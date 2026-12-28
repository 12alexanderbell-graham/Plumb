import Lean
import Lean.Elab.Frontend
import Lean.Util.CollectAxioms
import Lean.Util.CollectLevelParams

open Lean Meta Elab Tactic Command Term

/-!
# PlumbTacticRepl — Persistent Lean 4.35 Interactive Tactic REPL

Runs as a newline-delimited JSON-RPC server over stdin/stdout inside Lean 4.35's
`MetaM`/`TacticM` monad. Imports Mathlib modules ONCE per session, maintains an
immutable persistent proof-state table (`state_id -> GoalState`) for O(1) MCTS
backtracking, rejects `sorry`/`admit` by default, and kernel-checks extracted
proof terms via `Environment.addDecl` + `CollectAxioms.collect`.
-/

namespace PlumbTacticRepl

structure EnvEntry where
  env : Environment
  imports : Array String
  preamble : String

structure GoalStep where
  goalIdx : Nat
  beforeOpen : Nat := 0
  totalAfter : Nat := 0
  tactic : String

structure GoalState where
  env : Environment
  mctx : MetavarContext
  ngen : NameGenerator
  nextMacroScope : MacroScope
  goals : List MVarId
  rootMVar : MVarId
  theoremName : Name
  theoremType : Expr
  imports : Array String
  preamble : String
  localDefs : String
  history : Array GoalStep
  parentId : Option Nat

structure ReplState where
  baseEnvs : Array (Array String × Environment) := #[]
  envs : Array EnvEntry := #[]
  states : Array GoalState := #[]

private def errJson (msg : String) (elapsedMs : Nat := 0) : Json :=
  Json.mkObj [
    ("ok", Json.bool false),
    ("error", Json.str msg),
    ("elapsed_ms", Json.num elapsedMs)
  ]

private def fnv1aHex (s : String) : String :=
  let h : UInt64 := s.utf8ByteSize |> fun _ =>
    s.toUTF8.foldl (init := (14695981039346656037 : UInt64)) fun acc b =>
      (acc ^^^ b.toUInt64) * (1099511628211 : UInt64)
  let digits := "0123456789abcdef".toList.toArray
  Id.run do
    let mut out := ""
    let mut v := h
    for _ in [:16] do
      let nibble := (v >>> 60).toNat % 16
      out := out.push digits[nibble]!
      v := v <<< 4
    return out

private def formatSingleGoal (env : Environment) (mctx : MetavarContext) (g : MVarId) : IO Json := do
  let coreCtx : Core.Context := {
    fileName := "<repl>"
    fileMap := FileMap.ofString ""
    maxHeartbeats := 200000 * 1000
    maxRecDepth := 2000
  }
  let coreState : Core.State := { env := env }
  let metaState : Meta.State := { mctx := mctx }
  let action : MetaM Json := g.withContext do
    let lctx ← getLCtx
    let mut hyps : Array Json := #[]
    for ldecl in lctx do
      if !ldecl.isImplementationDetail then
        let ty ← instantiateMVars ldecl.type
        let tyStr := toString (← ppExpr ty)
        hyps := hyps.push (Json.mkObj [
          ("name", Json.str ldecl.userName.toString),
          ("type", Json.str tyStr)
        ])
    let tgt ← instantiateMVars (← g.getType)
    let tgtStr := toString (← ppExpr tgt)
    let ppFull := toString (← Meta.ppGoal g)
    return Json.mkObj [
      ("mvar_id", Json.str g.name.toString),
      ("hyps", Json.arr hyps),
      ("target", Json.str tgtStr),
      ("pp", Json.str ppFull)
    ]
  let ((res, _), _) ← (action.run {} metaState).toIO coreCtx coreState
  return res

private def formatGoalsAndHash (env : Environment) (mctx : MetavarContext) (goals : List MVarId) : IO (Array Json × String) := do
  let mut arr : Array Json := #[]
  let mut canonParts : Array String := #[]
  for g in goals do
    let j ← formatSingleGoal env mctx g
    arr := arr.push j
    let tgt := match j.getObjValAs? String "target" with | .ok s => s | .error _ => ""
    let hypsStr := match j.getObjVal? "hyps" with | .ok h => h.compress | .error _ => "[]"
    canonParts := canonParts.push (hypsStr ++ " |- " ++ tgt)
  let h := fnv1aHex (String.intercalate "\n===\n" canonParts.toList)
  return (arr, h)

private def isAllowedReplImport (s : String) : Bool :=
  let t := s.trimAscii.toString
  let mp (p : String) : Bool := t == p || t.startsWith (p ++ ".")
  if t == "Init" then true
  else if t.startsWith "Init." then
    !mp "Init.System" && !t.startsWith "Init.Data.IO" && !mp "Init.Internal"
  else if [
    "Std.Data", "Std.Sat", "Std.Classes", "Std.Tactic",
    "Batteries.Data", "Batteries.Classes", "Batteries.Logic",
    "Mathlib.Algebra", "Mathlib.AlgebraicGeometry", "Mathlib.AlgebraicTopology",
    "Mathlib.Analysis", "Mathlib.Basic", "Mathlib.CategoryTheory",
    "Mathlib.Combinatorics", "Mathlib.Computability", "Mathlib.Condensed",
    "Mathlib.Control", "Mathlib.Data", "Mathlib.Dynamics", "Mathlib.FieldTheory",
    "Mathlib.Geometry", "Mathlib.GroupTheory", "Mathlib.InformationTheory",
    "Mathlib.LinearAlgebra", "Mathlib.Logic", "Mathlib.MeasureTheory",
    "Mathlib.ModelTheory", "Mathlib.NumberTheory", "Mathlib.Order",
    "Mathlib.Probability", "Mathlib.RepresentationTheory", "Mathlib.RingTheory",
    "Mathlib.SetTheory", "Mathlib.Topology",
    "Mathlib.Tactic.Ring", "Mathlib.Tactic.Linarith", "Mathlib.Tactic.NormNum",
    "Mathlib.Tactic.Positivity", "Mathlib.Tactic.FieldSimp", "Mathlib.Tactic.LinearCombination",
    "Mathlib.Tactic.Nlinarith", "Mathlib.Tactic.Polyrith", "Mathlib.Tactic.Abel",
    "Mathlib.Tactic.Group", "Mathlib.Tactic.NoncommRing", "Mathlib.Tactic.IntervalCases",
    "Mathlib.Tactic.FinCases", "Mathlib.Tactic.FunProp", "Mathlib.Tactic.Continuity",
    "Mathlib.Tactic.Measurability", "Mathlib.Tactic.Bound", "Mathlib.Tactic.GCongr",
    "Mathlib.Tactic.PushNeg", "Mathlib.Tactic.Contrapose", "Mathlib.Tactic.ByContra",
    "Mathlib.Tactic.Tauto", "Mathlib.Tactic.Cases", "Mathlib.Tactic.Choose",
    "Mathlib.Tactic.Obtain", "Mathlib.Tactic.Rcases", "Mathlib.Tactic.Rintro",
    "Mathlib.Tactic.Use", "Mathlib.Tactic.Peel", "Mathlib.Tactic.Congr",
    "Mathlib.Tactic.Convert", "Mathlib.Tactic.Ext", "Mathlib.Tactic.Finiteness",
    "Mathlib.Tactic.NormCast", "Mathlib.Tactic.ModCases", "Mathlib.Tactic.Zify",
    "Mathlib.Tactic.Qify", "Mathlib.Tactic.Rify", "Mathlib.Tactic.Lift",
    "Mathlib.Tactic.SwapVar", "Mathlib.Tactic.WLOG", "Mathlib.Tactic.ClearExclamation",
    "Mathlib.Tactic.SimpRw", "Mathlib.Tactic.Set", "Mathlib.Tactic.Have",
    "Mathlib.Tactic.GeneralizeProofs", "Mathlib.Tactic.SplitIfs", "Mathlib.Tactic.CasesM",
    "Mathlib.Tactic.Simps", "Mathlib.Tactic.Monotonicity", "Mathlib.Tactic.Order",
    "Mathlib.Tactic.CC", "Mathlib.Tactic.ITauto", "Mathlib.Tactic.Sat",
    "Mathlib.Tactic.ApplyFun", "Mathlib.Tactic.CancelDenoms", "Mathlib.Tactic.Nontriviality",
    "Mathlib.Tactic.Generalize", "Mathlib.Tactic.ByCases"
  ].any mp then
    true
  else if t.startsWith "Checked." && !mp "Checked.Trust.NonVacuity" then
    true
  else
    false

private partial def isPrivateOpenSyntax (stx : Syntax) : Bool :=
  match stx with
  | .atom _ v => v.trimAscii.toString == "private"
  | .node _ _ args => args.any isPrivateOpenSyntax
  | _ => false

private def isReplAttrKind (k : Name) : Bool :=
  let s := k.toString
  s == "Lean.Parser.Term.attributes" ||
  s == "Lean.Parser.Term.attrInstance" ||
  s == "Lean.Parser.Command.attribute" ||
  s.startsWith "Lean.Parser.Attr."

private partial def checkSafeReplSyntax (stx : Syntax) (allowSorry : Bool := false) (inAttr : Bool := false) : Option String :=
  let badAtoms : List String := [
    "#eval", "#reduce", "#guard", "#guard_msgs", "#guard_expr", "#guard_panic", "#check", "#print", "#synth", "#exit",
    "run_cmd", "run_elab", "run_meta", "run_tac", "by_elab", "byElab", "conv_elab", "elab_as_elim",
    "initialize", "builtin_initialize", "unsafe", "opaque", "axiom", "partial", "partial_fixpoint", "meta",
    "elab", "elab_rules", "macro", "macro_rules", "syntax", "declare_syntax_cat", "syntax_cat",
    "simproc", "dsimproc", "simproc_decl", "dsimproc_decl", "builtin_simproc", "builtin_dsimproc",
    "sevalproc", "builtin_sevalproc", "seval", "cbv",
    "tactic_elab", "do_elab", "builtin_elab", "builtin_tactic", "scoped_macro",
    "parser", "formatter", "parenthesizer",
    "extern", "implemented_by", "csimp", "export", "init", "builtin_init", "include_str",
    "register_option", "set_option", "register_simp_attr", "prelude",
    "dbg_trace", "println!", "eprintln!", "native_decide", "bv_decide", "bv_check", "bv_normalize"
  ]
  let badAttrNames : List String := [
    "csimp", "implemented_by", "extern", "export", "init", "builtin_init",
    "simproc", "dsimproc", "simproc_decl", "dsimproc_decl", "builtin_simproc", "builtin_dsimproc",
    "sevalproc", "builtin_sevalproc", "seval", "cbv",
    "macro", "builtin_macro", "scoped_macro", "elab", "term_elab", "command_elab",
    "tactic", "tactic_elab", "do_elab", "builtin_elab", "builtin_tactic",
    "builtin_term_elab", "builtin_command_elab", "app_unexpander", "delab",
    "parser", "formatter", "parenthesizer"
  ]
  let badRoots : List Name := [`IO, `BaseIO, `EIO, `Lean, `Lake, `System, `Plausible, `ProofWidgets, `Qq, `Simproc, `DSimproc, `ByElab]
  let badMetaIdents : List String := [
    "modifyEnv", "addDeclWithoutChecking", "addAndCompile",
    "TermElabM", "TacticM", "MetaM", "CoreM", "CommandElabM", "MacroM"
  ]
  match stx with
  | .missing => none
  | .atom _ raw =>
    let v := raw.trimAscii.toString
    if badAtoms.contains v then some s!"forbidden REPL meta/escape atom `{v}`"
    else if v.startsWith "#" && v.length >= 2 && (match v.toList.drop 1 with | c :: _ => c.isAlpha || c == '_' | [] => false) then
      some s!"forbidden REPL hash command `{v}`"
    else if !allowSorry && (v == "sorry" || v == "admit") then some s!"forbidden `{v}` in REPL"
    else none
  | .ident _ _ val _ =>
    let vs := val.toString
    let lastComp := match val with | .str _ s => s | n => n.toString
    let hasBadStd :=
      (vs.splitOn "Std.Time").length > 1 || (vs.splitOn "Std.Net").length > 1 ||
      (vs.splitOn "Std.Sync").length > 1 || (vs.splitOn "Std.Internal").length > 1 ||
      (vs.splitOn "Std.Async").length > 1 || (vs.splitOn "Std.Http").length > 1 ||
      (vs.splitOn "System.FilePath").length > 1
    if inAttr && (badAttrNames.contains vs || badAttrNames.contains lastComp) then
      some s!"forbidden REPL attribute `@{vs}`"
    else if badRoots.contains val.getRoot || val.components.any (fun c => badRoots.contains c) || hasBadStd ||
       badMetaIdents.contains vs || badMetaIdents.contains lastComp then
      some s!"forbidden REPL system/meta identifier `{vs}`"
    else if vs == "native_decide" || vs == "bv_decide" || vs == "bv_check" || vs == "sorryAx" || vs == "ofReduceBool" || vs == "ofReduceNat" || vs == "trustCompiler" ||
            lastComp == "native_decide" || lastComp == "bv_decide" || lastComp == "bv_check" || lastComp == "sorryAx" || lastComp == "ofReduceBool" || lastComp == "ofReduceNat" || lastComp == "trustCompiler" then
      some s!"forbidden REPL kernel-bypass identifier `{vs}`"
    else if !allowSorry && (vs == "sorry" || vs == "admit" || lastComp == "sorry" || lastComp == "admit") then
      some s!"forbidden `{vs}` in REPL"
    else none
  | .node _ kind args =>
    let ks := kind.toString
    let kl := ks.toLower
    let nextInAttr := inAttr || isReplAttrKind kind
    let badKindSubstrs : List String := [
      "Command.axiom", "Command.unsafe", "Command.opaque", "Command.partial", "Command.meta",
      "Command.eval", "Command.reduce", "Command.guard", "Command.run_cmd", "Command.run_elab", "Command.run_meta",
      "Command.initialize", "Command.builtin_initialize",
      "Command.elab", "Command.macro", "Command.syntax", "Command.notation", "Command.mixfix",
      "Command.prefix", "Command.infix", "Command.postfix", "Command.register_option", "Command.set_option",
      "Term.set_option", "Tactic.set_option",
      "Command.simproc", "Command.dsimproc"
    ]
    if badKindSubstrs.any (fun sub => (ks.splitOn sub).length > 1) ||
       (kl.splitOn "simproc").length > 1 || (kl.splitOn "sevalproc").length > 1 ||
       (kl.splitOn "openprivate").length > 1 || (kl.splitOn "exportprivate").length > 1 ||
       (kl.splitOn "by_elab").length > 1 || (kl.splitOn "byelab").length > 1 || (kl.splitOn "conv_elab").length > 1 then
      some s!"forbidden REPL command/tactic kind `{ks}`"
    else if (ks.endsWith ".open" || ks.endsWith ".export") && isPrivateOpenSyntax stx then
      some s!"forbidden REPL `open private` / `export private` `{ks}`"
    else
      args.foldl (fun acc a => match acc with | some e => some e | none => checkSafeReplSyntax a allowSorry nextInAttr) none

private def elabCommandsIntoEnv (baseEnv : Environment) (code : String) (maxHb : Nat := 400000) : IO (Except String Environment) := do
  if code.trimAscii.toString.isEmpty then
    return .ok baseEnv
  let inputCtx := Parser.mkInputContext code "<preamble>"
  let opts := Options.empty.set `maxHeartbeats maxHb
  let mut cmdState := Command.mkState baseEnv {} opts
  let mut parserState : Parser.ModuleParserState := {}
  let cmdCtx : Command.Context := {
    fileName := "<preamble>"
    fileMap := inputCtx.fileMap
    snap? := none
    cancelTk? := none
  }
  let mut cmdFuel : Nat := 20000
  while true do
    if cmdFuel == 0 then
      return .error "REPL command count exceeded 20000 fuel limit"
    cmdFuel := cmdFuel - 1
    let (stx, nextParserState, msgLog) := Parser.parseCommand inputCtx { env := cmdState.env, options := opts } parserState cmdState.messages
    parserState := nextParserState
    cmdState := { cmdState with messages := msgLog }
    if Parser.isTerminalCommand stx then
      break
    if let some viol := checkSafeReplSyntax stx false then
      return .error s!"REPL security gate rejected command: {viol}"
    match ← ((Command.elabCommandTopLevel stx).run cmdCtx |>.run cmdState).toIO' with
    | .error ex =>
      return .error (← ex.toMessageData.toString)
    | .ok (_, nextCmdState) =>
      cmdState := nextCmdState
  if cmdState.messages.hasErrors then
    let mut errs : Array String := #[]
    for m in cmdState.messages.toList do
      if m.severity == .error then
        errs := errs.push (← m.toString)
    return .error (String.intercalate "\n" errs.toList)
  return .ok cmdState.env

private def handleLoadHeader (req : Json) (stRef : IO.Ref ReplState) : IO Json := do
  let t0 ← IO.monoMsNow
  let imports : Array String := match req.getObjValAs? (Array String) "imports" with
    | .ok arr => if arr.isEmpty then #["Init"] else arr
    | .error _ => #["Init"]
  let preamble : String := match req.getObjValAs? String "preamble" with
    | .ok s => s
    | .error _ => ""
  for impName in imports do
    if !isAllowedReplImport impName then
      return errJson s!"REPL security gate rejected forbidden import `{impName}`" ((← IO.monoMsNow) - t0)
  let impArr : Array Import := imports.map fun s => { module := s.toName }
  try
    let st0 ← stRef.get
    let cachedBase? := st0.baseEnvs.findSome? fun (imps, bEnv) => if imps == imports then some bEnv else none
    let baseEnv ← match cachedBase? with
      | some bEnv => pure bEnv
      | none =>
        let bEnv ← importModules impArr {} (trustLevel := 0) (loadExts := true)
        let st1 ← stRef.get
        stRef.set { st1 with baseEnvs := st1.baseEnvs.push (imports, bEnv) }
        pure bEnv
    let envRes ← elabCommandsIntoEnv baseEnv preamble
    match envRes with
    | .error e =>
      let dt := (← IO.monoMsNow) - t0
      return errJson s!"preamble elaboration failed: {e}" dt
    | .ok env =>
      let st ← stRef.get
      let envId := st.envs.size
      stRef.set { st with envs := st.envs.push { env, imports, preamble } }
      let dt := (← IO.monoMsNow) - t0
      return Json.mkObj [
        ("ok", Json.bool true),
        ("env_id", Json.num envId),
        ("imports", Json.arr (imports.map Json.str)),
        ("elapsed_ms", Json.num dt)
      ]
  catch e =>
    let dt := (← IO.monoMsNow) - t0
    return errJson s!"importModules failed: {e}" dt

private def handleStartGoal (req : Json) (stRef : IO.Ref ReplState) : IO Json := do
  let t0 ← IO.monoMsNow
  let envId : Nat := match req.getObjValAs? Nat "env_id" with | .ok n => n | .error _ => 0
  let thmNameStr : String := match req.getObjValAs? String "theorem_name" with | .ok s => if s.isEmpty then "main" else s | .error _ => "main"
  let thmTypeStr : String := match req.getObjValAs? String "theorem_type" with | .ok s => s | .error _ => ""
  let localDefs : String := match req.getObjValAs? String "local_defs" with | .ok s => s | .error _ => ""
  let levelNames : List Name :=
    match req.getObjValAs? (Array String) "level_params" with
    | .ok arr => (arr.toList.filter (!·.trimAscii.isEmpty)).map (fun s => Name.mkSimple s.trimAscii.toString)
    | .error _ => []
  let maxHb : Nat := match req.getObjValAs? Nat "max_heartbeats" with | .ok n => min (max n 20000) 2000000 | .error _ => 250000
  if thmTypeStr.trimAscii.isEmpty then
    return errJson "theorem_type is required" ((← IO.monoMsNow) - t0)
  let st ← stRef.get
  if st.states.size >= 8192 then
    return errJson "REPL state table capacity (8192) reached; send `clear_states` before starting new search trees" ((← IO.monoMsNow) - t0)
  if h : envId < st.envs.size then
    let entry := st.envs[envId]
    let envRes ← elabCommandsIntoEnv entry.env localDefs maxHb
    match envRes with
    | .error e =>
      return errJson s!"local_defs elaboration failed: {e}" ((← IO.monoMsNow) - t0)
    | .ok env =>
      match Parser.runParserCategory env `term thmTypeStr "<goal>" with
      | .error parseErr =>
        return errJson s!"failed to parse theorem_type: {parseErr}" ((← IO.monoMsNow) - t0)
      | .ok termStx =>
        if let some viol := checkSafeReplSyntax termStx false then
          return errJson s!"REPL security gate rejected theorem_type: {viol}" ((← IO.monoMsNow) - t0)
        let coreCtx : Core.Context := {
          fileName := "<goal>"
          fileMap := FileMap.ofString thmTypeStr
          maxHeartbeats := maxHb * 1000
          maxRecDepth := 2000
          options := ({} : Options).setBool `autoImplicit true
        }
        let coreState : Core.State := { env := env }
        let thmName := thmNameStr.toName
        let termStateInit : Term.State := { levelNames := levelNames }
        let elabAction : TermElabM (Expr × MVarId × String) := do
          let ty ← Term.elabType termStx
          Term.synthesizeSyntheticMVarsNoPostponing
          let ty ← instantiateMVars ty
          let ppAllInit ← withOptions (fun o => o.setBool `pp.all true) do
            pure (toString (← ppExpr ty))
          let mvar ← Meta.mkFreshExprMVar (some ty) .syntheticOpaque thmName
          return (ty, mvar.mvarId!, ppAllInit)
        try
          let resIO ← (((elabAction.run {} termStateInit).run {}).run coreCtx coreState).toIO'
          match resIO with
          | .error ex =>
            return errJson s!"theorem_type elaboration failed: {← ex.toMessageData.toString}" ((← IO.monoMsNow) - t0)
          | .ok ((((ty, rootMVar, ppAllInit), _termState), metaState), cs) =>
            if cs.messages.hasErrors then
              let mut errs : Array String := #[]
              for m in cs.messages.toList do
                if m.severity == .error then
                  errs := errs.push (← m.toString)
              return errJson s!"theorem_type elaboration failed: {String.intercalate "\n" errs.toList}" ((← IO.monoMsNow) - t0)
            let goals := [rootMVar]
            let (goalsJson, gHash) ← formatGoalsAndHash cs.env metaState.mctx goals
            let curSt ← stRef.get
            let sid := curSt.states.size
            let gs : GoalState := {
              env := cs.env
              mctx := metaState.mctx
              ngen := cs.ngen
              nextMacroScope := cs.nextMacroScope
              goals := goals
              rootMVar := rootMVar
              theoremName := thmName
              theoremType := ty
              imports := entry.imports
              preamble := entry.preamble
              localDefs := localDefs
              history := #[]
              parentId := none
            }
            stRef.set { curSt with states := curSt.states.push gs }
            let dt := (← IO.monoMsNow) - t0
            return Json.mkObj [
              ("ok", Json.bool true),
              ("state_id", Json.num sid),
              ("solved", Json.bool false),
              ("pp_all_type", Json.str ppAllInit),
              ("goal_count", Json.num goals.length),
              ("goals", Json.arr goalsJson),
              ("goal_hash", Json.str gHash),
              ("elapsed_ms", Json.num dt)
            ]
        catch e =>
          return errJson s!"theorem_type elaboration failed: {e}" ((← IO.monoMsNow) - t0)
  else
    return errJson s!"invalid env_id: {envId}" ((← IO.monoMsNow) - t0)

private def parseTacticInput (env : Environment) (tacStr : String) : Except String Syntax :=
  match Parser.runParserCategory env `tactic tacStr "<tactic>" with
  | .ok stx => .ok stx
  | .error e1 =>
    -- Fallback for multi-line / multi-tactic blocks: parse `by\n  ...` as a term and extract `tacticSeq`
    let indented := String.intercalate "\n" ((tacStr.splitOn "\n").map fun l => "  " ++ l)
    match Parser.runParserCategory env `term ("by\n" ++ indented) "<tactic>" with
    | .ok byStx =>
      if byStx.getNumArgs >= 2 then .ok (byStx.getArg 1)
      else .error e1
    | .error _ => .error e1

private def handleApplyTactic (req : Json) (stRef : IO.Ref ReplState) : IO Json := do
  let t0 ← IO.monoMsNow
  let sid : Nat := match req.getObjValAs? Nat "state_id" with | .ok n => n | .error _ => 0
  let goalIdx : Nat := match req.getObjValAs? Nat "goal_idx" with | .ok n => n | .error _ => 0
  let tacStr : String := match req.getObjValAs? String "tactic" with | .ok s => s | .error _ => ""
  let maxHb : Nat := match req.getObjValAs? Nat "max_heartbeats" with | .ok n => min (max n 10000) 2000000 | .error _ => 150000
  let allowSorry : Bool := match req.getObjValAs? Bool "allow_sorry" with | .ok b => b | .error _ => false
  if tacStr.trimAscii.toString.isEmpty then
    return errJson "tactic is required" ((← IO.monoMsNow) - t0)
  let st ← stRef.get
  if st.states.size >= 8192 then
    return errJson "REPL state table capacity (8192) reached; send `clear_states` to reclaim memory" ((← IO.monoMsNow) - t0)
  if h : sid < st.states.size then
    let gs := st.states[sid]
    if gs.goals.isEmpty then
      return errJson "state already has no open goals" ((← IO.monoMsNow) - t0)
    if goalIdx >= gs.goals.length then
      return errJson s!"goal_idx {goalIdx} out of range (goal_count={gs.goals.length})" ((← IO.monoMsNow) - t0)
    match parseTacticInput gs.env tacStr with
    | .error parseErr =>
      return errJson s!"tactic parse error: {parseErr}" ((← IO.monoMsNow) - t0)
    | .ok tacStx =>
      if let some viol := checkSafeReplSyntax tacStx allowSorry then
        return errJson s!"REPL security gate rejected tactic: {viol}" ((← IO.monoMsNow) - t0)
      let targetGoal := gs.goals[goalIdx]!
      let beforeGoals := gs.goals.take goalIdx
      let afterGoals := gs.goals.drop (goalIdx + 1)
      let coreCtx : Core.Context := {
        fileName := "<tactic>"
        fileMap := FileMap.ofString tacStr
        maxHeartbeats := maxHb * 1000
        maxRecDepth := 2000
      }
      let coreState : Core.State := {
        env := gs.env
        ngen := gs.ngen
        nextMacroScope := gs.nextMacroScope
      }
      let metaState : Meta.State := { mctx := gs.mctx }
      let tacAction : TermElabM (List MVarId × Bool) := do
        let remaining ← Tactic.run targetGoal (Tactic.evalTactic tacStx)
        Term.synthesizeSyntheticMVarsNoPostponing
        let mut openGoals : List MVarId := []
        for g in beforeGoals ++ remaining ++ afterGoals do
          if !(← g.isAssigned) && !openGoals.contains g then
            openGoals := openGoals ++ [g]
        let rootVal ← instantiateMVars (mkMVar gs.rootMVar)
        return (openGoals, rootVal.hasSorry)
      try
        let resIO ← (((tacAction.run {}).run {} metaState).run coreCtx coreState).toIO'
        match resIO with
        | .error ex =>
          return errJson s!"tactic failed: {← ex.toMessageData.toString}" ((← IO.monoMsNow) - t0)
        | .ok ((((newGoals, usedSorry), _ts), ms), cs) =>
          if cs.messages.hasErrors then
            let mut errs : Array String := #[]
            for m in cs.messages.toList do
              if m.severity == .error then
                errs := errs.push (← m.toString)
            return errJson (String.intercalate "\n" errs.toList) ((← IO.monoMsNow) - t0)
          if usedSorry && !allowSorry then
            return errJson "sorry/admit is forbidden in tactic steps" ((← IO.monoMsNow) - t0)
          let solved := newGoals.isEmpty && !usedSorry
          let (goalsJson, gHash) ← formatGoalsAndHash cs.env ms.mctx newGoals
          let curSt ← stRef.get
          let newSid := curSt.states.size
          let beforeOpenCount := (beforeGoals.filter (fun g => newGoals.contains g)).length
          let newGs : GoalState := {
            gs with
            env := cs.env
            mctx := ms.mctx
            ngen := cs.ngen
            nextMacroScope := cs.nextMacroScope
            goals := newGoals
            history := gs.history.push {
              goalIdx,
              beforeOpen := beforeOpenCount,
              totalAfter := newGoals.length,
              tactic := tacStr
            }
            parentId := some sid
          }
          stRef.set { curSt with states := curSt.states.push newGs }
          let dt := (← IO.monoMsNow) - t0
          return Json.mkObj [
            ("ok", Json.bool true),
            ("state_id", Json.num newSid),
            ("parent_id", Json.num sid),
            ("solved", Json.bool solved),
            ("used_sorry", Json.bool usedSorry),
            ("goal_count", Json.num newGoals.length),
            ("goals", Json.arr goalsJson),
            ("goal_hash", Json.str gHash),
            ("tactic", Json.str tacStr),
            ("elapsed_ms", Json.num dt)
          ]
      catch e =>
        return errJson s!"tactic failed: {e}" ((← IO.monoMsNow) - t0)
  else
    return errJson s!"invalid state_id: {sid}" ((← IO.monoMsNow) - t0)

private def renderStandaloneLean (gs : GoalState) (typeStr : String) (levelParams : List Name := []) : String :=
  let impLines := gs.imports.toList.filter (· != "Init") |>.map (fun m => s!"import {m}")
  let header := if impLines.isEmpty then "" else String.intercalate "\n" impLines ++ "\n\n"
  let preStr := gs.preamble.trimAscii.toString
  let pre := if preStr.isEmpty then "" else preStr ++ "\n\n"
  let ldefsStr := gs.localDefs.trimAscii.toString
  let ldefs := if ldefsStr.isEmpty then "" else ldefsStr ++ "\n\n"
  let univHdr :=
    if levelParams.isEmpty then ""
    else "universe " ++ String.intercalate " " (levelParams.map (·.toString)) ++ "\n\n"
  let tacLines := gs.history.toList.map fun step =>
    let body := step.tactic.trimAscii.toString
    let bodyFocused :=
      if (body.splitOn "\n").length > 1 then
        "  focus\n" ++ String.intercalate "\n" ((body.splitOn "\n").map ("    " ++ ·))
      else
        s!"  focus ({body})"
    if step.goalIdx == 0 then
      bodyFocused
    else
      let rotBack :=
        if step.beforeOpen > 0 && step.beforeOpen < step.totalAfter then
          s!"\n  rotate_right {step.beforeOpen}"
        else
          ""
      s!"  rotate_left {step.goalIdx}\n{bodyFocused}{rotBack}"
  let tacBlock := String.intercalate "\n" tacLines
  s!"{header}{pre}{ldefs}{univHdr}theorem {gs.theoremName} : {typeStr} := by\n{tacBlock}\n"

private def handleExtractProof (req : Json) (stRef : IO.Ref ReplState) : IO Json := do
  let t0 ← IO.monoMsNow
  let sid : Nat := match req.getObjValAs? Nat "state_id" with | .ok n => n | .error _ => 0
  let st ← stRef.get
  if h : sid < st.states.size then
    let gs := st.states[sid]
    if !gs.goals.isEmpty then
      return errJson s!"cannot extract proof: {gs.goals.length} unsolved goal(s) remain" ((← IO.monoMsNow) - t0)
    let coreCtx : Core.Context := {
      fileName := "<extract>"
      fileMap := FileMap.ofString ""
      maxHeartbeats := 400000 * 1000
      maxRecDepth := 2000
    }
    let coreState : Core.State := {
      env := gs.env
      ngen := gs.ngen
      nextMacroScope := gs.nextMacroScope
    }
    let metaState : Meta.State := { mctx := gs.mctx }
    let action : MetaM (String × String × String × List Name × Array String) := do
      let val ← instantiateMVars (mkMVar gs.rootMVar)
      let ty ← instantiateMVars gs.theoremType
      if val.hasSorry then
        throwError "extracted proof term contains sorry"
      if val.hasExprMVar then
        throwError "extracted proof term contains unassigned metavariables"
      let tyStr := toString (← ppExpr ty)
      let ppAllStr ← withOptions (fun o => o.setBool `pp.all true) do
        pure (toString (← ppExpr ty))
      let valStr := toString (← ppExpr val)
      let lparams := (Lean.collectLevelParams (Lean.collectLevelParams {} ty) val).params.toList
      let declName := Name.mkSimple s!"_repl_checked_{gs.theoremName.toString.replace "." "_"}"
      let decl := Declaration.thmDecl {
        name := declName
        levelParams := lparams
        type := ty
        value := val
      }
      Lean.addDecl decl
      let axioms ← Lean.collectAxioms declName
      return (tyStr, ppAllStr, valStr, lparams, axioms.map (·.toString))
    try
      let resIO ← ((action.run {} metaState).run coreCtx coreState).toIO'
      match resIO with
      | .error ex =>
        return errJson s!"proof extraction failed: {← ex.toMessageData.toString}" ((← IO.monoMsNow) - t0)
      | .ok (((tyStr, ppAllStr, valStr, lparams, axioms), _ms), _cs) =>
        let allowedAxioms : List String := ["propext", "Classical.choice", "Quot.sound"]
        let badAxioms := axioms.toList.filter (fun ax => !allowedAxioms.contains ax)
        if !badAxioms.isEmpty then
          return errJson s!"proof extraction rejected forbidden/non-standard axioms: {badAxioms}" ((← IO.monoMsNow) - t0)
        let tacArr := gs.history.map fun s => Json.mkObj [("goal_idx", Json.num s.goalIdx), ("tactic", Json.str s.tactic)]
        let leanSrc := renderStandaloneLean gs tyStr lparams
        let dt := (← IO.monoMsNow) - t0
        return Json.mkObj [
          ("ok", Json.bool true),
          ("kernel_checked", Json.bool true),
          ("theorem_name", Json.str gs.theoremName.toString),
          ("pp_type", Json.str tyStr),
          ("pp_all_type", Json.str ppAllStr),
          ("statement_representation", Json.str s!"PP_ALL:{ppAllStr}"),
          ("level_params", Json.arr (lparams.toArray.map (fun l => Json.str l.toString))),
          ("axioms", Json.arr (axioms.map Json.str)),
          ("tactic_steps", Json.arr tacArr),
          ("proof_term", Json.str valStr),
          ("lean_source", Json.str leanSrc),
          ("elapsed_ms", Json.num dt)
        ]
    catch e =>
      return errJson s!"proof extraction failed: {e}" ((← IO.monoMsNow) - t0)
  else
    return errJson s!"invalid state_id: {sid}" ((← IO.monoMsNow) - t0)

private def handleCheckConstsInEnv (req : Json) (stRef : IO.Ref ReplState) : IO Json := do
  let t0 ← IO.monoMsNow
  let envId : Nat := match req.getObjValAs? Nat "env_id" with | .ok n => n | .error _ => 0
  let names : Array String := match req.getObjValAs? (Array String) "names" with | .ok a => a | .error _ => #[]
  let st ← stRef.get
  if h : envId < st.envs.size then
    let env := st.envs[envId].env
    let mut present : Array String := #[]
    for nm in names do
      let n := nm.toName
      if env.contains n then
        present := present.push nm
    let dt := (← IO.monoMsNow) - t0
    return Json.mkObj [
      ("ok", Json.bool true),
      ("present", Json.arr (present.map Json.str)),
      ("elapsed_ms", Json.num dt)
    ]
  else
    return errJson s!"invalid env_id: {envId}" ((← IO.monoMsNow) - t0)

private def handleRequest (line : String) (stRef : IO.Ref ReplState) : IO (Bool × Json) := do
  match Json.parse line with
  | .error e => return (true, errJson s!"invalid JSON: {e}")
  | .ok req =>
    let cmd : String := match req.getObjValAs? String "cmd" with | .ok s => s | .error _ => ""
    match cmd with
    | "ping" =>
      return (true, Json.mkObj [("ok", Json.bool true), ("version", Json.str "PlumbTacticRepl-v1-lean4.35")])
    | "load_header" =>
      return (true, ← handleLoadHeader req stRef)
    | "check_consts_in_env" =>
      return (true, ← handleCheckConstsInEnv req stRef)
    | "start_goal" =>
      return (true, ← handleStartGoal req stRef)
    | "apply_tactic" =>
      return (true, ← handleApplyTactic req stRef)
    | "extract_proof" =>
      return (true, ← handleExtractProof req stRef)
    | "clear_states" =>
      let st ← stRef.get
      stRef.set { st with states := #[] }
      return (true, Json.mkObj [("ok", Json.bool true), ("cleared", Json.bool true)])
    | "quit" =>
      return (false, Json.mkObj [("ok", Json.bool true), ("bye", Json.bool true)])
    | _ =>
      return (true, errJson s!"unknown cmd: {cmd}")

end PlumbTacticRepl

unsafe def main (_args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let stRef ← IO.mkRef ({} : PlumbTacticRepl.ReplState)
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  while true do
    let line ← stdin.getLine
    if line.isEmpty then
      break
    let trimmed := line.trimAscii.toString
    if trimmed.isEmpty then
      continue
    let (keepGoing, resp) ← PlumbTacticRepl.handleRequest trimmed stRef
    stdout.putStrLn resp.compress
    stdout.flush
    if !keepGoing then
      break
  return 0
