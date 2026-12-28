import Lean
open Lean Parser

/-!
# OpenClose Repaired Plumb — Real Lean 4.35 CST Pre-Elaboration Gate (`PlumbCstGate.lean`)

Closes `T2-CRIT-2` & `T2-MIN-4` at root cause:
Uses Lean 4.35's OWN `Lean.Parser.parseHeader` + `Lean.Parser.parseCommand` in pure syntax mode
(ZERO elaboration, ZERO `#eval` execution, ZERO `run_cmd` execution, ZERO macro expansion,
`trustLevel := 0`) so lexer/string/comment/guillemet/raw-string phase-inversion exploits like
`Foo.s! "{"` and `Foo.r"\"` are structurally impossible!

Usage:
  PlumbCstGate [--permitted-axiom <Name>]... [--check-axioms-mode] <file1.lean> [<file2.lean> ...]
-/

def externalLibRoots : List Name :=
  [`Init, `Std, `Lean, `Lake, `System, `Batteries, `Mathlib, `Checked, `Aesop, `Qq, `ProofWidgets, `Plausible, `ImportGraph, `LeanSearchClient, `Cli]

/-- T2-20261205R3-CRIT-2 + R3-MIN-1: Strict pure-math import ALLOWLIST (replaces single-module denylist whack-a-mole).
    Rejects `Lean`, `Lake`, `System`, `Plausible`, `ProofWidgets`, `Qq`, `Aesop`, bare `Std`/`Batteries`/`Mathlib`/`Mathlib.Tactic`,
    `Std.Time/Net/Sync/Internal.*`, `Batteries.Tactic.*`, `Mathlib.Util.*`, `Mathlib.Tactic.{RunCmd,Eval,Widget,Linter,Explode,Check}`,
    `Checked.Trust.NonVacuity`, and ANY unallowlisted external library module by default! -/
def isAllowedPureMathImport (m : Name) : Bool :=
  let s := m.toString
  let matchesPref (p : String) : Bool := s == p || s.startsWith (p ++ ".")
  let matchesSub (p : String) : Bool := s.startsWith (p ++ ".")
  if s == "Init" then true
  else if matchesSub "Init" then
    !matchesPref "Init.System" && !s.startsWith "Init.Data.IO" && !matchesPref "Init.Internal"
  else if matchesPref "Std.Data" || matchesPref "Std.Sat" || matchesPref "Std.Classes" || matchesPref "Std.Tactic" then
    true
  else if matchesPref "Batteries.Data" || matchesPref "Batteries.Classes" || matchesPref "Batteries.Logic" then
    true
  else if matchesPref "Mathlib.Algebra" ||
          matchesPref "Mathlib.AlgebraicGeometry" ||
          matchesPref "Mathlib.AlgebraicTopology" ||
          matchesPref "Mathlib.Analysis" ||
          matchesPref "Mathlib.Basic" ||
          matchesPref "Mathlib.CategoryTheory" ||
          matchesPref "Mathlib.Combinatorics" ||
          matchesPref "Mathlib.Computability" ||
          matchesPref "Mathlib.Condensed" ||
          matchesPref "Mathlib.Control" ||
          matchesPref "Mathlib.Data" ||
          matchesPref "Mathlib.Dynamics" ||
          matchesPref "Mathlib.FieldTheory" ||
          matchesPref "Mathlib.Geometry" ||
          matchesPref "Mathlib.GroupTheory" ||
          matchesPref "Mathlib.InformationTheory" ||
          matchesPref "Mathlib.LinearAlgebra" ||
          matchesPref "Mathlib.Logic" ||
          matchesPref "Mathlib.MeasureTheory" ||
          matchesPref "Mathlib.ModelTheory" ||
          matchesPref "Mathlib.NumberTheory" ||
          matchesPref "Mathlib.Order" ||
          matchesPref "Mathlib.Probability" ||
          matchesPref "Mathlib.RepresentationTheory" ||
          matchesPref "Mathlib.RingTheory" ||
          matchesPref "Mathlib.SetTheory" ||
          matchesPref "Mathlib.Topology" then
    true
  else if [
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
  ].any matchesPref then
    true
  else if matchesSub "Checked" && !matchesPref "Checked.Trust.NonVacuity" then
    true
  else
    false

def isAllowedAirgappedMathImport (m : Name) : Bool :=
  if isAllowedPureMathImport m then true
  else
    let s := m.toString
    let matchesPref (p : String) : Bool := s == p || s.startsWith (p ++ ".")
    if matchesPref "Mathlib" then
      !matchesPref "Mathlib.Tactic.RunCmd" && !matchesPref "Mathlib.Tactic.Eval" && !matchesPref "Mathlib.Tactic.Widget"
    else if matchesPref "Aesop" then
      true
    else if matchesPref "Batteries" then
      !matchesPref "Batteries.Tactic.OpenPrivate" && !matchesPref "Batteries.Tactic.Lint" && !matchesPref "Batteries.CodeAction"
    else if s.startsWith "Std." then
      matchesPref "Std.Data" || matchesPref "Std.Sat" || matchesPref "Std.Classes" ||
      matchesPref "Std.Tactic" || matchesPref "Std.Do" || matchesPref "Std.WP"
    else
      false

def isAllowedImportInMode (m : Name) (localMods : Array Name) (checkAxiomsMode : Bool) (fullMathlibMode : Bool := false) : Bool :=
  if isAllowedPureMathImport m then
    true
  else if fullMathlibMode then
    isAllowedAirgappedMathImport m || (!externalLibRoots.contains m.getRoot && (localMods.isEmpty || localMods.contains m))
  else if checkAxiomsMode then
    -- Legacy Plumb `runs/**/Closure*.lean` files import exact `Mathlib` or local run siblings (never Plausible/ProofWidgets/Qq/Std/Batteries/Lean/Lake/System!)
    m == `Mathlib || !externalLibRoots.contains m.getRoot
  else
    -- Standard untrusted OpenClose proof mode: STRICT pure-math allowlist + explicitly staged non-library local artifact modules only!
    !externalLibRoots.contains m.getRoot && (localMods.isEmpty || localMods.contains m)

def isTrustedLibImport (m : Name) (checkAxiomsMode : Bool) (fullMathlibMode : Bool := false) : Bool :=
  isAllowedPureMathImport m || (fullMathlibMode && isAllowedAirgappedMathImport m) || (checkAxiomsMode && m == `Mathlib)

def forbiddenAttrNames : List String := [
  "implemented_by", "csimp", "extern", "export", "init", "builtin_init",
  "app_unexpander", "delab", "formatter", "parenthesizer",
  "command_elab", "term_elab", "tactic_elab", "do_elab", "tactic",
  "macro", "elab", "builtin_macro", "builtin_elab", "builtin_term_elab",
  "builtin_command_elab", "builtin_tactic", "scoped_macro", "parser", "unsafe",
  "simproc", "dsimproc", "simproc_decl", "dsimproc_decl",
  "builtin_simproc", "builtin_dsimproc", "sevalproc", "builtin_sevalproc",
  "seval", "cbv", "elab_as_elim"
]

def alwaysForbiddenMetaAtoms : List String := [
  "#eval", "#reduce", "#guard", "#guard_msgs", "#guard_expr", "#guard_panic",
  "eval%", "sudo_set_option",
  "run_cmd", "run_elab", "run_meta", "run_tac",
  "by_elab", "byElab", "conv_elab", "elab_as_elim",
  "initialize", "builtin_initialize",
  "simproc", "dsimproc", "simproc_decl", "dsimproc_decl",
  "builtin_simproc", "builtin_dsimproc", "builtin_simproc_decl", "builtin_dsimproc_decl",
  "simproc_pattern%", "sevalproc", "builtin_sevalproc",
  "plausible", "mk_rpc_widget%", "compile_def%", "compile_inductive%", "notation3",
  "register_tactic_tag", "register_error_explanation", "partial_fixpoint",
  "unsafe", "opaque", "include_str", "dbg_trace", "println!", "eprintln!"
]

def forbiddenMetaAtoms : List String :=
  alwaysForbiddenMetaAtoms ++ [
    "#check", "#print", "#synth", "#exit",
    "macro", "macro_rules", "syntax", "declare_syntax_cat", "syntax_cat",
    "elab", "elab_rules", "notation", "infix", "infixl", "infixr", "prefix", "postfix",
    "partial", "prelude", "register_option", "register_simp_attr", "set_option"
  ]

def forbiddenSorryAtoms : List String := [
  "sorry", "admit", "native_decide"
]

def forbiddenMetaIdents : List String := [
  "modifyEnv", "addDeclWithoutChecking", "addAndCompile",
  "eval%", "sudo_set_option",
  "debug.skipKernelTC", "skipKernelTC", "debug.byAsSorry", "byAsSorry",
  "debug.proofAsSorry", "proofAsSorry", "debug.terminalTacticsAsSorry", "terminalTacticsAsSorry",
  "dbg_trace", "println!", "eprintln!", "include_str",
  "run_cmd", "run_elab", "run_meta", "run_tac",
  "by_elab", "byElab", "conv_elab", "elab_as_elim",
  "plausible", "Plausible", "ProofWidgets", "Qq",
  "TermElabM", "TacticM", "MetaM", "CoreM", "CommandElabM", "MacroM",
  "IO", "BaseIO", "EIO"
]

def forbiddenSorryIdents : List String := [
  "sorry", "admit", "sorryAx", "native_decide",
  "ofReduceBool", "ofReduceNat", "trustCompiler",
  "Lean.ofReduceBool", "Lean.ofReduceNat", "Lean.trustCompiler"
]

def alwaysForbiddenCmdKindSubstrs : List String := [
  "Command.eval", "Command.reduce", "Command.guard", "Command.run_cmd",
  "Command.run_elab", "Command.run_meta", "Command.initialize", "Command.builtin_initialize",
  "Command.opaque", "Command.unsafe", "Command.meta",
  "Command.simproc", "Command.dsimproc", "simproc", "Simproc",
  "sevalproc", "Sevalproc", "plausible", "Plausible", "ProofWidgets",
  "mk_rpc_widget", "compile_def", "compile_inductive", "notation3",
  "register_tactic_tag", "register_error_explanation", "partial_fixpoint",
  "openPrivate", "exportPrivate",
  "by_elab", "byElab", "ByElab", "conv_elab", "elab_as_elim"
]

def forbiddenCmdKindSubstrs : List String :=
  alwaysForbiddenCmdKindSubstrs ++ [
    "Command.syntax", "Command.macro", "Command.elab", "Command.notation", "Command.mixfix",
    "Command.prefix", "Command.infix", "Command.postfix",
    "Command.partial", "Command.register_option", "Command.set_option"
  ]

structure FileScanState where
  metaViolations : Array String := #[]
  sorryViolations : Array String := #[]
  junkViolations : Array String := #[]
  declaredTheorems : Array String := #[]
  declaredAxioms : Array String := #[]
  explicitPrintAxioms : Array String := #[]
  hasSorry : Bool := false
  hasCustomAxiom : Bool := false
  hasSafeLocalNotation : Bool := false

def pushUnique (arr : Array String) (v : String) : Array String :=
  if arr.contains v then arr else arr.push v

def isAttrKind (k : Name) : Bool :=
  let s := k.toString
  s == "Lean.Parser.Command.attribute" ||
    s == "Lean.Parser.Term.attributes" ||
    s == "Lean.Parser.Term.attrInstance" ||
    s.startsWith "Lean.Parser.Attr."

def lastComponentStr (n : Name) : String :=
  match n with
  | .str _ s => s
  | _ => n.toString

partial def firstIdentIn (stx : Syntax) : Option Name :=
  match stx with
  | .ident _ _ val _ => some val
  | .node _ _ args =>
    args.foldl (fun acc a => match acc with | some _ => acc | none => firstIdentIn a) none
  | _ => none

partial def hasZeroLit (stx : Syntax) : Bool :=
  match stx with
  | .atom _ v => v.trimAscii.toString == "0"
  | .ident _ _ val _ =>
    let s := val.toString
    s == "Nat.zero" || s == "Int.zero" || s == "_root_.Nat.zero" || s == "_root_.Int.zero"
  | .node _ kind args =>
    let kStr := kind.toString
    if kind == `num then
      args.any (fun a => match a with | .atom _ v => v.trimAscii.toString == "0" | _ => false)
    else if kStr.endsWith "paren" || kStr.endsWith "typeAscription" then
      -- Unwrap `(0 : Nat)`, `(0)`, `(Nat.zero)` (closes V4-MED-3 at CST layer!)
      args.size >= 2 && hasZeroLit args[1]!
    else if args.size == 1 then
      hasZeroLit args[0]!
    else false
  | _ => false

partial def isPrivateMods (stx : Syntax) : Bool :=
  match stx with
  | .atom _ v => v.trimAscii.toString == "private"
  | .node _ _ args => args.any isPrivateMods
  | _ => false

partial def scanSyntax (stx : Syntax) (inAttr : Bool) (permittedAxioms : Array String)
    (checkAxiomsMode : Bool) (fullMathlibMode : Bool) (st : FileScanState) : FileScanState := Id.run do
  let allowNotationMeta := checkAxiomsMode || fullMathlibMode
  let strictNoElab := !checkAxiomsMode
  match stx with
  | .missing => return st
  | .atom _ rawVal =>
    let val := rawVal.trimAscii.toString
    let mut s := st
    if inAttr && forbiddenAttrNames.contains val then
      s := { s with metaViolations := pushUnique s.metaViolations s!"forbidden_attribute:{val}" }
    if alwaysForbiddenMetaAtoms.contains val ||
       (!allowNotationMeta && forbiddenMetaAtoms.contains val) ||
       (strictNoElab && (val == "elab" || val == "elab_rules" || val == "macro" || val == "macro_rules" || val == "syntax" || val == "declare_syntax_cat" || val == "syntax_cat" || val == "partial" || val == "register_option" || val == "prelude")) then
      s := { s with metaViolations := pushUnique s.metaViolations s!"forbidden_meta_atom:{val}" }
    -- V3-MIN-9: Block ALL `#<alpha>*` hash commands (`#check_failure`, `#time`, `#where`, `#eval`, `#print`, etc.)
    -- in untrusted proofs while preserving array literals `#[...]` and raw strings `r#"..."#`!
    if !checkAxiomsMode && val.startsWith "#" && val.length >= 2 then
      let rest := val.toList.drop 1
      if match rest with | c :: _ => c.isAlpha || c == '_' | [] => false then
        s := { s with metaViolations := pushUnique s.metaViolations s!"forbidden_hash_command:{val}" }
    if forbiddenSorryAtoms.contains val then
      s := { s with
        sorryViolations := pushUnique s.sorryViolations s!"forbidden_sorry_or_native_atom:{val}"
        hasSorry := s.hasSorry || val == "sorry" || val == "admit"
        hasCustomAxiom := s.hasCustomAxiom || val == "native_decide"
      }
    return s
  | .ident _ _ val _ =>
    let valStr := val.toString
    let lastStr := lastComponentStr val
    let root := val.getRoot
    let mut s := st
    if inAttr && (forbiddenAttrNames.contains valStr || forbiddenAttrNames.contains lastStr) then
      s := { s with metaViolations := pushUnique s.metaViolations s!"forbidden_attribute:{valStr}" }
    if forbiddenSorryIdents.contains valStr || forbiddenSorryIdents.contains lastStr then
      s := { s with
        sorryViolations := pushUnique s.sorryViolations s!"forbidden_sorry_or_axiom_ident:{valStr}"
        hasSorry := s.hasSorry || lastStr == "sorry" || lastStr == "admit" || lastStr == "sorryAx"
        hasCustomAxiom := s.hasCustomAxiom || lastStr == "native_decide" || lastStr == "ofReduceBool" || lastStr == "ofReduceNat" || lastStr == "trustCompiler"
      }
    -- V3-MIN-9 + T2-20261205-CRIT-3 + T2-20261205R2-CRIT-2: Enforce meta/IO/by_elab/Std.Time bans
    -- in BOTH standard gate mode AND `--check-axioms-mode`!
    let hasForbiddenComp := val.components.any (fun c =>
      c == `IO || c == `BaseIO || c == `EIO || c == `Lean || c == `Lake ||
      (c == `System && val.components.length >= 2) ||
      c == `Simproc || c == `DSimproc || c == `ByElab ||
      c == `Plausible || c == `ProofWidgets || c == `Qq)
    let hasForbiddenStdIo :=
      (valStr.splitOn "Std.Time").length > 1 ||
      (valStr.splitOn "Std.Net").length > 1 ||
      (valStr.splitOn "Std.Sync").length > 1 ||
      (valStr.splitOn "Std.Internal").length > 1 ||
      (valStr.splitOn "Std.Async").length > 1 ||
      (valStr.splitOn "Std.Http").length > 1 ||
      (valStr.splitOn "System.FilePath").length > 1
    if hasForbiddenComp || hasForbiddenStdIo ||
       forbiddenMetaIdents.contains valStr || forbiddenMetaIdents.contains lastStr then
      s := { s with metaViolations := pushUnique s.metaViolations s!"forbidden_meta_or_io_ident:{valStr}" }
    -- Wave 1 CRITICAL-1 (Round-2 + Round-3 NEW-LOW-1): Ban compiler-auxiliary identifier components on ALL `.ident`
    -- tokens in untrusted proofs, splitting guillemet single-component dotted strings (`«Evil.match_1»`, `«evil._proof_1»`)!
    if !checkAxiomsMode then
      let isMatchNum (cs : String) : Bool :=
        cs.startsWith "match_" &&
          match cs.toList.drop 6 with
          | c :: rest => c.isDigit && rest.all (fun ch => ch.isDigit || ch == '_')
          | [] => false
      let isBadPart (cs : String) : Bool :=
        isMatchNum cs || cs.startsWith "_proof_" || cs.startsWith "_default" ||
        cs.startsWith "_redArg" || cs.startsWith "_cstage" || cs.startsWith "_sunfold" ||
        cs.startsWith "_closed" || cs.startsWith "_simp_"
      let rawCompStr : Name → String
        | .str _ s => s
        | n => n.toString
      let hasCompilerAuxComp := val.components.any (fun c =>
        ((rawCompStr c).splitOn ".").any isBadPart)
      if hasCompilerAuxComp then
        s := { s with metaViolations := pushUnique s.metaViolations s!"forbidden_compiler_aux_ident:{valStr}" }
    return s
  | .node _ kind args =>
    let kStr := kind.toString
    let kLow := kStr.toLower
    let mut s := st
    let nextInAttr := inAttr || isAttrKind kind

    -- Safe `set_option` allowlist: permit benign elaboration resource/linter options (`maxHeartbeats`,
    -- `maxRecDepth`, `autoImplicit`, `linter.unusedVariables`, `pp.all`) while rejecting all other options
    -- (`debug.skipKernelTC`, `debug.byAsSorry`, `debug.proofAsSorry`, etc.) fail-closed!
    if kStr == "Lean.Parser.Command.set_option" then
      let safeOptNames : List String := [
        "maxHeartbeats", "maxRecDepth", "autoImplicit", "relaxedAutoImplicit",
        "linter.unusedVariables", "pp.all", "synthInstance.maxHeartbeats"
      ]
      let optNameStr := match (if args.size >= 2 then firstIdentIn args[1]! else firstIdentIn stx) with
        | some n => n.toString
        | none => ""
      if !safeOptNames.contains optNameStr then
        s := { s with metaViolations := pushUnique s.metaViolations s!"forbidden_set_option:{optNameStr}" }
      return s

    -- Permit strictly `local` / `scoped` symbolic mixfix/notation (`local infixl`, `scoped infix`, etc.)
    -- whose operator token cannot shadow any Lean identifier (no leading ASCII letter/`_` and no `.`),
    -- while STILL rejecting unscoped global notation/infix (`InfixClosure.lean`) and scanning all RHS tokens!
    if kStr == "Lean.Parser.Command.mixfix" || kStr == "Lean.Parser.Command.notation" then
      let rec hasLocalOrScoped : Syntax → Bool
        | .atom _ v =>
          let tv := v.trimAscii.toString
          tv == "local" || tv == "scoped"
        | .node _ _ ch => ch.any hasLocalOrScoped
        | _ => false
      let rec collectStrLits : Syntax → Array String → Array String
        | .node _ nk ch, acc =>
          if nk.toString == "str" then
            match (Syntax.node .none nk ch).isStrLit? with
            | some sv => acc.push sv
            | none => acc
          else ch.foldl (fun a c => collectStrLits c a) acc
        | _, acc => acc
      let isSafeSymbolicTok (tokRaw : String) : Bool :=
        let t := tokRaw.trimAscii.toString
        if t.isEmpty then false
        else if (t.splitOn ".").length > 1 then false
        else
          match t.toList with
          | c :: _ => !(c.isAlpha && c.val < 128) && c != '_'
          | [] => false
      if hasLocalOrScoped stx then
        let toks := collectStrLits stx #[]
        if !toks.isEmpty && toks.all isSafeSymbolicTok then
          let benignMixfixAtoms : List String := ["notation", "infix", "infixl", "infixr", "prefix", "postfix"]
          let rec scanScopedNotation : Syntax → FileScanState → FileScanState
            | .atom _ rawV, acc =>
              if benignMixfixAtoms.contains rawV.trimAscii.toString then acc
              else scanSyntax (.atom .none rawV) nextInAttr permittedAxioms checkAxiomsMode fullMathlibMode acc
            | .node _ nk ch, acc =>
              let nks := nk.toString
              if nks == "Lean.Parser.Command.mixfix" || nks == "Lean.Parser.Command.notation" ||
                 nks == "Lean.Parser.Command.infix" || nks == "Lean.Parser.Command.infixl" ||
                 nks == "Lean.Parser.Command.infixr" || nks == "Lean.Parser.Command.prefix" ||
                 nks == "Lean.Parser.Command.postfix" || nks == "null" then
                ch.foldl (fun st' c => scanScopedNotation c st') acc
              else
                scanSyntax (.node .none nk ch) nextInAttr permittedAxioms checkAxiomsMode fullMathlibMode acc
            | other, acc =>
              scanSyntax other nextInAttr permittedAxioms checkAxiomsMode fullMathlibMode acc
          let s2 := args.foldl (fun st' c => scanScopedNotation c st') { s with hasSafeLocalNotation := true }
          return s2

    -- Check forbidden command/term kinds (including `by_elab`/`conv_elab`/`simproc`/`plausible`/`open private`/`meta` EVEN in `--check-axioms-mode`, and `Command.elab`/`Command.partial` EVEN in `--full-mathlib-mode`!)
    let kindList := if allowNotationMeta then alwaysForbiddenCmdKindSubstrs else forbiddenCmdKindSubstrs
    let hasStrictElabCmd :=
      strictNoElab && (
        (kStr.splitOn "Command.elab").length > 1 ||
        (kStr.splitOn "Command.macro").length > 1 ||
        (kStr.splitOn "Command.syntax").length > 1 ||
        (kStr.splitOn "Command.partial").length > 1 ||
        (kStr.splitOn "Command.register_option").length > 1
      )
    if hasStrictElabCmd ||
       kindList.any (fun sub => (kStr.splitOn sub).length > 1) ||
       (kLow.splitOn "simproc").length > 1 ||
       (kLow.splitOn "sevalproc").length > 1 ||
       (kLow.splitOn "plausible").length > 1 ||
       (kLow.splitOn "openprivate").length > 1 ||
       (kLow.splitOn "exportprivate").length > 1 ||
       (kLow.splitOn "by_elab").length > 1 ||
       (kLow.splitOn "byelab").length > 1 ||
       (kLow.splitOn "conv_elab").length > 1 then
      s := { s with metaViolations := pushUnique s.metaViolations s!"forbidden_command_kind:{kStr}" }

    -- Ban `open private` / `export private` inside open/export commands!
    if (kStr == "Lean.Parser.Command.open" || kStr == "Lean.Parser.Command.export" || kStr.endsWith ".open" || kStr.endsWith ".export") &&
       isPrivateMods stx then
      s := { s with metaViolations := pushUnique s.metaViolations s!"forbidden_private_open_or_export:{kStr}" }

    -- Ban Lean 4.35 `meta` declaration modifier inside `declModifiers`!
    if kStr == "Lean.Parser.Command.declModifiers" then
      let rec hasMetaAtom : Syntax → Bool
        | .atom _ v => v.trimAscii.toString == "meta"
        | .node _ _ ch => ch.any hasMetaAtom
        | _ => false
      if hasMetaAtom stx then
        s := { s with metaViolations := pushUnique s.metaViolations "forbidden_meta_modifier" }

    -- Literal `/ 0` division-by-zero junk-value check
    if !checkAxiomsMode && (kind == `«term_/_» || kStr == "term_/_" || kStr.endsWith "_/_" || (kStr.splitOn "HDiv").length > 1) && args.size >= 3 then
      if hasZeroLit args[2]! then
        s := { s with junkViolations := pushUnique s.junkViolations "literal_div_by_zero" }

    -- `#print axioms <ident>` extraction (M-02 fix): permit strictly benign top-level `#print axioms <ident>`
    -- diagnostic lines in standard proof files while STILL rejecting `#eval`, `#reduce`, `#check`, arbitrary
    -- `#print`, and scanning the target `<ident>` itself against all forbidden meta/IO/sorry identifier bans!
    if kStr == "Lean.Parser.Command.printAxioms" then
      if let some targetN := firstIdentIn stx then
        s := { s with explicitPrintAxioms := pushUnique s.explicitPrintAxioms targetN.toString }
      for a in args do
        match a with
        | .atom _ rawV =>
          let tv := rawV.trimAscii.toString
          if tv != "#print" && tv != "axioms" then
            s := scanSyntax a nextInAttr permittedAxioms checkAxiomsMode fullMathlibMode s
        | _ =>
          s := scanSyntax a nextInAttr permittedAxioms checkAxiomsMode fullMathlibMode s
      return s

    -- `axiom <name>` check
    if kStr == "Lean.Parser.Command.axiom" then
      let axName := match (if args.size >= 2 then firstIdentIn args[1]! else firstIdentIn stx) with
        | some n => n.toString
        | none => "<unnamed>"
      s := { s with declaredAxioms := pushUnique s.declaredAxioms axName, hasCustomAxiom := true }
      let isPermAx := permittedAxioms.contains axName || permittedAxioms.any (fun p => p.endsWith ("." ++ axName))
      if !checkAxiomsMode && !isPermAx then
        s := { s with sorryViolations := pushUnique s.sorryViolations s!"unauthorized_axiom:{axName}" }

    -- `theorem` / `lemma` declaration capture (for check_axioms.py mode)
    if kStr == "Lean.Parser.Command.declaration" && args.size >= 2 then
      let mods := args[0]!
      let body := args[1]!
      let bk := body.getKind.toString
      if !isPrivateMods mods && (bk == "Lean.Parser.Command.theorem" || bk == "Lean.Parser.Command.lemma") then
        if body.getNumArgs >= 2 then
          if let some thmN := firstIdentIn body[1]! then
            s := { s with declaredTheorems := pushUnique s.declaredTheorems thmN.toString }

    -- Recurse into all children
    for a in args do
      s := scanSyntax a nextInAttr permittedAxioms checkAxiomsMode fullMathlibMode s
    return s

partial def headerHasPrelude (stx : Syntax) : Bool :=
  match stx with
  | .atom _ v => v.trimAscii.toString == "prelude"
  | .node _ _ args => args.any headerHasPrelude
  | _ => false

partial def headerHasModuleOrMeta (stx : Syntax) : Bool :=
  match stx with
  | .atom _ v =>
    let t := v.trimAscii.toString
    t == "module" || t == "meta"
  | .node _ _ args => args.any headerHasModuleOrMeta
  | _ => false

partial def collectSyntaxIdents (stx : Syntax) (acc : Array Name := #[]) : Array Name :=
  match stx with
  | .ident _ _ val _ => acc.push val
  | .node _ _ args => args.foldl (fun a c => collectSyntaxIdents c a) acc
  | _ => acc

/-- Pure-syntax extraction of namespace names opened by `open scoped ...`, `open ...`, or `namespace ...`
    so `Parser.parserExtension.activateScoped` can recognize allowlisted Mathlib scoped notations
    (e.g., `Matrix` `Qᵀ`, `BigOperators` `∑`, `ComplexConjugate`, `Pointwise`, `Topology`) with
    ZERO elaboration, ZERO `#eval`, and `trustLevel := 0`. -/
partial def extractOpenedNamespaces (cmd : Syntax) : Array Name :=
  let rec go (s : Syntax) (acc : Array Name) : Array Name :=
    match s with
    | .node _ kind args =>
      let ks := kind.toString
      if ks == "Lean.Parser.Command.openScoped" ||
         ks == "Lean.Parser.Command.openSimple" ||
         ks == "Lean.Parser.Command.openOnly" ||
         ks == "Lean.Parser.Command.openHiding" ||
         ks == "Lean.Parser.Command.openRenaming" then
        collectSyntaxIdents s acc
      else if ks == "Lean.Parser.Command.namespace" then
        collectSyntaxIdents s acc
      else
        args.foldl (fun a c => go c a) acc
    | _ => acc
  go cmd #[]

/-- Pure-syntax extraction of validated `local`/`scoped` `infixl`/`infixr`/`infix`/`prefix`/`postfix`
    declarations so `PlumbCstGate` can parse subsequent uses of the local operator token in the same
    file with ZERO elaboration, ZERO `#eval`, and ZERO macro execution. -/
partial def extractLocalMixfixes (cmd : Syntax) : Array (String × String × Nat) :=
  let rec hasLocalOrScoped (s : Syntax) : Bool :=
    match s with
    | .node _ kind args =>
      let ks := kind.toString
      ks == "Lean.Parser.Term.local" || ks == "Lean.Parser.Term.scoped" ||
      args.any hasLocalOrScoped
    | .atom _ v => v == "local" || v == "scoped"
    | _ => false
  let rec findKindStr (s : Syntax) : Option String :=
    match s with
    | .node _ kind args =>
      let ks := kind.toString
      if ks == "Lean.Parser.Command.infixl" then some "infixl"
      else if ks == "Lean.Parser.Command.infixr" then some "infixr"
      else if ks == "Lean.Parser.Command.infix" then some "infix"
      else if ks == "Lean.Parser.Command.prefix" then some "prefix"
      else if ks == "Lean.Parser.Command.postfix" then some "postfix"
      else args.findSome? findKindStr
    | _ => none
  let rec findStrLit (s : Syntax) : Option String :=
    match s with
    | .node _ kind args =>
      if kind.toString == "str" then s.isStrLit?
      else args.findSome? findStrLit
    | _ => none
  let rec findPrec (s : Syntax) : Option Nat :=
    match s with
    | .node _ kind args =>
      if kind.toString == "num" then s.isNatLit?
      else args.findSome? findPrec
    | _ => none
  let rec go (s : Syntax) (acc : Array (String × String × Nat)) : Array (String × String × Nat) :=
    match s with
    | .node _ kind args =>
      if kind.toString == "Lean.Parser.Command.mixfix" && hasLocalOrScoped s then
        match findKindStr s, findStrLit s with
        | some kStr, some tok =>
          let prec := (findPrec s).getD 65
          acc.push (kStr, tok, prec)
        | _, _ => acc
      else
        args.foldl (fun a c => go c a) acc
    | _ => acc
  go cmd #[]

def registerLocalMixfixInEnv (env : Environment) (kindStr : String) (tokRaw : String) (prec : Nat) (idx : Nat) : Environment :=
  let tok := tokRaw.trimAscii.toString
  if tok.isEmpty then env else
  let declName := Name.mkSimple s!"_plumb_local_mixfix_{idx}"
  let env1 := Parser.parserExtension.addLocalEntry env (.token tok)
  let (isLeading, p) :=
    if kindStr == "prefix" then
      (true, Parser.leadingNode declName prec (Parser.andthen (Parser.symbol tok) (Parser.termParser prec)))
    else if kindStr == "postfix" then
      (false, Parser.trailingNode declName prec prec (Parser.symbol tok))
    else
      let rprec := if kindStr == "infixr" then prec else prec + 1
      (false, Parser.trailingNode declName prec rprec (Parser.andthen (Parser.symbol tok) (Parser.termParser rprec)))
  Parser.parserExtension.addLocalEntry env1 (.parser `term declName isLeading p 1024)

unsafe def scanFile (fname : String) (permittedAxioms : Array String) (localMods : Array Name) (checkAxiomsMode : Bool)
    (fullMathlibMode : Bool)
    (envCache : IO.Ref (List (Array Name × Environment)))
    (extraTrustedMods : Array Name := #[]) : IO (Json × Array Name) := do
  let src ← IO.FS.readFile fname
  let inputCtx := Parser.mkInputContext src fname
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let mut st : FileScanState := {}
  if !checkAxiomsMode && headerHasPrelude header.raw then
    st := { st with metaViolations := pushUnique st.metaViolations "forbidden_prelude" }
  if headerHasModuleOrMeta header.raw then
    st := { st with metaViolations := pushUnique st.metaViolations "forbidden_module_or_meta_header" }

  let rawImports := Lean.Elab.headerToImports header
  let mut trustedMods : Array Name := #[`Init]
  let mut importsLocal := false
  for imp in rawImports do
    if !isAllowedImportInMode imp.module localMods checkAxiomsMode fullMathlibMode then
      st := { st with metaViolations := pushUnique st.metaViolations s!"forbidden_import:{imp.module}" }
    else if isTrustedLibImport imp.module checkAxiomsMode fullMathlibMode then
      if !trustedMods.contains imp.module then
        trustedMods := trustedMods.push imp.module
    else if localMods.contains imp.module then
      importsLocal := true
  if importsLocal then
    for tm in extraTrustedMods do
      if isTrustedLibImport tm checkAxiomsMode fullMathlibMode && !trustedMods.contains tm then
        trustedMods := trustedMods.push tm

  let loadEnv (mods : Array Name) : IO Environment := do
    let cache ← envCache.get
    match cache.find? (fun (ks, _) => ks == mods) with
    | some (_, e) => pure e
    | none =>
      let imps := mods.map (fun m => { module := m : Import })
      enableInitializersExecution
      let e ← importModules imps {} (trustLevel := 0) (loadExts := true)
      envCache.set ((mods, e) :: cache)
      pure e

  let parseWith (mods : Array Name) (stInit : FileScanState) : IO (FileScanState × Nat × Array String) := do
    let mut env ← loadEnv mods
    let mut pmctx : ParserModuleContext := { env := env, options := {} }
    let mut pstate := parserState
    let mut msgs := messages
    let mut stRun := stInit
    let mut cmdCount : Nat := 0
    let mut fuel : Nat := 20000
    while fuel > 0 do
      fuel := fuel - 1
      let (cmd, ps', ms') := Parser.parseCommand inputCtx pmctx pstate msgs
      pstate := ps'
      msgs := ms'
      if Parser.isTerminalCommand cmd then
        break
      cmdCount := cmdCount + 1
      stRun := scanSyntax cmd false permittedAxioms checkAxiomsMode fullMathlibMode stRun
      let opened := extractOpenedNamespaces cmd
      let mut envChanged := false
      if !opened.isEmpty then
        for ns in opened do
          if !ns.isAnonymous then
            env := Parser.parserExtension.activateScoped env ns
            envChanged := true
      if stRun.metaViolations.isEmpty then
        let localMix := extractLocalMixfixes cmd
        for idx in [:localMix.size] do
          let (kStr, tok, prec) := localMix[idx]!
          env := registerLocalMixfixInEnv env kStr tok prec (cmdCount * 16 + idx)
          envChanged := true
      if envChanged then
        pmctx := { env := env, options := {} }
    let mut errs : Array String := #[]
    for m in msgs.toList do
      if m.severity == .error then
        errs := errs.push (← m.toString)
    if fuel == 0 then
      errs := errs.push "cst_parser_command_limit_exceeded"
    return (stRun, cmdCount, errs)

  -- Fast Init-first CST parse: if `trustedMods` is already warm in `envCache` (persistent `--server` mode),
  -- parse directly with `trustedMods` in <15ms; otherwise try `Init` first and only load Mathlib/Checked
  -- `loadExts` when `Init` emits a parse error and no forbidden import has already tripped fail-closed.
  let cachedTrusted := (← envCache.get).any (fun (ks, _) => ks == trustedMods)
  let (stFinal, cmdCount, parseErrMsgs) ←
    if cachedTrusted && trustedMods.size > 1 && st.metaViolations.isEmpty then
      try
        parseWith trustedMods st
      catch ex =>
        pure (st, 0, #[s!"cst_import_load_error:{ex}"])
    else do
      let (st1, cmdCount1, errs1) ←
        try
          parseWith #[`Init] st
        catch ex =>
          pure (st, 0, #[s!"cst_import_load_error:{ex}"])
      if !errs1.isEmpty && trustedMods.size > 1 && st.metaViolations.isEmpty then
        try
          parseWith trustedMods st
        catch ex =>
          pure (st1, cmdCount1, errs1.push s!"cst_import_load_error:{ex}")
      else
        pure (st1, cmdCount1, errs1)
  st := stFinal
  if !checkAxiomsMode && !parseErrMsgs.isEmpty then
    st := { st with metaViolations := pushUnique st.metaViolations s!"cst_parse_error:{parseErrMsgs[0]!}" }

  let ok := st.metaViolations.isEmpty && st.sorryViolations.isEmpty && st.junkViolations.isEmpty && parseErrMsgs.isEmpty
  let outJson := Json.mkObj [
    ("file", Json.str fname),
    ("ok", Json.bool ok),
    ("commands_parsed", toJson cmdCount),
    ("parse_errors", Json.arr (parseErrMsgs.map Json.str)),
    ("meta_violations", Json.arr (st.metaViolations.map Json.str)),
    ("sorry_violations", Json.arr (st.sorryViolations.map Json.str)),
    ("junk_violations", Json.arr (st.junkViolations.map Json.str)),
    ("declared_theorems", Json.arr (st.declaredTheorems.map Json.str)),
    ("declared_axioms", Json.arr (st.declaredAxioms.map Json.str)),
    ("explicit_print_axioms", Json.arr (st.explicitPrintAxioms.map Json.str)),
    ("has_sorry", Json.bool st.hasSorry),
    ("has_custom_axiom", Json.bool st.hasCustomAxiom),
    ("has_safe_local_notation", Json.bool st.hasSafeLocalNotation)
  ]
  return (outJson, trustedMods)

def parseCliArgs (args : List String) : Array String × Array Name × Bool × Bool × Array String :=
  let rec go (rest : List String) (perm : Array String) (lmods : Array Name) (chkAx : Bool) (fullMl : Bool) (files : Array String) :=
    match rest with
    | [] => (perm, lmods, chkAx, fullMl, files)
    | "--permitted-axiom" :: ax :: tl => go tl (perm.push ax) lmods chkAx fullMl files
    | "--local-mod" :: lm :: tl => go tl perm (lmods.push lm.toName) chkAx fullMl files
    | "--check-axioms-mode" :: tl => go tl perm lmods true fullMl files
    | "--full-mathlib-mode" :: tl => go tl perm lmods chkAx true files
    | "--" :: tl => (perm, lmods, chkAx, fullMl, files ++ tl.toArray)
    | f :: tl => go tl perm lmods chkAx fullMl (files.push f)
  go args #[] #[] false false #[]

unsafe def runBatch (permittedAxioms : Array String) (localMods : Array Name)
    (checkAxiomsMode : Bool) (fullMathlibMode : Bool) (files : Array String)
    (envCache : IO.Ref (List (Array Name × Environment))) : IO (Bool × Json) := do
  let mut results : Array Json := #[]
  let mut allOk := true
  let mut batchTrusted : Array Name := #[]
  for f in files do
    let (r, fTrusted) ←
      try
        scanFile f permittedAxioms localMods checkAxiomsMode fullMathlibMode envCache batchTrusted
      catch ex =>
        let errObj := Json.mkObj [
          ("file", Json.str f),
          ("ok", Json.bool false),
          ("commands_parsed", toJson (0 : Nat)),
          ("parse_errors", Json.arr #[Json.str s!"cst_scan_error:{ex}"]),
          ("meta_violations", Json.arr #[Json.str s!"cst_scan_error:{ex}"]),
          ("sorry_violations", Json.arr #[]),
          ("junk_violations", Json.arr #[]),
          ("declared_theorems", Json.arr #[]),
          ("declared_axioms", Json.arr #[]),
          ("explicit_print_axioms", Json.arr #[]),
          ("has_sorry", Json.bool false),
          ("has_custom_axiom", Json.bool false),
          ("has_safe_local_notation", Json.bool false)
        ]
        pure (errObj, #[])
    for tm in fTrusted do
      if !batchTrusted.contains tm then
        batchTrusted := batchTrusted.push tm
    results := results.push r
    match r.getObjValAs? Bool "ok" with
    | .ok true => pure ()
    | _ => allOk := false
  return (allOk, Json.mkObj [("ok", Json.bool allOk), ("files", Json.arr results)])

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let envCache ← IO.mkRef ([] : List (Array Name × Environment))
  if args == ["--server"] then
    let stdin ← IO.getStdin
    let stdout ← IO.getStdout
    while true do
      let line ← stdin.getLine
      if line.isEmpty then
        break
      let trimmed := line.trimAscii.toString
      if trimmed.isEmpty then
        continue
      match Json.parse trimmed with
      | .error e =>
        stdout.putStrLn (Json.mkObj [("ok", Json.bool false), ("error", Json.str s!"invalid JSON: {e}")]).compress
        stdout.flush
      | .ok req =>
        let cmd : String := match req.getObjValAs? String "cmd" with | .ok s => s | .error _ => "scan"
        if cmd == "ping" then
          stdout.putStrLn (Json.mkObj [("ok", Json.bool true), ("version", Json.str "PlumbCstGate-server-v1")]).compress
          stdout.flush
        else if cmd == "quit" then
          stdout.putStrLn (Json.mkObj [("ok", Json.bool true), ("bye", Json.bool true)]).compress
          stdout.flush
          break
        else
          let permittedAxioms : Array String := match req.getObjValAs? (Array String) "permitted_axioms" with | .ok a => a | .error _ => #[]
          let localModStrs : Array String := match req.getObjValAs? (Array String) "local_mods" with | .ok a => a | .error _ => #[]
          let localMods : Array Name := localModStrs.map (·.toName)
          let checkAxiomsMode : Bool := match req.getObjValAs? Bool "check_axioms_mode" with | .ok b => b | .error _ => false
          let fullMathlibMode : Bool := match req.getObjValAs? Bool "full_mathlib_mode" with | .ok b => b | .error _ => false
          let files : Array String := match req.getObjValAs? (Array String) "files" with | .ok a => a | .error _ => #[]
          let (_, outJson) ← runBatch permittedAxioms localMods checkAxiomsMode fullMathlibMode files envCache
          stdout.putStrLn outJson.compress
          stdout.flush
    return 0
  let (permittedAxioms, localMods, checkAxiomsMode, fullMathlibMode, files) := parseCliArgs args
  if files.isEmpty then
    IO.eprintln "usage: PlumbCstGate [--server | [--permitted-axiom <Name>]... [--local-mod <Mod>]... [--check-axioms-mode] [--full-mathlib-mode] <file1.lean> ...]"
    return 2
  let (allOk, outJson) ← runBatch permittedAxioms localMods checkAxiomsMode fullMathlibMode files envCache
  IO.println outJson.compress
  return if checkAxiomsMode || allOk then 0 else 1
