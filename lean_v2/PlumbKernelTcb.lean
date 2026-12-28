import Lean
open Lean Meta

/-!
# OpenClose Plumb — Minimal Zero-Unsafe Lean 4.35 Soundness TCB (`PlumbKernelTcb.lean`)

Authoritative post-elaboration kernel/environment/axiom/closure inspector inside Plumb's
3-kernel soundness boundary (`lean4` + `PlumbKernelTcb` + `leanchecker` + `exportshard`/`nanoda`).

Soundness & Auditability Invariants:
- ~260 lines of pure Lean 4.35 (`trustLevel := 0`, `loadExts := false`).
- ZERO `unsafe` definitions, ZERO `unsafeCast`, ZERO `enableInitializersExecution`.
- Inspects raw `.olean` `ModuleData` imports & extension entries directly with zero extension code execution.
- Computes authoritative `kind`, `is_prop`, `pp_type` (`pp.all := true`), `axioms` (`Lean.collectAxioms`),
  `local_type_deps`, and memoized O(|DAG|) FIPS 180-4 SHA-256 `canonical_sha256` & `transitive_closure_sha256`.
-/

def kindOf : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "def"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec"

def isLocalConst (localMods : Array Name) (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx => localMods.contains (env.header.moduleNames[idx.toNat]!)
  | none => false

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
  else if [
    "Mathlib.Algebra", "Mathlib.AlgebraicGeometry", "Mathlib.AlgebraicTopology",
    "Mathlib.Analysis", "Mathlib.Basic", "Mathlib.CategoryTheory",
    "Mathlib.Combinatorics", "Mathlib.Computability", "Mathlib.Condensed",
    "Mathlib.Control", "Mathlib.Data", "Mathlib.Dynamics",
    "Mathlib.FieldTheory", "Mathlib.Geometry", "Mathlib.GroupTheory",
    "Mathlib.InformationTheory", "Mathlib.LinearAlgebra", "Mathlib.Logic",
    "Mathlib.MeasureTheory", "Mathlib.ModelTheory", "Mathlib.NumberTheory",
    "Mathlib.Order", "Mathlib.Probability", "Mathlib.RepresentationTheory",
    "Mathlib.RingTheory", "Mathlib.SetTheory", "Mathlib.Topology"
  ].any matchesPref then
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

def isAllowedPureLeanKernelConst (n : Name) : Bool :=
  let s := n.toString
  if s.startsWith "Lean.Grind." then
    !s.startsWith "Lean.Grind.Tactic." && !s.startsWith "Lean.Grind.Meta." && !s.startsWith "Lean.Grind.Elab."
  else if s.startsWith "Lean.RArray." || s == "Lean.RArray" then
    true
  else if s.startsWith "Lean.Order." then
    true
  else
    false

def collectMetaOrIORoots (localMods : Array Name) (env : Environment) (e : Expr) : Array Name := Id.run do
  let badRoots : List Name := [`IO, `EIO, `BaseIO, `Lean, `Lake, `System]
  let mut hits : Array Name := #[]
  let mut seen : NameSet := {}
  let mut queue : List Name := e.getUsedConstants.toList
  while !queue.isEmpty do
    match queue with
    | [] => break
    | n :: rest =>
      queue := rest
      if !seen.contains n then
        seen := seen.insert n
        if badRoots.contains n.getRoot && !isAllowedPureLeanKernelConst n then
          hits := hits.push n
        else if isLocalConst localMods env n then
          if let some ci := env.find? n then
            for c in ci.type.getUsedConstants do
              if !seen.contains c then queue := c :: queue
            if let some v := ci.value? then
              for c in v.getUsedConstants do
                if !seen.contains c then queue := c :: queue
  return hits

def sha256Hex (s : String) : String := Id.run do
  let K : Array UInt32 := #[
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
  ]
  let rotr (x : UInt32) (n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))
  let bytes := s.toUTF8
  let bitLen : UInt64 := bytes.size.toUInt64 * 8
  let mut msg : Array UInt8 := bytes.data
  msg := msg.push 0x80
  while msg.size % 64 != 56 do
    msg := msg.push 0x00
  for i in [0:8] do
    let shift : UInt64 := ((7 - i) * 8).toUInt64
    msg := msg.push ((bitLen >>> shift).toUInt8)
  let mut h0 : UInt32 := 0x6a09e667; let mut h1 : UInt32 := 0xbb67ae85
  let mut h2 : UInt32 := 0x3c6ef372; let mut h3 : UInt32 := 0xa54ff53a
  let mut h4 : UInt32 := 0x510e527f; let mut h5 : UInt32 := 0x9b05688c
  let mut h6 : UInt32 := 0x1f83d9ab; let mut h7 : UInt32 := 0x5be0cd19
  let nBlocks := msg.size / 64
  for blk in [0:nBlocks] do
    let base := blk * 64
    let mut w : Array UInt32 := Array.replicate 64 0
    for i in [0:16] do
      let b0 := msg[base + 4*i]!.toUInt32
      let b1 := msg[base + 4*i + 1]!.toUInt32
      let b2 := msg[base + 4*i + 2]!.toUInt32
      let b3 := msg[base + 4*i + 3]!.toUInt32
      w := w.set! i ((b0 <<< 24) ||| (b1 <<< 16) ||| (b2 <<< 8) ||| b3)
    for i in [16:64] do
      let s0 := (rotr w[i-15]! 7) ^^^ (rotr w[i-15]! 18) ^^^ (w[i-15]! >>> 3)
      let s1 := (rotr w[i-2]! 17) ^^^ (rotr w[i-2]! 19) ^^^ (w[i-2]! >>> 10)
      w := w.set! i (w[i-16]! + s0 + w[i-7]! + s1)
    let mut a := h0; let mut b := h1; let mut c := h2; let mut d := h3
    let mut e := h4; let mut f := h5; let mut g := h6; let mut hh := h7
    for i in [0:64] do
      let s1 := (rotr e 6) ^^^ (rotr e 11) ^^^ (rotr e 25)
      let ch := (e &&& f) ^^^ ((~~~e) &&& g)
      let t1 := hh + s1 + ch + K[i]! + w[i]!
      let s0 := (rotr a 2) ^^^ (rotr a 13) ^^^ (rotr a 22)
      let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
      let t2 := s0 + maj
      hh := g; g := f; f := e; e := d + t1
      d := c; c := b; b := a; a := t1 + t2
    h0 := h0 + a; h1 := h1 + b; h2 := h2 + c; h3 := h3 + d
    h4 := h4 + e; h5 := h5 + f; h6 := h6 + g; h7 := h7 + hh
  let toHex8 (x : UInt32) : String :=
    let s := String.ofList (Nat.toDigits 16 x.toNat)
    String.ofList (List.replicate (8 - s.length) '0') ++ s
  String.join ([h0, h1, h2, h3, h4, h5, h6, h7].map toHex8)

private partial def exprMerkleHashM (e : Expr) : StateM (Std.HashMap Expr String) String := do
  if let some h := (← get).get? e then
    return h
  let h ← match e with
    | .bvar i => pure (sha256Hex s!"b:{i}")
    | .fvar id => pure (sha256Hex s!"f:{id.name}")
    | .mvar id => pure (sha256Hex s!"m:{id.name}")
    | .sort u => pure (sha256Hex s!"s:{reprStr u}")
    | .const n us => pure (sha256Hex s!"c:{n}:{",".intercalate (us.map reprStr)}")
    | .lit (.natVal v) => pure (sha256Hex s!"ln:{v}")
    | .lit (.strVal v) => pure (sha256Hex s!"ls:{v}")
    | .app f a =>
      let hf ← exprMerkleHashM f; let ha ← exprMerkleHashM a
      pure (sha256Hex s!"a:{hf}:{ha}")
    | .lam n d b bi =>
      let hd ← exprMerkleHashM d; let hb ← exprMerkleHashM b
      pure (sha256Hex s!"l:{n}:{reprStr bi}:{hd}:{hb}")
    | .forallE n d b bi =>
      let hd ← exprMerkleHashM d; let hb ← exprMerkleHashM b
      pure (sha256Hex s!"p:{n}:{reprStr bi}:{hd}:{hb}")
    | .letE n t v b nd =>
      let ht ← exprMerkleHashM t; let hv ← exprMerkleHashM v; let hb ← exprMerkleHashM b
      pure (sha256Hex s!"e:{n}:{nd}:{ht}:{hv}:{hb}")
    | .mdata _ b => exprMerkleHashM b
    | .proj tn i s =>
      let hs ← exprMerkleHashM s
      pure (sha256Hex s!"j:{tn}:{i}:{hs}")
  modify (·.insert e h)
  return h

def exprMerkleHash (e : Expr) : String :=
  (exprMerkleHashM e).run' {}

def canonicalHashCached (env : Environment) (cacheRef : IO.Ref (Std.HashMap Name String)) (ci : ConstantInfo) : IO String := do
  if let some h := (← cacheRef.get).get? ci.name then
    return h
  let base := s!"{kindOf ci}|{ci.name}|{ci.levelParams}|{exprMerkleHash ci.type}"
  let raw := match ci with
    | .defnInfo v => s!"{base}|VAL:{exprMerkleHash v.value}"
    | .opaqueInfo v => s!"{base}|VAL:{exprMerkleHash v.value}"
    | .inductInfo iv =>
      let ctorsStr := String.intercalate ";" (iv.ctors.map fun cn =>
        match env.find? cn with
        | some cci => s!"{cn}:{exprMerkleHash cci.type}"
        | none => s!"{cn}:MISSING")
      s!"{base}|IND:params={iv.numParams},indices={iv.numIndices},all={iv.all},unsafe={iv.isUnsafe},refl={iv.isReflexive},nested={iv.isNested}|CTORS:{ctorsStr}"
    | _ => base
  let h := sha256Hex raw
  cacheRef.modify (·.insert ci.name h)
  return h

def collectLocalTypeDepClosure (localMods : Array Name) (env : Environment) (localDefaults : Array Name)
    (selfName : Name) (startExpr : Expr) : (Array Name × Bool) := Id.run do
  let mut queue : List Name :=
    startExpr.getUsedConstants.toList.filter (fun c => c != selfName && isLocalConst localMods env c)
  let mut visited : NameSet := {}
  let mut acc : Array Name := #[]
  let mut fuel : Nat := 4096
  while fuel > 0 do
    match queue with
    | [] => break
    | n :: rest =>
      fuel := fuel - 1
      queue := rest
      if !visited.contains n && n != selfName && isLocalConst localMods env n then
        visited := visited.insert n
        acc := acc.push n
        if let some ci := env.find? n then
          for c in ci.type.getUsedConstants do
            if !visited.contains c && isLocalConst localMods env c then queue := c :: queue
          if let some v := ci.value? then
            for c in v.getUsedConstants do
              if !visited.contains c && isLocalConst localMods env c then queue := c :: queue
          if let .inductInfo iv := ci then
            for cn in iv.ctors do
              if let some cci := env.find? cn then
                for c in cci.type.getUsedConstants do
                  if !visited.contains c && isLocalConst localMods env c then queue := c :: queue
            let pref := n.toString ++ "."
            for kn in localDefaults do
              if kn.toString.startsWith pref && !visited.contains kn then queue := kn :: queue
  let exhausted := fuel == 0 && !queue.isEmpty
  return (acc.qsort (fun a b => a.toString < b.toString), exhausted)

def transitiveClosureHashCached (localMods : Array Name) (env : Environment) (localDefaults : Array Name)
    (cacheRef : IO.Ref (Std.HashMap Name String)) (ci : ConstantInfo) : IO (Array Name × String × Bool) := do
  let (deps, exhausted) := collectLocalTypeDepClosure localMods env localDefaults ci.name ci.type
  let mut depParts : List String := []
  for d in deps do
    if let some dci := env.find? d then
      let dh ← canonicalHashCached env cacheRef dci
      depParts := depParts ++ [s!"{d}:{dh}"]
  let suffix := if exhausted then "|ERR_CLOSURE_FUEL_EXCEEDED" else ""
  let rep := s!"DECL:{ci.name}|LEVELS:{ci.levelParams}|TYPE:{exprMerkleHash ci.type}|LOCAL_DEPS:" ++
    String.intercalate "||" depParts ++ suffix
  return (deps, sha256Hex rep, exhausted)

def isEqNumAux (ns : String) : Bool :=
  match ns.splitOn ".eq_" with
  | [_, tail] => !tail.isEmpty && tail.all Char.isDigit
  | _ => false

def isMatchNumAux (ns : String) : Bool :=
  match ns.splitOn ".match_" with
  | [_, tail] => !tail.isEmpty && tail.all (fun ch => ch.isDigit || ch == '_')
  | _ => false

def matchesDeclQuery (primaryMod : Name) (queries : Array String) (n : Name) : Bool :=
  let ns := n.toString
  let uName := (privateToUserName n).toString
  let pm := primaryMod.toString
  queries.any fun q =>
    ns == q || uName == q || ns == s!"{pm}.{q}" || uName == s!"{pm}.{q}" ||
    ns.endsWith s!".{q}" || uName.endsWith s!".{q}"

def runKernelTcb (modNames : List Name) (targetQueries : Array String) (witnessQueries : Array String)
    (allowFullMathlib : Bool) (allowLocalNotation : Bool := false) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let imports := modNames.toArray.map (fun m => { module := m : Import })
  let env ← importModules imports {} (trustLevel := 0) (loadExts := false)
  let localMods := modNames.toArray
  let primaryMod := modNames.headD .anonymous
  let scopedMode := !targetQueries.isEmpty

  let forbiddenExtSubstrs : List String := [
    "implementedByAttr", "CSimp.ext", "externAttr", "exportAttr",
    "regularInitAttr", "builtinInitAttr", "appUnexpanderAttribute",
    "delabAttribute", "formatterAttribute", "parenthesizerAttribute",
    "commandElabAttribute", "termElabAttribute", "tacticElabAttribute",
    "doElemElabAttribute", "macroAttribute", "parserExtension",
    "scopedMacros", "simproc", "Simproc", "dsimproc", "DSimproc", "seval"
  ]
  let mut oleanViolations : Array Json := #[]
  for m in localMods do
    let oleanPath ← findOLean m
    let (md, _) ← readModuleData oleanPath
    for imp in md.imports do
      let impOk := localMods.contains imp.module ||
        (if allowFullMathlib then isAllowedAirgappedMathImport imp.module else isAllowedPureMathImport imp.module)
      if !impOk then
        oleanViolations := oleanViolations.push <| Json.mkObj [
          ("name", Json.str m.toString),
          ("forbidden_import", Json.str imp.module.toString),
          ("module", Json.str m.toString)
        ]
    for (extName, ents) in md.entries do
      if ents.size > 0 && !allowFullMathlib then
        let extStr := extName.toString
        let isLocalNotationExt :=
          allowLocalNotation && (
            (extStr.splitOn "parserExtension").length > 1 ||
            (extStr.splitOn "macroAttribute").length > 1 ||
            (extStr.splitOn "scopedMacros").length > 1 ||
            (extStr.splitOn "appUnexpanderAttribute").length > 1
          )
        if !isLocalNotationExt &&
           (forbiddenExtSubstrs.any (fun sub => (extStr.splitOn sub).length > 1) ||
            (extStr.toLower.splitOn "simproc").length > 1) then
          oleanViolations := oleanViolations.push <| Json.mkObj [
            ("name", Json.str m.toString),
            ("forbidden_attribute", Json.str extStr),
            ("entry_count", toJson ents.size),
            ("module", Json.str m.toString)
          ]
      else if ents.size > 0 && allowFullMathlib then
        let extStr := extName.toString
        let hardCompilerSubstrs := [
          "implementedByAttr", "CSimp.ext", "externAttr", "exportAttr",
          "regularInitAttr", "builtinInitAttr",
          "commandElabAttribute", "termElabAttribute", "tacticElabAttribute", "doElemElabAttribute"
        ]
        if hardCompilerSubstrs.any (fun sub => (extStr.splitOn sub).length > 1) then
          oleanViolations := oleanViolations.push <| Json.mkObj [
            ("name", Json.str m.toString),
            ("forbidden_attribute", Json.str extStr),
            ("entry_count", toJson ents.size),
            ("module", Json.str m.toString)
          ]

  let isUserDecl (n : Name) : Bool :=
    let ns := n.toString
    let isCtorOrIndAux :=
      (ns.endsWith ".inj" || ns.endsWith ".injEq" || ns.endsWith ".sizeOf_spec") &&
      (match env.find? n.getPrefix with | some (.ctorInfo _) | some (.inductInfo _) => true | _ => false)
    !((privateToUserName n).isInternal || isCtorOrIndAux || isMatchNumAux ns ||
      (ns.splitOn "._proof_").length > 1 || (ns.splitOn "._simp_").length > 1 ||
      (ns.splitOn "._cstage").length > 1 || (ns.splitOn "._closed").length > 1 ||
      ns.endsWith ".eq_def" || isEqNumAux ns || ns.endsWith ".noConfusion" ||
      ns.endsWith ".noConfusionType" || ns.endsWith ".casesOn" || ns.endsWith ".recOn" ||
      ns.endsWith ".brecOn" || ns.endsWith ".binductionOn" || ns.endsWith ".below" ||
      ns.endsWith ".ibelow" || ns.endsWith ".ctorIdx" || ns.endsWith "._unsafe_rec")

  let metaAction : MetaM Json := do
    let mut metaViolations : Array Json := oleanViolations
    let mut localDecls : Array (Name × ConstantInfo) := #[]
    let mut seenLocal : NameSet := {}
    for idx in [:env.header.moduleNames.size] do
      let m := env.header.moduleNames[idx]!
      if localMods.contains m then
        for c in env.header.moduleData[idx]!.constNames do
          if !seenLocal.contains c then
            if let some ci := env.find? c then
              seenLocal := seenLocal.insert c
              localDecls := localDecls.push (c, ci)
    for (c, ci) in env.constants.map₂.toList do
      if !seenLocal.contains c && isLocalConst localMods env c then
        seenLocal := seenLocal.insert c
        localDecls := localDecls.push (c, ci)

    let isNotationAuxName (nm : Name) : Bool :=
      let ns := nm.toString
      let last := match nm with | .str _ s => s | _ => ""
      (ns.splitOn "___macroRules_").length > 1 ||
      (ns.splitOn "___unexpand_").length > 1 ||
      last.startsWith "term"
    let mut nonUnsafeRecUsed : NameSet := {}
    let mut nonNotationUsed : NameSet := {}
    let mut localDefaults : Array Name := #[]
    for (c, ci) in localDecls do
      if c.toString.endsWith "._default" then
        localDefaults := localDefaults.push c
      if !c.toString.endsWith "._unsafe_rec" then
        for u in ci.type.getUsedConstants do nonUnsafeRecUsed := nonUnsafeRecUsed.insert u
        if let some v := ci.value? then
          for u in v.getUsedConstants do nonUnsafeRecUsed := nonUnsafeRecUsed.insert u
        if !isNotationAuxName c then
          for u in ci.type.getUsedConstants do nonNotationUsed := nonNotationUsed.insert u
          if let some v := ci.value? then
            for u in v.getUsedConstants do nonNotationUsed := nonNotationUsed.insert u

    for (n, ci) in localDecls do
      let isOpaque := match ci with | .opaqueInfo _ => true | _ => false
      let implBy := Lean.Compiler.getImplementedBy? env n
      let hasCsimp := Lean.Compiler.hasCSimpAttribute env n
      let isExt := Lean.isExtern env n
      let expName? := Lean.getExportNameFor? env n
      let hasInit := Lean.hasInitAttr env n || Lean.isIOUnitInitFn env n
      let mut forbiddenAttrs : Array String := #[]
      if let some t := implBy then forbiddenAttrs := forbiddenAttrs.push s!"implemented_by:{t}"
      if hasCsimp then forbiddenAttrs := forbiddenAttrs.push "csimp"
      if isExt then forbiddenAttrs := forbiddenAttrs.push "extern"
      if let some exn := expName? then forbiddenAttrs := forbiddenAttrs.push s!"export:{exn}"
      if hasInit then forbiddenAttrs := forbiddenAttrs.push "init"
      let isCompilerUnsafeRec :=
        match n with
        | .str parent "_unsafe_rec" =>
          if !ci.isPartial || ci.isUnsafe || isOpaque || !forbiddenAttrs.isEmpty then false
          else if nonUnsafeRecUsed.contains n then false
          else match env.find? parent with
            | some (.defnInfo pdi) =>
              pdi.safety == .safe && (Lean.Compiler.getImplementedBy? env parent).isNone &&
              !Lean.Compiler.hasCSimpAttribute env parent && !Lean.isExtern env parent
            | _ => false
        | _ => false
      let typeHits := collectMetaOrIORoots localMods env ci.type
      let valHits := match ci.value? with | some v => collectMetaOrIORoots localMods env v | none => #[]
      let hits := typeHits ++ valHits
      let tyHead := ci.type.consumeMData.getAppFn
      let isUnreachableLocalNotationAux :=
        allowLocalNotation && !ci.isUnsafe && !ci.isPartial && !isOpaque && forbiddenAttrs.isEmpty &&
        !nonNotationUsed.contains n && isNotationAuxName n &&
        (tyHead.isConstOf `Lean.Macro || tyHead.isConstOf `Lean.ParserDescr ||
         tyHead.isConstOf `Lean.TrailingParserDescr || tyHead.isConstOf `Lean.PrettyPrinter.Unexpander)
      if (!hits.isEmpty && !isUnreachableLocalNotationAux) || ci.isUnsafe || (ci.isPartial && !isCompilerUnsafeRec) || isOpaque || !forbiddenAttrs.isEmpty then
        metaViolations := metaViolations.push <| Json.mkObj [
          ("name", Json.str n.toString),
          ("is_unsafe", Json.bool ci.isUnsafe),
          ("is_partial", Json.bool ci.isPartial),
          ("is_opaque", Json.bool isOpaque),
          ("forbidden_attributes", Json.arr (forbiddenAttrs.map Json.str)),
          ("meta_roots", Json.arr (hits.map (fun h => Json.str h.toString)))
        ]

    let hashCacheRef ← IO.mkRef ({} : Std.HashMap Name String)
    let mut declEntries : List (String × Json) := []
    let mut allDeclHashes : List (String × Json) := []

    let emitAllUsers := !scopedMode || localDecls.size <= 4096
    for (n, ci) in localDecls do
      let isAxiomDecl := match ci with | .axiomInfo _ => true | _ => false
      let isTargetMatch := scopedMode && matchesDeclQuery primaryMod targetQueries n
      let isWitnessMatch := scopedMode && matchesDeclQuery primaryMod witnessQueries n
      -- In scoped mode on huge modules (>256 decls), emit axioms + matched targets/witnesses
      -- to prevent heartbeat blowup across thousands of helper decls; on normal modules emit all user decls.
      let shouldEmit := isAxiomDecl || isTargetMatch || isWitnessMatch || (emitAllUsers && isUserDecl n)
      if isAxiomDecl || shouldEmit then
        let canShaQuick ← canonicalHashCached env hashCacheRef ci
        allDeclHashes := (n.toString, Json.str canShaQuick) :: allDeclHashes
      if shouldEmit then
        let axs ← collectAxioms n
        let ppTy ← withOptions (fun o => o.setBool `pp.all true) do
          let fmt ← ppExpr ci.type
          pure fmt.pretty
        let canSha ← canonicalHashCached env hashCacheRef ci
        let (localDeps, closureSha, closureExhausted) ← transitiveClosureHashCached localMods env localDefaults hashCacheRef ci
        -- Fail closed on `isProp` error/timeout: default `true` so a Prop-valued `def` cannot spoof `DEFINITION_PIN`!
        let isPropDecl ←
          match ci with
          | .thmInfo _ => pure true
          | _ =>
            try
              withOptions (fun o => o.set `maxHeartbeats (500000 : Nat)) (isProp ci.type)
            catch _ =>
              pure true
        let declMod := match env.getModuleIdxFor? n with
          | some idx =>
            if h : idx.toNat < env.header.moduleNames.size then
              env.header.moduleNames[idx.toNat].toString
            else
              primaryMod.toString
          | none => primaryMod.toString
        let entry := Json.mkObj [
          ("kind", Json.str (kindOf ci)),
          ("module", Json.str declMod),
          ("is_prop", Json.bool isPropDecl),
          ("is_private", Json.bool (isPrivateName n)),
          ("level_params", Json.arr (ci.levelParams.toArray.map (fun l => Json.str l.toString))),
          ("pp_type", Json.str ppTy),
          ("canonical_sha256", Json.str canSha),
          ("local_type_deps", Json.arr (localDeps.map (fun d => Json.str d.toString))),
          ("transitive_closure_sha256", Json.str closureSha),
          ("closure_fuel_exceeded", Json.bool closureExhausted),
          ("axioms", Json.arr (axs.map (fun a => Json.str a.toString)))
        ]
        declEntries := (n.toString, entry) :: declEntries

    return Json.mkObj [
      ("tcb_version", Json.str "PlumbKernelTcb-v1-zero-unsafe"),
      ("modules", Json.arr (localMods.map (fun m => Json.str m.toString))),
      ("meta_code_violations", Json.arr metaViolations),
      ("declaration_canonical_sha256", Json.mkObj allDeclHashes),
      ("declarations", Json.mkObj declEntries)
    ]

  let (jsonOut, _) ← metaAction.run' |>.toIO
    { fileName := "<PlumbKernelTcb>", fileMap := default, maxHeartbeats := 1000000000 }
    { env := env }
  IO.println jsonOut.compress
  return 0

def main (args : List String) : IO UInt32 := do
  let mut modNames : List Name := []
  let mut targets : Array String := #[]
  let mut witnesses : Array String := #[]
  let mut allowFullMathlib : Bool := false
  let mut allowLocalNotation : Bool := false
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--target" :: t :: tl =>
      targets := targets.push t
      rest := tl
    | "--witness" :: w :: tl =>
      witnesses := witnesses.push w
      rest := tl
    | "--allow-full-mathlib" :: tl =>
      allowFullMathlib := true
      rest := tl
    | "--allow-local-notation" :: tl =>
      allowLocalNotation := true
      rest := tl
    | "--" :: tl =>
      modNames := modNames ++ tl.map String.toName
      break
    | m :: tl =>
      modNames := modNames ++ [m.toName]
      rest := tl
    | [] => break
  if modNames.isEmpty then
    IO.eprintln "usage: PlumbKernelTcb [--target <DeclFQN>]... [--witness <DeclFQN>]... [--allow-full-mathlib] [--allow-local-notation] <PrimaryModule> [<HelperModule> ...]"
    return 2
  runKernelTcb modNames targets witnesses allowFullMathlib allowLocalNotation
