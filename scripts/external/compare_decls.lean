import Lean
open Lean

/-!
Comparator-style check of an outside result (external test; run 2026-11-26T1529Z, after the
diagnosis of the target-1 replay failure: copying a challenge's `structure`s into another namespace
makes new types, so a challenge must be compared, not copied).

Hardened for T2-20261205R2-CRIT-4:
- Replaces module-name prefix `isExternalPkg` allowlist with physical `.olean` provenance verification
  against `sysroot` / `--trusted-pkg-root` / `PLUMB_TRUSTED_PKG_ROOT` / canonical repo `.lake/packages`.
  Shadowed `Batteries.*` / `Std.*` / `Mathlib.*` modules in local build directories are NEVER skipped!
- Traverses structure `._default` field-default constants (`StructName.<field>._default`) inside the
  reachable closure so weakened default values (`threshold := 100 -> 0`) fail comparison immediately.
- Audits ALL non-system/non-trusted-package modules of the solution environment (`envS`) for
  `unsafe`, non-compiler `partial`, `opaque`, local `axiom`, `@[implemented_by]`/`@[csimp]`/`@[extern]`/
  `@[export]`/`@[init]`/`simproc` `.olean` extensions, forbidden host-IO/meta imports, and meta/IO roots.

Usage:
  lake env lean --run scripts/external/compare_decls.lean [--trusted-pkg-root <dir>]... <ChallengeModule> <SolutionModule> <thm>...
-/

def kindOf : ConstantInfo → String
  | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot" | .inductInfo _ => "inductive"
  | .ctorInfo _ => "ctor" | .recInfo _ => "rec"

def isSystemStdMod (m : Name) : Bool :=
  let r := m.getRoot
  r == `Init || r == `Std || r == `Lean || r == `Lake || r == `Batteries || r == `Mathlib || r == `Aesop || r == `Qq || r == `ProofWidgets

def isTrustedSystemMod (sysroot : System.FilePath) (trustedPkgRoots : Array System.FilePath) (m : Name) : IO Bool := do
  if !isSystemStdMod m then return false
  try
    let p ← findOLean m
    let pReal ← IO.FS.realPath p
    let srReal ← IO.FS.realPath sysroot
    let pStr := pReal.toString
    let srStr := srReal.toString
    if pStr == srStr || pStr.startsWith (srStr ++ "/") then
      return true
    let r := m.getRoot
    let expectedPkg? : Option String :=
      if r == `Mathlib then some "mathlib"
      else if r == `Batteries then some "batteries"
      else if r == `Aesop then some "aesop"
      else if r == `Qq then some "Qq"
      else if r == `ProofWidgets then some "proofwidgets"
      else none
    if let some pkgDir := expectedPkg? then
      let mut candPkgBases : Array System.FilePath := trustedPkgRoots
      if let some envRoots ← IO.getEnv "PLUMB_TRUSTED_PKG_ROOT" then
        for seg in envRoots.splitOn ":" do
          if !seg.isEmpty then
            candPkgBases := candPkgBases.push (System.FilePath.mk seg)
      let mut repoPkgBases : Array System.FilePath := #[]
      let appP ← IO.FS.realPath (← IO.appPath)
      if let some toolsDir := appP.parent then
        if let some repoRoot := toolsDir.parent then
          let marker := repoRoot / "scripts" / "external" / "compare_decls.lean"
          if ← marker.pathExists then
            let rp := repoRoot / ".lake" / "packages"
            candPkgBases := candPkgBases.push rp
            repoPkgBases := repoPkgBases.push rp
      let cwd ← IO.currentDir
      let cwdMarker := cwd / "scripts" / "external" / "compare_decls.lean"
      if ← cwdMarker.pathExists then
        let cp := cwd / ".lake" / "packages"
        candPkgBases := candPkgBases.push cp
        repoPkgBases := repoPkgBases.push cp
      for base in candPkgBases do
        let pkgsDir := base / pkgDir
        if ← pkgsDir.pathExists then
          let pkgsReal ← IO.FS.realPath pkgsDir
          let pkgsStr := pkgsReal.toString
          if pStr == pkgsStr || pStr.startsWith (pkgsStr ++ "/") then
            return true
      for rbase in repoPkgBases do
        let libRoot := rbase / pkgDir / ".lake" / "build" / "lib" / "lean"
        let canonOlean := Lean.modToFilePath libRoot m "olean"
        if ← canonOlean.pathExists then
          let bActual ← IO.FS.readBinFile pReal
          let bCanon ← IO.FS.readBinFile canonOlean
          if bActual == bCanon then
            return true
    return false
  catch _ =>
    return false

/-- T2-20261205R3-CRIT-2 + R3-MIN-1: Strict pure-math import ALLOWLIST for all audited local solution modules. -/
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
    "Mathlib.Tactic.CC", "Mathlib.Tactic.ITauto", "Mathlib.Tactic.Sat"
  ].any matchesPref then
    true
  else if matchesSub "Checked" && !matchesPref "Checked.Trust.NonVacuity" then
    true
  else
    false

def isCompilerUnsafeRec (env : Environment) (nonUnsafeRecUsed : NameSet) (n : Name) (ci : ConstantInfo) : Bool :=
  match n with
  | .str parent "_unsafe_rec" =>
    let isOpaque := match ci with | .opaqueInfo _ => true | _ => false
    if !ci.isPartial || ci.isUnsafe || isOpaque then false
    else if nonUnsafeRecUsed.contains n then false
    else match env.find? parent with
      | some (.defnInfo pdi) =>
        pdi.safety == .safe &&
        (Lean.Compiler.getImplementedBy? env parent).isNone &&
        !Lean.Compiler.hasCSimpAttribute env parent &&
        !Lean.isExtern env parent
      | _ => false
  | _ => false

def isLocalModConst (mods : Array Name) (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx => mods.contains (env.header.moduleNames[idx.toNat]!)
  | none => false

def collectMetaOrIORoots (localMods : Array Name) (env : Environment) (e : Expr) : Array Name := Id.run do
  let badRoots : List Name := [`IO, `EIO, `BaseIO, `Lean, `Lake]
  let mut hits : Array Name := #[]
  let mut seen : NameSet := {}
  let mut queue : List Name := e.getUsedConstants.toList
  while !queue.isEmpty do
    match queue with
    | [] => break
    | n :: rest =>
      queue := rest
      if seen.contains n then continue
      seen := seen.insert n
      if badRoots.contains n.getRoot then
        hits := hits.push n
      else if isLocalModConst localMods env n then
        if let some ci := env.find? n then
          for c in ci.type.getUsedConstants do
            if !seen.contains c then queue := c :: queue
          if let some v := ci.value? then
            for c in v.getUsedConstants do
              if !seen.contains c then queue := c :: queue
  return hits

def localModDecls (env : Environment) (mods : Array Name) : Array (Name × ConstantInfo) := Id.run do
  let mut out : Array (Name × ConstantInfo) := #[]
  for idx in [:env.header.moduleNames.size] do
    if mods.contains env.header.moduleNames[idx]! then
      for c in env.header.moduleData[idx]!.constNames do
        if let some ci := env.find? c then
          out := out.push (c, ci)
  return out

def parseOpts (args : List String) : Array System.FilePath × List String :=
  let rec go (rest : List String) (roots : Array System.FilePath) (pos : List String) :=
    match rest with
    | [] => (roots, pos.reverse)
    | "--trusted-pkg-root" :: r :: tl => go tl (roots.push (System.FilePath.mk r)) pos
    | x :: tl => go tl roots (x :: pos)
  go args #[] []

unsafe def main (args : List String) : IO UInt32 := do
  let sysroot ← findSysroot
  initSearchPath sysroot
  let (trustedPkgRoots, posArgs) := parseOpts args
  match posArgs with
  | chal :: sol :: thms =>
    if thms.isEmpty then
      IO.eprintln "ERROR: compare_decls requires at least one target theorem name (empty target list forbidden)"
      return 1
    let chal := chal.toName
    let sol := sol.toName
    let thms := thms.map String.toName
    let envS ← importModules #[{ module := sol }] {} (trustLevel := 0)
    let envC ← importModules #[{ module := chal }] {} (trustLevel := 0)

    -- T2-20261205R2-CRIT-4: Physical `.olean` provenance check (NEVER trust module-name prefix `isExternalPkg`!).
    let mut chalLocalMods : Array Name := #[]
    for m in envC.header.moduleNames do
      if !(← isTrustedSystemMod sysroot trustedPkgRoots m) then
        chalLocalMods := chalLocalMods.push m
    let mut solLocalMods : Array Name := #[]
    for m in envS.header.moduleNames do
      if !(← isTrustedSystemMod sysroot trustedPkgRoots m) then
        solLocalMods := solLocalMods.push m

    let chalDecls := localModDecls envC chalLocalMods
    let mut byName : NameMap ConstantInfo := {}
    let mut localConsts : Array ConstantInfo := #[]
    let mut localDefaults : Array Name := #[]
    for (n, ci) in chalDecls do
      byName := byName.insert n ci
      localConsts := localConsts.push ci
      if n.toString.endsWith "._default" then
        localDefaults := localDefaults.push n
    let consts := localConsts

    -- Declarations of the challenge (including shadowed non-sysroot imports & structure `._default` values!)
    -- reachable from target statements
    let mut reach : NameSet := {}
    let mut work : List Name := thms
    while !work.isEmpty do
      match work with
      | [] => pure ()
      | c :: rest =>
        work := rest
        if reach.contains c then continue
        let some ci := byName.find? c | continue
        reach := reach.insert c
        let isTarget := thms.contains c
        let exprs : List Expr := match ci with
          | .defnInfo v => [v.type, v.value]
          | .opaqueInfo v => [v.type, v.value]
          | .thmInfo v => if isTarget then [v.type] else [v.type, v.value]
          | _ => [ci.type]
        let mut extra : List Name := match ci with
          | .inductInfo v => v.all ++ v.ctors ++ [c ++ `rec]
          | .ctorInfo v => [v.induct]
          | _ => []
        if let .inductInfo _ := ci then
          let pref := c.toString ++ "."
          for kn in localDefaults do
            if kn.toString.startsWith pref then
              extra := kn :: extra
        for e in exprs do
          for d in e.getUsedConstants do
            if byName.contains d && !reach.contains d then work := d :: work
        for d in extra do
          if byName.contains d && !reach.contains d then work := d :: work

    let skipped := consts.filter (fun ci => !reach.contains ci.name) |>.map (·.name)
    IO.println s!"skipped {skipped.size} local challenge declarations not reachable from the target statements: {skipped.toList}"
    let mut bad := 0
    let mut n := 0
    for ci in consts do
      let c := ci.name
      unless reach.contains c do continue
      n := n + 1
      match envS.find? c with
      | none => IO.println s!"MISSING in solution: {c}"; bad := bad + 1
      | some si =>
        if kindOf ci != kindOf si then
          IO.println s!"KIND differs: {c} ({kindOf ci} vs {kindOf si})"; bad := bad + 1
        else if ci.levelParams != si.levelParams then
          IO.println s!"UNIVERSES differ: {c}"; bad := bad + 1
        else if !(ci.type == si.type) then
          IO.println s!"TYPE differs: {c}"; bad := bad + 1
        else
          match ci, si with
          | .defnInfo a, .defnInfo b =>
            if !(a.value == b.value) then IO.println s!"VALUE differs: {c}"; bad := bad + 1
          | .opaqueInfo a, .opaqueInfo b =>
            if !(a.value == b.value) then IO.println s!"VALUE differs: {c}"; bad := bad + 1
          | .inductInfo a, .inductInfo b =>
            if a.numParams != b.numParams || a.numIndices != b.numIndices || a.ctors != b.ctors ||
               a.all != b.all || a.isUnsafe != b.isUnsafe || a.isReflexive != b.isReflexive || a.isNested != b.isNested then
              IO.println s!"INDUCTIVE differs: {c}"; bad := bad + 1
          | .ctorInfo a, .ctorInfo b =>
            if a.induct != b.induct || a.cidx != b.cidx || a.numParams != b.numParams || a.numFields != b.numFields || a.isUnsafe != b.isUnsafe then
              IO.println s!"CTOR differs: {c}"; bad := bad + 1
          | .recInfo a, .recInfo b =>
            if a.all != b.all || a.numParams != b.numParams || a.numIndices != b.numIndices || a.numMotives != b.numMotives || a.numMinors != b.numMinors || a.k != b.k || a.isUnsafe != b.isUnsafe then
              IO.println s!"RECURSOR differs: {c}"; bad := bad + 1
          | _, _ => pure ()
    IO.println s!"compared {n} reachable challenge declarations: {bad} differences"

    -- T2-20261205R2-CRIT-4: Audit ALL non-system/non-trusted modules of `$SOL` for `.olean` compiler/elab/simproc
    -- extensions, forbidden host-IO/meta imports, `unsafe`/`partial`/`opaque`, local axioms, and meta/IO roots!
    let forbiddenExtSubstrs : List String := [
      "implementedByAttr", "CSimp.ext", "externAttr", "exportAttr", "regularInitAttr", "builtinInitAttr",
      "appUnexpanderAttribute", "delabAttribute", "formatterAttribute", "parenthesizerAttribute",
      "commandElabAttribute", "termElabAttribute", "tacticElabAttribute", "doElemElabAttribute",
      "macroAttribute", "parserExtension", "scopedMacros",
      "simproc", "Simproc", "simprocExtension", "dsimproc", "DSimproc", "seval"
    ]
    for m in solLocalMods do
      let p ← findOLean m
      let (md, _) ← readModuleData p
      for imp in md.imports do
        if !(solLocalMods.contains imp.module || isAllowedPureMathImport imp.module) then
          IO.println s!"FORBIDDEN IMPORT in solution module {m}: {imp.module}"
          bad := bad + 1
      for (extName, ents) in md.entries do
        if ents.size > 0 then
          let extStr := extName.toString
          if forbiddenExtSubstrs.any (fun sub => (extStr.splitOn sub).length > 1) ||
             (extStr.toLower.splitOn "simproc").length > 1 then
            IO.println s!"FORBIDDEN EXTENSION in solution module {m}: {extStr} ({ents.size} entries)"
            bad := bad + 1

    let solDecls := localModDecls envS solLocalMods
    let mut nonUnsafeRecUsed : NameSet := {}
    for (c, ci) in solDecls do
      if !c.toString.endsWith "._unsafe_rec" then
        for u in ci.type.getUsedConstants do
          nonUnsafeRecUsed := nonUnsafeRecUsed.insert u
        if let some v := ci.value? then
          for u in v.getUsedConstants do
            nonUnsafeRecUsed := nonUnsafeRecUsed.insert u
    for (dn, ci) in solDecls do
      let isOpaque := match ci with | .opaqueInfo _ => true | _ => false
      let isCompRec := isCompilerUnsafeRec envS nonUnsafeRecUsed dn ci
      let implBy := Lean.Compiler.getImplementedBy? envS dn
      let hasCsimp := Lean.Compiler.hasCSimpAttribute envS dn
      let isExt := Lean.isExtern envS dn
      let expName? := Lean.getExportNameFor? envS dn
      let hasInit := Lean.hasInitAttr envS dn || Lean.isIOUnitInitFn envS dn
      let metaHits :=
        collectMetaOrIORoots solLocalMods envS ci.type ++
        (match ci.value? with | some v => collectMetaOrIORoots solLocalMods envS v | none => #[])
      if ci.isUnsafe || (ci.isPartial && !isCompRec) || isOpaque ||
         implBy.isSome || hasCsimp || isExt || expName?.isSome || hasInit || !metaHits.isEmpty then
        IO.println s!"FORBIDDEN SOLUTION DECL {dn}: unsafe={ci.isUnsafe} partial={ci.isPartial} opaque={isOpaque} implBy={implBy} csimp={hasCsimp} extern={isExt} export={expName?} init={hasInit} metaHits={metaHits.toList}"
        bad := bad + 1
      if let .axiomInfo _ := ci then
        IO.println s!"LOCAL AXIOM in solution: {dn}"
        bad := bad + 1

    -- target theorems: present in both with identical statements (checked above); now their axioms in envS
    for t in thms do
      if !(consts.any (·.name == t)) then IO.println s!"TARGET not in challenge: {t}"; bad := bad + 1
      match envS.find? t with
      | none => IO.println s!"TARGET not in solution: {t}"; bad := bad + 1
      | some _ =>
        let (axs, _) ← (collectAxioms t : CoreM (Array Name)).toIO
          { fileName := "<compare_decls>", fileMap := default } { env := envS }
        let ax := axs.toList
        let extra := ax.filter fun a => !([``propext, ``Classical.choice, ``Quot.sound].contains a)
        IO.println s!"'{t}' depends on axioms: {ax}"
        if extra.length != 0 then IO.println s!"NON-STANDARD AXIOMS {t}: {extra}"; bad := bad + 1
    IO.println (if bad == 0 then "COMPARE OK" else s!"COMPARE FAILED: {bad}")
    return (if bad == 0 then 0 else 1)
  | _ => IO.eprintln "usage: compare_decls [--trusted-pkg-root <dir>]... <Challenge> <Solution> <thm>..."; return 2
