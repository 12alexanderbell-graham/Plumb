import Lean
open Lean Meta

/-!
# OpenClose Repaired Plumb — Kernel-Backed External Coverage & Axiom Verifier (`ExternalKernelCheck.lean`)

Closes CRITICAL-5 (replaces regex-only `coverage.py` and `check_axioms.py` with direct Lean 4.35 kernel
verification under `trustLevel := 0`, zero initializer execution):

1. Inspects raw `.olean` `ModuleData.entries` for EVERY checked module (catching `@[«implemented_by»]`,
   `@[«csimp»]`, `@[extern]`, `@[init]`, `@[app_unexpander]`, `@[delab]`, custom elabs/macros).
2. Calls kernel `Environment.collectAxioms` on EVERY theorem/lemma in every closure module, failing
   closed on `sorryAx`, `Lean.ofReduceBool`, `Lean.ofReduceNat`, `Lean.trustCompiler`, or any axiom
   outside `{propext, Classical.choice, Quot.sound}`.
3. Checks EVERY binder of every bridge theorem via pure kernel `isPlainInhabited` (rejecting empty
   `Type`-valued inductives like `inductive Bad : Type | mk : Bad → Bad`, `Empty`, `PEmpty`, `Fin 0`,
   `Subtype`, `Sigma`, `Box`, or local contradictions `False`/`0 = 1`) and verifies kernel `isDefEq`
   correspondence with unproved (`sorryAx`) reading theorems!

Usage:
  lean --run scripts/external/ExternalKernelCheck.lean --axioms-only <Mod1> [<Mod2> ...]
  lean --run scripts/external/ExternalKernelCheck.lean --reading <ReadingMod> --closure <ClosureMod1> [...]
-/

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def isLocalModConst (mods : Array Name) (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx => mods.contains (env.header.moduleNames[idx.toNat]!)
  | none => false

def isUserDecl (n : Name) : Bool :=
  !(privateToUserName n).isInternal &&
  !n.toString.endsWith ".noConfusion" &&
  !n.toString.endsWith ".noConfusionType" &&
  !n.toString.endsWith ".casesOn" &&
  !n.toString.endsWith ".recOn" &&
  !n.toString.endsWith ".brecOn" &&
  !n.toString.endsWith ".binductionOn" &&
  !n.toString.endsWith ".below" &&
  !n.toString.endsWith ".ibelow" &&
  !n.toString.endsWith ".ctorIdx" &&
  !n.toString.endsWith "._unsafe_rec"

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

/-- Pure kernel empty-data detector (`Empty`, `PEmpty`, `Fin 0`, 0-constructor inductives). -/
def isEmptyDataType (t : Expr) : MetaM Bool := do
  let w := (← withTransparency .default (whnf t)).consumeMData
  if w.isConstOf ``Empty || w.isConstOf ``PEmpty then return true
  if w.isAppOfArity ``Fin 1 then
    let arg := (← withTransparency .default (whnf w.appArg!)).consumeMData
    if arg == mkRawNatLit 0 || arg == mkNatLit 0 || arg.isConstOf ``Nat.zero then return true
  if let .const n _ := w.getAppFn then
    if let some (.inductInfo iv) := (← getEnv).find? n then
      if iv.ctors.isEmpty then return true
  return false

def isSystemStdMod (m : Name) : Bool :=
  let r := m.getRoot
  r == `Init || r == `Std || r == `Lean || r == `Lake || r == `Batteries || r == `Mathlib || r == `Aesop || r == `Qq || r == `ProofWidgets

/-- Pass v27 S9-HIGH-2 + Pass v29 S9-HIGH-1 + Pass v30 V29-S9-FP-1:
Verify physical `.olean` origin on disk via `findOLean` + `realPath`:
1. Lean `sysroot` stdlib (`Init`, `Std`, `Lean`, `Lake`) -> always trusted.
2. Known Lake dependency (`Mathlib`, `Batteries`, `Aesop`, `Qq`, `ProofWidgets`) inside:
   - any explicit `--trusted-pkg-root <dir>` (or `PLUMB_TRUSTED_PKG_ROOT`), e.g. `$WORK/.lake/packages` from `replay.sh`, OR
   - the authentic repository's `<repoRoot>/.lake/packages/<expectedPkg>/` (derived from `IO.appPath`, OR `<cwd>` under `lean --run` when `<cwd>/scripts/external/ExternalKernelCheck.lean` exists), OR
   - a byte-for-byte identical copy of the repository's canonical `.lake/packages/<expectedPkg>/.lake/build/lib/lean/<mod>.olean`!
NEVER trusts forged `/tmp/.../.lake/packages/{evil,mathlib}/.../Mathlib/AuditEvil.olean`! -/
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
      -- Collect canonical repo `.lake/packages` root from either `.tools/external_kernel_check` or `lean --run` cwd
      let mut repoPkgBases : Array System.FilePath := #[]
      let appP ← IO.FS.realPath (← IO.appPath)
      if let some toolsDir := appP.parent then
        if let some repoRoot := toolsDir.parent then
          let marker := repoRoot / "scripts" / "external" / "ExternalKernelCheck.lean"
          if ← marker.pathExists then
            let rp := repoRoot / ".lake" / "packages"
            candPkgBases := candPkgBases.push rp
            repoPkgBases := repoPkgBases.push rp
      let cwd ← IO.currentDir
      let cwdMarker := cwd / "scripts" / "external" / "ExternalKernelCheck.lean"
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
      -- Byte-for-byte identity fallback against authentic repo `.lake/packages/<pkgDir>/.lake/build/lib/lean/<mod>.olean`:
      -- Allows copied `$WORK/.lake/packages/batteries/` without `--trusted-pkg-root` while rejecting ANY forged/modified `.olean`!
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

/-- Pure kernel structural inhabitance check (defeats `inductive Bad : Type | mk : Bad → Bad`,
mutual empty inductives, `Fin 0`, `Empty`, `Subtype`/`Sigma` carrying `Prop`s, and `Nonempty Bad` bootstrapping!). -/
partial def isPlainInhabited (localMods : Array Name) (t : Expr)
    (fuel : Nat := 12) (visited : NameSet := {}) : MetaM Bool := do
  if fuel = 0 then return false
  if ← isProp t then return false
  if ← isEmptyDataType t then return false
  let w := (← withTransparency .default (whnf t)).consumeMData
  if ← isEmptyDataType w then return false
  if let .sort lvl := w then
    return !lvl.isZero
  if w.isForall then
    return ← forallTelescope w fun _ b => isPlainInhabited localMods b (fuel - 1) visited
  if w.isAppOf ``Quot && w.getAppNumArgs >= 1 then
    return ← isPlainInhabited localMods w.getAppArgs[0]! (fuel - 1) visited
  let .const n lvls := w.getAppFn | return false
  if visited.contains n then return false
  let visited' := visited.insert n
  let args := w.getAppArgs
  if let some (.inductInfo iv) := (← getEnv).find? n then
    if iv.numIndices > 0 then return false
    if iv.numParams ≤ args.size then
      let params := args.extract 0 iv.numParams
      for c in iv.ctors do
        let ctorOk ← try
            forallTelescopeReducing (← inferType (mkAppN (mkConst c lvls) params)) fun fs _ => do
              let mut allOk := true
              for f in fs do
                let ft ← inferType f
                if ← isProp ft then
                  allOk := false
                  break
                if !(← isPlainInhabited localMods ft (fuel - 1) visited') then
                  allOk := false
                  break
              return allOk
          catch _ => pure false
        if ctorOk then return true
  return false

/-- T2-20261205R3-CRIT-2 + R3-MIN-1: Strict pure-math import ALLOWLIST for all audited local modules. -/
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

def checkOleanForbiddenExts (mods : Array Name) (allowedLocalMods : Array Name := mods) : IO (Array Json) := do
  let forbiddenExtSubstrs : List String := [
    "implementedByAttr", "CSimp.ext", "externAttr", "exportAttr", "regularInitAttr", "builtinInitAttr",
    "appUnexpanderAttribute", "delabAttribute", "formatterAttribute", "parenthesizerAttribute",
    "commandElabAttribute", "termElabAttribute", "tacticElabAttribute", "doElemElabAttribute",
    "macroAttribute", "parserExtension", "scopedMacros",
    "simproc", "Simproc", "simprocExtension", "dsimproc", "DSimproc", "seval"
  ]
  let mut out : Array Json := #[]
  for m in mods do
    let p ← findOLean m
    let (md, _) ← readModuleData p
    for imp in md.imports do
      if !(allowedLocalMods.contains imp.module || isAllowedPureMathImport imp.module) then
        out := out.push <| Json.mkObj [
          ("module", Json.str m.toString),
          ("forbidden_import", Json.str imp.module.toString)
        ]
    for (extName, ents) in md.entries do
      if ents.size > 0 then
        let extStr := extName.toString
        if forbiddenExtSubstrs.any (fun sub => (extStr.splitOn sub).length > 1) ||
           (extStr.toLower.splitOn "simproc").length > 1 then
          out := out.push <| Json.mkObj [
            ("module", Json.str m.toString),
            ("forbidden_extension", Json.str extStr),
            ("entry_count", toJson ents.size)
          ]
  return out

/-- T2-20261205-CRIT-3: Transitive finite-DAG scan for meta/IO/Simproc roots across local declarations. -/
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

/-- WHITELIST premise check (closes NEW-CRIT-2 & NEW-CRIT-4!):
A `Prop` premise `p` in an external closure theorem is valid ONLY if `p` is kernel-`isDefEq` to `True`,
a conjunction of valid premises, OR the exact type of an actually-proved (zero `sorryAx`, allowed-axioms-only)
external/frozen solution theorem imported by the closure module!
This completely defeats `0 < 0`, `False ∧ True`, `Nonempty Empty`, `Nonempty Bad`, `∀ P, P`, `HEq 0 1`,
`True ↔ False`, `(R ∧ True) ↔ R`, `MyFalse ↔ R`, and every conceivable contradictory Init/local Prop! -/
partial def isAllowedWhitelistedPremise (extProvedTypes : Array Expr) (p : Expr) (fuel : Nat := 8) : MetaM Bool := do
  if fuel = 0 then return false
  let w := p.consumeMData
  if w.isConstOf ``True then return true
  if w.isAppOfArity ``And 2 then
    if (← isAllowedWhitelistedPremise extProvedTypes w.appFn!.appArg! (fuel - 1)) &&
       (← isAllowedWhitelistedPremise extProvedTypes w.appArg! (fuel - 1)) then
      return true
  for ety in extProvedTypes do
    let eqv ← try withTransparency .default (withNewMCtxDepth (isDefEq w ety)) catch _ => pure false
    if eqv then return true
  return false

def localModDecls (env : Environment) (mods : Array Name) : Array (Name × ConstantInfo) := Id.run do
  let mut out : Array (Name × ConstantInfo) := #[]
  for idx in [:env.header.moduleNames.size] do
    if mods.contains env.header.moduleNames[idx]! then
      for c in env.header.moduleData[idx]!.constNames do
        if let some ci := env.find? c then
          out := out.push (c, ci)
  return out

def runAxiomsOnly (mods : List Name) (readingMods : List Name := []) (trustedPkgRoots : Array System.FilePath := #[]) : IO UInt32 := do
  let sysroot ← findSysroot
  initSearchPath sysroot
  let modArr := mods.toArray
  let readArr := readingMods.toArray
  let imports := modArr.map (fun m => { module := m : Import })
  let env ← importModules imports {} (trustLevel := 0)
  -- LIVE-CRIT-4 + Pass v27 S9-HIGH-2: Inspect raw `.olean` extensions across ALL imported non-sysroot modules
  -- (defeating local `Std/AuditEvil.lean` masquerading!)
  let mut nonSysMods : Array Name := #[]
  for m in env.header.moduleNames do
    if !(← isTrustedSystemMod sysroot trustedPkgRoots m) then
      nonSysMods := nonSysMods.push m
  let extViols ← checkOleanForbiddenExts nonSysMods
  if !extViols.isEmpty then
    let res := Json.mkObj [
      ("mode", Json.str "axioms_only"),
      ("ok", Json.bool false),
      ("audited_theorems", toJson (0 : Nat)),
      ("ext_violations", Json.arr extViols),
      ("meta_violations", Json.arr #[]),
      ("axiom_violations", Json.arr #[])
    ]
    IO.println res.compress
    return 1
  let nonSysDecls := localModDecls env nonSysMods
  let action : MetaM Json := do
    let mut axViols : Array Json := #[]
    let mut metaViols : Array Json := #[]
    let mut audited : Array String := #[]
    let mut nonUnsafeRecUsed : NameSet := {}
    for (c, ci) in nonSysDecls do
      if !c.toString.endsWith "._unsafe_rec" then
        for u in ci.type.getUsedConstants do
          nonUnsafeRecUsed := nonUnsafeRecUsed.insert u
        if let some v := ci.value? then
          for u in v.getUsedConstants do
            nonUnsafeRecUsed := nonUnsafeRecUsed.insert u
    for (n, ci) in nonSysDecls do
      -- T2-CRIT-6 + V3-HIGH-4: Audit unsafe/partial/opaque, local axioms, AND `collectAxioms` across ALL
      -- imported non-system modules (`nonSysMods`), exempting ONLY explicitly declared `--reading-module` stubs!
      let isOpaque := match ci with | .opaqueInfo _ => true | _ => false
      let isCompRec := isCompilerUnsafeRec env nonUnsafeRecUsed n ci
      let isDeclaredReading := !readArr.isEmpty && isLocalModConst readArr env n
      let metaHits :=
        if isDeclaredReading then #[]
        else
          let th := collectMetaOrIORoots nonSysMods env ci.type
          let vh := match ci.value? with | some v => collectMetaOrIORoots nonSysMods env v | none => #[]
          th ++ vh
      if ci.isUnsafe || (ci.isPartial && !isCompRec) || isOpaque || !metaHits.isEmpty then
        metaViols := metaViols.push <| Json.mkObj [
          ("decl", Json.str n.toString),
          ("is_unsafe", Json.bool ci.isUnsafe),
          ("is_partial", Json.bool ci.isPartial),
          ("is_opaque", Json.bool isOpaque),
          ("meta_roots", Json.arr (metaHits.map (fun h => Json.str h.toString)))
        ]
      if let .axiomInfo _ := ci then
        axViols := axViols.push <| Json.mkObj [
          ("decl", Json.str n.toString),
          ("bad_axioms", Json.arr #[Json.str s!"local_axiom:{n}"])
        ]
      match ci with
      | .thmInfo _ | .defnInfo _ =>
        if isLocalModConst modArr env n && (match ci with | .thmInfo _ => isUserDecl n | _ => false) then
          audited := audited.push n.toString
        if !isDeclaredReading then
          let axs ← collectAxioms n
          let bad := axs.filter (fun a => !allowedAxioms.contains a)
          if !bad.isEmpty then
            axViols := axViols.push <| Json.mkObj [
              ("decl", Json.str n.toString),
              ("bad_axioms", Json.arr (bad.map (fun a => Json.str a.toString)))
            ]
      | _ => pure ()
    let ok := extViols.isEmpty && axViols.isEmpty && metaViols.isEmpty && !audited.isEmpty
    return Json.mkObj [
      ("mode", Json.str "axioms_only"),
      ("ok", Json.bool ok),
      ("audited_theorems", toJson audited.size),
      ("ext_violations", Json.arr extViols),
      ("meta_violations", Json.arr metaViols),
      ("axiom_violations", Json.arr axViols)
    ]
  let (res, _) ← action.run' |>.toIO { fileName := "<ExternalKernelCheck>", fileMap := default } { env := env }
  IO.println res.compress
  return match res.getObjValAs? Bool "ok" with
    | .ok true => 0
    | _ => 1

def runCoverage (readingMod : Name) (closureMods : List Name) (trustedPkgRoots : Array System.FilePath := #[]) : IO UInt32 := do
  let sysroot ← findSysroot
  initSearchPath sysroot
  let closArr := closureMods.toArray
  let allMods := #[readingMod] ++ closArr
  let imports := allMods.map (fun m => { module := m : Import })
  let env ← importModules imports {} (trustLevel := 0)
  -- LIVE-CRIT-4 + Pass v27 S9-HIGH-2: Scan `.olean` extensions across ALL imported non-sysroot modules
  -- (defeating local `Std/AuditEvil.lean` masquerading!)
  let mut trustedSysSet : NameSet := {}
  let mut checkMods : Array Name := #[]
  let mut extMods : Array Name := #[]
  for m in env.header.moduleNames do
    if ← isTrustedSystemMod sysroot trustedPkgRoots m then
      trustedSysSet := trustedSysSet.insert m
    else if m != readingMod then
      checkMods := checkMods.push m
      if !closArr.contains m then
        extMods := extMods.push m
  let extViols ← checkOleanForbiddenExts checkMods (checkMods.push readingMod)
  if !extViols.isEmpty then
    let res := Json.mkObj [
      ("mode", Json.str "coverage"),
      ("ok", Json.bool false),
      ("reading_targets", toJson (0 : Nat)),
      ("closed_targets", toJson (0 : Nat)),
      ("uncovered", Json.arr #[]),
      ("ext_violations", Json.arr extViols),
      ("meta_violations", Json.arr #[]),
      ("axiom_violations", Json.arr #[]),
      ("vacuity_violations", Json.arr #[])
    ]
    IO.println res.compress
    return 1

  let readingDecls := localModDecls env #[readingMod]
  let extDecls := localModDecls env extMods
  let checkDecls := localModDecls env checkMods
  let action : MetaM Json := do
    -- 1. Extract EVERY unproved (sorryAx) theorem or Prop def from ReadingMod directly via kernel!
    let mut readingTargets : Array (Name × Expr) := #[]
    for (n, ci) in readingDecls do
      if isUserDecl n then
        match ci with
        | .thmInfo tv =>
          let axs ← collectAxioms n
          if axs.contains ``sorryAx then
            readingTargets := readingTargets.push (n, tv.type)
        | .defnInfo dv =>
          -- LIVE-CRIT-4: For `def goal_prop (...) : Prop := ...`, push `∀ ..., goal_prop ...` (NOT bare `Prop`!).
          let isPropSortRet ← forallTelescope dv.type fun _ b => pure (b == .sort .zero)
          if isPropSortRet then
            let goalTy ← forallTelescope dv.type fun xs _ => mkForallFVars xs (mkAppN (mkConst n) xs)
            readingTargets := readingTargets.push (n, goalTy)
          else if ← isProp dv.type then
            readingTargets := readingTargets.push (n, dv.type)
        | _ => pure ()

    -- 1b. Collect ALL genuinely proved (zero sorryAx, allowed-axioms-only) external/frozen theorems from imported
    -- non-system, non-reading, non-closure modules as the EXCLUSIVE whitelist for closure `Prop` premises!
    let mut extProvedTypes : Array Expr := #[]
    for (n, ci) in extDecls do
      if let .thmInfo tv := ci then
        if isUserDecl n then
          let axs ← collectAxioms n
          if axs.all (allowedAxioms.contains ·) then
            extProvedTypes := extProvedTypes.push tv.type

    -- 2. Inspect EVERY closure declaration: axioms (ALL local .thmInfo & .defnInfo!), unsafe/partial/opaque, binder inhabitance, & reading closure
    let mut nonUnsafeRecUsedCov : NameSet := {}
    for (c, ci) in checkDecls do
      if !c.toString.endsWith "._unsafe_rec" then
        for u in ci.type.getUsedConstants do
          nonUnsafeRecUsedCov := nonUnsafeRecUsedCov.insert u
        if let some v := ci.value? then
          for u in v.getUsedConstants do
            nonUnsafeRecUsedCov := nonUnsafeRecUsedCov.insert u
    let mut axViols : Array Json := #[]
    let mut metaViols : Array Json := #[]
    let mut vacViols : Array Json := #[]
    let mut closedSet : NameSet := {}
    -- Pass v12 M4: Defer non-vacuous conditional-helper prefix mismatches until all closure theorems are scanned;
    -- a sound helper lemma `(h : 1 = 1) (n : Nat) : n = n` sharing a reading target's conclusion does NOT cause a false
    -- positive once another closure theorem cleanly closes that reading target, while ANY genuinely vacuous/absurd
    -- prefix (`False`, `0 < 0`, uninhabited binder, unwhitelisted `Iff`) OR unclosed target still fails closed!
    let mut deferredHelperBads : Array (Name × Array Name × Array String) := #[]
    let isManifestlyAbsurdProp (e : Expr) : MetaM Bool := do
      let natLitVal? (t : Expr) : Option Nat :=
        let t0 := t.consumeMData
        if t0.isConstOf ``Nat.zero then some 0
        else if let some v := t0.rawNatLit? then some v
        else if t0.isAppOf ``OfNat.ofNat && t0.getAppNumArgs >= 2 then t0.getAppArgs[1]!.rawNatLit?
        else if t0.isAppOfArity ``Nat.succ 1 then
          match t0.appArg!.rawNatLit? with
          | some k => some (k + 1)
          | none => if t0.appArg!.isConstOf ``Nat.zero then some 1 else none
        else none
      let checkOne (x : Expr) : Bool :=
        let x0 := x.consumeMData
        if x0.isConstOf ``False then true
        else if x0.isAppOf ``LT.lt && x0.getAppNumArgs >= 4 then
          let a := x0.getAppArgs
          if a[0]!.isConstOf ``Nat then
            (natLitVal? a[3]! == some 0) || (a[2]! == a[3]!) ||
            (match natLitVal? a[2]!, natLitVal? a[3]! with | some l, some r => l ≥ r | _, _ => false)
          else false
        else if x0.isAppOfArity ``Nat.lt 2 then
          let a := x0.getAppArgs
          (natLitVal? a[1]! == some 0) || (a[0]! == a[1]!) ||
          (match natLitVal? a[0]!, natLitVal? a[1]! with | some l, some r => l ≥ r | _, _ => false)
        else if x0.isAppOf ``LE.le && x0.getAppNumArgs >= 4 then
          let a := x0.getAppArgs
          if a[0]!.isConstOf ``Nat then
            (natLitVal? a[3]! == some 0 && a[2]!.isAppOfArity ``Nat.succ 1) ||
            (match natLitVal? a[2]!, natLitVal? a[3]! with | some l, some r => l > r | _, _ => false)
          else false
        else if x0.isAppOfArity ``Nat.le 2 then
          let a := x0.getAppArgs
          (natLitVal? a[1]! == some 0 && a[0]!.isAppOfArity ``Nat.succ 1) ||
          (match natLitVal? a[0]!, natLitVal? a[1]! with | some l, some r => l > r | _, _ => false)
        else if x0.isAppOfArity ``Eq 3 then
          let a := x0.getAppArgs
          match natLitVal? a[1]!, natLitVal? a[2]! with
          | some l, some r => l != r
          | _, _ => false
        else false
      if checkOne e then return true
      let x ← try withTransparency .default (whnf e) catch _ => pure e
      if checkOne x then return true
      if x.isAppOfArity ``Not 1 then
        let inner ← try withTransparency .default (whnf x.appArg!) catch _ => pure x.appArg!
        if inner.isConstOf ``True then return true
        if inner.isAppOfArity ``Eq 3 && inner.getAppArgs[1]! == inner.getAppArgs[2]! then return true
      return false

    for (n, ci) in checkDecls do
      -- T2-CRIT-6: Audit unsafe/partial/opaque & local axioms across ALL non-system helper/closure modules (`checkMods`)!
      let isOpaque := match ci with | .opaqueInfo _ => true | _ => false
      let isCompRec := isCompilerUnsafeRec env nonUnsafeRecUsedCov n ci
      let metaHitsCov :=
        let th := collectMetaOrIORoots checkMods env ci.type
        let vh := match ci.value? with | some v => collectMetaOrIORoots checkMods env v | none => #[]
        th ++ vh
      if ci.isUnsafe || (ci.isPartial && !isCompRec) || isOpaque || !metaHitsCov.isEmpty then
        metaViols := metaViols.push <| Json.mkObj [
          ("decl", Json.str n.toString),
          ("reason", Json.str (if !metaHitsCov.isEmpty then "meta_or_io_roots" else "unsafe_or_partial_or_opaque")),
          ("meta_roots", Json.arr (metaHitsCov.map (fun h => Json.str h.toString)))
        ]
      if let .axiomInfo _ := ci then
        axViols := axViols.push <| Json.mkObj [("decl", Json.str n.toString), ("bad_axioms", Json.arr #[Json.str s!"local_axiom:{n}"])]
      -- V3-HIGH-4: Audit `collectAxioms` across ALL imported helper & closure modules (`checkMods \ {readingMod}`),
      -- catching unreferenced `sorry` in imported helper modules!
      if !isLocalModConst #[readingMod] env n then
        match ci with
        | .thmInfo _ | .defnInfo _ =>
          let axsAll ← collectAxioms n
          let badAll := axsAll.filter (fun a => !allowedAxioms.contains a)
          if !badAll.isEmpty then
            axViols := axViols.push <| Json.mkObj [("decl", Json.str n.toString), ("bad_axioms", Json.arr (badAll.map (fun a => Json.str a.toString)))]
        | _ => pure ()
      if isLocalModConst closArr env n then
        if let .thmInfo tv := ci then
          if isUserDecl n then
            let axs ← collectAxioms n
            let bad := axs.filter (fun a => !allowedAxioms.contains a)
            if bad.isEmpty then
              -- Check closure prefix binders for non-vacuity and strict external-proved-theorem premise whitelisting,
              -- while allowing conditional reading targets (`∀ n, n > 0 → ...`) to retain their own target binders (Pass v10 T1-FP)!
              let matchedNames ← forallTelescope tv.type fun xs concl => do
                let validatePrefix (prefixLen : Nat) : MetaM (Array String × Bool) := do
                  let mut bBad : Array String := #[]
                  let mut hardVac : Bool := false
                  for i in [0:prefixLen] do
                    let xt ← inferType xs[i]!
                    if ← isProp xt then
                      if !(← isAllowedWhitelistedPremise extProvedTypes xt) then
                        bBad := bBad.push s!"unwhitelisted_prop_premise:{reprStr xt}"
                        if ← isManifestlyAbsurdProp xt then
                          hardVac := true
                    else
                      -- Non-Prop data binder (including implicit `{x : Bad}` / `{x : Fin 0}`!): MUST be structurally inhabited!
                      if !(← isPlainInhabited closArr xt) then
                        bBad := bBad.push s!"uninhabited_or_proof_carrying_binder:{reprStr xt}"
                        hardVac := true
                  return (bBad, hardVac)
                let checkTarget (cand : Expr) : MetaM (Array Name) := do
                  let mut hs : Array Name := #[]
                  for (rn, rty) in readingTargets do
                    let eqv ← try withTransparency .default (withNewMCtxDepth (isDefEq cand rty)) catch _ => pure false
                    if eqv then hs := hs.push rn
                  return hs
                -- Pass v11 FP-2 & FP-3 + Pass v12 M4 fixes:
                -- 1. Check direct suffix-match against `readingTargets` BEFORE the `Iff`-bridge branch so
                --    legitimate `Iff`-concluding reading theorems (`(n+1 > 1) ↔ (n ≥ 1)`) close cleanly!
                -- 2. Only enforce `validatePrefix` / `Iff`-side checks on theorems that match/target a
                --    reading theorem; defer non-vacuous conditional helpers sharing a reading conclusion
                --    until we know whether the target was cleanly closed by another theorem (M4)!
                let mut hits : Array Name := #[]
                let mut matchedTargets : Array Name := #[]
                let mut rejectedPrefixBads : Array String := #[]
                let mut rejectedHardVac : Bool := false
                for k in [0:xs.size + 1] do
                  let suffixCand ← mkForallFVars (xs.extract k xs.size) concl
                  let hs ← checkTarget suffixCand
                  if !hs.isEmpty then
                    for h in hs do
                      if !matchedTargets.contains h then matchedTargets := matchedTargets.push h
                    let (pBad, pHard) ← validatePrefix k
                    if pBad.isEmpty then
                      for h in hs do
                        if !hits.contains h then hits := hits.push h
                    else
                      rejectedPrefixBads := rejectedPrefixBads ++ pBad
                      if pHard then rejectedHardVac := true
                if !hits.isEmpty then
                  return (hits, #[], #[], false)
                else if !matchedTargets.isEmpty then
                  return (#[], matchedTargets, rejectedPrefixBads, rejectedHardVac)
                else if concl.isAppOfArity ``Iff 2 then
                  let lhs := concl.appFn!.appArg!
                  let rhs := concl.appArg!
                  let lhsReading ← checkTarget lhs
                  let rhsReading ← checkTarget rhs
                  if !lhsReading.isEmpty || !rhsReading.isEmpty then
                    let (binderBad, _) ← validatePrefix xs.size
                    if !binderBad.isEmpty then
                      return (#[], lhsReading ++ rhsReading, binderBad, true)
                    -- For `lhs ↔ rhs`: one side MUST match a reading target AND the OTHER side MUST be a whitelisted proved theorem!
                    -- Defeats `(TargetClaim ∧ True) ↔ TargetClaim`, `(0 < 0) ↔ TargetClaim`, `MyFalse ↔ TargetClaim`, and `R ↔ R` on unproved `R`!
                    let mut iffHits : Array Name := #[]
                    if !rhsReading.isEmpty && (← isAllowedWhitelistedPremise extProvedTypes lhs) then
                      iffHits := iffHits ++ rhsReading
                    if !lhsReading.isEmpty && (← isAllowedWhitelistedPremise extProvedTypes rhs) then
                      iffHits := iffHits ++ lhsReading
                    if iffHits.isEmpty then
                      return (#[], lhsReading ++ rhsReading, #[s!"unwhitelisted_iff_side:{reprStr concl}"], true)
                    return (iffHits, #[], #[], false)
                  else
                    return (#[], #[], #[], false)
                else
                  return (#[], #[], #[], false)
              let (hits, matchedTargets, bads, hardVac) := matchedNames
              if !bads.isEmpty then
                if hardVac then
                  vacViols := vacViols.push <| Json.mkObj [
                    ("decl", Json.str n.toString),
                    ("reasons", Json.arr (bads.map Json.str))
                  ]
                else
                  deferredHelperBads := deferredHelperBads.push (n, matchedTargets, bads)
              else
                for h in hits do
                  closedSet := closedSet.insert h

    -- Emit deferred helper violations ONLY when at least one matched target was NOT cleanly closed elsewhere!
    for (dn, mTargets, bads) in deferredHelperBads do
      if !(mTargets.all (closedSet.contains ·)) then
        vacViols := vacViols.push <| Json.mkObj [
          ("decl", Json.str dn.toString),
          ("reasons", Json.arr (bads.map Json.str))
        ]

    let mut closedOut : Array String := #[]
    let mut uncovOut : Array String := #[]
    for (rn, _) in readingTargets do
      if closedSet.contains rn then
        closedOut := closedOut.push rn.toString
      else
        uncovOut := uncovOut.push rn.toString
    -- Fail closed if ANY vacuous/unwhitelisted bridge theorem exists in the closure module (defeats polyglots!)
    let ok := extViols.isEmpty && axViols.isEmpty && metaViols.isEmpty && vacViols.isEmpty && uncovOut.isEmpty && !readingTargets.isEmpty
    return Json.mkObj [
      ("mode", Json.str "coverage"),
      ("ok", Json.bool ok),
      ("reading_total", toJson readingTargets.size),
      ("closed", Json.arr (closedOut.map Json.str)),
      ("uncovered", Json.arr (uncovOut.map Json.str)),
      ("ext_violations", Json.arr extViols),
      ("meta_violations", Json.arr metaViols),
      ("axiom_violations", Json.arr axViols),
      ("vacuity_violations", Json.arr vacViols)
    ]

  let (res, _) ← action.run' |>.toIO { fileName := "<ExternalKernelCheck>", fileMap := default } { env := env }
  IO.println res.compress
  return match res.getObjValAs? Bool "ok" with
    | .ok true => 0
    | _ => 1

def main (args : List String) : IO UInt32 := do
  -- Extract `--trusted-pkg-root <dir>` flags from anywhere in `args` cleanly
  let arr0 := args.toArray
  let mut trustedPkgRoots : Array System.FilePath := #[]
  let mut cleanArgs : List String := []
  let mut k := 0
  while k < arr0.size do
    if arr0[k]! == "--trusted-pkg-root" && k + 1 < arr0.size then
      trustedPkgRoots := trustedPkgRoots.push (System.FilePath.mk arr0[k + 1]!)
      k := k + 2
    else
      cleanArgs := cleanArgs ++ [arr0[k]!]
      k := k + 1
  match cleanArgs with
  | "--axioms-only" :: rest =>
    let mut mods : List Name := []
    let mut readingMods : List Name := []
    let mut i := 0
    let arr := rest.toArray
    while i < arr.size do
      let a := arr[i]!
      if a == "--reading-module" && i + 1 < arr.size then
        readingMods := readingMods ++ [arr[i + 1]!.toName]
        i := i + 2
      else
        mods := mods ++ [a.toName]
        i := i + 1
    if mods.isEmpty then
      IO.eprintln "Usage: ExternalKernelCheck.lean [--trusted-pkg-root <dir>] --axioms-only [--reading-module <RMod>] <Mod1> [<Mod2> ...]"
      return 2
    runAxiomsOnly mods readingMods trustedPkgRoots
  | "--reading" :: rMod :: "--closure" :: cMods =>
    if cMods.isEmpty then
      IO.eprintln "Usage: ExternalKernelCheck.lean [--trusted-pkg-root <dir>] --reading <ReadingMod> --closure <ClosureMod1> [...]"
      return 2
    runCoverage rMod.toName (cMods.map (·.toName)) trustedPkgRoots
  | _ =>
    IO.eprintln "Usage: ExternalKernelCheck.lean [--trusted-pkg-root <dir>] (--axioms-only [--reading-module <RMod>] <Mods...> | --reading <RMod> --closure <CMods...>)"
    return 2
