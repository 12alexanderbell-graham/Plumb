import Lean
import Lean.Elab.Tactic.Omega
open Lean Meta

/-!
# OpenClose Repaired Plumb — Hardened Lean 4.35 Kernel Inspector (`PlumbInspect.lean`, C4 Remediated)

Runs via `lean --run lean_v2/PlumbInspect.lean <PrimaryModule> [<HelperModule> ...]` inside an
OS-confined zero-network sandbox (`trustLevel := 0`, NEVER `1024`).

Hardened against EVERY blind-audit C4 exploit:
1. Recursive `containsMetaOrIO` descends through `forallE`/`lam`/`app`/`letE` unfolding local
   `abbrev`/`def`s across ALL compiled local modules (catches `abbrev T := IO PUnit; def hook (_ : Unit) : T`).
2. `unfoldLocalHead` unfolds non-reducible local `def`s (catches `def MyClaim : Prop := False → 0 = 1`).
3. `isEmptyDataType` detects `Empty`, `PEmpty`, `Fin 0`, and zero-constructor inductives (`empty_data_domain`).
4. Detects implications disguised inside `Or` (even without `False` sibling!), `Exists`, and `Membership.mem`.
5. Separates `negated_exists_refutation` so `IMPOSSIBILITY_REFUTATION` works cleanly while `MAIN_CLAIM` rejects it.
6. Local delta + iota + projection reduction in `reduceProofTerm` defeats `def keep _ b := b` and `(And.intro p h).1` decoys!
7. Verifies declared `necessity%` countermodels (`∃ all-but-i, ¬C`) and `dropped%` witnesses (`∀ all-but-i, C`).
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

def isExternalRoot (r : Name) : Bool :=
  r == `Init || r == `Std || r == `Lean || r == `Mathlib || r == `Batteries || r == `Aesop || r == `Qq || r == `ProofWidgets

def isLocalConst (localMods : Array Name) (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx => localMods.contains (env.header.moduleNames[idx.toNat]!)
  | none => false

/-- Return `true` iff `n` is a genuine standard-library / Mathlib scalar numeric/string type
(NEVER a locally shadowed `structure Real : Type where bad : False` — closes Pass v8 C1!). -/
def isTrustedScalarConst (localMods : Array Name) (env : Environment) (n : Name) : Bool :=
  let isScalarName :=
    n == `Rat || n == `Real || n == `Complex || n == `NNReal || n == `ENNReal ||
    n == ``Float || n == ``Char || n == ``String
  if !isScalarName then false
  else
    match env.getModuleIdxFor? n with
    | some idx =>
      let modName := env.header.moduleNames[idx.toNat]!
      let r := modName.getRoot
      !localMods.contains modName && (r == `Init || r == `Std || r == `Batteries || r == `Mathlib)
    | none => false

/-- Return `true` iff `n` is a genuine stdlib unconditionally-inhabited fixed-width bitvector/integer type
(`BitVec w` for all `w` since `2^w ≥ 1`, `UInt8..64`, `USize`, `Int8..64`, `ISize` — closes Pass v17 S1-HIGH-3 FPs
without leaking into unbounded ring polynomial evaluators or allowing locally shadowed types!). -/
def isTrustedInhabitedBitType (localMods : Array Name) (env : Environment) (n : Name) : Bool :=
  let isBitName :=
    n == ``BitVec || n == `UInt8 || n == `UInt16 || n == `UInt32 || n == `UInt64 || n == `USize ||
    n == `Int8 || n == `Int16 || n == `Int32 || n == `Int64 || n == `ISize
  if !isBitName then false
  else
    match env.getModuleIdxFor? n with
    | some idx =>
      let modName := env.header.moduleNames[idx.toNat]!
      let r := modName.getRoot
      !localMods.contains modName && (r == `Init || r == `Std || r == `Batteries || r == `Mathlib)
    | none => false

/-- Return `true` iff `n` is a genuine stdlib/Mathlib `Decidable*` typeclass (not locally shadowed). -/
def isTrustedDecidableConst (localMods : Array Name) (env : Environment) (n : Name) : Bool :=
  let isDecName :=
    n == ``Decidable || n == ``DecidableEq || n == ``DecidablePred ||
    n == ``DecidableRel || n == `DecidableLE || n == `DecidableLT
  if !isDecName then false
  else
    match env.getModuleIdxFor? n with
    | some idx =>
      let modName := env.header.moduleNames[idx.toNat]!
      let r := modName.getRoot
      !localMods.contains modName && (r == `Init || r == `Std || r == `Batteries || r == `Mathlib)
    | none => false

/-- Return `true` iff `n` comes from a genuine trusted external library (`Init`, `Std`, `Batteries`, `Mathlib`),
NEVER a locally declared/shadowed symbol. -/
def isTrustedExternalConst (localMods : Array Name) (env : Environment) (n : Name) : Bool :=
  if isLocalConst localMods env n then false
  else match env.getModuleIdxFor? n with
    | some idx =>
      let modName := env.header.moduleNames[idx.toNat]!
      let r := modName.getRoot
      !localMods.contains modName && (r == `Init || r == `Std || r == `Batteries || r == `Mathlib)
    | none => false

/-- Return `true` iff `n` is a trusted external stdlib/Mathlib type that is unconditionally inhabited
(via `∅`, `0`, `⊥`, `1`, `[]`, `none`, etc.) regardless of its type parameters. -/
def isTrustedUncondInhabitedType (localMods : Array Name) (env : Environment) (n : Name) : Bool :=
  if !isTrustedExternalConst localMods env n then false
  else
    n == `Finset || n == `Multiset || n == `Set || n == `SimpleGraph ||
    n == `Polynomial || n == `MvPolynomial || n == `LaurentPolynomial || n == `PowerSeries ||
    n == `Finsupp || n == `DFinsupp || n == `AddMonoidAlgebra || n == `MonoidAlgebra ||
    n == `Ideal || n == `Submodule || n == `Subgroup || n == `AddSubgroup ||
    n == `Submonoid || n == `AddSubmonoid || n == `Subring || n == `Subsemiring ||
    n == `Filter || n == `TopologicalSpace || n == `MeasurableSpace ||
    n == `ZMod || n == `EReal || n == `Padic || n == `PadicInt ||
    n == `WithTop || n == `WithBot || n == `WithZero || n == `WithOne ||
    n == `FreeMonoid || n == `FreeGroup || n == `FreeAbelianGroup ||
    n == ``List || n == ``Array || n == ``Option || n == ``Nat || n == ``Int ||
    n == ``Bool || n == ``Unit || n == ``PUnit || n == ``String || n == ``Char || n == ``Float

/-- Return `true` iff `n` is a trusted external Mathlib wrapper type inhabited whenever its type parameters are. -/
def isTrustedParamInhabitedType (localMods : Array Name) (env : Environment) (n : Name) : Bool :=
  if !isTrustedExternalConst localMods env n then false
  else
    n == `Sym2 || n == `Matrix || n == `OrderDual || n == `Lex ||
    n == `Additive || n == `Multiplicative || n == ``ULift

/-- Run a `MetaM` sub-check under a tight local heartbeat cap so speculative `whnf`/`isDefEq` probes
on large computational matrix/decision terms can never burn minutes of CPU.
Converts Lean 4.35's uncatchable internal `RuntimeException` (maxHeartbeats / maxRecDepth) into a
normal catchable `Exception.error` via `tryCatchRuntimeEx` so every `try ... catch _` caller handles
local probe timeouts gracefully instead of crashing `PlumbInspect` with exit code 1. -/
def withBoundedHeartbeats (maxHb : Nat) (x : MetaM α) : MetaM α := do
  let cur ← IO.getNumHeartbeats
  tryCatchRuntimeEx
    (withTheReader Core.Context (fun c => { c with initHeartbeats := cur, maxHeartbeats := maxHb }) x)
    (fun ex => do throwError s!"bounded_heartbeats_exceeded:{← ex.toMessageData.toString}")

/-- Extract the `BinderInfo` for each argument position of `fn` (up to `nArgs`),
instantiating binders via `forallBoundedTelescope` so dependent return types never pass
loose `bvar`s into `whnf` (closes R5-MED-2). -/
def getArgBinderInfos (fn : Expr) (nArgs : Nat) : MetaM (Array BinderInfo) := do
  if nArgs == 0 then return #[]
  try
    let fnTy ← inferType fn
    withBoundedHeartbeats 5000000 do
      forallBoundedTelescope fnTy (some nArgs) fun xs _ => do
        let lctx ← getLCtx
        let mut acc : Array BinderInfo := #[]
        for x in xs do
          match lctx.find? x.fvarId! with
          | some ldecl => acc := acc.push ldecl.binderInfo
          | none => acc := acc.push .default
        return acc
  catch _ =>
    return #[]

/-- Return `true` iff `e` contains NO constant from any local artifact module. -/
def usesOnlyExternalConsts (localMods : Array Name) (env : Environment) (e : Expr) : Bool :=
  !e.getUsedConstants.any (fun c => isLocalConst localMods env c)

/-- Unfold head through `whnfR` AND any local non-reducible `def` / `abbrev` (closes C4 Exploit 4).
Bounded heartbeats prevent massive computational `Fin`/`Rat` terms from exhausting global heartbeats (M-02). -/
partial def unfoldLocalHead (localMods : Array Name) (e : Expr) (fuel : Nat := 32) : MetaM Expr := do
  if fuel = 0 then return e
  let e := (← try withBoundedHeartbeats 10000000 (whnfR e) catch _ => pure e).consumeMData
  match e.getAppFn with
  | .const n _ =>
    if isLocalConst localMods (← getEnv) n then
      match ← unfoldDefinition? e with
      | some e' => unfoldLocalHead localMods e' (fuel - 1)
      | none => return e
    else return e
  | .proj sName idx structExpr =>
    let s' ← unfoldLocalHead localMods structExpr (fuel - 1)
    if s' != structExpr then
      unfoldLocalHead localMods (mkAppN (.proj sName idx s') e.getAppArgs) (fuel - 1)
    else return e
  | _ => return e

/-- Exact finite-graph transitive meta/IO detector over Lean's native DAG-memoized `getUsedConstants`
(closes C4 Exploit 2 `abbrev T := IO PUnit; def hook (_ : Unit) : T` AND eliminates exponential tree
walk & `.noConfusion` fuel false positives — closes V5-MIN-1 permanently in O(|DAG|) microseconds!). -/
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

def collectMetaOrIORoots (localMods : Array Name) (e : Expr) : MetaM (Array Name) := do
  let env ← getEnv
  let badRoots : List Name := [`IO, `EIO, `BaseIO, `Lean, `Lake]
  let mut hits : Array Name := #[]
  let mut seen : NameSet := {}
  let mut queue : List Name := e.getUsedConstants.toList
  while !queue.isEmpty do
    match queue with
    | [] => break
    | n :: rest =>
      queue := rest
      if seen.contains n then
        continue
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

/-- True iff `e` reduces to literal `1` (`1`, `Nat.succ 0`, `OfNat.ofNat _ 1 _`, `One.one`, `Int.ofNat 1`). -/
partial def isOneValueExpr (localMods : Array Name) (e : Expr) (fuel : Nat := 12) : MetaM Bool := do
  if fuel = 0 then return false
  let e0 := (← unfoldLocalHead localMods e).consumeMData
  let checkNode (x : Expr) : MetaM Bool := do
    if x == mkRawNatLit 1 || x == mkNatLit 1 then return true
    if x.isAppOfArity ``Nat.succ 1 then
      let a := x.appArg!.consumeMData
      if a == mkRawNatLit 0 || a == mkNatLit 0 || a.isConstOf ``Nat.zero then return true
    if x.isAppOf `One.one || x.isConstOf `One.one then return true
    if x.isAppOf ``OfNat.ofNat && x.getAppNumArgs >= 2 then
      if ← isOneValueExpr localMods x.getAppArgs[1]! (fuel - 1) then return true
    if x.isAppOfArity ``Int.ofNat 1 then
      if ← isOneValueExpr localMods x.appArg! (fuel - 1) then return true
    return false
  if ← checkNode e0 then return true
  let w := (← withTransparency .default (whnf e0)).consumeMData
  if w != e0 then
    if ← checkNode w then return true
  return false

mutual
/-- True iff `le` is a syntactically provably non-empty `List` expression (Pass v14 S1-F2 + Pass v15 S1-2). -/
partial def isNonEmptyListExpr (localMods : Array Name) (le : Expr) (fuel : Nat := 10) : MetaM Bool := do
  if fuel = 0 then return false
  let lu := (← unfoldLocalHead localMods le).consumeMData
  if lu.isAppOf ``List.cons then return true
  if lu.isAppOf `List.concat && lu.getAppNumArgs >= 3 then return true
  if lu.isAppOf ``List.replicate && lu.getAppNumArgs >= 3 then
    return ← isPositiveNatOrIntExpr localMods lu.getAppArgs[1]! (fuel - 1)
  if lu.isAppOf ``List.range && lu.getAppNumArgs >= 1 then
    return ← isPositiveNatOrIntExpr localMods lu.getAppArgs[0]! (fuel - 1)
  if lu.isAppOf ``List.range' && lu.getAppNumArgs >= 2 then
    return ← isPositiveNatOrIntExpr localMods lu.getAppArgs[1]! (fuel - 1)
  if (lu.isAppOf ``List.map || lu.isAppOf ``List.mapTR) && lu.getAppNumArgs >= 4 then
    return ← isNonEmptyListExpr localMods lu.getAppArgs[3]! (fuel - 1)
  if lu.isAppOf ``List.reverse && lu.getAppNumArgs >= 2 then
    return ← isNonEmptyListExpr localMods lu.getAppArgs[1]! (fuel - 1)
  if lu.isAppOf ``List.append && lu.getAppNumArgs >= 3 then
    return (← isNonEmptyListExpr localMods lu.getAppArgs[1]! (fuel - 1)) || (← isNonEmptyListExpr localMods lu.getAppArgs[2]! (fuel - 1))
  if lu.isAppOf ``HAppend.hAppend && lu.getAppNumArgs >= 6 then
    return (← isNonEmptyListExpr localMods lu.getAppArgs[4]! (fuel - 1)) || (← isNonEmptyListExpr localMods lu.getAppArgs[5]! (fuel - 1))
  if lu.isAppOf ``Append.append && lu.getAppNumArgs >= 4 then
    return (← isNonEmptyListExpr localMods lu.getAppArgs[2]! (fuel - 1)) || (← isNonEmptyListExpr localMods lu.getAppArgs[3]! (fuel - 1))
  if lu.isAppOf ``Array.toList && lu.getAppNumArgs >= 2 then
    return ← isNonEmptyArrayExpr localMods lu.getAppArgs[1]! (fuel - 1)
  return false

/-- True iff `ae` is a syntactically provably non-empty `Array` expression (Pass v15 S1-2). -/
partial def isNonEmptyArrayExpr (localMods : Array Name) (ae : Expr) (fuel : Nat := 10) : MetaM Bool := do
  if fuel = 0 then return false
  let au := (← unfoldLocalHead localMods ae).consumeMData
  if au.isAppOf ``Array.push && au.getAppNumArgs >= 3 then return true
  if (au.isAppOf ``Array.mk || au.isAppOf ``List.toArray) && au.getAppNumArgs >= 2 then
    return ← isNonEmptyListExpr localMods au.getAppArgs[1]! (fuel - 1)
  if (au.isAppOf ``Array.replicate || au.isAppOf `Array.mkArray) && au.getAppNumArgs >= 3 then
    return ← isPositiveNatOrIntExpr localMods au.getAppArgs[1]! (fuel - 1)
  if au.isAppOf ``Array.range && au.getAppNumArgs >= 1 then
    return ← isPositiveNatOrIntExpr localMods au.getAppArgs[0]! (fuel - 1)
  if au.isAppOf ``Array.reverse && au.getAppNumArgs >= 2 then
    return ← isNonEmptyArrayExpr localMods au.getAppArgs[1]! (fuel - 1)
  if au.isAppOf ``Array.map && au.getAppNumArgs >= 4 then
    return ← isNonEmptyArrayExpr localMods au.getAppArgs[3]! (fuel - 1)
  if au.isAppOf ``Array.append && au.getAppNumArgs >= 3 then
    return (← isNonEmptyArrayExpr localMods au.getAppArgs[1]! (fuel - 1)) || (← isNonEmptyArrayExpr localMods au.getAppArgs[2]! (fuel - 1))
  if au.isAppOf ``HAppend.hAppend && au.getAppNumArgs >= 6 then
    return (← isNonEmptyArrayExpr localMods au.getAppArgs[4]! (fuel - 1)) || (← isNonEmptyArrayExpr localMods au.getAppArgs[5]! (fuel - 1))
  if au.isAppOf ``Append.append && au.getAppNumArgs >= 4 then
    return (← isNonEmptyArrayExpr localMods au.getAppArgs[2]! (fuel - 1)) || (← isNonEmptyArrayExpr localMods au.getAppArgs[3]! (fuel - 1))
  return false

/-- True iff `se` is a syntactically provably non-empty `String` expression (Pass v15 S1-2). -/
partial def isNonEmptyStringExpr (localMods : Array Name) (se : Expr) (fuel : Nat := 10) : MetaM Bool := do
  if fuel = 0 then return false
  let su := (← unfoldLocalHead localMods se).consumeMData
  match su with
  | .lit (.strVal s) => return !s.isEmpty
  | _ => pure ()
  if su.isAppOf ``String.push || su.isAppOf ``String.singleton then return true
  if (su.isAppOf `String.mk || su.isAppOf `String.ofList) && su.getAppNumArgs >= 1 then
    return ← isNonEmptyListExpr localMods su.getAppArgs[0]! (fuel - 1)
  if su.isAppOf ``String.append && su.getAppNumArgs >= 2 then
    return (← isNonEmptyStringExpr localMods su.getAppArgs[0]! (fuel - 1)) || (← isNonEmptyStringExpr localMods su.getAppArgs[1]! (fuel - 1))
  if su.isAppOf ``HAppend.hAppend && su.getAppNumArgs >= 6 then
    return (← isNonEmptyStringExpr localMods su.getAppArgs[4]! (fuel - 1)) || (← isNonEmptyStringExpr localMods su.getAppArgs[5]! (fuel - 1))
  if su.isAppOf ``Append.append && su.getAppNumArgs >= 4 then
    return (← isNonEmptyStringExpr localMods su.getAppArgs[2]! (fuel - 1)) || (← isNonEmptyStringExpr localMods su.getAppArgs[3]! (fuel - 1))
  if (su.isAppOf `String.toUpper || su.isAppOf `String.toLower) && su.getAppNumArgs >= 1 then
    return ← isNonEmptyStringExpr localMods su.getAppArgs[0]! (fuel - 1)
  return false

/-- True iff `e` is syntactically provably strictly positive (`> 0`) on `Nat`/`Int` (`1`, `Nat.succ _`, `n + 1`, `1 + n`, etc.). -/
partial def isPositiveNatOrIntExpr (localMods : Array Name) (e : Expr) (fuel : Nat := 12) : MetaM Bool := do
  if fuel = 0 then return false
  let e0 := (← unfoldLocalHead localMods e).consumeMData
  let checkNode (x : Expr) : MetaM Bool := do
    match x with
    | .lit (.natVal v) => return v > 0
    | _ => pure ()
    if x.isAppOfArity ``Nat.succ 1 then return true
    if x.isAppOf ``OfNat.ofNat && x.getAppNumArgs >= 2 then
      if ← isPositiveNatOrIntExpr localMods x.getAppArgs[1]! (fuel - 1) then return true
    if x.isAppOfArity ``Int.ofNat 1 then
      if ← isPositiveNatOrIntExpr localMods x.appArg! (fuel - 1) then return true
    let addPair? : Option (Expr × Expr × Bool) :=
      if x.isAppOf ``HAdd.hAdd && x.getAppNumArgs >= 6 then
        let a := x.getAppArgs; some (a[4]!, a[5]!, a[0]!.isConstOf ``Nat)
      else if x.isAppOf ``Add.add && x.getAppNumArgs >= 4 then
        let a := x.getAppArgs; some (a[2]!, a[3]!, a[0]!.isConstOf ``Nat)
      else if x.isAppOf ``Nat.add && x.getAppNumArgs >= 2 then
        let a := x.getAppArgs; some (a[0]!, a[1]!, true)
      else if x.isAppOf ``Int.add && x.getAppNumArgs >= 2 then
        let a := x.getAppArgs; some (a[0]!, a[1]!, false)
      else none
    if let some (lhs, rhs, isNat) := addPair? then
      let lp ← isPositiveNatOrIntExpr localMods lhs (fuel - 1)
      let rp ← isPositiveNatOrIntExpr localMods rhs (fuel - 1)
      if isNat && (lp || rp) then return true
      if !isNat && lp && rp then return true
    let mulPair? : Option (Expr × Expr) :=
      if x.isAppOf ``HMul.hMul && x.getAppNumArgs >= 6 then
        let a := x.getAppArgs; some (a[4]!, a[5]!)
      else if x.isAppOf ``Mul.mul && x.getAppNumArgs >= 4 then
        let a := x.getAppArgs; some (a[2]!, a[3]!)
      else if (x.isAppOf ``Nat.mul || x.isAppOf ``Int.mul) && x.getAppNumArgs >= 2 then
        let a := x.getAppArgs; some (a[0]!, a[1]!)
      else none
    if let some (lhs, rhs) := mulPair? then
      if (← isPositiveNatOrIntExpr localMods lhs (fuel - 1)) &&
         (← isPositiveNatOrIntExpr localMods rhs (fuel - 1)) then
        return true
    -- V7-MED-1: `a - 0` is positive whenever `a` is positive (prevents `(n + k) - 0` from burning `omegaBudget`!)
    let subPair? : Option (Expr × Expr) :=
      if x.isAppOf ``HSub.hSub && x.getAppNumArgs >= 6 then
        let a := x.getAppArgs; some (a[4]!, a[5]!)
      else if x.isAppOf ``Sub.sub && x.getAppNumArgs >= 4 then
        let a := x.getAppArgs; some (a[2]!, a[3]!)
      else if (x.isAppOf ``Nat.sub || x.isAppOf ``Int.sub) && x.getAppNumArgs >= 2 then
        let a := x.getAppArgs; some (a[0]!, a[1]!)
      else none
    if let some (lhs, rhs) := subPair? then
      let rhsZero :=
        rhs == mkRawNatLit 0 || rhs == mkNatLit 0 || rhs.isConstOf ``Nat.zero ||
        rhs.isAppOf ``Zero.zero || rhs.isConstOf ``Zero.zero ||
        (rhs.isAppOf ``OfNat.ofNat && rhs.getAppNumArgs >= 2 &&
          (rhs.getAppArgs[1]! == mkRawNatLit 0 || rhs.getAppArgs[1]! == mkNatLit 0)) ||
        (rhs.isAppOfArity ``Int.ofNat 1 &&
          (rhs.appArg! == mkRawNatLit 0 || rhs.appArg! == mkNatLit 0 || rhs.appArg!.isConstOf ``Nat.zero))
      if rhsZero && (← isPositiveNatOrIntExpr localMods lhs (fuel - 1)) then
        return true
      -- Pass v16 S1-V1: Sound linear lower-bound check for `Nat` subtraction `lhs - rhs > 0`
      -- (catches `(2 * n + 2) - n`, `(n + 1) - n`, `(3 * n + 5) - 2 * n`, etc.!)
      let isNatSub ← try
          if x.isAppOf ``Nat.sub then pure true
          else pure ((← withTransparency .default (whnf (← inferType lhs))).isConstOf ``Nat)
        catch _ => pure false
      if isNatSub then
        let rec collectNatLin (ex : Expr) (sgn : Int) (lf : Nat := 8) : MetaM (Option (Int × Array (Expr × Int))) := do
          if lf == 0 then return none
          let xu := (← unfoldLocalHead localMods ex).consumeMData
          match xu with
          | .lit (.natVal v) => return some (sgn * Int.ofNat v, #[])
          | _ => pure ()
          if xu.isConstOf ``Nat.zero || xu.isConstOf ``Zero.zero || xu.isAppOf ``Zero.zero then
            return some (0, #[])
          if xu.isAppOf ``OfNat.ofNat && xu.getAppNumArgs >= 2 then
            return ← collectNatLin xu.getAppArgs[1]! sgn (lf - 1)
          if xu.isAppOfArity ``Nat.succ 1 then
            let some (c, ts) ← collectNatLin xu.appArg! sgn (lf - 1) | return none
            return some (c + sgn, ts)
          let addP? : Option (Expr × Expr) :=
            if xu.isAppOf ``HAdd.hAdd && xu.getAppNumArgs >= 6 then let a := xu.getAppArgs; some (a[4]!, a[5]!)
            else if xu.isAppOf ``Add.add && xu.getAppNumArgs >= 4 then let a := xu.getAppArgs; some (a[2]!, a[3]!)
            else if xu.isAppOf ``Nat.add && xu.getAppNumArgs >= 2 then let a := xu.getAppArgs; some (a[0]!, a[1]!)
            else none
          if let some (a, b) := addP? then
            let some (c1, t1) ← collectNatLin a sgn (lf - 1) | return none
            let some (c2, t2) ← collectNatLin b sgn (lf - 1) | return none
            return some (c1 + c2, t1 ++ t2)
          let mulP? : Option (Expr × Expr) :=
            if xu.isAppOf ``HMul.hMul && xu.getAppNumArgs >= 6 then let a := xu.getAppArgs; some (a[4]!, a[5]!)
            else if xu.isAppOf ``Mul.mul && xu.getAppNumArgs >= 4 then let a := xu.getAppArgs; some (a[2]!, a[3]!)
            else if xu.isAppOf ``Nat.mul && xu.getAppNumArgs >= 2 then let a := xu.getAppArgs; some (a[0]!, a[1]!)
            else none
          if let some (a, b) := mulP? then
            let some (c1, t1) ← collectNatLin a 1 (lf - 1) | return none
            let some (c2, t2) ← collectNatLin b 1 (lf - 1) | return none
            if t1.isEmpty then
              return some (sgn * c1 * c2, t2.map fun (e, k) => (e, sgn * c1 * k))
            if t2.isEmpty then
              return some (sgn * c2 * c1, t1.map fun (e, k) => (e, sgn * c2 * k))
            return some (0, #[(xu, sgn)])
          return some (0, #[(xu, sgn)])
        if let (some (cL, tL), some (cR, tR)) := (← collectNatLin lhs 1, ← collectNatLin rhs (-1)) then
          let cTot := cL + cR
          if cTot > 0 then
            let mut merged : Array (Expr × Int) := #[]
            for (te, tk) in tL ++ tR do
              let mut found := false
              for i in [0:merged.size] do
                let eqT ← try withTransparency .default (withNewMCtxDepth (isDefEq merged[i]!.1 te)) catch _ => pure false
                if eqT then
                  merged := merged.set! i (merged[i]!.1, merged[i]!.2 + tk)
                  found := true
                  break
              if !found then
                merged := merged.push (te, tk)
            if merged.all (fun (_, k) => k >= 0) then
              return true
    -- Pass v14 S1-F2 + Pass v15 S1-2: `b ^ e > 0`, `a <<< e > 0` (`Nat`), `a ||| b > 0`, `max`/`min`,
    -- `Nat.gcd`/`Nat.lcm`, and `List.length` / `Array.size` / `String.length` on provably non-empty containers!
    let powPair? : Option (Expr × Expr) :=
      if x.isAppOf ``HPow.hPow && x.getAppNumArgs >= 6 then let a := x.getAppArgs; some (a[4]!, a[5]!)
      else if x.isAppOf ``Pow.pow && x.getAppNumArgs >= 4 then let a := x.getAppArgs; some (a[2]!, a[3]!)
      else if x.isAppOf ``Nat.pow && x.getAppNumArgs >= 2 then let a := x.getAppArgs; some (a[0]!, a[1]!)
      else none
    if let some (base, _) := powPair? then
      if ← isPositiveNatOrIntExpr localMods base (fuel - 1) then return true
    let shlPair? : Option (Expr × Expr) :=
      if x.isAppOf ``HShiftLeft.hShiftLeft && x.getAppNumArgs >= 6 then let a := x.getAppArgs; some (a[4]!, a[5]!)
      else if x.isAppOf ``ShiftLeft.shiftLeft && x.getAppNumArgs >= 4 then let a := x.getAppArgs; some (a[2]!, a[3]!)
      else if x.isAppOf ``Nat.shiftLeft && x.getAppNumArgs >= 2 then let a := x.getAppArgs; some (a[0]!, a[1]!)
      else none
    if let some (lhs, _) := shlPair? then
      let isNatShl ← try
          if x.isAppOf ``Nat.shiftLeft then pure true
          else pure ((← withTransparency .default (whnf (← inferType lhs))).isConstOf ``Nat)
        catch _ => pure false
      if isNatShl && (← isPositiveNatOrIntExpr localMods lhs (fuel - 1)) then
        return true
    let lorPair? : Option (Expr × Expr) :=
      if x.isAppOf ``HOr.hOr && x.getAppNumArgs >= 6 then let a := x.getAppArgs; some (a[4]!, a[5]!)
      else if x.isAppOf ``OrOp.or && x.getAppNumArgs >= 4 then let a := x.getAppArgs; some (a[2]!, a[3]!)
      else if x.isAppOf ``Nat.lor && x.getAppNumArgs >= 2 then let a := x.getAppArgs; some (a[0]!, a[1]!)
      else none
    if let some (lhs, rhs) := lorPair? then
      let isNatOr ← try
          if x.isAppOf ``Nat.lor then pure true
          else pure ((← withTransparency .default (whnf (← inferType lhs))).isConstOf ``Nat)
        catch _ => pure false
      if isNatOr then
        if (← isPositiveNatOrIntExpr localMods lhs (fuel - 1)) ||
           (← isPositiveNatOrIntExpr localMods rhs (fuel - 1)) then
          return true
    let maxPair? : Option (Expr × Expr) :=
      if x.isAppOf ``Max.max && x.getAppNumArgs >= 4 then let a := x.getAppArgs; some (a[2]!, a[3]!)
      else if (x.isAppOf ``Nat.max || x.isAppOf `Int.max) && x.getAppNumArgs >= 2 then let a := x.getAppArgs; some (a[0]!, a[1]!)
      else none
    if let some (lhs, rhs) := maxPair? then
      if (← isPositiveNatOrIntExpr localMods lhs (fuel - 1)) ||
         (← isPositiveNatOrIntExpr localMods rhs (fuel - 1)) then
        return true
    let minPair? : Option (Expr × Expr) :=
      if x.isAppOf ``Min.min && x.getAppNumArgs >= 4 then let a := x.getAppArgs; some (a[2]!, a[3]!)
      else if (x.isAppOf ``Nat.min || x.isAppOf `Int.min) && x.getAppNumArgs >= 2 then let a := x.getAppArgs; some (a[0]!, a[1]!)
      else none
    if let some (lhs, rhs) := minPair? then
      if (← isPositiveNatOrIntExpr localMods lhs (fuel - 1)) &&
         (← isPositiveNatOrIntExpr localMods rhs (fuel - 1)) then
        return true
    if x.isAppOf ``Nat.gcd && x.getAppNumArgs >= 2 then
      let a := x.getAppArgs
      if (← isPositiveNatOrIntExpr localMods a[0]! (fuel - 1)) ||
         (← isPositiveNatOrIntExpr localMods a[1]! (fuel - 1)) then
        return true
    if x.isAppOf `Nat.lcm && x.getAppNumArgs >= 2 then
      let a := x.getAppArgs
      if (← isPositiveNatOrIntExpr localMods a[0]! (fuel - 1)) &&
         (← isPositiveNatOrIntExpr localMods a[1]! (fuel - 1)) then
        return true
    if x.isAppOf ``List.length && x.getAppNumArgs >= 2 then
      if ← isNonEmptyListExpr localMods x.getAppArgs[1]! (fuel - 1) then return true
    if x.isAppOf ``Array.size && x.getAppNumArgs >= 2 then
      if ← isNonEmptyArrayExpr localMods x.getAppArgs[1]! (fuel - 1) then return true
    if (x.isAppOf ``String.length || x.isAppOf `String.utf8ByteSize) && x.getAppNumArgs >= 1 then
      if ← isNonEmptyStringExpr localMods x.getAppArgs[0]! (fuel - 1) then return true
    return false
  if ← checkNode e0 then return true
  let w := (← withTransparency .default (whnf e0)).consumeMData
  if w != e0 then
    if ← checkNode w then return true
  return false
end

/-- Canonical multivariate integer polynomial representation for fast, zero-FP algebraic identity
& truncated-subtraction checking across `Nat`, `Int`, `ℚ`, `ℝ` (closes V7-MED-1!). -/
private abbrev PolyMonom := List Nat
private abbrev Poly := List (PolyMonom × Int)

private def monomCmp : PolyMonom → PolyMonom → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs =>
    if a < b then .lt else if a > b then .gt else monomCmp as bs

private def monomMul (m1 m2 : PolyMonom) : PolyMonom :=
  (m1 ++ m2).mergeSort (· ≤ ·)

private def polyAdd (p q : Poly) : Poly :=
  let rec go (a b : Poly) (fuel : Nat) : Poly :=
    match fuel, a, b with
    | 0, _, _ => []
    | _ + 1, [], ys => ys
    | _ + 1, xs, [] => xs
    | f + 1, (m1, c1) :: xs, (m2, c2) :: ys =>
      match monomCmp m1 m2 with
      | .lt => (m1, c1) :: go xs ((m2, c2) :: ys) f
      | .gt => (m2, c2) :: go ((m1, c1) :: xs) ys f
      | .eq =>
        let s := c1 + c2
        if s == 0 then go xs ys f else (m1, s) :: go xs ys f
  go p q (p.length + q.length + 2)

private def polyNeg (p : Poly) : Poly :=
  p.map (fun (m, c) => (m, -c))

private def polySub (p q : Poly) : Poly :=
  polyAdd p (polyNeg q)

private def polyConst (c : Int) : Poly :=
  if c == 0 then [] else [([], c)]

private def polyMul (p q : Poly) : Option Poly := Id.run do
  if p.isEmpty || q.isEmpty then return some []
  if p.length * q.length > 2048 then return none
  let mut acc : Poly := []
  for (m1, c1) in p do
    for (m2, c2) in q do
      let m := monomMul m1 m2
      if m.length > 64 then return none
      acc := polyAdd acc [(m, c1 * c2)]
      if acc.length > 512 then return none
  return some acc

private def polyPow (p : Poly) (k : Nat) : Option Poly :=
  if k > 32 then none
  else
    let rec go (base : Poly) (exp : Nat) (acc : Poly) (fuel : Nat) : Option Poly :=
      match fuel, exp with
      | 0, _ => none
      | _, 0 => some acc
      | f + 1, e =>
        let accNext? := if e % 2 == 1 then polyMul acc base else some acc
        match accNext? with
        | none => none
        | some acc' =>
          if e / 2 == 0 then some acc'
          else match polyMul base base with
            | none => none
            | some b2 => go b2 (e / 2) acc' f
    go p k [([], 1)] 10

private def getOrAddAtom (atoms : IO.Ref (Array Expr)) (e : Expr) : MetaM Nat := do
  let cur ← atoms.get
  if let some idx := cur.findIdx? (· == e) then
    return idx
  atoms.set (cur.push e)
  return cur.size

private def intPowNat (base : Int) (exp : Nat) : Int :=
  let rec go (b : Int) (e : Nat) (acc : Int) (fuel : Nat) : Int :=
    match fuel, e with
    | 0, _ => acc
    | _, 0 => acc
    | f + 1, n =>
      let acc' := if n % 2 == 1 then acc * b else acc
      if n / 2 == 0 then acc'
      else go (b * b) (n / 2) acc' f
  go base exp 1 64

private def evalPolyAt (p : Poly) (vals : Array Int) : Int :=
  p.foldl (fun acc (m, c) =>
    let mv := m.foldl (fun prod idx => prod * vals.getD idx 0) (1 : Int)
    acc + c * mv) (0 : Int)

private def evalUnivar (coeffs : Array Int) (x : Int) : Int := Id.run do
  let mut acc : Int := 0
  let mut powX : Int := 1
  for c in coeffs do
    acc := acc + c * powX
    powX := powX * x
  return acc

/-- Exact finite Cauchy-box positivity prover for a univariate polynomial `P(x)` over `ℕ` (`nonNeg=true`)
or `ℤ` (`nonNeg=false`). Returns `some minVal` where `minVal = min_{x} P(x)` is mathematically
guaranteed across ALL `x` in the domain (handles `n^2 - n + 1`, `2*n^2 - 3*n + 2`, `n^4 - 3*n^2 + 4`, etc.
with ZERO false positives — closes Pass v9 H1 `E11` & `E13e`!). -/
private def exactUnivarMin (coeffs : Array Int) (nonNeg : Bool) : Option Int := Id.run do
  let mut deg : Nat := 0
  for i in [0:coeffs.size] do
    if coeffs[i]! != 0 then deg := i
  if deg == 0 then
    return some (coeffs.getD 0 0)
  let lead := coeffs[deg]!
  if !(lead > 0) then return none
  if !nonNeg && deg % 2 == 1 then return none
  -- Fast exact quadratic minimum: `a*x^2 + b*x + c` with `a > 0`
  if deg == 2 then
    let a := coeffs[2]!
    let b := coeffs.getD 1 0
    let x0 : Int := (-b) / (2 * a)
    let mut cands : Array Int := #[x0 - 1, x0, x0 + 1]
    if nonNeg then
      cands := cands.map (fun v => if v < 0 then 0 else v)
      cands := cands.push 0
    let mut best := evalUnivar coeffs cands[0]!
    for v in cands do
      let fv := evalUnivar coeffs v
      if fv < best then best := fv
    return some best
  -- General Cauchy root bound: for `|x| > B = 1 + max_{i<d} |a_i| / a_d`, `P(x) > P(±B)` and `> 0`
  let mut maxAbs : Nat := 0
  for i in [0:deg] do
    let av := coeffs[i]!.natAbs
    if av > maxAbs then maxAbs := av
  let bound : Nat := 1 + maxAbs / lead.natAbs + 1
  if bound > 128 then return none
  let startX : Int := if nonNeg then 0 else -(Int.ofNat bound)
  let endX : Int := Int.ofNat bound
  let mut best := evalUnivar coeffs startX
  let mut cur := startX + 1
  while cur ≤ endX do
    let fv := evalUnivar coeffs cur
    if fv < best then best := fv
    cur := cur + 1
  return some best

/-- Exact positivity prover: returns `true` iff `p > 0` for EVERY assignment of free variables
(where `isNonNeg[i]` indicates atom `i` ranges over `ℕ` rather than `ℤ`). Combines fast non-negative
check with exact univariate & separable-multivariate Cauchy-box minima (closes Pass v9 H1!). -/
private def isPolyAlwaysPos (p : Poly) (isNonNeg : Array Bool) : Bool := Id.run do
  let isMonomNonNeg (m : PolyMonom) : Bool := Id.run do
    let mut cur : Option (Nat × Nat) := none
    for idx in m do
      match cur with
      | none => cur := some (idx, 1)
      | some (prev, cnt) =>
        if idx == prev then cur := some (prev, cnt + 1)
        else
          if cnt % 2 == 1 && !isNonNeg.getD prev false then return false
          cur := some (idx, 1)
    if let some (prev, cnt) := cur then
      if cnt % 2 == 1 && !isNonNeg.getD prev false then return false
    return true
  let constVal : Int := p.foldl (fun acc (m, c) => if m.isEmpty then acc + c else acc) (0 : Int)
  if constVal > 0 && p.all (fun (m, c) => m.isEmpty || (c ≥ 0 && isMonomNonNeg m)) then
    return true
  -- Group pure single-variable monomials `c * x_i^k` (`k >= 1`) vs mixed monomials
  let mut maxVar : Nat := 0
  for (m, _) in p do
    for idx in m do
      if idx + 1 > maxVar then maxVar := idx + 1
  let mut varPolys : Array (Array Int) := Array.replicate maxVar #[]
  let mut hasMixedNeg := false
  for (m, c) in p do
    if m.isEmpty then continue
    let firstVar := m.head!
    let allSame := m.all (· == firstVar)
    if allSame then
      let deg := m.length
      if deg > 12 then return false
      let mut arr := varPolys[firstVar]!
      while arr.size ≤ deg do
        arr := arr.push 0
      arr := arr.set! deg (arr[deg]! + c)
      varPolys := varPolys.set! firstVar arr
    else
      if !(c ≥ 0 && isMonomNonNeg m) then
        hasMixedNeg := true
  if hasMixedNeg then return false
  let mut totalMin : Int := constVal
  for vIdx in [0:maxVar] do
    let arr := varPolys[vIdx]!
    if arr.isEmpty then continue
    match exactUnivarMin arr (isNonNeg.getD vIdx false) with
    | none => return false
    | some mv => totalMin := totalMin + mv
  return totalMin > 0

/-- Exact finite-residue modular divisibility check for a single modulus `q` (after dividing out `gcd(coeffs, q)`,
requires reduced modulus `q' ≤ 4096` and `q'^k ≤ 4096`). -/
private def isPolyAlwaysZeroModDirect (p : Poly) (q : Nat) : Bool := Id.run do
  if q ≤ 1 then return true
  let mut g : Nat := q
  for (_, c) in p do
    g := Nat.gcd g c.natAbs
    if g == 1 then break
  let qRed := q / g
  if qRed ≤ 1 then return true
  if qRed > 4096 then return false
  let pRed : Poly :=
    if g == 1 then p
    else p.map (fun (m, c) => (m, c / Int.ofNat g))
  let mut usedVars : Array Nat := #[]
  for (mon, _) in pRed do
    for idx in mon do
      if !usedVars.contains idx then usedVars := usedVars.push idx
  let k := usedVars.size
  if k == 0 then
    let c := evalPolyAt pRed #[]
    return (c % Int.ofNat qRed) == 0
  let mut totalTuples : Nat := 1
  for _ in [0:k] do
    totalTuples := totalTuples * qRed
    if totalTuples > 4096 then return false
  let mut maxIdx : Nat := 0
  for idx in usedVars do
    if idx + 1 > maxIdx then maxIdx := idx + 1
  let mut vals : Array Int := Array.replicate maxIdx 0
  for code in [0:totalTuples] do
    let mut rem := code
    for vPos in [0:k] do
      let digit := rem % qRed
      rem := rem / qRed
      vals := vals.set! usedVars[vPos]! (Int.ofNat digit)
    let v := evalPolyAt pRed vals
    if (v % Int.ofNat qRed) != 0 then return false
  return true

/-- Pass v25 + v26 S1-HIGH-1: Exact Chinese Remainder Theorem prime-power modular divisibility check
with coefficient-GCD reduction: `P(x) ≡ 0 (mod m)` for all integer vectors `x` iff for every prime-power
factor `p_i^{e_i} ‖ m`, `(P(x) / g_i) ≡ 0 (mod p_i^{e_i} / g_i)` where `g_i = gcd(coeffs(P), p_i^{e_i})`.
Handles arbitrary smooth factorials/composites AND large prime powers (e.g. `((4*n^2+4*n)^4) % 4096`,
`5040`, `10!`, up to `m ≤ 10^9`) with 100% soundness and 0 FP! -/
private def isPolyAlwaysZeroMod (p : Poly) (m : Nat) : Bool := Id.run do
  if m ≤ 1 || m > 1000000000 then return false
  if isPolyAlwaysZeroModDirect p m then return true
  let mut rem := m
  let mut factors : Array Nat := #[]
  let mut d : Nat := 2
  while d * d ≤ rem && d ≤ 4096 do
    if rem % d == 0 then
      let mut pp : Nat := 1
      while rem % d == 0 do
        rem := rem / d
        pp := pp * d
      factors := factors.push pp
    d := if d == 2 then 3 else d + 2
  if rem > 1 then
    factors := factors.push rem
  if factors.isEmpty then return false
  for q in factors do
    if !isPolyAlwaysZeroModDirect p q then return false
  return true

/-- Modular exponentiation `(base ^ exp) % p` for Schwartz-Zippel high-degree ring zero checks. -/
private def powModInt (base : Int) (exp : Nat) (p : Int) : Int :=
  let rec go (b : Int) (e : Nat) (acc : Int) (fuel : Nat) : Int :=
    match fuel, e with
    | 0, _ => acc
    | _, 0 => acc
    | f + 1, n =>
      let acc' := if n % 2 == 1 then (acc * b) % p else acc
      if n / 2 == 0 then acc'
      else go ((b * b) % p) (n / 2) acc' f
  let b0 := ((base % p) + p) % p
  go b0 exp 1 64

/-- Evaluate a pure ring expression (`+`, `-`, `*`, `^`, unary `-`, casts, literals, atoms)
modulo a large prime `p` (handles arbitrary exponents like `(n + 1)^17 - (1 + n)^17` or
`((q + 1)^1000 - (1 + q)^1000)` in O(log k) with ZERO degree blowup — closes Pass v9 H1 `E9`/`E12`!).
For `Nat.sub`, ONLY allows `Nat.sub` at `allowTopNatSub = true` (top-level difference of two pure
ring subexpressions, where `lhs = rhs` in the ring implies `Nat.sub lhs rhs = 0` unconditionally!). -/
private partial def evalRingExprMod (localMods : Array Name) (e : Expr) (atoms : IO.Ref (Array Expr))
    (p : Int) (trial : Nat) (allowTopNatSub : Bool) (fuel : Nat := 40) : MetaM (Option Int) := do
  if fuel = 0 then return none
  let x := (← unfoldLocalHead localMods e).consumeMData
  let norm (v : Int) : Int := ((v % p) + p) % p
  if x == mkRawNatLit 0 || x == mkNatLit 0 || x.isConstOf ``Nat.zero ||
     x.isAppOf ``Zero.zero || x.isConstOf ``Zero.zero then
    return some 0
  if x == mkRawNatLit 1 || x == mkNatLit 1 || x.isAppOf `One.one || x.isConstOf `One.one then
    return some 1
  match x with
  | .lit (.natVal v) => return some (norm (Int.ofNat v))
  | _ => pure ()
  if x.isAppOf ``OfNat.ofNat && x.getAppNumArgs >= 2 then
    return ← evalRingExprMod localMods x.getAppArgs[1]! atoms p trial false (fuel - 1)
  if x.isAppOfArity ``Int.ofNat 1 then
    return ← evalRingExprMod localMods x.appArg! atoms p trial false (fuel - 1)
  if x.isAppOfArity ``Int.negSucc 1 then
    if let some va ← evalRingExprMod localMods x.appArg! atoms p trial false (fuel - 1) then
      return some (norm (-(va + 1)))
    return none
  if (x.isAppOf `Nat.cast || x.isAppOf ``NatCast.natCast || x.isAppOf `Rat.ofInt ||
      x.isAppOf `Int.cast || x.isAppOf ``IntCast.intCast) && x.getAppNumArgs >= 1 then
    return ← evalRingExprMod localMods x.getAppArgs.back! atoms p trial false (fuel - 1)
  if x.isAppOfArity ``Nat.succ 1 then
    if let some va ← evalRingExprMod localMods x.appArg! atoms p trial false (fuel - 1) then
      return some (norm (va + 1))
    return none
  if x.isAppOf ``Neg.neg && x.getAppNumArgs >= 3 then
    if let some va ← evalRingExprMod localMods x.getAppArgs[2]! atoms p trial false (fuel - 1) then
      return some (norm (-va))
    return none
  if (x.isAppOfArity ``Int.neg 1 || x.isAppOfArity `Rat.neg 1) then
    if let some va ← evalRingExprMod localMods x.appArg! atoms p trial false (fuel - 1) then
      return some (norm (-va))
    return none
  let addPair? : Option (Expr × Expr) :=
    if x.isAppOf ``HAdd.hAdd && x.getAppNumArgs >= 6 then let a := x.getAppArgs; some (a[4]!, a[5]!)
    else if x.isAppOf ``Add.add && x.getAppNumArgs >= 4 then let a := x.getAppArgs; some (a[2]!, a[3]!)
    else if (x.isAppOf ``Nat.add || x.isAppOf ``Int.add || x.isAppOf `Rat.add) && x.getAppNumArgs >= 2 then let a := x.getAppArgs; some (a[0]!, a[1]!)
    else none
  if let some (lhs, rhs) := addPair? then
    if let (some vl, some vr) := (← evalRingExprMod localMods lhs atoms p trial false (fuel - 1),
                                  ← evalRingExprMod localMods rhs atoms p trial false (fuel - 1)) then
      return some (norm (vl + vr))
    return none
  let subPair? : Option (Expr × Expr × Bool) :=
    if x.isAppOf ``HSub.hSub && x.getAppNumArgs >= 6 then let a := x.getAppArgs; some (a[4]!, a[5]!, a[0]!.isConstOf ``Nat)
    else if x.isAppOf ``Sub.sub && x.getAppNumArgs >= 4 then let a := x.getAppArgs; some (a[2]!, a[3]!, a[0]!.isConstOf ``Nat)
    else if x.isAppOf ``Nat.sub && x.getAppNumArgs >= 2 then let a := x.getAppArgs; some (a[0]!, a[1]!, true)
    else if (x.isAppOf ``Int.sub || x.isAppOf `Rat.sub) && x.getAppNumArgs >= 2 then let a := x.getAppArgs; some (a[0]!, a[1]!, false)
    else none
  if let some (lhs, rhs, subIsNat) := subPair? then
    if subIsNat && !allowTopNatSub then return none
    if let (some vl, some vr) := (← evalRingExprMod localMods lhs atoms p trial false (fuel - 1),
                                  ← evalRingExprMod localMods rhs atoms p trial false (fuel - 1)) then
      return some (norm (vl - vr))
    return none
  let mulPair? : Option (Expr × Expr) :=
    if x.isAppOf ``HMul.hMul && x.getAppNumArgs >= 6 then let a := x.getAppArgs; some (a[4]!, a[5]!)
    else if x.isAppOf ``Mul.mul && x.getAppNumArgs >= 4 then let a := x.getAppArgs; some (a[2]!, a[3]!)
    else if (x.isAppOf ``Nat.mul || x.isAppOf ``Int.mul || x.isAppOf `Rat.mul) && x.getAppNumArgs >= 2 then let a := x.getAppArgs; some (a[0]!, a[1]!)
    else none
  if let some (lhs, rhs) := mulPair? then
    if let (some vl, some vr) := (← evalRingExprMod localMods lhs atoms p trial false (fuel - 1),
                                  ← evalRingExprMod localMods rhs atoms p trial false (fuel - 1)) then
      return some (norm (vl * vr))
    return none
  let powPair? : Option (Expr × Expr) :=
    if x.isAppOf ``HPow.hPow && x.getAppNumArgs >= 6 then let a := x.getAppArgs; some (a[4]!, a[5]!)
    else if x.isAppOf ``Pow.pow && x.getAppNumArgs >= 4 then let a := x.getAppArgs; some (a[2]!, a[3]!)
    else if x.isAppOf ``Nat.pow && x.getAppNumArgs >= 2 then let a := x.getAppArgs; some (a[0]!, a[1]!)
    else none
  if let some (base, exp) := powPair? then
    let expU := (← unfoldLocalHead localMods exp).consumeMData
    let rec evalSmallNatExp (ex : Expr) (efuel : Nat := 12) : MetaM (Option Nat) := do
      if efuel == 0 then return none
      let ex0 := (← unfoldLocalHead localMods ex).consumeMData
      match ex0 with
      | .lit (.natVal v) => return some v
      | _ =>
        if ex0.isAppOf ``OfNat.ofNat && ex0.getAppNumArgs >= 2 then
          match ex0.getAppArgs[1]!.consumeMData with
          | .lit (.natVal v) => return some v
          | _ => pure ()
        if ex0.isAppOfArity ``Nat.succ 1 then
          if let some v ← evalSmallNatExp ex0.appArg! (efuel - 1) then return some (v + 1)
        if ex0.isAppOf ``HAdd.hAdd && ex0.getAppNumArgs >= 6 then
          let a := ex0.getAppArgs
          if let (some l, some r) := (← evalSmallNatExp a[4]! (efuel - 1), ← evalSmallNatExp a[5]! (efuel - 1)) then
            return some (l + r)
        if ex0.isAppOf ``Nat.add && ex0.getAppNumArgs >= 2 then
          let a := ex0.getAppArgs
          if let (some l, some r) := (← evalSmallNatExp a[0]! (efuel - 1), ← evalSmallNatExp a[1]! (efuel - 1)) then
            return some (l + r)
        if ex0.isAppOf ``HMul.hMul && ex0.getAppNumArgs >= 6 then
          let a := ex0.getAppArgs
          if let (some l, some r) := (← evalSmallNatExp a[4]! (efuel - 1), ← evalSmallNatExp a[5]! (efuel - 1)) then
            if l * r <= 1000000 then return some (l * r) else return none
        if ex0.isAppOf ``Nat.mul && ex0.getAppNumArgs >= 2 then
          let a := ex0.getAppArgs
          if let (some l, some r) := (← evalSmallNatExp a[0]! (efuel - 1), ← evalSmallNatExp a[1]! (efuel - 1)) then
            if l * r <= 1000000 then return some (l * r) else return none
        -- Variable or arbitrary Nat exponent (e.g. `(n+1)^k - (1+n)^k` — Pass v10 L2!):
        let eTy? ← try pure (some (← withTransparency .default (whnf (← inferType ex0)))) catch _ => pure none
        if let some eTy := eTy? then
          if eTy.isConstOf ``Nat then
            let eIdx ← getOrAddAtom atoms ex0
            return some (2 + ((eIdx + 1) * 3 + (trial + 1) * 5) % 11)
        return none
    if let some k ← evalSmallNatExp expU then
      if let some vb ← evalRingExprMod localMods base atoms p trial false (fuel - 1) then
        return some (powModInt vb k p)
    return none
  -- Refuse non-ring ops (`div`, `mod`, `ite`, `cond`) inside Schwartz-Zippel ring eval
  if x.isAppOf ``HDiv.hDiv || x.isAppOf ``Div.div || x.isAppOf ``Nat.div ||
     x.isAppOf ``HMod.hMod || x.isAppOf ``Mod.mod || x.isAppOf ``Nat.mod ||
     x.isAppOf ``ite || x.isAppOf ``dite || x.isAppOf ``cond then
    return none
  let idx ← getOrAddAtom atoms x
  -- Deterministic large distinct non-small evaluation point per `(atom idx, trial)`
  let seed : Int := Int.ofNat (135791 + 98765 * (idx + 1) + 777773 * (trial + 1) + 31337 * (idx + 1) * (trial + 1))
  return some (norm seed)

/-- Two-prime 12-point Schwartz-Zippel zero-identity test for arbitrary-degree ring expressions
over `Nat`/`Int`/`ℚ` (`(n+1)^17 - (1+n)^17`, `((q+1)^17 - (1+q)^17)⁻¹`, etc. — closes Pass v9 H1!). -/
def isRingZeroMod (localMods : Array Name) (e : Expr) : MetaM Bool := do
  try
    let ty ← withTransparency .default (whnf (← inferType e))
    let isNatDom := ty.isConstOf ``Nat
    let env ← getEnv
    let tyHead := match ty.getAppFn with | .const cn _ => cn | _ => .anonymous
    if !(isNatDom || ty.isConstOf ``Int || isTrustedScalarConst localMods env tyHead) then
      return false
    let atoms ← IO.mkRef #[]
    for p in #[1000000007, 1000000009] do
      for trial in [0:6] do
        match ← evalRingExprMod localMods e atoms p trial true with
        | some 0 => pure ()
        | _ => return false
    return true
  catch _ =>
    return false

private partial def exprToPoly (localMods : Array Name) (e : Expr) (atoms : IO.Ref (Array Expr))
    (isNatDom : Bool) (fuel : Nat := 32) : MetaM (Option Poly) := do
  if fuel = 0 then return none
  let x := (← unfoldLocalHead localMods e).consumeMData
  if x == mkRawNatLit 0 || x == mkNatLit 0 || x.isConstOf ``Nat.zero ||
     x.isAppOf ``Zero.zero || x.isConstOf ``Zero.zero then
    return some []
  if x == mkRawNatLit 1 || x == mkNatLit 1 || x.isAppOf `One.one || x.isConstOf `One.one then
    return some [([], 1)]
  match x with
  | .lit (.natVal v) => return some (polyConst (Int.ofNat v))
  | _ => pure ()
  if x.isAppOf ``OfNat.ofNat && x.getAppNumArgs >= 2 then
    return ← exprToPoly localMods x.getAppArgs[1]! atoms isNatDom (fuel - 1)
  if x.isAppOfArity ``Int.ofNat 1 then
    return ← exprToPoly localMods x.appArg! atoms true (fuel - 1)
  if x.isAppOfArity ``Int.negSucc 1 then
    if let some pa ← exprToPoly localMods x.appArg! atoms true (fuel - 1) then
      return some (polyNeg (polyAdd pa [([], 1)]))
  if (x.isAppOf `Nat.cast || x.isAppOf ``NatCast.natCast) && x.getAppNumArgs >= 1 then
    return ← exprToPoly localMods x.getAppArgs.back! atoms true (fuel - 1)
  if (x.isAppOf `Rat.ofInt || x.isAppOf `Int.cast || x.isAppOf ``IntCast.intCast) && x.getAppNumArgs >= 1 then
    return ← exprToPoly localMods x.getAppArgs.back! atoms false (fuel - 1)
  if x.isAppOfArity ``Nat.succ 1 then
    if let some p ← exprToPoly localMods x.appArg! atoms isNatDom (fuel - 1) then
      return some (polyAdd p [([], 1)])
  if !isNatDom then
    if x.isAppOf ``Neg.neg && x.getAppNumArgs >= 3 then
      if let some p ← exprToPoly localMods x.getAppArgs[2]! atoms isNatDom (fuel - 1) then
        return some (polyNeg p)
    if (x.isAppOfArity ``Int.neg 1 || x.isAppOfArity `Rat.neg 1) then
      if let some p ← exprToPoly localMods x.appArg! atoms isNatDom (fuel - 1) then
        return some (polyNeg p)
  let addPair? : Option (Expr × Expr) :=
    if x.isAppOf ``HAdd.hAdd && x.getAppNumArgs >= 6 then
      let a := x.getAppArgs; some (a[4]!, a[5]!)
    else if x.isAppOf ``Add.add && x.getAppNumArgs >= 4 then
      let a := x.getAppArgs; some (a[2]!, a[3]!)
    else if (x.isAppOf ``Nat.add || x.isAppOf ``Int.add || x.isAppOf `Rat.add) && x.getAppNumArgs >= 2 then
      let a := x.getAppArgs; some (a[0]!, a[1]!)
    else none
  if let some (lhs, rhs) := addPair? then
    if let (some pl, some pr) := (← exprToPoly localMods lhs atoms isNatDom (fuel - 1),
                                  ← exprToPoly localMods rhs atoms isNatDom (fuel - 1)) then
      return some (polyAdd pl pr)
  let subPair? : Option (Expr × Expr × Bool) :=
    if x.isAppOf ``HSub.hSub && x.getAppNumArgs >= 6 then
      let a := x.getAppArgs; some (a[4]!, a[5]!, isNatDom || a[0]!.isConstOf ``Nat)
    else if x.isAppOf ``Sub.sub && x.getAppNumArgs >= 4 then
      let a := x.getAppArgs; some (a[2]!, a[3]!, isNatDom || a[0]!.isConstOf ``Nat)
    else if x.isAppOf ``Nat.sub && x.getAppNumArgs >= 2 then
      let a := x.getAppArgs; some (a[0]!, a[1]!, true)
    else if (x.isAppOf ``Int.sub || x.isAppOf `Rat.sub) && x.getAppNumArgs >= 2 then
      let a := x.getAppArgs; some (a[0]!, a[1]!, false)
    else none
  if let some (lhs, rhs, subIsNat) := subPair? then
    if let (some pl, some pr) := (← exprToPoly localMods lhs atoms subIsNat (fuel - 1),
                                  ← exprToPoly localMods rhs atoms subIsNat (fuel - 1)) then
      let diff := polySub pl pr
      if !subIsNat then
        return some diff
      else
        if diff.all (fun (_, c) => c ≤ 0) then
          return some []
        else if diff.all (fun (_, c) => c ≥ 0) then
          return some diff
        else
          let atomArr ← atoms.get
          let nn := Array.replicate atomArr.size true
          if isPolyAlwaysPos (polyNeg diff) nn then
            return some []
  let mulPair? : Option (Expr × Expr) :=
    if x.isAppOf ``HMul.hMul && x.getAppNumArgs >= 6 then
      let a := x.getAppArgs; some (a[4]!, a[5]!)
    else if x.isAppOf ``Mul.mul && x.getAppNumArgs >= 4 then
      let a := x.getAppArgs; some (a[2]!, a[3]!)
    else if (x.isAppOf ``Nat.mul || x.isAppOf ``Int.mul || x.isAppOf `Rat.mul) && x.getAppNumArgs >= 2 then
      let a := x.getAppArgs; some (a[0]!, a[1]!)
    else none
  if let some (lhs, rhs) := mulPair? then
    if let (some pl, some pr) := (← exprToPoly localMods lhs atoms isNatDom (fuel - 1),
                                  ← exprToPoly localMods rhs atoms isNatDom (fuel - 1)) then
      if let some pm := polyMul pl pr then
        return some pm
  -- Pass v8 H2 + Pass v9 H1: Truncating `Nat.div` where `lhs < rhs` via exact Cauchy positivity (`n / (n*n + 1) = 0`)
  let natDivPair? : Option (Expr × Expr) :=
    if x.isAppOf ``Nat.div && x.getAppNumArgs >= 2 then
      let a := x.getAppArgs; some (a[0]!, a[1]!)
    else if isNatDom && x.isAppOf ``HDiv.hDiv && x.getAppNumArgs >= 6 then
      let a := x.getAppArgs; some (a[4]!, a[5]!)
    else if isNatDom && x.isAppOf ``Div.div && x.getAppNumArgs >= 4 then
      let a := x.getAppArgs; some (a[2]!, a[3]!)
    else none
  if let some (lhs, rhs) := natDivPair? then
    if let (some pl, some pr) := (← exprToPoly localMods lhs atoms true (fuel - 1),
                                  ← exprToPoly localMods rhs atoms true (fuel - 1)) then
      let diff := polySub pr pl
      let atomArr ← atoms.get
      let nn := Array.replicate atomArr.size true
      if isPolyAlwaysPos diff nn then
        return some []
  -- Pass v13 V13-2: Exact `Nat.mod` simplification when `lhs < rhs` (`n % (n + 1) = n`, catching `(n % (n + 1)) - n = 0`!)
  let natModPair? : Option (Expr × Expr) :=
    if x.isAppOf ``Nat.mod && x.getAppNumArgs >= 2 then
      let a := x.getAppArgs; some (a[0]!, a[1]!)
    else if isNatDom && x.isAppOf ``HMod.hMod && x.getAppNumArgs >= 6 then
      let a := x.getAppArgs; some (a[4]!, a[5]!)
    else if isNatDom && x.isAppOf ``Mod.mod && x.getAppNumArgs >= 4 then
      let a := x.getAppArgs; some (a[2]!, a[3]!)
    else none
  if let some (lhs, rhs) := natModPair? then
    if let (some pl, some pr) := (← exprToPoly localMods lhs atoms true (fuel - 1),
                                  ← exprToPoly localMods rhs atoms true (fuel - 1)) then
      let diff := polySub pr pl
      let atomArr ← atoms.get
      let nn := Array.replicate atomArr.size true
      if isPolyAlwaysPos diff nn then
        return some pl
  let powPair? : Option (Expr × Expr) :=
    if x.isAppOf ``HPow.hPow && x.getAppNumArgs >= 6 then
      let a := x.getAppArgs; some (a[4]!, a[5]!)
    else if x.isAppOf ``Pow.pow && x.getAppNumArgs >= 4 then
      let a := x.getAppArgs; some (a[2]!, a[3]!)
    else if x.isAppOf ``Nat.pow && x.getAppNumArgs >= 2 then
      let a := x.getAppArgs; some (a[0]!, a[1]!)
    else none
  if let some (base, exp) := powPair? then
    let expU := (← unfoldLocalHead localMods exp).consumeMData
    let kOpt : Option Nat :=
      match expU with
      | .lit (.natVal v) => some v
      | _ =>
        if expU.isAppOf ``OfNat.ofNat && expU.getAppNumArgs >= 2 then
          match expU.getAppArgs[1]!.consumeMData with
          | .lit (.natVal v) => some v
          | _ => none
        else none
    if let some k := kOpt then
      if k ≤ 32 then
        if let some pb ← exprToPoly localMods base atoms isNatDom (fuel - 1) then
          if let some pp := polyPow pb k then
            return some pp
  let idx ← getOrAddAtom atoms x
  return some [([idx], 1)]

def isPolyZero (localMods : Array Name) (e : Expr) : MetaM Bool := do
  try
    let ty ← withTransparency .default (whnf (← inferType e))
    let isNatDom := ty.isConstOf ``Nat
    let env ← getEnv
    let tyHead := match ty.getAppFn with | .const cn _ => cn | _ => .anonymous
    let isSupported :=
      isNatDom || ty.isConstOf ``Int || isTrustedScalarConst localMods env tyHead
    if !isSupported then return false
    let atoms ← IO.mkRef #[]
    if let some p ← exprToPoly localMods e atoms isNatDom then
      if p.isEmpty then return true
    -- Pass v9 H1: Arbitrary-degree Schwartz-Zippel ring zero check (catches `(n+1)^17 - (1+n)^17`, `((q+1)^17 - (1+q)^17)⁻¹`, etc.)
    if ← isRingZeroMod localMods e then return true
    return false
  catch _ =>
    return false

private def polyTotalDegree (p : Poly) : Nat :=
  p.foldl (fun mx (m, _) => max mx m.length) 0

/-- Compute provably-sound `Nat` polynomial lower bounds for `b ^ e` (`b >= 2`) up to arbitrary target degree
`maxDeg` (clamped to 20), factoring out common exponent GCD (`2^(7*n + 1) = 128^n * 2`) and large additive shifts
(`c <= 128`) so `n^7 / 2^(n + 100)`, `n^7 >>> (n + 100)`, and `n^7 / 2^(7*n + 1)` ALL fail closed (Pass v13 V13-2!). -/
private def natPowExpLowerBounds (bMin : Nat) (pe : Poly) (atoms : IO.Ref (Array Expr))
    (maxDeg : Nat := 6) : MetaM (Array Poly) := do
  if bMin < 2 then return #[]
  let atomArr ← atoms.get
  let nn := Array.replicate atomArr.size true
  let nonConstNonNeg := pe.all (fun (m, c) => m.isEmpty || decide ((0 : Int) ≤ c))
  let (eRest, cNat) : Poly × Nat :=
    if nonConstNonNeg then
      let c := match pe.find? (fun (m, _) => m.isEmpty) with
        | some (_, v) => v.toNat
        | none => 0
      (pe.filter (fun (m, _) => !m.isEmpty), c)
    else
      (pe, 0)
  -- Soundness gate: ensure `eRest >= 0` for all `Nat` assignments
  if !nonConstNonNeg then
    if !(isPolyAlwaysPos (polyAdd eRest [([], 1)]) nn) then
      return #[]
  let bCap := min bMin 16
  let cCap := min cNat 128
  let mut out : Array Poly := #[]
  -- Factor positive GCD `g >= 1` out of `eRest` so `b ^ (g * eUnit + c) = (b^g) ^ eUnit * b^c`!
  let (eUnit, eGcd) : Poly × Nat :=
    if nonConstNonNeg && !eRest.isEmpty then
      let g := eRest.foldl (fun acc (_, c) => Nat.gcd acc c.toNat) 0
      if Nat.ble 2 g then
        let gCap := min g 12
        let scaled := eRest.map (fun (m, c) => (m, Int.ofNat (c.toNat / gCap)))
        (scaled, gCap)
      else
        (eRest, 1)
    else
      (eRest, 1)
  let bEff : Nat := min (bCap ^ eGcd) 1000000
  let cPow : Nat := min (bCap ^ cCap) (10 ^ 38)
  -- Linear lower bound: `b ^ (eRest + c) >= (b^c) * ((b - 1) * eRest + 1)`
  let linScale : Int := Int.ofNat (min cPow 1000000000000)
  if let some scaledRest := polyMul [([], Int.ofNat (bCap - 1))] eRest then
    if let some lbLin := polyMul [([], linScale)] (polyAdd scaledRest [([], 1)]) then
      out := out.push lbLin
  -- Build degree set `{2, 3, 4, 5, 6}` plus `maxDeg` (up to 20)
  let degHi := max 6 (min maxDeg 20)
  let mut degs : Array Nat := #[2, 3, 4, 5, 6]
  if Nat.ble 7 degHi then
    if Nat.ble 8 degHi then
      degs := degs.push (degHi - 1)
    degs := degs.push degHi
  -- Exact arbitrary-precision `Nat` verification over `k ∈ [1 .. 5*d]`:
  -- For all `k >= 5*d`, `((k+1)/k)^d < e^(1/5) < 2 <= bEff`, so `minRatio` proves `bEff^eUnit * bCap^c >= minRatio * eUnit^d + 1` for ALL `Nat`!
  for d in degs do
    let mut minRatio : Nat := 1000000000
    for k in [1 : 5 * d + 1] do
      let lhsVal : Nat := (bEff ^ k) * (bCap ^ cCap)
      let kd : Nat := k ^ d
      let q : Nat := if Nat.ble 1 lhsVal then (if Nat.ble 1 kd then (lhsVal - 1) / kd else 0) else 0
      if q < minRatio then
        minRatio := q
    if Nat.ble 1 minRatio then
      if let some ePowD := polyPow eUnit d then
        if let some scaledD := polyMul [([], Int.ofNat minRatio)] ePowD then
          out := out.push (polyAdd scaledD [([], 1)])
  return out

private partial def natExprLowerBounds (localMods : Array Name) (rhs : Expr) (atoms : IO.Ref (Array Expr))
    (maxDeg : Nat := 6) (fuel : Nat := 12) : MetaM (Array Poly) := do
  if fuel = 0 then return #[]
  let x := (← unfoldLocalHead localMods rhs).consumeMData
  let mut out : Array Poly := #[]
  if let some exactP ← exprToPoly localMods x atoms true (fuel - 1) then
    out := out.push exactP
  let powPair? : Option (Expr × Expr) :=
    if x.isAppOf ``HPow.hPow && x.getAppNumArgs >= 6 then let a := x.getAppArgs; some (a[4]!, a[5]!)
    else if x.isAppOf ``Pow.pow && x.getAppNumArgs >= 4 then let a := x.getAppArgs; some (a[2]!, a[3]!)
    else if x.isAppOf ``Nat.pow && x.getAppNumArgs >= 2 then let a := x.getAppArgs; some (a[0]!, a[1]!)
    else none
  if let some (base, exp) := powPair? then
    if let (some pb, some pe) := (← exprToPoly localMods base atoms true (fuel - 1),
                                  ← exprToPoly localMods exp atoms true (fuel - 1)) then
      let atomArr ← atoms.get
      let nn := Array.replicate atomArr.size true
      let bMin : Nat :=
        if pb.all (fun (m, c) => m.isEmpty || decide ((0 : Int) ≤ c)) then
          match pb.find? (fun (m, _) => m.isEmpty) with
          | some (_, v) => if Nat.ble 2 v.toNat then v.toNat else 0
          | none => 0
        else if isPolyAlwaysPos (polySub pb [([], 1)]) nn then 2
        else 0
      if Nat.ble 2 bMin then
        out := out ++ (← natPowExpLowerBounds bMin pe atoms maxDeg)
      -- Pass v12 H2 + Pass v13 V13-2: Variable-base power lower bounds (100% sound over `Nat`!):
      let peNonConstNonNeg : Bool := pe.all (fun (m, c) => m.isEmpty || decide ((0 : Int) ≤ c))
      if peNonConstNonNeg then
        let cExp : Nat := match pe.find? (fun (m, _) => m.isEmpty) with
          | some (_, v) => v.toNat
          | none => 0
        if Nat.ble 1 cExp then
          if let some pbPow := polyPow pb (min cExp 12) then
            out := out.push pbPow
        let pbAllNonNeg : Bool := pb.all (fun (_, c) => decide ((0 : Int) ≤ c))
        let pbConst : Int := match pb.find? (fun (m, _) => m.isEmpty) with
          | some (_, v) => v
          | none => 0
        let cBase : Nat := pbConst.toNat
        if pbAllNonNeg && Nat.ble 1 cBase then
          let pbMinus1 := polySub pb [([], 1)]
          if let some bern := polyMul pbMinus1 pe then
            out := out.push (polyAdd bern [([], 1)])
          -- Growing variable-base power theorem (Pass v13 V13-2):
          -- If `B = bRest + cBase` (`cBase >= 1`, `bRest >= 0` non-empty) and `E = eRest + cExp` (`eRest >= bRest`),
          -- then for all `k >= d`, `(k + cBase)^(k + cExp) >= (k + 1)^d >= k^d + 1`.
          -- Checking `(k + cBase)^(k + cExp) >= k^d + 1` in exact `Nat` for `0 <= k < d` proves `B^E >= bRest^d + 1` for ALL `Nat`!
          let bRest := pb.filter (fun (m, _) => !m.isEmpty)
          let eRest := pe.filter (fun (m, _) => !m.isEmpty)
          if !bRest.isEmpty && !eRest.isEmpty then
            let eGeB := (polySub eRest bRest).all (fun (_, c) => decide ((0 : Int) ≤ c))
            if eGeB then
              let degHi := max 6 (min maxDeg 20)
              let mut vDegs : Array Nat := #[2, 3, 4, 5, 6]
              if Nat.ble 7 degHi then
                vDegs := vDegs.push degHi
              for d in vDegs do
                let mut okSmall := true
                for k in [0 : d] do
                  let lhsV : Nat := (k + cBase) ^ (k + cExp)
                  let rhsV : Nat := (k ^ d) + 1
                  if !(Nat.ble rhsV lhsV) then
                    okSmall := false
                if okSmall then
                  if let some bPowD := polyPow bRest d then
                    out := out.push (polyAdd bPowD [([], 1)])
  let shlPair? : Option (Expr × Expr) :=
    if x.isAppOf ``HShiftLeft.hShiftLeft && x.getAppNumArgs >= 6 then let a := x.getAppArgs; some (a[4]!, a[5]!)
    else if x.isAppOf ``ShiftLeft.shiftLeft && x.getAppNumArgs >= 4 then let a := x.getAppArgs; some (a[2]!, a[3]!)
    else if x.isAppOf ``Nat.shiftLeft && x.getAppNumArgs >= 2 then let a := x.getAppArgs; some (a[0]!, a[1]!)
    else none
  if let some (sa, se) := shlPair? then
    if ← isPositiveNatOrIntExpr localMods sa then
      if let some pe ← exprToPoly localMods se atoms true (fuel - 1) then
        out := out ++ (← natPowExpLowerBounds 2 pe atoms maxDeg)
  let addPair? : Option (Expr × Expr) :=
    if x.isAppOf ``HAdd.hAdd && x.getAppNumArgs >= 6 then let a := x.getAppArgs; some (a[4]!, a[5]!)
    else if x.isAppOf ``Add.add && x.getAppNumArgs >= 4 then let a := x.getAppArgs; some (a[2]!, a[3]!)
    else if x.isAppOf ``Nat.add && x.getAppNumArgs >= 2 then let a := x.getAppArgs; some (a[0]!, a[1]!)
    else none
  if let some (r1, r2) := addPair? then
    let b1 ← natExprLowerBounds localMods r1 atoms maxDeg (fuel - 1)
    let b2 ← natExprLowerBounds localMods r2 atoms maxDeg (fuel - 1)
    for p1 in b1 do
      for p2 in b2 do
        if out.size < 12 then
          out := out.push (polyAdd p1 p2)
  let mulPair? : Option (Expr × Expr) :=
    if x.isAppOf ``HMul.hMul && x.getAppNumArgs >= 6 then let a := x.getAppArgs; some (a[4]!, a[5]!)
    else if x.isAppOf ``Mul.mul && x.getAppNumArgs >= 4 then let a := x.getAppArgs; some (a[2]!, a[3]!)
    else if x.isAppOf ``Nat.mul && x.getAppNumArgs >= 2 then let a := x.getAppArgs; some (a[0]!, a[1]!)
    else none
  if let some (r1, r2) := mulPair? then
    let b1 ← natExprLowerBounds localMods r1 atoms maxDeg (fuel - 1)
    let b2 ← natExprLowerBounds localMods r2 atoms maxDeg (fuel - 1)
    for p1 in b1 do
      for p2 in b2 do
        if out.size < 12 then
          if let some pm := polyMul p1 p2 then
            out := out.push pm
  return out

/-- Exact inductive unimodal verification for arbitrary-degree `base ^ d < b ^ exp` over `Nat`
(Pass v14 S1-F1: removes the `d <= 20` cliff — handles `n^21 / 2^(21*n + 1)`, `n^50 / 2^(n + 500)`, etc.
in exact arbitrary-precision `Nat` arithmetic with ZERO polynomial expansion and ZERO false positives!). -/
private def isDirectPowLtBaseExp (localMods : Array Name) (lhs : Expr) (bMin : Nat) (expExpr : Expr) : MetaM Bool := do
  if bMin < 2 then return false
  let x := (← unfoldLocalHead localMods lhs).consumeMData
  let powPair? : Option (Expr × Expr) :=
    if x.isAppOf ``HPow.hPow && x.getAppNumArgs >= 6 then let a := x.getAppArgs; some (a[4]!, a[5]!)
    else if x.isAppOf ``Pow.pow && x.getAppNumArgs >= 4 then let a := x.getAppArgs; some (a[2]!, a[3]!)
    else if x.isAppOf ``Nat.pow && x.getAppNumArgs >= 2 then let a := x.getAppArgs; some (a[0]!, a[1]!)
    else none
  let some (baseExpr, degExpr) := powPair? | return false
  let degU := (← unfoldLocalHead localMods degExpr).consumeMData
  let dOpt : Option Nat :=
    match degU with
    | .lit (.natVal v) => some v
    | _ =>
      if degU.isAppOf ``OfNat.ofNat && degU.getAppNumArgs >= 2 then
        match degU.getAppArgs[1]!.consumeMData with
        | .lit (.natVal v) => some v
        | _ => none
      else none
  let some d := dOpt | return false
  if d == 0 || d > 512 then return false
  let atoms ← IO.mkRef #[]
  let some pb ← exprToPoly localMods baseExpr atoms true | return false
  let some pe ← exprToPoly localMods expExpr atoms true | return false
  if !pb.all (fun (_, c) => decide ((0 : Int) ≤ c)) then return false
  if !pe.all (fun (_, c) => decide ((0 : Int) ≤ c)) then return false
  let cExp : Nat := match pe.find? (fun (m, _) => m.isEmpty) with
    | some (_, v) => v.toNat
    | none => 0
  let eRest := pe.filter (fun (m, _) => !m.isEmpty)
  if eRest.isEmpty then return false
  let bConst : Nat := match pb.find? (fun (m, _) => m.isEmpty) with
    | some (_, v) => v.toNat
    | none => 0
  let bRest := pb.filter (fun (m, _) => !m.isEmpty)
  -- Factor GCD `eGcd` out of `eRest = eGcd * eUnit` and check `bRest <= aCoeff * eUnit` termwise!
  let eGcd := eRest.foldl (fun acc (_, c) => Nat.gcd acc c.toNat) 0
  if eGcd == 0 then return false
  let eUnit := eRest.map (fun (m, c) => (m, Int.ofNat (c.toNat / eGcd)))
  -- Compute smallest integer `aCoeff >= 1` such that `bRest <= aCoeff * eUnit` termwise over `Nat`
  let mut aCoeff : Nat := 1
  for (m, c) in bRest do
    let cNat := c.toNat
    match eUnit.find? (fun (me, _) => me == m) with
    | none => return false
    | some (_, ce) =>
      let ceNat := ce.toNat
      if ceNat == 0 then return false
      let need := (cNat + ceNat - 1) / ceNat
      if need > aCoeff then aCoeff := need
  -- Now `base <= aCoeff * k + bConst` and `bMin ^ exp >= (bMin ^ eGcd) ^ k * bMin ^ cExp` where `k = eUnit >= 0`!
  let bCap := min bMin 16
  let gCap := min eGcd 64
  let cCap := min cExp 2048
  let bEff : Nat := bCap ^ gCap
  let basePowC : Nat := bCap ^ cCap
  -- Exact inductive unimodal check: verify `(a*k + B)^d < bEff^k * basePowC` for `0 <= k <= kStar`
  -- until `kStar >= 1` satisfies `(a*(kStar + 1) + B)^d <= bEff * (a*kStar + B)^d`!
  -- Because `(a*(k+1)+B)/(a*k+B)` is strictly decreasing in `k >= 1`, the inequality then holds for ALL `k : Nat`!
  let mut curPow : Nat := basePowC
  for k in [0 : 1200] do
    let lhsK : Nat := (aCoeff * k + bConst) ^ d
    if !(lhsK < curPow) then
      return false
    if k >= 1 then
      let lhsNext : Nat := (aCoeff * (k + 1) + bConst) ^ d
      if Nat.ble lhsNext (bEff * lhsK) then
        return true
    curPow := curPow * bEff
  return false

/-- True iff `lhs < rhs` unconditionally over `Nat` via exact Cauchy-box polynomial positivity on
`rhs - lhs` OR exponential/variable-base lower bounds (closes Pass v8 H2, v9 H1, v11 CRIT-3, v12 H2, v13 V13-2, & v14 S1-F1!). -/
def isNatPolyLt (localMods : Array Name) (lhs rhs : Expr) : MetaM Bool := do
  try
    -- Pass v14 S1-F1: Direct arbitrary-degree `base ^ d < b ^ exp` check BEFORE `exprToPoly`'s `d <= 32` cap!
    let rhsU := (← unfoldLocalHead localMods rhs).consumeMData
    let rPow? : Option (Expr × Expr) :=
      if rhsU.isAppOf ``HPow.hPow && rhsU.getAppNumArgs >= 6 then let a := rhsU.getAppArgs; some (a[4]!, a[5]!)
      else if rhsU.isAppOf ``Pow.pow && rhsU.getAppNumArgs >= 4 then let a := rhsU.getAppArgs; some (a[2]!, a[3]!)
      else if rhsU.isAppOf ``Nat.pow && rhsU.getAppNumArgs >= 2 then let a := rhsU.getAppArgs; some (a[0]!, a[1]!)
      else none
    if let some (rb, re) := rPow? then
      let aTmp ← IO.mkRef #[]
      if let some pb ← exprToPoly localMods rb aTmp true then
        let aArr ← aTmp.get
        let nnTmp := Array.replicate aArr.size true
        let bMin : Nat :=
          if pb.all (fun (m, c) => m.isEmpty || decide ((0 : Int) ≤ c)) then
            match pb.find? (fun (m, _) => m.isEmpty) with
            | some (_, v) => if Nat.ble 2 v.toNat then v.toNat else 0
            | none => 0
          else if isPolyAlwaysPos (polySub pb [([], 1)]) nnTmp then 2
          else 0
        if Nat.ble 2 bMin then
          if ← isDirectPowLtBaseExp localMods lhs bMin re then
            return true
    -- Pass v15 S1-1: Treat `a <<< e` (with `a > 0`) as `>= 2 ^ e` for arbitrary-degree `lhs < a <<< e`!
    let rShl? : Option (Expr × Expr) :=
      if rhsU.isAppOf ``HShiftLeft.hShiftLeft && rhsU.getAppNumArgs >= 6 then let a := rhsU.getAppArgs; some (a[4]!, a[5]!)
      else if rhsU.isAppOf ``ShiftLeft.shiftLeft && rhsU.getAppNumArgs >= 4 then let a := rhsU.getAppArgs; some (a[2]!, a[3]!)
      else if rhsU.isAppOf ``Nat.shiftLeft && rhsU.getAppNumArgs >= 2 then let a := rhsU.getAppArgs; some (a[0]!, a[1]!)
      else none
    if let some (ra, re) := rShl? then
      if ← isPositiveNatOrIntExpr localMods ra then
        if ← isDirectPowLtBaseExp localMods lhs 2 re then
          return true
    let atoms ← IO.mkRef #[]
    if let some pl ← exprToPoly localMods lhs atoms true then
      let deg := max 6 (min (polyTotalDegree pl) 20)
      let lbs ← natExprLowerBounds localMods rhs atoms deg
      let atomArr ← atoms.get
      let nn := Array.replicate atomArr.size true
      for pr in lbs do
        if isPolyAlwaysPos (polySub pr pl) nn then
          return true
    return false
  catch _ =>
    return false

/-- True iff `lhs < 2 ^ shift` unconditionally over `Nat` (hence `lhs >>> shift = 0` — closes Pass v11 CRIT-3, v13 V13-2, & v14 S1-F1!). -/
def isNatLtTwoPow (localMods : Array Name) (lhs shift : Expr) : MetaM Bool := do
  try
    if ← isDirectPowLtBaseExp localMods lhs 2 shift then
      return true
    let atoms ← IO.mkRef #[]
    if let (some pl, some pe) := (← exprToPoly localMods lhs atoms true,
                                  ← exprToPoly localMods shift atoms true) then
      let deg := max 6 (min (polyTotalDegree pl) 20)
      let lbs ← natPowExpLowerBounds 2 pe atoms deg
      let atomArr ← atoms.get
      let nn := Array.replicate atomArr.size true
      for pr in lbs do
        if isPolyAlwaysPos (polySub pr pl) nn then
          return true
    return false
  catch _ =>
    return false

/-- True iff `lhs` is structurally divisible by `rhs` (e.g. `(n * n) % n`, `(74 * n) % 74`, `(a * b) % b`,
`(n ^ 2) % n` — closes Pass v10 L2 `J4_mul_mod_self` and `J5_mod_74` for arbitrary symbolic or large moduli!). -/
partial def hasFactorMod (localMods : Array Name) (lhs rhs : Expr) (fuel : Nat := 12) : MetaM Bool := do
  if fuel = 0 then return false
  let l0 := (← unfoldLocalHead localMods lhs).consumeMData
  let eqSame ← try withTransparency .default (withNewMCtxDepth (isDefEq l0 rhs)) catch _ => pure false
  if eqSame then return true
  if l0.isAppOfArity ``Int.ofNat 1 then
    if ← hasFactorMod localMods l0.appArg! rhs (fuel - 1) then return true
  if l0.isAppOf ``Neg.neg && l0.getAppNumArgs >= 3 then
    if ← hasFactorMod localMods l0.getAppArgs[2]! rhs (fuel - 1) then return true
  if l0.isAppOfArity ``Int.neg 1 then
    if ← hasFactorMod localMods l0.appArg! rhs (fuel - 1) then return true
  let mulP? : Option (Expr × Expr) :=
    if l0.isAppOf ``HMul.hMul && l0.getAppNumArgs >= 6 then let a := l0.getAppArgs; some (a[4]!, a[5]!)
    else if l0.isAppOf ``Mul.mul && l0.getAppNumArgs >= 4 then let a := l0.getAppArgs; some (a[2]!, a[3]!)
    else if (l0.isAppOf ``Nat.mul || l0.isAppOf ``Int.mul) && l0.getAppNumArgs >= 2 then let a := l0.getAppArgs; some (a[0]!, a[1]!)
    else none
  if let some (a, b) := mulP? then
    if ← hasFactorMod localMods a rhs (fuel - 1) then return true
    if ← hasFactorMod localMods b rhs (fuel - 1) then return true
  let addSubP? : Option (Expr × Expr) :=
    if (l0.isAppOf ``HAdd.hAdd || l0.isAppOf ``HSub.hSub) && l0.getAppNumArgs >= 6 then let a := l0.getAppArgs; some (a[4]!, a[5]!)
    else if (l0.isAppOf ``Add.add || l0.isAppOf ``Sub.sub) && l0.getAppNumArgs >= 4 then let a := l0.getAppArgs; some (a[2]!, a[3]!)
    else if (l0.isAppOf ``Nat.add || l0.isAppOf ``Int.add || l0.isAppOf ``Int.sub) && l0.getAppNumArgs >= 2 then let a := l0.getAppArgs; some (a[0]!, a[1]!)
    else none
  if let some (a, b) := addSubP? then
    if (← hasFactorMod localMods a rhs (fuel - 1)) && (← hasFactorMod localMods b rhs (fuel - 1)) then
      return true
  let powP? : Option (Expr × Expr) :=
    if l0.isAppOf ``HPow.hPow && l0.getAppNumArgs >= 6 then let a := l0.getAppArgs; some (a[4]!, a[5]!)
    else if l0.isAppOf ``Pow.pow && l0.getAppNumArgs >= 4 then let a := l0.getAppArgs; some (a[2]!, a[3]!)
    else if l0.isAppOf ``Nat.pow && l0.getAppNumArgs >= 2 then let a := l0.getAppArgs; some (a[0]!, a[1]!)
    else none
  if let some (base, exp) := powP? then
    if ← isPositiveNatOrIntExpr localMods exp then
      if ← hasFactorMod localMods base rhs (fuel - 1) then return true
  return false

/-- Exact bitwise/ring congruence evaluator modulo `m ∈ {2, 4, 8}` over `Nat` (Pass v13 V13-2):
all supported ops (`+`, `*`, `^k`, `&&&`, `|||`, `^^^`, `<<<k`, `% (c*m)`) are exact homomorphisms mod `2^w`,
so exhaustive evaluation over `{0 .. m-1}^k` mathematically proves `(n &&& (n + 1)) % 2 == 0` with 0 FPs! -/
private inductive BitModExpr
  | lit (v : Nat)
  | var (idx : Nat)
  | add (a b : BitModExpr)
  | mul (a b : BitModExpr)
  | pow (a : BitModExpr) (k : Nat)
  | land (a b : BitModExpr)
  | lor (a b : BitModExpr)
  | lxor (a b : BitModExpr)
  | shl (a : BitModExpr) (k : Nat)

private def evalBitModExpr (e : BitModExpr) (vals : Array Nat) (m : Nat) : Nat :=
  match e with
  | .lit v => v % m
  | .var i => (vals.getD i 0) % m
  | .add a b => (evalBitModExpr a vals m + evalBitModExpr b vals m) % m
  | .mul a b => (evalBitModExpr a vals m * evalBitModExpr b vals m) % m
  | .pow a k => ((evalBitModExpr a vals m) ^ k) % m
  | .land a b => (evalBitModExpr a vals m &&& evalBitModExpr b vals m) % m
  | .lor a b => (evalBitModExpr a vals m ||| evalBitModExpr b vals m) % m
  | .lxor a b => (evalBitModExpr a vals m ^^^ evalBitModExpr b vals m) % m
  | .shl a k => (evalBitModExpr a vals m <<< k) % m

private partial def exprToBitMod (localMods : Array Name) (e : Expr) (atoms : IO.Ref (Array Expr))
    (m : Nat) (fuel : Nat := 16) : MetaM (Option BitModExpr) := do
  if fuel = 0 then return none
  let x := (← unfoldLocalHead localMods e).consumeMData
  match x with
  | .lit (.natVal v) => return some (.lit v)
  | _ => pure ()
  if x.isConstOf ``Nat.zero then return some (.lit 0)
  if x.isAppOf ``OfNat.ofNat && x.getAppNumArgs >= 2 then
    match x.getAppArgs[1]!.consumeMData with
    | .lit (.natVal v) => return some (.lit v)
    | _ => pure ()
  if x.isAppOfArity ``Nat.succ 1 then
    if let some a ← exprToBitMod localMods x.appArg! atoms m (fuel - 1) then
      return some (.add a (.lit 1))
    return none
  let extractBin (hName cName nName : Name) : Option (Expr × Expr) :=
    if x.isAppOf hName && x.getAppNumArgs >= 6 then let a := x.getAppArgs; some (a[4]!, a[5]!)
    else if x.isAppOf cName && x.getAppNumArgs >= 4 then let a := x.getAppArgs; some (a[2]!, a[3]!)
    else if x.isAppOf nName && x.getAppNumArgs >= 2 then let a := x.getAppArgs; some (a[0]!, a[1]!)
    else none
  if let some (a, b) := extractBin ``HAdd.hAdd ``Add.add ``Nat.add then
    if let (some ea, some eb) := (← exprToBitMod localMods a atoms m (fuel - 1), ← exprToBitMod localMods b atoms m (fuel - 1)) then
      return some (.add ea eb)
    return none
  if let some (a, b) := extractBin ``HMul.hMul ``Mul.mul ``Nat.mul then
    if let (some ea, some eb) := (← exprToBitMod localMods a atoms m (fuel - 1), ← exprToBitMod localMods b atoms m (fuel - 1)) then
      return some (.mul ea eb)
    return none
  if let some (a, b) := extractBin ``HAnd.hAnd ``AndOp.and ``Nat.land then
    if let (some ea, some eb) := (← exprToBitMod localMods a atoms m (fuel - 1), ← exprToBitMod localMods b atoms m (fuel - 1)) then
      return some (.land ea eb)
    return none
  if let some (a, b) := extractBin ``HOr.hOr ``OrOp.or ``Nat.lor then
    if let (some ea, some eb) := (← exprToBitMod localMods a atoms m (fuel - 1), ← exprToBitMod localMods b atoms m (fuel - 1)) then
      return some (.lor ea eb)
    return none
  if let some (a, b) := extractBin ``HXor.hXor ``XorOp.xor ``Nat.xor then
    if let (some ea, some eb) := (← exprToBitMod localMods a atoms m (fuel - 1), ← exprToBitMod localMods b atoms m (fuel - 1)) then
      return some (.lxor ea eb)
    return none
  let getConstNat (t : Expr) : MetaM (Option Nat) := do
    let u := (← unfoldLocalHead localMods t).consumeMData
    match u with
    | .lit (.natVal v) => return some v
    | _ =>
      if u.isAppOf ``OfNat.ofNat && u.getAppNumArgs >= 2 then
        match u.getAppArgs[1]!.consumeMData with
        | .lit (.natVal v) => return some v
        | _ => return none
      else return none
  if let some (a, b) := extractBin ``HPow.hPow ``Pow.pow ``Nat.pow then
    if let some k ← getConstNat b then
      if k ≤ 32 then
        if let some ea ← exprToBitMod localMods a atoms m (fuel - 1) then
          return some (.pow ea k)
    return none
  if let some (a, b) := extractBin ``HShiftLeft.hShiftLeft ``ShiftLeft.shiftLeft ``Nat.shiftLeft then
    if let some k ← getConstNat b then
      if k ≤ 16 then
        if let some ea ← exprToBitMod localMods a atoms m (fuel - 1) then
          return some (.shl ea k)
    return none
  if let some (a, b) := extractBin ``HMod.hMod ``Mod.mod ``Nat.mod then
    if let some k ← getConstNat b then
      if Nat.ble 1 k && k % m == 0 then
        return ← exprToBitMod localMods a atoms m (fuel - 1)
    return none
  let idx ← getOrAddAtom atoms x
  return some (.var idx)

private def isNatBitwiseModPow2Zero (localMods : Array Name) (lhs : Expr) (m : Nat) : MetaM Bool := do
  if !(m == 2 || m == 4 || m == 8) then return false
  let maxVars : Nat := if m == 2 then 4 else if m == 4 then 3 else 2
  let atoms ← IO.mkRef #[]
  let some bme ← exprToBitMod localMods lhs atoms m | return false
  let nVars := (← atoms.get).size
  if nVars > maxVars then return false
  let total := m ^ nVars
  for code in [0 : total] do
    let mut vals : Array Nat := Array.mkEmpty nVars
    let mut tmp := code
    for _ in [0 : nVars] do
      vals := vals.push (tmp % m)
      tmp := tmp / m
    if evalBitModExpr bme vals m != 0 then
      return false
  return true

/-- True iff `lhs % rhs = 0` unconditionally via:
(1) exact structural/polynomial divisibility for ANY constant `m > 1` (no `m ≤ 64` cap!) or symbolic factor `rhs`, OR
(2) exact finite-residue check over `{0, ..., m-1}^k` for `2 ≤ m ≤ 64` (including bitwise mod-2^w — Pass v13 V13-2!). -/
def isPolyModZero (localMods : Array Name) (lhs rhs : Expr) : MetaM Bool := do
  try
    if ← hasFactorMod localMods lhs rhs then return true
    let rhsU := (← unfoldLocalHead localMods rhs).consumeMData
    let mOpt : Option Nat :=
      match rhsU with
      | .lit (.natVal v) => some v
      | _ =>
        if rhsU.isAppOf ``OfNat.ofNat && rhsU.getAppNumArgs >= 2 then
          match rhsU.getAppArgs[1]!.consumeMData with
          | .lit (.natVal v) => some v
          | _ => none
        else if rhsU.isAppOfArity ``Int.ofNat 1 then
          match rhsU.appArg!.consumeMData with
          | .lit (.natVal v) => some v
          | _ => none
        else none
    let some m := mOpt | return false
    if m ≤ 1 then return false
    let lty ← withTransparency .default (whnf (← inferType lhs))
    let isNatDom := lty.isConstOf ``Nat
    if !(isNatDom || lty.isConstOf ``Int) then return false
    if isNatDom && (m == 2 || m == 4 || m == 8) then
      if ← isNatBitwiseModPow2Zero localMods lhs m then
        return true
    let atoms ← IO.mkRef #[]
    if let some pl ← exprToPoly localMods lhs atoms isNatDom then
      let mInt : Int := Int.ofNat m
      if pl.all (fun (_, c) => c % mInt == 0) then
        return true
      if m ≤ 1000000000 then
        return isPolyAlwaysZeroMod pl m
    return false
  catch _ =>
    return false

/-- True iff `e : Int` evaluates to a strictly negative integer for ALL assignments of free variables
via exact Cauchy-box positivity on `-e` (closes V7-MED-1, Pass v8 H2 `-(1 : ℤ) - (n : ℤ)`, AND Pass v9 H1
`E13e`: `-(n * n - n + 1)`!). -/
def isPolyAlwaysNegInt (localMods : Array Name) (e : Expr) : MetaM Bool := do
  try
    let ty ← withTransparency .default (whnf (← inferType e))
    if !ty.isConstOf ``Int then return false
    let atoms ← IO.mkRef #[]
    if let some p ← exprToPoly localMods e atoms false then
      let atomArr ← atoms.get
      let mut isNonNeg : Array Bool := #[]
      for a in atomArr do
        let nn ← try
            let aty ← withTransparency .default (whnf (← inferType a))
            pure (aty.isConstOf ``Nat)
          catch _ => pure false
        isNonNeg := isNonNeg.push nn
      return isPolyAlwaysPos (polyNeg p) isNonNeg
    return false
  catch _ =>
    return false

/-- True iff `e` is a provably negative integer (`Int.negSucc _`, `-(k)` for positive `k`,
`(n : ℤ) - ((n : ℤ) + 1)`, or always-negative polynomial `-(1 : ℤ) - (n : ℤ)` — closes V7-MED-1 & Pass v8 H2!). -/
partial def isNegativeIntExpr (localMods : Array Name) (e : Expr) (fuel : Nat := 12) : MetaM Bool := do
  if fuel = 0 then return false
  let e0 := (← unfoldLocalHead localMods e).consumeMData
  let checkNode (x : Expr) : MetaM Bool := do
    if x.isAppOfArity ``Int.negSucc 1 then return true
    if x.isAppOf ``Neg.neg && x.getAppNumArgs >= 3 then
      if ← isPositiveNatOrIntExpr localMods x.getAppArgs[2]! (fuel - 1) then return true
    if x.isAppOfArity ``Int.neg 1 then
      if ← isPositiveNatOrIntExpr localMods x.appArg! (fuel - 1) then return true
    return false
  if ← checkNode e0 then return true
  if ← isPolyAlwaysNegInt localMods e0 then return true
  let w := (← withTransparency .default (whnf e0)).consumeMData
  if w != e0 then
    if ← checkNode w then return true
    if ← isPolyAlwaysNegInt localMods w then return true
  return false

/-- True iff `lhs ≤ rhs` syntactically on `Nat` (catches `n - (n + 1)`, `n - (n + k + 1)`, `0 - k`). -/
partial def natLeSyntactic (localMods : Array Name) (lhs rhs : Expr) (fuel : Nat := 10) : MetaM Bool := do
  if fuel = 0 then return false
  let eqSame ← try withTransparency .default (withNewMCtxDepth (isDefEq lhs rhs)) catch _ => pure false
  if eqSame then return true
  let r0 := (← unfoldLocalHead localMods rhs).consumeMData
  if r0.isAppOfArity ``Nat.succ 1 then
    if ← natLeSyntactic localMods lhs r0.appArg! (fuel - 1) then return true
  let addPair? : Option (Expr × Expr) :=
    if r0.isAppOf ``HAdd.hAdd && r0.getAppNumArgs >= 6 then
      let a := r0.getAppArgs; some (a[4]!, a[5]!)
    else if r0.isAppOf ``Add.add && r0.getAppNumArgs >= 4 then
      let a := r0.getAppArgs; some (a[2]!, a[3]!)
    else if r0.isAppOf ``Nat.add && r0.getAppNumArgs >= 2 then
      let a := r0.getAppArgs; some (a[0]!, a[1]!)
    else none
  if let some (a, b) := addPair? then
    if ← natLeSyntactic localMods lhs a (fuel - 1) then return true
    if ← natLeSyntactic localMods lhs b (fuel - 1) then return true
  return false

/-- Lazily-loaded, strictly isolated `Init`-only stdlib environment (`loadExts := true` ONLY on Lean's
trusted `Init` module, NEVER on any untrusted user module, which stays strictly `trustLevel := 0, loadExts := false`!).
Used solely to run kernel-verified `Lean.Elab.Tactic.Omega.omega` probes for `V6-CRIT-3` and `V6-MED-1`. -/
unsafe def loadTrustedInitEnvImpl : IO Environment := do
  Lean.enableInitializersExecution
  importModules #[{ module := `Init.Omega }] {} (trustLevel := 0) (loadExts := true)

@[implemented_by loadTrustedInitEnvImpl]
opaque loadTrustedInitEnv : IO Environment

initialize trustedInitEnvCache : IO.Ref (Option Environment) ← IO.mkRef none

/-- Ground-truth compiler-generated matcher map (`Name → MatcherInfo`) extracted directly from `.olean`
`ModuleData.entries` under `Lean.Meta.Match.Extension.extension.name` with ZERO initializer execution
(`trustLevel := 0, loadExts := false`), eliminating all user-defined `.match_N` name/shape spoofing and
providing exact `getFirstAltPos` / `altNumParams` arity bounds (Wave 1 CRITICAL-1 + Round-3 NEW-HIGH-1). -/
initialize gVerifiedLocalMatchersRef : IO.Ref (NameMap Lean.Meta.Match.MatcherInfo) ← IO.mkRef {}

unsafe def extractMatchExtEntriesImpl (ents : Array EnvExtensionEntry) : Array (Name × Lean.Meta.Match.MatcherInfo) :=
  ents.map (fun e => let entry : Lean.Meta.Match.Extension.Entry := unsafeCast e; (entry.name, entry.info))

@[implemented_by extractMatchExtEntriesImpl]
opaque extractMatchExtEntries (ents : Array EnvExtensionEntry) : Array (Name × Lean.Meta.Match.MatcherInfo)

def getTrustedInitEnv : IO Environment := do
  if let some e ← trustedInitEnvCache.get then
    return e
  let e ← loadTrustedInitEnv
  trustedInitEnvCache.set (some e)
  return e

/-- Return `true` iff every constant referenced by `e` exists in `env`. -/
def allConstsInEnv (env : Environment) (e : Expr) : Bool :=
  e.getUsedConstants.all (fun c => env.contains c)

/-- Recursively unfold local `def`/`abbrev` constants inside an arithmetic term (bounded fuel)
so `tryOmegaUncondEqZero` catches `def z (n : Nat) := 2 * n - (n + n); 1 / z n = 0`! -/
partial def unfoldLocalArith (localMods : Array Name) (e : Expr) (fuel : Nat := 8) : MetaM Expr := do
  if fuel = 0 then return e
  let e0 := (← unfoldLocalHead localMods e).consumeMData
  match e0 with
  | .app f a =>
    let f' ← unfoldLocalArith localMods f (fuel - 1)
    let a' ← unfoldLocalArith localMods a (fuel - 1)
    let app' := mkApp f' a'
    if f'.isLambda then unfoldLocalArith localMods app'.headBeta (fuel - 1)
    else return app'
  | .letE _ _ v b _ => unfoldLocalArith localMods (b.instantiate1 v) (fuel - 1)
  | _ => return e0

/-- Fast syntactic filter: only invoke `omega` to check unconditional `e = 0` when `e` is a
compound expression that could plausibly cancel to 0 (mentions subtraction, negation, modulo,
division, `ite`/`dite`/`cond`, or a zero literal), NEVER on bare variables or positive literals! -/
def exprMayCancelToZero (e : Expr) : Bool :=
  let e0 := e.consumeMData
  if e0.isFVar || e0.isLit || e0.isBVar || e0.isSort || e0.isConst then false
  else
    let cs := e0.getUsedConstants
    cs.any fun c =>
      c == ``HSub.hSub || c == ``Sub.sub || c == ``Nat.sub || c == ``Int.sub ||
      c == ``Neg.neg || c == ``Int.neg || c == ``Int.negSucc ||
      c == ``HMod.hMod || c == ``Mod.mod || c == ``Nat.mod || c == ``Int.emod ||
      c == ``Int.tmod || c == ``Int.fmod || c == `Int.mod ||
      c == ``HDiv.hDiv || c == ``Div.div || c == ``Nat.div || c == ``Int.ediv ||
      c == ``Int.tdiv || c == ``Int.fdiv || c == `Int.div ||
      c == ``HAnd.hAnd || c == ``AndOp.and || c == ``Nat.land ||
      c == ``HShiftLeft.hShiftLeft || c == ``ShiftLeft.shiftLeft || c == ``Nat.shiftLeft ||
      c == ``HShiftRight.hShiftRight || c == ``ShiftRight.shiftRight || c == ``Nat.shiftRight ||
      c == ``ite || c == ``dite || c == ``cond

/-- Unconditional kernel-verified `omega` check for `e = 0` on `Nat`/`Int` inside the isolated
trusted `Init.Omega` environment (strips ALL `Prop` hypotheses before `falseOrByContra`, so it ONLY
succeeds when `e = 0` holds identically for ALL values of free variables, e.g. `(n + 1) - (n + 2) = 0`,
`2 * n - (n + n) = 0`, or local-def-wrapped `z n = 0` — closes V6-MED-1 with ZERO false positives!). -/
def tryOmegaUncondEqZero (localMods : Array Name) (e : Expr) (omegaBudget : IO.Ref Nat) : MetaM Bool := do
  if e.hasLooseBVars then return false
  let rem ← omegaBudget.get
  if rem == 0 then return false
  try
    let eu ← unfoldLocalArith localMods e
    if !exprMayCancelToZero eu then return false
    if ← isPositiveNatOrIntExpr localMods eu then return false
    if ← isNegativeIntExpr localMods eu then return false
    let ty ← withTransparency .default (whnf (← inferType eu))
    let zeroExpr? : Option Expr :=
      if ty.isConstOf ``Nat then some (mkNatLit 0)
      else if ty.isConstOf ``Int then some (mkApp (mkConst ``Int.ofNat) (mkNatLit 0))
      else none
    let some zExpr := zeroExpr? | return false
    omegaBudget.set (rem - 1)
    let initEnv ← getTrustedInitEnv
    if !allConstsInEnv initEnv eu then return false
    let curLctx ← getLCtx
    let mut dataLctx : LocalContext := {}
    let mut keepFVars : Array FVarId := #[]
    for decl in curLctx do
      let isP ← try isProp decl.type catch _ => pure true
      if !isP && allConstsInEnv initEnv decl.type then
        dataLctx := dataLctx.addDecl decl
        keepFVars := keepFVars.push decl.fvarId
    if (Lean.collectFVars {} eu).fvarIds.any (!keepFVars.contains ·) then return false
    let target ← mkEq eu zExpr
    let probeAct : MetaM Bool :=
      withLCtx dataLctx #[] do
        let mvar ← mkFreshExprMVar (some target)
        try
          if let some mvar' ← mvar.mvarId!.falseOrByContra then
            mvar'.withContext do
              let mut facts : List Expr := []
              for decl in ← getLCtx do
                if !decl.isImplementationDetail then
                  if (← try isProp decl.type catch _ => pure false) then
                    facts := facts ++ [mkFVar decl.fvarId]
              Lean.Elab.Tactic.Omega.omega facts mvar'
        catch _ =>
          return false
        if !(← mvar.mvarId!.isAssigned) then return false
        let prf ← instantiateMVars mvar
        Meta.check prf
        return true
    let (ok, _) ← probeAct.run' |>.toIO
      { fileName := "<PlumbInspect-Omega>", fileMap := default, maxHeartbeats := 1000000 }
      { env := initEnv }
    return ok
  catch _ =>
    return false

/-- T2-20261205-CRIT-4 + T2-20261205R2-CRIT-3: Kernel-verified isolated `Init` contradiction probe
(`omega`, `subst` + `contradiction { useDecide := true }` for `Bool`/`Option`/inductive constructor
disjointness, and bounded finite-domain `cases` on `Bool`/`Unit`). Every `true` result is kernel
type-checked via `Meta.check` in isolated `Init.Omega` (0 false positives!). -/
partial def closeInitFalseGoal (g : MVarId) (splitFuel : Nat) : MetaM Bool := do
  g.withContext do
    let mut facts : List Expr := []
    for decl in ← getLCtx do
      if !decl.isImplementationDetail then
        if (← try isProp decl.type catch _ => pure false) then
          facts := facts ++ [mkFVar decl.fvarId]
    let okOmega ← try
        Lean.Elab.Tactic.Omega.omega facts g
        g.isAssigned
      catch _ => pure false
    if okOmega then return true
    -- Substitute local FVar equalities (`b = true`, `o = none`, `x = y`) before `contradictionCore { useDecide := true }`
    let mut curG := g
    for _ in [0:6] do
      let next? ← curG.withContext do
        for decl in ← getLCtx do
          if !decl.isImplementationDetail then
            let ty ← try whnf decl.type catch _ => pure decl.type
            if ty.isAppOfArity ``Eq 3 then
              let lhs := ty.getAppArgs[1]!.consumeMData
              let rhs := ty.getAppArgs[2]!.consumeMData
              if lhs.isFVar || rhs.isFVar then
                if let some g' ← try pure (some (← Lean.Meta.subst curG decl.fvarId)) catch _ => pure none then
                  return some g'
        return none
      match next? with
      | some g' => curG := g'
      | none => break
    let okContra ← try
        curG.contradictionCore { useDecide := true }
      catch _ => pure false
    if okContra then return true
    -- Bounded case-split on finite-domain data variables (`Bool`, `Unit`, `PUnit`) so `(b = true) ∨ (b = false)` is detected!
    if splitFuel > 0 then
      let splitCand? ← curG.withContext do
        for decl in ← getLCtx do
          if !decl.isImplementationDetail then
            let dty ← try whnf decl.type catch _ => pure decl.type
            if dty.isConstOf ``Bool || dty.isConstOf ``Unit || dty.isConstOf ``PUnit then
              return some decl.fvarId
        return none
      if let some fv := splitCand? then
        let subgoals? ← try pure (some (← curG.cases fv)) catch _ => pure none
        if let some subgoals := subgoals? then
          let mut allClosed := true
          for sg in subgoals do
            if !(← closeInitFalseGoal sg.mvarId (splitFuel - 1)) then
              allClosed := false
              break
          if allClosed then return true
    return false

def tryOmegaProveFalse (localMods : Array Name) (assumptions : Array Expr) : MetaM Bool := do
  if assumptions.isEmpty then return false
  try
    let initEnv ← getTrustedInitEnv
    let mut uAssumps : Array Expr := #[]
    for a in assumptions do
      let au ← unfoldLocalHead localMods a
      if au.hasLooseBVars || !allConstsInEnv initEnv au then
        continue
      uAssumps := uAssumps.push au
    if uAssumps.isEmpty then return false
    let curLctx ← getLCtx
    let mut dataLctx : LocalContext := {}
    let mut keepFVars : Array FVarId := #[]
    for decl in curLctx do
      if !decl.isImplementationDetail then
        let isP ← try isProp decl.type catch _ => pure true
        if !isP && allConstsInEnv initEnv decl.type then
          dataLctx := dataLctx.addDecl decl
          keepFVars := keepFVars.push decl.fvarId
    let mut validAssumps : Array Expr := #[]
    for au in uAssumps do
      if !(Lean.collectFVars {} au).fvarIds.any (!keepFVars.contains ·) then
        validAssumps := validAssumps.push au
    if validAssumps.isEmpty then return false
    let mut goalTy := mkConst ``False
    for au in validAssumps.reverse do
      goalTy := mkForall `_ .default au goalTy
    let probeAct : MetaM Bool :=
      withLCtx dataLctx #[] do
        let mvar ← mkFreshExprMVar (some goalTy)
        let closed ← try
            let (_, mvar') ← mvar.mvarId!.intros
            closeInitFalseGoal mvar' 2
          catch _ => pure false
        if !closed || !(← mvar.mvarId!.isAssigned) then return false
        let prf ← instantiateMVars mvar
        Meta.check prf
        return true
    let (ok, _) ← probeAct.run' |>.toIO
      { fileName := "<PlumbInspect-InitVac>", fileMap := default, maxHeartbeats := 1000000 }
      { env := initEnv }
    return ok
  catch _ =>
    return false

/-- Sound Nat literal evaluator supporting `0`, `Nat.succ`, `OfNat.ofNat`, `b ^ k`, and `a <<< k` (arbitrary precision up to `k <= 256`). -/
private partial def getNatLitOptTop (localMods : Array Name) (ex : Expr) (f2 : Nat := 8) : MetaM (Option Nat) := do
  if f2 == 0 then return none
  let xu := (← unfoldLocalHead localMods ex).consumeMData
  match xu with
  | .lit (.natVal v) => return some v
  | _ =>
    if xu.isConstOf ``Nat.zero || xu.isConstOf ``Zero.zero || xu.isAppOf ``Zero.zero then return some 0
    if xu.isAppOf ``OfNat.ofNat && xu.getAppNumArgs >= 2 then
      return ← getNatLitOptTop localMods xu.getAppArgs[1]! (f2 - 1)
    if xu.isAppOfArity ``Nat.succ 1 then
      if let some v ← getNatLitOptTop localMods xu.appArg! (f2 - 1) then return some (v + 1)
    if xu.isAppOf ``HPow.hPow && xu.getAppNumArgs >= 6 then
      let a := xu.getAppArgs
      if let (some b, some k) := (← getNatLitOptTop localMods a[4]! (f2 - 1), ← getNatLitOptTop localMods a[5]! (f2 - 1)) then
        if b <= 16 && k <= 256 then return some (b ^ k)
    if xu.isAppOf ``Nat.pow && xu.getAppNumArgs >= 2 then
      let a := xu.getAppArgs
      if let (some b, some k) := (← getNatLitOptTop localMods a[0]! (f2 - 1), ← getNatLitOptTop localMods a[1]! (f2 - 1)) then
        if b <= 16 && k <= 256 then return some (b ^ k)
    let shlP? : Option (Expr × Expr) :=
      if xu.isAppOf ``HShiftLeft.hShiftLeft && xu.getAppNumArgs >= 6 then let a := xu.getAppArgs; some (a[4]!, a[5]!)
      else if xu.isAppOf ``ShiftLeft.shiftLeft && xu.getAppNumArgs >= 4 then let a := xu.getAppArgs; some (a[2]!, a[3]!)
      else if xu.isAppOf ``Nat.shiftLeft && xu.getAppNumArgs >= 2 then let a := xu.getAppArgs; some (a[0]!, a[1]!)
      else none
    if let some (sa, sb) := shlP? then
      if let (some a, some k) := (← getNatLitOptTop localMods sa (f2 - 1), ← getNatLitOptTop localMods sb (f2 - 1)) then
        if a <= (1 <<< 128) && k <= 256 then return some (a <<< k)
    return none

/-- Sound constant lower bound on a `Nat` expression (capped at 65536). -/
private partial def natConstLowerBoundTop (localMods : Array Name) (ex : Expr) (f2 : Nat := 8) : MetaM Nat := do
  if f2 == 0 then return 0
  if let some v ← getNatLitOptTop localMods ex f2 then return min 65536 v
  let xu := (← unfoldLocalHead localMods ex).consumeMData
  if xu.isAppOfArity ``Nat.succ 1 then
    return min 65536 (1 + (← natConstLowerBoundTop localMods xu.appArg! (f2 - 1)))
  if xu.isAppOf ``HAdd.hAdd && xu.getAppNumArgs >= 6 then
    let a := xu.getAppArgs
    return min 65536 ((← natConstLowerBoundTop localMods a[4]! (f2 - 1)) + (← natConstLowerBoundTop localMods a[5]! (f2 - 1)))
  if xu.isAppOf ``Nat.add && xu.getAppNumArgs >= 2 then
    let a := xu.getAppArgs
    return min 65536 ((← natConstLowerBoundTop localMods a[0]! (f2 - 1)) + (← natConstLowerBoundTop localMods a[1]! (f2 - 1)))
  if xu.isAppOf ``HMul.hMul && xu.getAppNumArgs >= 6 then
    let a := xu.getAppArgs
    return min 65536 ((← natConstLowerBoundTop localMods a[4]! (f2 - 1)) * (← natConstLowerBoundTop localMods a[5]! (f2 - 1)))
  if xu.isAppOf ``Nat.mul && xu.getAppNumArgs >= 2 then
    let a := xu.getAppArgs
    return min 65536 ((← natConstLowerBoundTop localMods a[0]! (f2 - 1)) * (← natConstLowerBoundTop localMods a[1]! (f2 - 1)))
  if ← isPositiveNatOrIntExpr localMods xu then return 1
  return 0

/-- Sound lower bound on the 2-adic valuation `v_2(ex)` (i.e. `2^k | ex` unconditionally for all assignments), capped at `cap`
(closes Pass v16 S1-N4 `BitVec.ofNat 8 (256 * n)` and arbitrary-width `2^w` divisibility!). -/
private partial def natTwoAdicValMin (localMods : Array Name) (ex : Expr) (cap : Nat := 256) (f2 : Nat := 10) : MetaM Nat := do
  if f2 == 0 || cap == 0 then return 0
  let xu := (← unfoldLocalHead localMods ex).consumeMData
  if let some v ← getNatLitOptTop localMods xu 6 then
    if v == 0 then return cap
    let mut tmp := v
    let mut k := 0
    while k < cap && tmp % 2 == 0 do
      tmp := tmp / 2
      k := k + 1
    return k
  let mulP? : Option (Expr × Expr) :=
    if xu.isAppOf ``HMul.hMul && xu.getAppNumArgs >= 6 then let a := xu.getAppArgs; some (a[4]!, a[5]!)
    else if xu.isAppOf ``Mul.mul && xu.getAppNumArgs >= 4 then let a := xu.getAppArgs; some (a[2]!, a[3]!)
    else if xu.isAppOf ``Nat.mul && xu.getAppNumArgs >= 2 then let a := xu.getAppArgs; some (a[0]!, a[1]!)
    else none
  if let some (a, b) := mulP? then
    let ka ← natTwoAdicValMin localMods a cap (f2 - 1)
    let kb ← natTwoAdicValMin localMods b cap (f2 - 1)
    return min cap (ka + kb)
  let addSubP? : Option (Expr × Expr) :=
    if (xu.isAppOf ``HAdd.hAdd || xu.isAppOf ``HSub.hSub) && xu.getAppNumArgs >= 6 then let a := xu.getAppArgs; some (a[4]!, a[5]!)
    else if (xu.isAppOf ``Add.add || xu.isAppOf ``Sub.sub) && xu.getAppNumArgs >= 4 then let a := xu.getAppArgs; some (a[2]!, a[3]!)
    else if (xu.isAppOf ``Nat.add || xu.isAppOf ``Nat.sub) && xu.getAppNumArgs >= 2 then let a := xu.getAppArgs; some (a[0]!, a[1]!)
    else none
  if let some (a, b) := addSubP? then
    let ka ← natTwoAdicValMin localMods a cap (f2 - 1)
    if ka == 0 then return 0
    let kb ← natTwoAdicValMin localMods b cap (f2 - 1)
    return min ka kb
  let shlP? : Option (Expr × Expr) :=
    if xu.isAppOf ``HShiftLeft.hShiftLeft && xu.getAppNumArgs >= 6 then let a := xu.getAppArgs; some (a[4]!, a[5]!)
    else if xu.isAppOf ``ShiftLeft.shiftLeft && xu.getAppNumArgs >= 4 then let a := xu.getAppArgs; some (a[2]!, a[3]!)
    else if xu.isAppOf ``Nat.shiftLeft && xu.getAppNumArgs >= 2 then let a := xu.getAppArgs; some (a[0]!, a[1]!)
    else none
  if let some (a, b) := shlP? then
    let ka ← natTwoAdicValMin localMods a cap (f2 - 1)
    let kb ← natConstLowerBoundTop localMods b 6
    return min cap (ka + kb)
  let powP? : Option (Expr × Expr) :=
    if xu.isAppOf ``HPow.hPow && xu.getAppNumArgs >= 6 then let a := xu.getAppArgs; some (a[4]!, a[5]!)
    else if xu.isAppOf ``Pow.pow && xu.getAppNumArgs >= 4 then let a := xu.getAppArgs; some (a[2]!, a[3]!)
    else if xu.isAppOf ``Nat.pow && xu.getAppNumArgs >= 2 then let a := xu.getAppArgs; some (a[0]!, a[1]!)
    else none
  if let some (a, b) := powP? then
    let ka ← natTwoAdicValMin localMods a cap (f2 - 1)
    if ka >= 1 then
      let ke ← natConstLowerBoundTop localMods b 6
      return min cap (ka * ke)
  let andP? : Option (Expr × Expr) :=
    if xu.isAppOf ``HAnd.hAnd && xu.getAppNumArgs >= 6 then let a := xu.getAppArgs; some (a[4]!, a[5]!)
    else if xu.isAppOf ``AndOp.and && xu.getAppNumArgs >= 4 then let a := xu.getAppArgs; some (a[2]!, a[3]!)
    else if xu.isAppOf ``Nat.land && xu.getAppNumArgs >= 2 then let a := xu.getAppArgs; some (a[0]!, a[1]!)
    else none
  if let some (a, b) := andP? then
    let ka ← natTwoAdicValMin localMods a cap (f2 - 1)
    let kb ← natTwoAdicValMin localMods b cap (f2 - 1)
    return max ka kb
  let orXorP? : Option (Expr × Expr) :=
    if (xu.isAppOf ``HOr.hOr || xu.isAppOf ``HXor.hXor) && xu.getAppNumArgs >= 6 then let a := xu.getAppArgs; some (a[4]!, a[5]!)
    else if (xu.isAppOf ``OrOp.or || xu.isAppOf ``XorOp.xor) && xu.getAppNumArgs >= 4 then let a := xu.getAppArgs; some (a[2]!, a[3]!)
    else if (xu.isAppOf ``Nat.lor || xu.isAppOf ``Nat.xor) && xu.getAppNumArgs >= 2 then let a := xu.getAppArgs; some (a[0]!, a[1]!)
    else none
  if let some (a, b) := orXorP? then
    let ka ← natTwoAdicValMin localMods a cap (f2 - 1)
    if ka == 0 then return 0
    let kb ← natTwoAdicValMin localMods b cap (f2 - 1)
    return min ka kb
  return 0

/-- Pass v25 S1-HIGH-3: Soundly checks whether two expressions are provably equal (including `x - x == 0`,
`x ^^^ x == 0`, syntactically/defEq identical terms, or algebraically identical integer/Nat polynomials). -/
private def isSimpleZeroTerm (localMods : Array Name) (e : Expr) : MetaM Bool := do
  let u := (← unfoldLocalHead localMods e).consumeMData
  if u.isConstOf ``Nat.zero || u.isAppOf ``Zero.zero || u.isConstOf ``Zero.zero || u == .lit (.natVal 0) then
    return true
  if u.isAppOf ``OfNat.ofNat && u.getAppNumArgs >= 2 then
    let nArg := u.getAppArgs[1]!.consumeMData
    if nArg == .lit (.natVal 0) || nArg.isConstOf ``Nat.zero then return true
  if u.isAppOf ``Int.ofNat && u.getAppNumArgs >= 1 then
    let nArg := u.getAppArgs[0]!.consumeMData
    if nArg == .lit (.natVal 0) || nArg.isConstOf ``Nat.zero then return true
  let subPair? : Option (Expr × Expr) :=
    if u.isAppOf ``HSub.hSub && u.getAppNumArgs >= 6 then some (u.getAppArgs[4]!, u.getAppArgs[5]!)
    else if u.isAppOf ``Sub.sub && u.getAppNumArgs >= 4 then some (u.getAppArgs[2]!, u.getAppArgs[3]!)
    else if (u.isAppOf ``Nat.sub || u.isAppOf ``Int.sub) && u.getAppNumArgs >= 2 then some (u.getAppArgs[0]!, u.getAppArgs[1]!)
    else if u.isAppOf ``HXor.hXor && u.getAppNumArgs >= 6 then some (u.getAppArgs[4]!, u.getAppArgs[5]!)
    else if u.isAppOf ``XorOp.xor && u.getAppNumArgs >= 4 then some (u.getAppArgs[2]!, u.getAppArgs[3]!)
    else if u.isAppOf ``Nat.xor && u.getAppNumArgs >= 2 then some (u.getAppArgs[0]!, u.getAppArgs[1]!)
    else none
  if let some (l, r) := subPair? then
    let lu := (← unfoldLocalHead localMods l).consumeMData
    let ru := (← unfoldLocalHead localMods r).consumeMData
    if lu == ru then return true
    if ← (try isDefEq lu ru catch _ => pure false) then return true
  return false

private def areProvablyEqualTerms (localMods : Array Name) (a b : Expr) : MetaM Bool := do
  let au := (← unfoldLocalHead localMods a).consumeMData
  let bu := (← unfoldLocalHead localMods b).consumeMData
  if au == bu then return true
  if ← (try isDefEq au bu catch _ => pure false) then return true
  if (← isSimpleZeroTerm localMods au) && (← isSimpleZeroTerm localMods bu) then return true
  return false

/-- Pass v26 S1-HIGH-1: Sound strict-inequality check `lhs < rhs` for `Nat` and `Int` expressions
(via `isNatPolyLt` for `Nat` and exact constant polynomial shift `rhs - lhs = c > 0` for `Nat`/`Int`). -/
private def isStrictLtNatOrInt (localMods : Array Name) (lhs rhs : Expr) : MetaM Bool := do
  let tyKind : Nat ← try
      let ty ← withTransparency .default (whnf (← inferType lhs))
      if ty.isConstOf ``Nat then pure 1
      else if ty.isConstOf ``Int then pure 2
      else pure 0
    catch _ => pure 0
  if tyKind == 0 then return false
  if tyKind == 1 then
    if ← isNatPolyLt localMods lhs rhs then return true
  try
    let atoms ← IO.mkRef #[]
    if let (some pl, some pr) := (← exprToPoly localMods lhs atoms false, ← exprToPoly localMods rhs atoms false) then
      match polySub pr pl with
      | [([], c)] => if c > 0 then return true
      | _ => pure ()
  catch _ => pure ()
  return false

/-- Pass v25 + v26 S1-HIGH-1: Soundly checks whether a `Bool` expression `body` evaluates unconditionally to `want`
(`false` or `true`), catching reflexive `x != x`, `!(x == x)`, `x - x != 0`, `x < x`, `x > x`, `x < 0` on `Nat`,
and strict `Nat`/`Int` polynomial inequalities (`x + 1 == x`, `x + 1 < x`, `x + 1 ≤ x`, etc.)! -/
private partial def isConstBoolExpr (localMods : Array Name) (body : Expr) (want : Bool) (f2 : Nat := 8) : MetaM Bool := do
  if f2 == 0 then return false
  let bu := (← unfoldLocalHead localMods body).consumeMData
  if want && bu.isConstOf ``Bool.true then return true
  if !want && bu.isConstOf ``Bool.false then return true
  if (bu.isAppOf ``Bool.not || bu.isAppOf ``not) && bu.getAppNumArgs >= 1 then
    return ← isConstBoolExpr localMods bu.getAppArgs[bu.getAppNumArgs - 1]! (!want) (f2 - 1)
  if (bu.isAppOf ``Bool.and || bu.isAppOf ``and) && bu.getAppNumArgs >= 2 then
    let args := bu.getAppArgs
    let a := args[args.size - 2]!
    let b := args[args.size - 1]!
    if !want then
      if (← isConstBoolExpr localMods a false (f2 - 1)) || (← isConstBoolExpr localMods b false (f2 - 1)) then
        return true
    else
      if (← isConstBoolExpr localMods a true (f2 - 1)) && (← isConstBoolExpr localMods b true (f2 - 1)) then
        return true
  if (bu.isAppOf ``Bool.or || bu.isAppOf ``or) && bu.getAppNumArgs >= 2 then
    let args := bu.getAppArgs
    let a := args[args.size - 2]!
    let b := args[args.size - 1]!
    if want then
      if (← isConstBoolExpr localMods a true (f2 - 1)) || (← isConstBoolExpr localMods b true (f2 - 1)) then
        return true
    else
      if (← isConstBoolExpr localMods a false (f2 - 1)) && (← isConstBoolExpr localMods b false (f2 - 1)) then
        return true
  if bu.isAppOf ``bne && bu.getAppNumArgs >= 4 then
    let a := bu.getAppArgs[bu.getAppNumArgs - 2]!
    let b := bu.getAppArgs[bu.getAppNumArgs - 1]!
    if !want && (← areProvablyEqualTerms localMods a b) then return true
    if want && ((← isStrictLtNatOrInt localMods a b) || (← isStrictLtNatOrInt localMods b a)) then return true
  if (bu.isAppOf ``BEq.beq && bu.getAppNumArgs >= 4) ||
     ((bu.isAppOf ``Nat.beq || bu.isAppOf `Int.beq || bu.isAppOf `Bool.beq) && bu.getAppNumArgs >= 2) then
    let a := bu.getAppArgs[bu.getAppNumArgs - 2]!
    let b := bu.getAppArgs[bu.getAppNumArgs - 1]!
    if want && (← areProvablyEqualTerms localMods a b) then return true
    if !want && ((← isStrictLtNatOrInt localMods a b) || (← isStrictLtNatOrInt localMods b a)) then return true
  if (bu.isAppOf ``Nat.blt || bu.isAppOf `Int.blt) && bu.getAppNumArgs >= 2 then
    let a := bu.getAppArgs[bu.getAppNumArgs - 2]!
    let b := bu.getAppArgs[bu.getAppNumArgs - 1]!
    if !want then
      if (← areProvablyEqualTerms localMods a b) then return true
      if bu.isAppOf ``Nat.blt && (← isSimpleZeroTerm localMods b) then return true
      if ← isStrictLtNatOrInt localMods b a then return true
    else
      if ← isStrictLtNatOrInt localMods a b then return true
  if (bu.isAppOf ``Nat.ble || bu.isAppOf `Int.ble) && bu.getAppNumArgs >= 2 then
    let a := bu.getAppArgs[bu.getAppNumArgs - 2]!
    let b := bu.getAppArgs[bu.getAppNumArgs - 1]!
    if want then
      if (← areProvablyEqualTerms localMods a b) then return true
      if bu.isAppOf ``Nat.ble && (← isSimpleZeroTerm localMods a) then return true
      if ← isStrictLtNatOrInt localMods a b then return true
    else
      if ← isStrictLtNatOrInt localMods b a then return true
  if (bu.isAppOf ``decide || bu.isAppOf ``Decidable.decide) && bu.getAppNumArgs >= 1 then
    let p := (← unfoldLocalHead localMods bu.getAppArgs[0]!).consumeMData
    if !want && p.isConstOf ``False then return true
    if want && p.isConstOf ``True then return true
    if p.isAppOf ``Not && p.getAppNumArgs >= 1 then
      let innerP := p.getAppArgs[0]!.consumeMData
      if want && innerP.isConstOf ``False then return true
      if !want && innerP.isConstOf ``True then return true
      if innerP.isAppOf ``Eq && innerP.getAppNumArgs >= 3 then
        if !want && (← areProvablyEqualTerms localMods innerP.getAppArgs[1]! innerP.getAppArgs[2]!) then return true
        if want && ((← isStrictLtNatOrInt localMods innerP.getAppArgs[1]! innerP.getAppArgs[2]!) ||
                    (← isStrictLtNatOrInt localMods innerP.getAppArgs[2]! innerP.getAppArgs[1]!)) then return true
      if (innerP.isAppOf ``LT.lt && innerP.getAppNumArgs >= 4) || (innerP.isAppOf ``Nat.lt && innerP.getAppNumArgs >= 2) then
        let lhs := innerP.getAppArgs[innerP.getAppNumArgs - 2]!
        let rhs := innerP.getAppArgs[innerP.getAppNumArgs - 1]!
        if want && (← areProvablyEqualTerms localMods lhs rhs) then return true
        if want && (innerP.isAppOf ``Nat.lt || (innerP.isAppOf ``LT.lt && innerP.getAppArgs[0]!.consumeMData.isConstOf ``Nat)) && (← isSimpleZeroTerm localMods rhs) then return true
        if want && (← isStrictLtNatOrInt localMods rhs lhs) then return true
        if !want && (← isStrictLtNatOrInt localMods lhs rhs) then return true
    if p.isAppOf ``Eq && p.getAppNumArgs >= 3 then
      let eqL := p.getAppArgs[1]!
      let eqR := p.getAppArgs[2]!
      if want && (← areProvablyEqualTerms localMods eqL eqR) then return true
      if !want && ((← isStrictLtNatOrInt localMods eqL eqR) ||
                   (← isStrictLtNatOrInt localMods eqR eqL)) then return true
      let eqLu := (← unfoldLocalHead localMods eqL).consumeMData
      let eqRu := (← unfoldLocalHead localMods eqR).consumeMData
      if eqRu.isConstOf ``Bool.true then
        if ← isConstBoolExpr localMods eqL want (f2 - 1) then return true
      if eqRu.isConstOf ``Bool.false then
        if ← isConstBoolExpr localMods eqL (!want) (f2 - 1) then return true
      if eqLu.isConstOf ``Bool.true then
        if ← isConstBoolExpr localMods eqR want (f2 - 1) then return true
      if eqLu.isConstOf ``Bool.false then
        if ← isConstBoolExpr localMods eqR (!want) (f2 - 1) then return true
    if p.isAppOf ``Ne && p.getAppNumArgs >= 3 then
      if !want && (← areProvablyEqualTerms localMods p.getAppArgs[1]! p.getAppArgs[2]!) then return true
      if want && ((← isStrictLtNatOrInt localMods p.getAppArgs[1]! p.getAppArgs[2]!) ||
                  (← isStrictLtNatOrInt localMods p.getAppArgs[2]! p.getAppArgs[1]!)) then return true
    if (p.isAppOf ``LT.lt && p.getAppNumArgs >= 4) || (p.isAppOf ``GT.gt && p.getAppNumArgs >= 4) || (p.isAppOf ``Nat.lt && p.getAppNumArgs >= 2) then
      let lhs := p.getAppArgs[p.getAppNumArgs - 2]!
      let rhs := p.getAppArgs[p.getAppNumArgs - 1]!
      let (smallE, bigE) := if p.isAppOf ``GT.gt then (rhs, lhs) else (lhs, rhs)
      if !want && (← areProvablyEqualTerms localMods smallE bigE) then return true
      let isNatCmp := p.isAppOf ``Nat.lt || ((p.isAppOf ``LT.lt || p.isAppOf ``GT.gt) && p.getAppArgs[0]!.consumeMData.isConstOf ``Nat)
      if !want && isNatCmp && (← isSimpleZeroTerm localMods bigE) then return true
      if !want && (← isStrictLtNatOrInt localMods bigE smallE) then return true
      if want && (← isStrictLtNatOrInt localMods smallE bigE) then return true
    if (p.isAppOf ``LE.le && p.getAppNumArgs >= 4) || (p.isAppOf ``GE.ge && p.getAppNumArgs >= 4) || (p.isAppOf ``Nat.le && p.getAppNumArgs >= 2) then
      let lhs := p.getAppArgs[p.getAppNumArgs - 2]!
      let rhs := p.getAppArgs[p.getAppNumArgs - 1]!
      let (smallE, bigE) := if p.isAppOf ``GE.ge then (rhs, lhs) else (lhs, rhs)
      if want && (← areProvablyEqualTerms localMods smallE bigE) then return true
      if want && (← isStrictLtNatOrInt localMods smallE bigE) then return true
      if !want && (← isStrictLtNatOrInt localMods bigE smallE) then return true
  if !body.hasLooseBVars then
    let bw := (← withTransparency .default (whnf bu)).consumeMData
    if want && bw.isConstOf ``Bool.true then return true
    if !want && bw.isConstOf ``Bool.false then return true
  return false

/-- True iff `fnExpr` is a constant-`false` boolean predicate (`fun _ => false`, `fun x => x != x`, `fun x => x + 1 == x`,
`fun b : Bool => b && !b`, etc.). -/
private partial def isConstFalseBoolFn (localMods : Array Name) (fnExpr : Expr) (f2 : Nat := 8) : MetaM Bool := do
  if f2 == 0 then return false
  let xu := (← unfoldLocalHead localMods fnExpr).consumeMData
  if xu.isAppOf ``Function.const && xu.getAppNumArgs >= 3 then
    let v := (← unfoldLocalHead localMods xu.getAppArgs[2]!).consumeMData
    return v.isConstOf ``Bool.false
  match xu with
  | .lam n d b bi =>
    let dW := (← withTransparency .default (whnf d)).consumeMData
    if dW.isConstOf ``Bool then
      let env ← getEnv
      let lctx ← getLCtx
      let rT := match Lean.Kernel.whnf env lctx (b.instantiate1 (mkConst ``Bool.true)) with
        | .ok e => e.consumeMData.isConstOf ``Bool.false
        | .error _ => false
      let rF := match Lean.Kernel.whnf env lctx (b.instantiate1 (mkConst ``Bool.false)) with
        | .ok e => e.consumeMData.isConstOf ``Bool.false
        | .error _ => false
      if rT && rF then return true
    if b.hasLooseBVars then
      withLocalDecl n bi d fun x => isConstBoolExpr localMods (b.instantiate1 x) false f2
    else
      isConstBoolExpr localMods b false f2
  | _ => return false

/-- Pass v24 + v25: True iff `fnExpr` is a constant-`true` boolean predicate (`fun _ => true`, `fun x => x == x`,
`fun b : Bool => b || !b`, etc.). -/
private partial def isConstTrueBoolFn (localMods : Array Name) (fnExpr : Expr) (f2 : Nat := 8) : MetaM Bool := do
  if f2 == 0 then return false
  let xu := (← unfoldLocalHead localMods fnExpr).consumeMData
  if xu.isAppOf ``Function.const && xu.getAppNumArgs >= 3 then
    let v := (← unfoldLocalHead localMods xu.getAppArgs[2]!).consumeMData
    return v.isConstOf ``Bool.true
  match xu with
  | .lam n d b bi =>
    let dW := (← withTransparency .default (whnf d)).consumeMData
    if dW.isConstOf ``Bool then
      let env ← getEnv
      let lctx ← getLCtx
      let rT := match Lean.Kernel.whnf env lctx (b.instantiate1 (mkConst ``Bool.true)) with
        | .ok e => e.consumeMData.isConstOf ``Bool.true
        | .error _ => false
      let rF := match Lean.Kernel.whnf env lctx (b.instantiate1 (mkConst ``Bool.false)) with
        | .ok e => e.consumeMData.isConstOf ``Bool.true
        | .error _ => false
      if rT && rF then return true
    if b.hasLooseBVars then
      withLocalDecl n bi d fun x => isConstBoolExpr localMods (b.instantiate1 x) true f2
    else
      isConstBoolExpr localMods b true f2
  | _ => return false

/-- Helper: evaluate a `Prop` condition of `ite`/`dite` against `isConstBoolExpr`. -/
private def isConstIteCond (localMods : Array Name) (condProp : Expr) (decInst : Expr) (want : Bool) : MetaM Bool :=
  isConstBoolExpr localMods (mkApp2 (mkConst ``decide) condProp decInst) want

/-- Pass v24 + v26 S1-HIGH-1: True iff `fnExpr` is a constant-`Option.none` function (`fun _ => none`,
`fun x => if x != x then some x else none`, `Function.const _ none`, etc.). -/
private partial def isConstNoneOptionFn (localMods : Array Name) (fnExpr : Expr) (f2 : Nat := 8) : MetaM Bool := do
  if f2 == 0 then return false
  let xu := (← unfoldLocalHead localMods fnExpr).consumeMData
  let rec isNoneBody (body : Expr) (bf : Nat := 8) : MetaM Bool := do
    if bf == 0 then return false
    let bu := (← unfoldLocalHead localMods body).consumeMData
    if bu.isAppOf ``Option.none || bu.isConstOf ``Option.none then return true
    if bu.isAppOf ``ite && bu.getAppNumArgs >= 5 then
      let a := bu.getAppArgs
      if ← isConstIteCond localMods a[1]! a[2]! false then return ← isNoneBody a[4]! (bf - 1)
      if ← isConstIteCond localMods a[1]! a[2]! true then return ← isNoneBody a[3]! (bf - 1)
      if (← isNoneBody a[3]! (bf - 1)) && (← isNoneBody a[4]! (bf - 1)) then return true
    if bu.isAppOf ``dite && bu.getAppNumArgs >= 5 then
      let a := bu.getAppArgs
      if ← isConstIteCond localMods a[1]! a[2]! false then
        match (← unfoldLocalHead localMods a[4]!).consumeMData with
        | .lam n d b bi => return ← withLocalDecl n bi d fun h => isNoneBody (b.instantiate1 h) (bf - 1)
        | _ => pure ()
      if ← isConstIteCond localMods a[1]! a[2]! true then
        match (← unfoldLocalHead localMods a[3]!).consumeMData with
        | .lam n d b bi => return ← withLocalDecl n bi d fun h => isNoneBody (b.instantiate1 h) (bf - 1)
        | _ => pure ()
    if bu.isAppOf ``cond && bu.getAppNumArgs >= 4 then
      let a := bu.getAppArgs
      if ← isConstBoolExpr localMods a[1]! false then return ← isNoneBody a[3]! (bf - 1)
      if ← isConstBoolExpr localMods a[1]! true then return ← isNoneBody a[2]! (bf - 1)
      if (← isNoneBody a[2]! (bf - 1)) && (← isNoneBody a[3]! (bf - 1)) then return true
    if bu.isAppOf `Option.filter && bu.getAppNumArgs >= 3 then
      if ← isConstFalseBoolFn localMods bu.getAppArgs[1]! (f2 - 1) then return true
      if ← isNoneBody bu.getAppArgs[2]! (bf - 1) then return true
    if bu.isAppOf ``Option.bind && bu.getAppNumArgs >= 4 then
      if ← isNoneBody bu.getAppArgs[2]! (bf - 1) then return true
      if ← isConstNoneOptionFn localMods bu.getAppArgs[3]! (f2 - 1) then return true
    if !body.hasLooseBVars then
      let bw := (← withTransparency .default (whnf bu)).consumeMData
      if bw.isAppOf ``Option.none || bw.isConstOf ``Option.none then return true
    return false
  if xu.isAppOf ``Function.const && xu.getAppNumArgs >= 3 then
    return ← isNoneBody xu.getAppArgs[2]!
  match xu with
  | .lam n d b bi =>
    if b.hasLooseBVars then
      withLocalDecl n bi d fun x => isNoneBody (b.instantiate1 x)
    else
      isNoneBody b
  | _ => return false

/-- Pass v24 + v26 S1-HIGH-1: True iff `fnExpr` is a constant-empty-list function (`fun _ => []`,
`fun x => List.replicate 0 x`, `fun x => List.range 0`, `fun x => if x != x then [x] else []`, etc.). -/
private partial def isConstEmptyListFn (localMods : Array Name) (fnExpr : Expr) (f2 : Nat := 8) : MetaM Bool := do
  if f2 == 0 then return false
  let xu := (← unfoldLocalHead localMods fnExpr).consumeMData
  let rec isEmptyListBody (body : Expr) (bf : Nat := 8) : MetaM Bool := do
    if bf == 0 then return false
    let bu := (← unfoldLocalHead localMods body).consumeMData
    if bu.isAppOf ``List.nil || bu.isConstOf ``List.nil then return true
    if bu.isAppOf ``List.replicate && bu.getAppNumArgs >= 3 then
      let kArg := bu.getAppArgs[1]!
      if ← isSimpleZeroTerm localMods kArg then return true
    if bu.isAppOf ``List.range && bu.getAppNumArgs >= 1 then
      if ← isSimpleZeroTerm localMods bu.getAppArgs[0]! then return true
    if bu.isAppOf ``List.range' && bu.getAppNumArgs >= 2 then
      if ← isSimpleZeroTerm localMods bu.getAppArgs[1]! then return true
    if bu.isAppOf ``List.take && bu.getAppNumArgs >= 3 then
      if ← isSimpleZeroTerm localMods bu.getAppArgs[1]! then return true
    if (bu.isAppOf ``List.filter || bu.isAppOf `List.takeWhile) && bu.getAppNumArgs >= 3 then
      if ← isConstFalseBoolFn localMods bu.getAppArgs[1]! (f2 - 1) then return true
    if bu.isAppOf `List.dropWhile && bu.getAppNumArgs >= 3 then
      if ← isConstTrueBoolFn localMods bu.getAppArgs[1]! (f2 - 1) then return true
    if bu.isAppOf `List.filterMap && bu.getAppNumArgs >= 4 then
      if ← isConstNoneOptionFn localMods bu.getAppArgs[2]! (f2 - 1) then return true
    if bu.isAppOf ``ite && bu.getAppNumArgs >= 5 then
      let a := bu.getAppArgs
      if ← isConstIteCond localMods a[1]! a[2]! false then return ← isEmptyListBody a[4]! (bf - 1)
      if ← isConstIteCond localMods a[1]! a[2]! true then return ← isEmptyListBody a[3]! (bf - 1)
      if (← isEmptyListBody a[3]! (bf - 1)) && (← isEmptyListBody a[4]! (bf - 1)) then return true
    if bu.isAppOf ``cond && bu.getAppNumArgs >= 4 then
      let a := bu.getAppArgs
      if ← isConstBoolExpr localMods a[1]! false then return ← isEmptyListBody a[3]! (bf - 1)
      if ← isConstBoolExpr localMods a[1]! true then return ← isEmptyListBody a[2]! (bf - 1)
      if (← isEmptyListBody a[2]! (bf - 1)) && (← isEmptyListBody a[3]! (bf - 1)) then return true
    if !body.hasLooseBVars then
      let bw := (← withTransparency .default (whnf bu)).consumeMData
      if bw.isAppOf ``List.nil || bw.isConstOf ``List.nil then return true
    return false
  if xu.isAppOf ``Function.const && xu.getAppNumArgs >= 3 then
    return ← isEmptyListBody xu.getAppArgs[2]!
  match xu with
  | .lam n d b bi =>
    if b.hasLooseBVars then
      withLocalDecl n bi d fun x => isEmptyListBody (b.instantiate1 x)
    else
      isEmptyListBody b
  | _ => return false

/-- Pass v24 + v26 S1-HIGH-1: True iff `fnExpr` is a constant-empty-array function (`fun _ => #[]`,
`fun x => Array.replicate 0 x`, `fun x => Array.range 0`, `fun x => if x != x then #[x] else #[]`, etc.). -/
private partial def isConstEmptyArrayFn (localMods : Array Name) (fnExpr : Expr) (f2 : Nat := 8) : MetaM Bool := do
  if f2 == 0 then return false
  let xu := (← unfoldLocalHead localMods fnExpr).consumeMData
  let rec isEmptyArrExpr (e : Expr) (bf : Nat := 8) : MetaM Bool := do
    if bf == 0 then return false
    let eu := (← unfoldLocalHead localMods e).consumeMData
    if eu.isAppOf `Array.empty || eu.isConstOf `Array.empty || eu.isAppOf `Array.mkEmpty || eu.isAppOf `Array.emptyWithCapacity then
      return true
    if eu.isAppOf ``Array.mk && eu.getAppNumArgs >= 2 then
      let inner := (← unfoldLocalHead localMods eu.getAppArgs[1]!).consumeMData
      if inner.isAppOf ``List.nil || inner.isConstOf ``List.nil then return true
    if (eu.isAppOf `Array.replicate || eu.isAppOf `Array.mkArray) && eu.getAppNumArgs >= 3 then
      if ← isSimpleZeroTerm localMods eu.getAppArgs[1]! then return true
    if eu.isAppOf ``Array.range && eu.getAppNumArgs >= 1 then
      if ← isSimpleZeroTerm localMods eu.getAppArgs[0]! then return true
    if eu.isAppOf ``ite && eu.getAppNumArgs >= 5 then
      let a := eu.getAppArgs
      if ← isConstIteCond localMods a[1]! a[2]! false then return ← isEmptyArrExpr a[4]! (bf - 1)
      if ← isConstIteCond localMods a[1]! a[2]! true then return ← isEmptyArrExpr a[3]! (bf - 1)
      if (← isEmptyArrExpr a[3]! (bf - 1)) && (← isEmptyArrExpr a[4]! (bf - 1)) then return true
    if eu.isAppOf ``cond && eu.getAppNumArgs >= 4 then
      let a := eu.getAppArgs
      if ← isConstBoolExpr localMods a[1]! false then return ← isEmptyArrExpr a[3]! (bf - 1)
      if ← isConstBoolExpr localMods a[1]! true then return ← isEmptyArrExpr a[2]! (bf - 1)
      if (← isEmptyArrExpr a[2]! (bf - 1)) && (← isEmptyArrExpr a[3]! (bf - 1)) then return true
    return false
  if xu.isAppOf ``Function.const && xu.getAppNumArgs >= 3 then
    return ← isEmptyArrExpr xu.getAppArgs[2]!
  match xu with
  | .lam n d b bi =>
    if b.hasLooseBVars then
      withLocalDecl n bi d fun x => isEmptyArrExpr (b.instantiate1 x)
    else
      isEmptyArrExpr b
  | _ => return false

/-- Sound lower bound on the 2-adic valuation `v_2(ex)` for `Int` expressions (including negative integers `Int.negSucc`,
unary negation, `Int.ofNat`, products, sums, differences — closes Pass v17 S1-HIGH-1 `BitVec.ofInt 8 (-256)` & `Int8.ofInt (-256)`!). -/
private partial def intTwoAdicValMin (localMods : Array Name) (ex : Expr) (cap : Nat := 256) (f2 : Nat := 10) : MetaM Nat := do
  if f2 == 0 || cap == 0 then return 0
  let xu := (← unfoldLocalHead localMods ex).consumeMData
  let countNatTz (v : Nat) : Nat := Id.run do
    if v == 0 then return cap
    let mut tmp := v
    let mut k := 0
    while k < cap && tmp % 2 == 0 do
      tmp := tmp / 2
      k := k + 1
    return k
  if xu.isAppOfArity ``Int.ofNat 1 then
    return ← natTwoAdicValMin localMods xu.appArg! cap (f2 - 1)
  if xu.isAppOfArity ``Int.negSucc 1 then
    if let some v ← getNatLitOptTop localMods xu.appArg! 6 then
      return countNatTz (v + 1)
    return 0
  if xu.isAppOf ``OfNat.ofNat && xu.getAppNumArgs >= 2 then
    return ← natTwoAdicValMin localMods xu.getAppArgs[1]! cap (f2 - 1)
  if xu.isAppOf ``Neg.neg && xu.getAppNumArgs >= 3 then
    return ← intTwoAdicValMin localMods xu.getAppArgs[2]! cap (f2 - 1)
  if xu.isAppOfArity ``Int.neg 1 then
    return ← intTwoAdicValMin localMods xu.appArg! cap (f2 - 1)
  let mulP? : Option (Expr × Expr) :=
    if xu.isAppOf ``HMul.hMul && xu.getAppNumArgs >= 6 then let a := xu.getAppArgs; some (a[4]!, a[5]!)
    else if xu.isAppOf ``Mul.mul && xu.getAppNumArgs >= 4 then let a := xu.getAppArgs; some (a[2]!, a[3]!)
    else if xu.isAppOf ``Int.mul && xu.getAppNumArgs >= 2 then let a := xu.getAppArgs; some (a[0]!, a[1]!)
    else none
  if let some (a, b) := mulP? then
    let ka ← intTwoAdicValMin localMods a cap (f2 - 1)
    let kb ← intTwoAdicValMin localMods b cap (f2 - 1)
    return min cap (ka + kb)
  let addSubP? : Option (Expr × Expr) :=
    if (xu.isAppOf ``HAdd.hAdd || xu.isAppOf ``HSub.hSub) && xu.getAppNumArgs >= 6 then let a := xu.getAppArgs; some (a[4]!, a[5]!)
    else if (xu.isAppOf ``Add.add || xu.isAppOf ``Sub.sub) && xu.getAppNumArgs >= 4 then let a := xu.getAppArgs; some (a[2]!, a[3]!)
    else if (xu.isAppOf ``Int.add || xu.isAppOf ``Int.sub) && xu.getAppNumArgs >= 2 then let a := xu.getAppArgs; some (a[0]!, a[1]!)
    else none
  if let some (a, b) := addSubP? then
    let ka ← intTwoAdicValMin localMods a cap (f2 - 1)
    if ka == 0 then return 0
    let kb ← intTwoAdicValMin localMods b cap (f2 - 1)
    return min ka kb
  return 0

/-- Sound lower bound on the modular 2-adic valuation of a fixed-width `BitVec w` / `UInt8..64` / `Int8..64` expression
(returns `w` iff the value is unconditionally `0 mod 2^w` — closes Pass v17 S1-HIGH-1 shifts `<<< 8`/`>>> 8`,
modular products `128#8 * (2#8 * x)` & `(128 : UInt8) * (2 * x)`, and `BitVec.ofInt 8 (-256)`!). -/
private partial def fixedModTwoAdicValMin (localMods : Array Name) (ex : Expr) (w : Nat) (f2 : Nat := 10) : MetaM Nat := do
  if f2 == 0 || w == 0 then return w
  let xu := (← unfoldLocalHead localMods ex).consumeMData
  if (xu.isAppOf `UInt8.toBitVec || xu.isAppOf `UInt16.toBitVec || xu.isAppOf `UInt32.toBitVec ||
      xu.isAppOf `UInt64.toBitVec || xu.isAppOf `Int8.toBitVec || xu.isAppOf `Int16.toBitVec ||
      xu.isAppOf `Int32.toBitVec || xu.isAppOf `Int64.toBitVec) && xu.getAppNumArgs >= 1 then
    return ← fixedModTwoAdicValMin localMods xu.getAppArgs[0]! w (f2 - 1)
  if xu.isAppOf ``Zero.zero || xu.isConstOf ``Zero.zero || xu.isAppOf `BitVec.zero then return w
  if xu.isAppOf ``OfNat.ofNat && xu.getAppNumArgs >= 2 then
    return ← natTwoAdicValMin localMods xu.getAppArgs[1]! w 8
  if xu.isAppOf ``BitVec.ofNat && xu.getAppNumArgs >= 2 then
    return ← natTwoAdicValMin localMods xu.getAppArgs[1]! w 8
  if xu.isAppOf `BitVec.ofInt && xu.getAppNumArgs >= 2 then
    return ← intTwoAdicValMin localMods xu.getAppArgs[1]! w 8
  if (xu.isAppOf `UInt8.ofNat || xu.isAppOf `UInt16.ofNat || xu.isAppOf `UInt32.ofNat || xu.isAppOf `UInt64.ofNat) && xu.getAppNumArgs >= 1 then
    return ← natTwoAdicValMin localMods xu.getAppArgs[0]! w 8
  if (xu.isAppOf `Int8.ofInt || xu.isAppOf `Int16.ofInt || xu.isAppOf `Int32.ofInt || xu.isAppOf `Int64.ofInt) && xu.getAppNumArgs >= 1 then
    return ← intTwoAdicValMin localMods xu.getAppArgs[0]! w 8
  if xu.isAppOf ``Neg.neg && xu.getAppNumArgs >= 3 then
    return ← fixedModTwoAdicValMin localMods xu.getAppArgs[2]! w (f2 - 1)
  if (xu.isAppOf `BitVec.neg && xu.getAppNumArgs >= 2) then
    return ← fixedModTwoAdicValMin localMods xu.getAppArgs[1]! w (f2 - 1)
  if (xu.isAppOf `UInt8.neg || xu.isAppOf `UInt16.neg || xu.isAppOf `UInt32.neg || xu.isAppOf `UInt64.neg ||
      xu.isAppOf `Int8.neg || xu.isAppOf `Int16.neg || xu.isAppOf `Int32.neg || xu.isAppOf `Int64.neg) && xu.getAppNumArgs >= 1 then
    return ← fixedModTwoAdicValMin localMods xu.getAppArgs[0]! w (f2 - 1)
  let mulP? : Option (Expr × Expr) :=
    if xu.isAppOf ``HMul.hMul && xu.getAppNumArgs >= 6 then let a := xu.getAppArgs; some (a[4]!, a[5]!)
    else if xu.isAppOf ``Mul.mul && xu.getAppNumArgs >= 4 then let a := xu.getAppArgs; some (a[2]!, a[3]!)
    else if xu.isAppOf `BitVec.mul && xu.getAppNumArgs >= 3 then let a := xu.getAppArgs; some (a[1]!, a[2]!)
    else if (xu.isAppOf `UInt8.mul || xu.isAppOf `UInt16.mul || xu.isAppOf `UInt32.mul || xu.isAppOf `UInt64.mul ||
             xu.isAppOf `Int8.mul || xu.isAppOf `Int16.mul || xu.isAppOf `Int32.mul || xu.isAppOf `Int64.mul) && xu.getAppNumArgs >= 2 then
      let a := xu.getAppArgs; some (a[0]!, a[1]!)
    else none
  if let some (a, b) := mulP? then
    let ka ← fixedModTwoAdicValMin localMods a w (f2 - 1)
    let kb ← fixedModTwoAdicValMin localMods b w (f2 - 1)
    return min w (ka + kb)
  let addSubP? : Option (Expr × Expr) :=
    if (xu.isAppOf ``HAdd.hAdd || xu.isAppOf ``HSub.hSub) && xu.getAppNumArgs >= 6 then let a := xu.getAppArgs; some (a[4]!, a[5]!)
    else if (xu.isAppOf ``Add.add || xu.isAppOf ``Sub.sub) && xu.getAppNumArgs >= 4 then let a := xu.getAppArgs; some (a[2]!, a[3]!)
    else if (xu.isAppOf `BitVec.add || xu.isAppOf `BitVec.sub) && xu.getAppNumArgs >= 3 then let a := xu.getAppArgs; some (a[1]!, a[2]!)
    else if (xu.isAppOf `UInt8.add || xu.isAppOf `UInt8.sub || xu.isAppOf `UInt16.add || xu.isAppOf `UInt16.sub ||
             xu.isAppOf `UInt32.add || xu.isAppOf `UInt32.sub || xu.isAppOf `UInt64.add || xu.isAppOf `UInt64.sub ||
             xu.isAppOf `Int8.add || xu.isAppOf `Int8.sub || xu.isAppOf `Int16.add || xu.isAppOf `Int16.sub ||
             xu.isAppOf `Int32.add || xu.isAppOf `Int32.sub || xu.isAppOf `Int64.add || xu.isAppOf `Int64.sub) && xu.getAppNumArgs >= 2 then
      let a := xu.getAppArgs; some (a[0]!, a[1]!)
    else none
  if let some (a, b) := addSubP? then
    let ka ← fixedModTwoAdicValMin localMods a w (f2 - 1)
    if ka == 0 then return 0
    let kb ← fixedModTwoAdicValMin localMods b w (f2 - 1)
    return min ka kb
  let shlP? : Option (Expr × Expr) :=
    if xu.isAppOf ``HShiftLeft.hShiftLeft && xu.getAppNumArgs >= 6 then let a := xu.getAppArgs; some (a[4]!, a[5]!)
    else if xu.isAppOf ``ShiftLeft.shiftLeft && xu.getAppNumArgs >= 4 then let a := xu.getAppArgs; some (a[2]!, a[3]!)
    else if (xu.isAppOf `BitVec.shiftLeft || xu.isAppOf `BitVec.shiftLeftZeroExtend) && xu.getAppNumArgs >= 3 then let a := xu.getAppArgs; some (a[1]!, a[2]!)
    else if (xu.isAppOf `UInt8.shiftLeft || xu.isAppOf `UInt16.shiftLeft || xu.isAppOf `UInt32.shiftLeft || xu.isAppOf `UInt64.shiftLeft ||
             xu.isAppOf `Int8.shiftLeft || xu.isAppOf `Int16.shiftLeft || xu.isAppOf `Int32.shiftLeft || xu.isAppOf `Int64.shiftLeft) && xu.getAppNumArgs >= 2 then
      let a := xu.getAppArgs; some (a[0]!, a[1]!)
    else none
  if let some (a, s) := shlP? then
    let isModWidthShift ← try
        let ty ← withTransparency .default (whnf (← inferType xu))
        pure (ty.isConstOf `UInt8 || ty.isConstOf `UInt16 || ty.isConstOf `UInt32 || ty.isConstOf `UInt64 ||
              ty.isConstOf `Int8 || ty.isConstOf `Int16 || ty.isConstOf `Int32 || ty.isConstOf `Int64)
      catch _ => pure false
    let ka ← fixedModTwoAdicValMin localMods a w (f2 - 1)
    let ks ←
      if isModWidthShift then
        match ← getNatLitOptTop localMods s 6 with
        | some kv => pure (kv % w)
        | none => pure 0
      else
        natConstLowerBoundTop localMods s 6
    return min w (ka + ks)
  let ushrP? : Option (Expr × Expr) :=
    if xu.isAppOf ``HShiftRight.hShiftRight && xu.getAppNumArgs >= 6 then let a := xu.getAppArgs; some (a[4]!, a[5]!)
    else if xu.isAppOf ``ShiftRight.shiftRight && xu.getAppNumArgs >= 4 then let a := xu.getAppArgs; some (a[2]!, a[3]!)
    else if xu.isAppOf `BitVec.ushiftRight && xu.getAppNumArgs >= 3 then let a := xu.getAppArgs; some (a[1]!, a[2]!)
    else if (xu.isAppOf `UInt8.shiftRight || xu.isAppOf `UInt16.shiftRight || xu.isAppOf `UInt32.shiftRight || xu.isAppOf `UInt64.shiftRight) && xu.getAppNumArgs >= 2 then
      let a := xu.getAppArgs; some (a[0]!, a[1]!)
    else none
  if let some (_, s) := ushrP? then
    -- Logical right shift on `BitVec w` (`HShiftRight` on `BitVec` is logical `ushiftRight`!): shift >= w clears all w bits!
    -- Note: `UInt8..64.shiftRight` reduces shift count modulo `w` (`s % w < w`), handled soundly in `fixedMaxActiveBits`!
    let isFixedIntTy ← try
        let ty ← withTransparency .default (whnf (← inferType xu))
        pure (ty.isConstOf `UInt8 || ty.isConstOf `UInt16 || ty.isConstOf `UInt32 || ty.isConstOf `UInt64 ||
              ty.isConstOf `Int8 || ty.isConstOf `Int16 || ty.isConstOf `Int32 || ty.isConstOf `Int64)
      catch _ => pure false
    if !isFixedIntTy then
      let ks ← natConstLowerBoundTop localMods s 6
      if ks >= w then return w
  let andP? : Option (Expr × Expr) :=
    if xu.isAppOf ``HAnd.hAnd && xu.getAppNumArgs >= 6 then let a := xu.getAppArgs; some (a[4]!, a[5]!)
    else if xu.isAppOf ``AndOp.and && xu.getAppNumArgs >= 4 then let a := xu.getAppArgs; some (a[2]!, a[3]!)
    else if xu.isAppOf `BitVec.and && xu.getAppNumArgs >= 3 then let a := xu.getAppArgs; some (a[1]!, a[2]!)
    else if (xu.isAppOf `UInt8.land || xu.isAppOf `UInt16.land || xu.isAppOf `UInt32.land || xu.isAppOf `UInt64.land ||
             xu.isAppOf `Int8.land || xu.isAppOf `Int16.land || xu.isAppOf `Int32.land || xu.isAppOf `Int64.land) && xu.getAppNumArgs >= 2 then
      let a := xu.getAppArgs; some (a[0]!, a[1]!)
    else none
  if let some (a, b) := andP? then
    let ka ← fixedModTwoAdicValMin localMods a w (f2 - 1)
    let kb ← fixedModTwoAdicValMin localMods b w (f2 - 1)
    return max ka kb
  let orXorP? : Option (Expr × Expr) :=
    if (xu.isAppOf ``HOr.hOr || xu.isAppOf ``HXor.hXor) && xu.getAppNumArgs >= 6 then let a := xu.getAppArgs; some (a[4]!, a[5]!)
    else if (xu.isAppOf ``OrOp.or || xu.isAppOf ``XorOp.xor) && xu.getAppNumArgs >= 4 then let a := xu.getAppArgs; some (a[2]!, a[3]!)
    else if (xu.isAppOf `BitVec.or || xu.isAppOf `BitVec.xor) && xu.getAppNumArgs >= 3 then let a := xu.getAppArgs; some (a[1]!, a[2]!)
    else if (xu.isAppOf `UInt8.lor || xu.isAppOf `UInt16.lor || xu.isAppOf `UInt32.lor || xu.isAppOf `UInt64.lor ||
             xu.isAppOf `UInt8.xor || xu.isAppOf `UInt16.xor || xu.isAppOf `UInt32.xor || xu.isAppOf `UInt64.xor ||
             xu.isAppOf `Int8.lor || xu.isAppOf `Int16.lor || xu.isAppOf `Int32.lor || xu.isAppOf `Int64.lor ||
             xu.isAppOf `Int8.xor || xu.isAppOf `Int16.xor || xu.isAppOf `Int32.xor || xu.isAppOf `Int64.xor) && xu.getAppNumArgs >= 2 then
      let a := xu.getAppArgs; some (a[0]!, a[1]!)
    else none
  if let some (a, b) := orXorP? then
    let ka ← fixedModTwoAdicValMin localMods a w (f2 - 1)
    if ka == 0 then return 0
    let kb ← fixedModTwoAdicValMin localMods b w (f2 - 1)
    return min ka kb
  -- Pass v24 S1-HIGH-1: `BitVec.extractLsb'` (`{n} → start → len → BitVec n → BitVec len`),
  -- `BitVec.extractLsb` (`{n} → hi → lo → BitVec n → BitVec (hi - lo + 1)`), and `setWidth`/`truncate`/`zeroExtend`!
  if xu.isAppOf `BitVec.extractLsb' && xu.getAppNumArgs >= 4 then
    let a := xu.getAppArgs
    if let some st ← getNatLitOptTop localMods a[1]! 6 then
      let srcW := (← getNatLitOptTop localMods a[0]! 6).getD (st + w)
      if st >= srcW then return w
      let kv ← fixedModTwoAdicValMin localMods a[3]! srcW (f2 - 1)
      return min w (kv - st)
  if xu.isAppOf `BitVec.extractLsb && xu.getAppNumArgs >= 4 then
    let a := xu.getAppArgs
    if let some lo ← getNatLitOptTop localMods a[2]! 6 then
      let srcW := (← getNatLitOptTop localMods a[0]! 6).getD (lo + w)
      if lo >= srcW then return w
      let kv ← fixedModTwoAdicValMin localMods a[3]! srcW (f2 - 1)
      return min w (kv - lo)
  if (xu.isAppOf `BitVec.setWidth || xu.isAppOf `BitVec.truncate || xu.isAppOf `BitVec.zeroExtend || xu.isAppOf `BitVec.setWidth') && xu.getAppNumArgs >= 3 then
    let a := xu.getAppArgs
    let srcW := (← getNatLitOptTop localMods a[0]! 6).getD w
    let kv ← fixedModTwoAdicValMin localMods a[a.size - 1]! srcW (f2 - 1)
    return min w kv
  return 0

/-- Pass v25 S1-HIGH-2: Sound upper bound on active bit width (`0..w`) of an unsigned fixed-width
`BitVec w` / `UInt8..64` expression (`0 ≤ val < 2^k`). Returns `0` iff unconditionally `0` — closes
`(x &&& 1#32) >>> 1`, `(x &&& 7#32) >>> 3`, `(x % 4#32) >>> 2`, and masked `extractLsb'` with 0 FP! -/
private partial def fixedMaxActiveBits (localMods : Array Name) (ex : Expr) (w : Nat) (f2 : Nat := 10) : MetaM Nat := do
  if f2 == 0 || w == 0 then return w
  let xu := (← unfoldLocalHead localMods ex).consumeMData
  if (xu.isAppOf `UInt8.toBitVec || xu.isAppOf `UInt16.toBitVec || xu.isAppOf `UInt32.toBitVec ||
      xu.isAppOf `UInt64.toBitVec) && xu.getAppNumArgs >= 1 then
    return ← fixedMaxActiveBits localMods xu.getAppArgs[0]! w (f2 - 1)
  if xu.isAppOf ``Zero.zero || xu.isConstOf ``Zero.zero || xu.isAppOf `BitVec.zero then return 0
  let natBitWidthMod (nv : Nat) (wn : Nat) : Nat :=
    if wn == 0 then 0
    else
      let v := if wn ≤ 256 then nv % (1 <<< wn) else nv
      if v == 0 then 0 else min wn (Nat.log2 v + 1)
  if xu.isAppOf ``OfNat.ofNat && xu.getAppNumArgs >= 2 then
    if let some nv ← getNatLitOptTop localMods xu.getAppArgs[1]! 6 then
      return natBitWidthMod nv w
  if xu.isAppOf ``BitVec.ofNat && xu.getAppNumArgs >= 2 then
    if let some nv ← getNatLitOptTop localMods xu.getAppArgs[1]! 6 then
      return natBitWidthMod nv w
  if (xu.isAppOf `UInt8.ofNat || xu.isAppOf `UInt16.ofNat || xu.isAppOf `UInt32.ofNat || xu.isAppOf `UInt64.ofNat) && xu.getAppNumArgs >= 1 then
    if let some nv ← getNatLitOptTop localMods xu.getAppArgs[0]! 6 then
      return natBitWidthMod nv w
  let andP? : Option (Expr × Expr) :=
    if xu.isAppOf ``HAnd.hAnd && xu.getAppNumArgs >= 6 then let a := xu.getAppArgs; some (a[4]!, a[5]!)
    else if xu.isAppOf ``AndOp.and && xu.getAppNumArgs >= 4 then let a := xu.getAppArgs; some (a[2]!, a[3]!)
    else if xu.isAppOf `BitVec.and && xu.getAppNumArgs >= 3 then let a := xu.getAppArgs; some (a[1]!, a[2]!)
    else if (xu.isAppOf `UInt8.land || xu.isAppOf `UInt16.land || xu.isAppOf `UInt32.land || xu.isAppOf `UInt64.land) && xu.getAppNumArgs >= 2 then
      let a := xu.getAppArgs; some (a[0]!, a[1]!)
    else none
  if let some (a, b) := andP? then
    let ba ← fixedMaxActiveBits localMods a w (f2 - 1)
    let bb ← fixedMaxActiveBits localMods b w (f2 - 1)
    return min ba bb
  let orXorP? : Option (Expr × Expr) :=
    if (xu.isAppOf ``HOr.hOr || xu.isAppOf ``HXor.hXor) && xu.getAppNumArgs >= 6 then let a := xu.getAppArgs; some (a[4]!, a[5]!)
    else if (xu.isAppOf ``OrOp.or || xu.isAppOf ``XorOp.xor) && xu.getAppNumArgs >= 4 then let a := xu.getAppArgs; some (a[2]!, a[3]!)
    else if (xu.isAppOf `BitVec.or || xu.isAppOf `BitVec.xor) && xu.getAppNumArgs >= 3 then let a := xu.getAppArgs; some (a[1]!, a[2]!)
    else if (xu.isAppOf `UInt8.lor || xu.isAppOf `UInt16.lor || xu.isAppOf `UInt32.lor || xu.isAppOf `UInt64.lor ||
             xu.isAppOf `UInt8.xor || xu.isAppOf `UInt16.xor || xu.isAppOf `UInt32.xor || xu.isAppOf `UInt64.xor) && xu.getAppNumArgs >= 2 then
      let a := xu.getAppArgs; some (a[0]!, a[1]!)
    else none
  if let some (a, b) := orXorP? then
    let ba ← fixedMaxActiveBits localMods a w (f2 - 1)
    let bb ← fixedMaxActiveBits localMods b w (f2 - 1)
    return max ba bb
  let ushrP? : Option (Expr × Expr) :=
    if xu.isAppOf ``HShiftRight.hShiftRight && xu.getAppNumArgs >= 6 then let a := xu.getAppArgs; some (a[4]!, a[5]!)
    else if xu.isAppOf ``ShiftRight.shiftRight && xu.getAppNumArgs >= 4 then let a := xu.getAppArgs; some (a[2]!, a[3]!)
    else if xu.isAppOf `BitVec.ushiftRight && xu.getAppNumArgs >= 3 then let a := xu.getAppArgs; some (a[1]!, a[2]!)
    else if (xu.isAppOf `UInt8.shiftRight || xu.isAppOf `UInt16.shiftRight || xu.isAppOf `UInt32.shiftRight || xu.isAppOf `UInt64.shiftRight) && xu.getAppNumArgs >= 2 then
      let a := xu.getAppArgs; some (a[0]!, a[1]!)
    else none
  if let some (a, s) := ushrP? then
    let (isSignedInt, isUIntModShift) ← try
        let ty ← withTransparency .default (whnf (← inferType xu))
        pure (ty.isConstOf `Int8 || ty.isConstOf `Int16 || ty.isConstOf `Int32 || ty.isConstOf `Int64,
              ty.isConstOf `UInt8 || ty.isConstOf `UInt16 || ty.isConstOf `UInt32 || ty.isConstOf `UInt64)
      catch _ => pure (false, false)
    if !isSignedInt then
      let ba ← fixedMaxActiveBits localMods a w (f2 - 1)
      let ks ←
        if isUIntModShift then
          match ← getNatLitOptTop localMods s 6 with
          | some kv => pure (kv % w)
          | none => pure 0
        else
          natConstLowerBoundTop localMods s 6
      return ba - ks
  let modP? : Option (Expr × Expr) :=
    if xu.isAppOf ``HMod.hMod && xu.getAppNumArgs >= 6 then let a := xu.getAppArgs; some (a[4]!, a[5]!)
    else if xu.isAppOf ``Mod.mod && xu.getAppNumArgs >= 4 then let a := xu.getAppArgs; some (a[2]!, a[3]!)
    else if xu.isAppOf `BitVec.umod && xu.getAppNumArgs >= 3 then let a := xu.getAppArgs; some (a[1]!, a[2]!)
    else if (xu.isAppOf `UInt8.mod || xu.isAppOf `UInt16.mod || xu.isAppOf `UInt32.mod || xu.isAppOf `UInt64.mod) && xu.getAppNumArgs >= 2 then
      let a := xu.getAppArgs; some (a[0]!, a[1]!)
    else none
  if let some (a, b) := modP? then
    let ba ← fixedMaxActiveBits localMods a w (f2 - 1)
    let bb ← fixedMaxActiveBits localMods b w (f2 - 1)
    return min ba bb
  if xu.isAppOf `BitVec.extractLsb' && xu.getAppNumArgs >= 4 then
    let a := xu.getAppArgs
    if let some st ← getNatLitOptTop localMods a[1]! 6 then
      let srcW := (← getNatLitOptTop localMods a[0]! 6).getD (st + w)
      let bv ← fixedMaxActiveBits localMods a[3]! srcW (f2 - 1)
      return min w (bv - st)
  if xu.isAppOf `BitVec.extractLsb && xu.getAppNumArgs >= 4 then
    let a := xu.getAppArgs
    if let some lo ← getNatLitOptTop localMods a[2]! 6 then
      let srcW := (← getNatLitOptTop localMods a[0]! 6).getD (lo + w)
      let bv ← fixedMaxActiveBits localMods a[3]! srcW (f2 - 1)
      return min w (bv - lo)
  if (xu.isAppOf `BitVec.setWidth || xu.isAppOf `BitVec.truncate || xu.isAppOf `BitVec.zeroExtend || xu.isAppOf `BitVec.setWidth') && xu.getAppNumArgs >= 3 then
    let a := xu.getAppArgs
    let srcW := (← getNatLitOptTop localMods a[0]! 6).getD w
    let bv ← fixedMaxActiveBits localMods a[a.size - 1]! srcW (f2 - 1)
    return min w bv
  return w

/-- Sound arbitrary-precision upper bound `some ub` on a `Nat` expression (`∀ vars, ex ≤ ub`)
(closes Pass v16 S1-N6 `(n &&& (1 <<< 64)) >>> 65`, S1-N9 `(n % 3) >>> 2`, S1-N10 `Nat.log2 (n % 2)`, S1-N11 `Nat.sqrt`). -/
private partial def natUpperBoundTop? (localMods : Array Name) (ex : Expr) (f2 : Nat := 12) : MetaM (Option Nat) := do
  if f2 == 0 then return none
  let xu := (← unfoldLocalHead localMods ex).consumeMData
  if let some v ← getNatLitOptTop localMods xu 6 then
    return some v
  let andP? : Option (Expr × Expr) :=
    if xu.isAppOf ``HAnd.hAnd && xu.getAppNumArgs >= 6 then let a := xu.getAppArgs; some (a[4]!, a[5]!)
    else if xu.isAppOf ``AndOp.and && xu.getAppNumArgs >= 4 then let a := xu.getAppArgs; some (a[2]!, a[3]!)
    else if xu.isAppOf ``Nat.land && xu.getAppNumArgs >= 2 then let a := xu.getAppArgs; some (a[0]!, a[1]!)
    else none
  if let some (a, b) := andP? then
    let ua ← natUpperBoundTop? localMods a (f2 - 1)
    let ub ← natUpperBoundTop? localMods b (f2 - 1)
    match ua, ub with
    | some x, some y => return some (min x y)
    | some x, none => return some x
    | none, some y => return some y
    | none, none => return none
  let modP? : Option (Expr × Expr) :=
    if xu.isAppOf ``HMod.hMod && xu.getAppNumArgs >= 6 then let a := xu.getAppArgs; some (a[4]!, a[5]!)
    else if xu.isAppOf ``Mod.mod && xu.getAppNumArgs >= 4 then let a := xu.getAppArgs; some (a[2]!, a[3]!)
    else if xu.isAppOf ``Nat.mod && xu.getAppNumArgs >= 2 then let a := xu.getAppArgs; some (a[0]!, a[1]!)
    else none
  if let some (a, b) := modP? then
    if let some mv ← getNatLitOptTop localMods b 6 then
      if mv >= 1 then return some (mv - 1)
    if ← isPositiveNatOrIntExpr localMods b then
      if let some mv ← natUpperBoundTop? localMods b (f2 - 1) then
        if mv >= 1 then return some (mv - 1)
    if let some ua ← natUpperBoundTop? localMods a (f2 - 1) then
      return some ua
  let shrP? : Option (Expr × Expr) :=
    if xu.isAppOf ``HShiftRight.hShiftRight && xu.getAppNumArgs >= 6 then let a := xu.getAppArgs; some (a[4]!, a[5]!)
    else if xu.isAppOf ``ShiftRight.shiftRight && xu.getAppNumArgs >= 4 then let a := xu.getAppArgs; some (a[2]!, a[3]!)
    else if xu.isAppOf ``Nat.shiftRight && xu.getAppNumArgs >= 2 then let a := xu.getAppArgs; some (a[0]!, a[1]!)
    else none
  if let some (a, b) := shrP? then
    if let some ua ← natUpperBoundTop? localMods a (f2 - 1) then
      let kl ← natConstLowerBoundTop localMods b 6
      return some (ua >>> kl)
  let divP? : Option (Expr × Expr) :=
    if xu.isAppOf ``HDiv.hDiv && xu.getAppNumArgs >= 6 then let a := xu.getAppArgs; some (a[4]!, a[5]!)
    else if xu.isAppOf ``Div.div && xu.getAppNumArgs >= 4 then let a := xu.getAppArgs; some (a[2]!, a[3]!)
    else if xu.isAppOf ``Nat.div && xu.getAppNumArgs >= 2 then let a := xu.getAppArgs; some (a[0]!, a[1]!)
    else none
  if let some (a, b) := divP? then
    if (← getNatLitOptTop localMods b 6) == some 0 then return some 0
    if let some ua ← natUpperBoundTop? localMods a (f2 - 1) then
      let dl ← natConstLowerBoundTop localMods b 6
      if dl >= 1 then return some (ua / dl)
      return some ua
  let minP? : Option (Expr × Expr) :=
    if xu.isAppOf ``Min.min && xu.getAppNumArgs >= 4 then let a := xu.getAppArgs; some (a[2]!, a[3]!)
    else if xu.isAppOf ``Nat.min && xu.getAppNumArgs >= 2 then let a := xu.getAppArgs; some (a[0]!, a[1]!)
    else none
  if let some (a, b) := minP? then
    let ua ← natUpperBoundTop? localMods a (f2 - 1)
    let ub ← natUpperBoundTop? localMods b (f2 - 1)
    match ua, ub with
    | some x, some y => return some (min x y)
    | some x, none => return some x
    | none, some y => return some y
    | none, none => return none
  let maxP? : Option (Expr × Expr) :=
    if xu.isAppOf ``Max.max && xu.getAppNumArgs >= 4 then let a := xu.getAppArgs; some (a[2]!, a[3]!)
    else if xu.isAppOf ``Nat.max && xu.getAppNumArgs >= 2 then let a := xu.getAppArgs; some (a[0]!, a[1]!)
    else none
  if let some (a, b) := maxP? then
    if let (some ua, some ub) := (← natUpperBoundTop? localMods a (f2 - 1), ← natUpperBoundTop? localMods b (f2 - 1)) then
      return some (max ua ub)
  let addP? : Option (Expr × Expr) :=
    if xu.isAppOf ``HAdd.hAdd && xu.getAppNumArgs >= 6 then let a := xu.getAppArgs; some (a[4]!, a[5]!)
    else if xu.isAppOf ``Add.add && xu.getAppNumArgs >= 4 then let a := xu.getAppArgs; some (a[2]!, a[3]!)
    else if xu.isAppOf ``Nat.add && xu.getAppNumArgs >= 2 then let a := xu.getAppArgs; some (a[0]!, a[1]!)
    else none
  if let some (a, b) := addP? then
    if let (some ua, some ub) := (← natUpperBoundTop? localMods a (f2 - 1), ← natUpperBoundTop? localMods b (f2 - 1)) then
      return some (ua + ub)
  let subP? : Option (Expr × Expr) :=
    if xu.isAppOf ``HSub.hSub && xu.getAppNumArgs >= 6 then let a := xu.getAppArgs; some (a[4]!, a[5]!)
    else if xu.isAppOf ``Sub.sub && xu.getAppNumArgs >= 4 then let a := xu.getAppArgs; some (a[2]!, a[3]!)
    else if xu.isAppOf ``Nat.sub && xu.getAppNumArgs >= 2 then let a := xu.getAppArgs; some (a[0]!, a[1]!)
    else none
  if let some (a, b) := subP? then
    if let some ua ← natUpperBoundTop? localMods a (f2 - 1) then
      let lb ← natConstLowerBoundTop localMods b 6
      return some (ua - lb)
  let mulP? : Option (Expr × Expr) :=
    if xu.isAppOf ``HMul.hMul && xu.getAppNumArgs >= 6 then let a := xu.getAppArgs; some (a[4]!, a[5]!)
    else if xu.isAppOf ``Mul.mul && xu.getAppNumArgs >= 4 then let a := xu.getAppArgs; some (a[2]!, a[3]!)
    else if xu.isAppOf ``Nat.mul && xu.getAppNumArgs >= 2 then let a := xu.getAppArgs; some (a[0]!, a[1]!)
    else none
  if let some (a, b) := mulP? then
    let ua ← natUpperBoundTop? localMods a (f2 - 1)
    let ub ← natUpperBoundTop? localMods b (f2 - 1)
    if ua == some 0 || ub == some 0 then return some 0
    if let (some x, some y) := (ua, ub) then
      if x <= (1 <<< 256) && y <= (1 <<< 256) then return some (x * y)
  if xu.isAppOf ``Nat.log2 && xu.getAppNumArgs >= 1 then
    if let some ua ← natUpperBoundTop? localMods xu.getAppArgs[0]! (f2 - 1) then
      return some (Nat.log2 ua)
  if xu.isAppOf ``Nat.sqrt && xu.getAppNumArgs >= 1 then
    if let some ua ← natUpperBoundTop? localMods xu.getAppArgs[0]! (f2 - 1) then
      return some (Nat.sqrt ua)
  if xu.isAppOf ``Fin.val && xu.getAppNumArgs >= 2 then
    if let some kv ← getNatLitOptTop localMods xu.getAppArgs[0]! 6 then
      if kv >= 1 then return some (kv - 1)
  if xu.isAppOf ``BitVec.toNat && xu.getAppNumArgs >= 2 then
    if let some wv ← getNatLitOptTop localMods xu.getAppArgs[0]! 6 then
      if wv <= 256 then return some ((1 <<< wv) - 1)
  if xu.isAppOf `UInt8.toNat then return some 255
  if xu.isAppOf `UInt16.toNat then return some 65535
  if xu.isAppOf `UInt32.toNat then return some ((1 <<< 32) - 1)
  if xu.isAppOf `UInt64.toNat then return some ((1 <<< 64) - 1)
  -- Pass v23 S1-HIGH-1: Sound `Int.natAbs` upper bound from integer interval (`Int.bmod`/`Int.tmod`/`Int.emod`/`Int.fmod`/ring/div)!
  if xu.isAppOf ``Int.natAbs && xu.getAppNumArgs >= 1 then
    let rec smallIntLitAbs (ie : Expr) (lf : Nat := 6) : MetaM (Option Int) := do
      if lf == 0 then return none
      let iu := (← unfoldLocalHead localMods ie).consumeMData
      if iu.isAppOf ``Int.ofNat && iu.getAppNumArgs >= 1 then
        match iu.getAppArgs[0]!.consumeMData with
        | .lit (.natVal v) => return some (Int.ofNat v)
        | x => if x.isConstOf ``Nat.zero then return some 0 else return none
      if iu.isAppOf ``Int.negSucc && iu.getAppNumArgs >= 1 then
        match iu.getAppArgs[0]!.consumeMData with
        | .lit (.natVal v) => return some (Int.negSucc v)
        | x => if x.isConstOf ``Nat.zero then return some (-1) else return none
      if iu.isAppOf ``OfNat.ofNat && iu.getAppNumArgs >= 2 then
        match iu.getAppArgs[1]!.consumeMData with
        | .lit (.natVal v) => return some (Int.ofNat v)
        | _ => return none
      if iu.isAppOf ``Neg.neg && iu.getAppNumArgs >= 3 then
        return (← smallIntLitAbs iu.getAppArgs[2]! (lf - 1)).map (- ·)
      if iu.isAppOf ``Int.neg && iu.getAppNumArgs >= 1 then
        return (← smallIntLitAbs iu.getAppArgs[0]! (lf - 1)).map (- ·)
      match iu with
      | .lit (.natVal v) => return some (Int.ofNat v)
      | _ => return none
    let rec intRangeAbs (ie : Expr) (rf : Nat := 12) : MetaM (Option (Int × Int)) := do
      if rf == 0 then return none
      let iu := (← unfoldLocalHead localMods ie).consumeMData
      if let some k ← smallIntLitAbs iu then return some (k, k)
      if (iu.isAppOf ``HMod.hMod && iu.getAppNumArgs >= 6) ||
         (iu.isAppOf ``Mod.mod && iu.getAppNumArgs >= 4) ||
         (iu.isAppOf ``Int.emod && iu.getAppNumArgs >= 2) ||
         (iu.isAppOf `Int.mod && iu.getAppNumArgs >= 2) ||
         (iu.isAppOf ``Int.fmod && iu.getAppNumArgs >= 2) then
        let a := iu.getAppArgs
        let mr := if iu.isAppOf ``HMod.hMod then a[5]! else if iu.isAppOf ``Mod.mod then a[3]! else a[1]!
        if let some d ← smallIntLitAbs mr then
          if d > 0 then return some (0, d - 1)
          if d < 0 then
            if iu.isAppOf ``Int.fmod then return some (d + 1, 0)
            else return some (0, (-d) - 1)
        return none
      if iu.isAppOf ``Int.bmod && iu.getAppNumArgs >= 2 then
        if let some d ← smallIntLitAbs iu.getAppArgs[1]! then
          if d > 0 then
            let m := d.toNat
            return some (-(Int.ofNat (m / 2)), Int.ofNat ((m - 1) / 2))
        return none
      if iu.isAppOf ``Int.tmod && iu.getAppNumArgs >= 2 then
        if let some d ← smallIntLitAbs iu.getAppArgs[1]! then
          let ad := if d >= 0 then d else -d
          if ad > 0 then return some (-(ad - 1), ad - 1)
        return none
      if (iu.isAppOf ``Neg.neg && iu.getAppNumArgs >= 3) || (iu.isAppOf ``Int.neg && iu.getAppNumArgs >= 1) then
        let arg := if iu.isAppOf ``Neg.neg then iu.getAppArgs[2]! else iu.getAppArgs[0]!
        if let some (lo, hi) ← intRangeAbs arg (rf - 1) then return some (-hi, -lo)
        return none
      if (iu.isAppOf ``HAdd.hAdd && iu.getAppNumArgs >= 6) || (iu.isAppOf ``Add.add && iu.getAppNumArgs >= 4) ||
         (iu.isAppOf ``Int.add && iu.getAppNumArgs >= 2) then
        let a := iu.getAppArgs
        let (la, ra) := if iu.isAppOf ``HAdd.hAdd then (a[4]!, a[5]!) else if iu.isAppOf ``Add.add then (a[2]!, a[3]!) else (a[0]!, a[1]!)
        if let (some (l1, h1), some (l2, h2)) := (← intRangeAbs la (rf - 1), ← intRangeAbs ra (rf - 1)) then
          return some (l1 + l2, h1 + h2)
        return none
      if (iu.isAppOf ``HSub.hSub && iu.getAppNumArgs >= 6) || (iu.isAppOf ``Sub.sub && iu.getAppNumArgs >= 4) ||
         (iu.isAppOf ``Int.sub && iu.getAppNumArgs >= 2) then
        let a := iu.getAppArgs
        let (la, ra) := if iu.isAppOf ``HSub.hSub then (a[4]!, a[5]!) else if iu.isAppOf ``Sub.sub then (a[2]!, a[3]!) else (a[0]!, a[1]!)
        if let (some (l1, h1), some (l2, h2)) := (← intRangeAbs la (rf - 1), ← intRangeAbs ra (rf - 1)) then
          return some (l1 - h2, h1 - l2)
        return none
      if (iu.isAppOf ``HMul.hMul && iu.getAppNumArgs >= 6) || (iu.isAppOf ``Mul.mul && iu.getAppNumArgs >= 4) ||
         (iu.isAppOf ``Int.mul && iu.getAppNumArgs >= 2) then
        let a := iu.getAppArgs
        let (la, ra) := if iu.isAppOf ``HMul.hMul then (a[4]!, a[5]!) else if iu.isAppOf ``Mul.mul then (a[2]!, a[3]!) else (a[0]!, a[1]!)
        if let (some (l1, h1), some (l2, h2)) := (← intRangeAbs la (rf - 1), ← intRangeAbs ra (rf - 1)) then
          let p1 := l1 * l2; let p2 := l1 * h2; let p3 := h1 * l2; let p4 := h1 * h2
          return some (min (min p1 p2) (min p3 p4), max (max p1 p2) (max p3 p4))
        return none
      return none
    if let some (lo, hi) ← intRangeAbs xu.getAppArgs[0]! then
      return some (max lo.natAbs hi.natAbs)
  if (xu.isAppOf ``ite || xu.isAppOf ``dite) && xu.getAppNumArgs >= 5 then
    let a := xu.getAppArgs
    if let (some u1, some u2) := (← natUpperBoundTop? localMods a[3]! (f2 - 1), ← natUpperBoundTop? localMods a[4]! (f2 - 1)) then
      return some (max u1 u2)
  if xu.isAppOf ``cond && xu.getAppNumArgs >= 4 then
    let a := xu.getAppArgs
    if let (some u1, some u2) := (← natUpperBoundTop? localMods a[2]! (f2 - 1), ← natUpperBoundTop? localMods a[3]! (f2 - 1)) then
      return some (max u1 u2)
  return none

/-- Sound structural-induction zero checker for local recursive/non-recursive definitions
(closes Pass v30 V29-S1-HIGH-1 & V29-S1-HIGH-2 unconditionally across ALL hypotheses, large literals,
`String.length`, `WellFounded.fix`, `T.brecOn`, `T.rec`/`T.recOn`, `T.casesOn`, `match`, `ite`/`dite`/`cond`,
and arbitrary user inductives like `BinTree` — with MATHEMATICALLY ZERO false positives!). -/
private partial def isStructurallyZeroLocalFn (localMods : Array Name) (fnName : Name)
    (fnStack : NameSet := {}) (depth : Nat := 6) : MetaM Bool := do
  if depth == 0 || fnStack.contains fnName then return false
  let env ← getEnv
  if !isLocalConst localMods env fnName then return false
  let some (.defnInfo di) := env.find? fnName | return false
  let fnStack' := fnStack.insert fnName
  let isZeroLitOnly (x : Expr) : Bool :=
    let u := x.consumeMData
    u == mkRawNatLit 0 || u == mkNatLit 0 || u.isConstOf ``Nat.zero ||
    u.isConstOf ``Zero.zero || u.isAppOf ``Zero.zero ||
    (u.isAppOf ``OfNat.ofNat && u.getAppNumArgs >= 2 &&
      (u.getAppArgs[1]!.consumeMData == mkRawNatLit 0 || u.getAppArgs[1]!.consumeMData == mkNatLit 0 || u.getAppArgs[1]!.consumeMData.isConstOf ``Nat.zero)) ||
    (u.isAppOfArity ``Int.ofNat 1 &&
      (u.appArg!.consumeMData == mkRawNatLit 0 || u.appArg!.consumeMData == mkNatLit 0 || u.appArg!.consumeMData.isConstOf ``Nat.zero)) ||
    (u.isAppOf `BitVec.ofNat && u.getAppNumArgs >= 2 &&
      (u.getAppArgs[1]!.consumeMData == mkRawNatLit 0 || u.getAppArgs[1]!.consumeMData == mkNatLit 0)) ||
    ((u.isAppOf `UInt8.ofNat || u.isAppOf `UInt16.ofNat || u.isAppOf `UInt32.ofNat || u.isAppOf `UInt64.ofNat ||
      u.isAppOf `Int8.ofInt || u.isAppOf `Int16.ofInt || u.isAppOf `Int32.ofInt || u.isAppOf `Int64.ofInt) &&
      u.getAppNumArgs >= 1 &&
      (u.getAppArgs[0]!.consumeMData == mkRawNatLit 0 || u.getAppArgs[0]!.consumeMData == mkNatLit 0))
  let rec isBelowProj (belowFVars : Array FVarId) (x : Expr) (pf : Nat := 16) : Bool :=
    if pf == 0 then false
    else
      let u := x.consumeMData
      match u with
      | .proj _ _ s =>
        match s.consumeMData with
        | .fvar fid => belowFVars.contains fid
        | _ => isBelowProj belowFVars s (pf - 1)
      | _ =>
        if (u.isAppOf ``PProd.fst || u.isAppOf ``PProd.snd || u.isAppOf ``Prod.fst || u.isAppOf ``Prod.snd) && u.getAppNumArgs >= 3 then
          let s := u.getAppArgs[2]!.consumeMData
          match s with
          | .fvar fid => belowFVars.contains fid
          | _ => isBelowProj belowFVars s (pf - 1)
        else false
  let rec isZeroBody (ihFVars : Array FVarId) (belowFVars : Array FVarId) (cur : Expr) (bf : Nat := 24) : MetaM Bool := do
    if bf == 0 then return false
    let e := cur.headBeta.consumeMData
    if isZeroLitOnly e then return true
    match e with
    | .lam .. =>
      return ← lambdaTelescope e fun _ body => isZeroBody ihFVars belowFVars body (bf - 1)
    | .letE n t v b _ =>
      let b' := b.instantiate1 v
      return ← isZeroBody ihFVars belowFVars b' (bf - 1)
    | .fvar fid =>
      return ihFVars.contains fid
    | _ => pure ()
    if isBelowProj belowFVars e then return true
    if let .fvar fid := e.getAppFn then
      if ihFVars.contains fid then return true
    -- Handle `ite` / `dite` / `cond`: BOTH branches must be structurally zero
    if (e.isAppOf ``ite || e.isAppOf ``dite) && e.getAppNumArgs >= 5 then
      let a := e.getAppArgs
      let extra := a.extract 5 a.size
      let tBr := mkAppN a[3]! extra
      let eBr := mkAppN a[4]! extra
      return (← isZeroBody ihFVars belowFVars tBr (bf - 1)) && (← isZeroBody ihFVars belowFVars eBr (bf - 1))
    if e.isAppOf ``cond && e.getAppNumArgs >= 4 then
      let a := e.getAppArgs
      let extra := a.extract 4 a.size
      return (← isZeroBody ihFVars belowFVars (mkAppN a[2]! extra) (bf - 1)) &&
             (← isZeroBody ihFVars belowFVars (mkAppN a[3]! extra) (bf - 1))
    -- Handle arithmetic combinations of structurally-zero terms
    let addP? : Option (Expr × Expr) :=
      if e.isAppOf ``HAdd.hAdd && e.getAppNumArgs >= 6 then let a := e.getAppArgs; some (a[4]!, a[5]!)
      else if e.isAppOf ``Add.add && e.getAppNumArgs >= 4 then let a := e.getAppArgs; some (a[2]!, a[3]!)
      else if (e.isAppOf ``Nat.add || e.isAppOf ``Int.add) && e.getAppNumArgs >= 2 then let a := e.getAppArgs; some (a[0]!, a[1]!)
      else none
    if let some (la, ra) := addP? then
      return (← isZeroBody ihFVars belowFVars la (bf - 1)) && (← isZeroBody ihFVars belowFVars ra (bf - 1))
    let mulP? : Option (Expr × Expr) :=
      if e.isAppOf ``HMul.hMul && e.getAppNumArgs >= 6 then let a := e.getAppArgs; some (a[4]!, a[5]!)
      else if e.isAppOf ``Mul.mul && e.getAppNumArgs >= 4 then let a := e.getAppArgs; some (a[2]!, a[3]!)
      else if (e.isAppOf ``Nat.mul || e.isAppOf ``Int.mul) && e.getAppNumArgs >= 2 then let a := e.getAppArgs; some (a[0]!, a[1]!)
      else none
    if let some (la, ra) := mulP? then
      if ← isZeroBody ihFVars belowFVars la (bf - 1) then return true
      if ← isZeroBody ihFVars belowFVars ra (bf - 1) then return true
    let subP? : Option (Expr × Expr) :=
      if e.isAppOf ``HSub.hSub && e.getAppNumArgs >= 6 then let a := e.getAppArgs; some (a[4]!, a[5]!)
      else if e.isAppOf ``Sub.sub && e.getAppNumArgs >= 4 then let a := e.getAppArgs; some (a[2]!, a[3]!)
      else if (e.isAppOf ``Nat.sub || e.isAppOf ``Int.sub) && e.getAppNumArgs >= 2 then let a := e.getAppArgs; some (a[0]!, a[1]!)
      else none
    if let some (la, ra) := subP? then
      if la == ra then return true
      if (← isZeroBody ihFVars belowFVars la (bf - 1)) && (← isZeroBody ihFVars belowFVars ra (bf - 1)) then return true
      let isNatS ← try pure ((← withTransparency .default (whnf (← inferType la))).isConstOf ``Nat) catch _ => pure false
      if isNatS && (← isZeroBody ihFVars belowFVars la (bf - 1)) then return true
    let divModP? : Option Expr :=
      if (e.isAppOf ``HDiv.hDiv || e.isAppOf ``HMod.hMod) && e.getAppNumArgs >= 6 then some e.getAppArgs[4]!
      else if (e.isAppOf ``Div.div || e.isAppOf ``Mod.mod) && e.getAppNumArgs >= 4 then some e.getAppArgs[2]!
      else if (e.isAppOf ``Nat.div || e.isAppOf ``Nat.mod || e.isAppOf ``Int.ediv || e.isAppOf ``Int.emod) && e.getAppNumArgs >= 2 then some e.getAppArgs[0]!
      else none
    if let some la := divModP? then
      if ← isZeroBody ihFVars belowFVars la (bf - 1) then return true
    if (e.isAppOf ``Neg.neg && e.getAppNumArgs >= 3) then
      if ← isZeroBody ihFVars belowFVars e.getAppArgs[2]! (bf - 1) then return true
    if e.isAppOfArity ``Int.neg 1 || e.isAppOfArity ``Int.ofNat 1 || e.isAppOfArity ``Int.toNat 1 then
      if ← isZeroBody ihFVars belowFVars e.appArg! (bf - 1) then return true
    if let .const gn _ := e.getAppFn then
      let args := e.getAppArgs
      -- Recursive call back to `fnName` (or mutually recursive zero function already on stack)
      if fnStack'.contains gn then return true
      -- `WellFounded.fix` / `WellFounded.Nat.fix`: step function `F` takes `(x, ih)` -> `ih` is in `ihFVars`!
      if (gn == ``WellFounded.fix && args.size >= 5) || (gn == `WellFounded.Nat.fix && args.size >= 4) then
        let stepFn := if gn == ``WellFounded.fix then args[4]! else args[3]!
        let extra := if gn == ``WellFounded.fix then args.extract 6 args.size else args.extract 5 args.size
        return ← lambdaTelescope stepFn fun sxs sbody => do
          if sxs.size >= 2 then
            let ihId := sxs[1]!.fvarId!
            let rest := mkAppN sbody extra
            isZeroBody (ihFVars.push ihId) belowFVars rest (bf - 1)
          else
            return false
      -- `T.brecOn`: step function `F` takes `(x, below)` -> `below` is in `belowFVars`!
      if let .str indN "brecOn" := gn then
        if let some (.inductInfo iv) := env.find? indN then
          let stepIdx := iv.numParams + 1 + iv.numIndices + 1
          if args.size > stepIdx then
            let mut stepFn := args[stepIdx]!
            let extra := args.extract (stepIdx + 1) args.size
            if let .const sfn _ := stepFn.getAppFn then
              if isLocalConst localMods env sfn then
                if let some uStep ← try unfoldDefinition? stepFn catch _ => pure none then
                  stepFn := uStep
            return ← lambdaTelescope stepFn fun sxs sbody => do
              if sxs.size >= 2 then
                let belowId := sxs[sxs.size - 1]!.fvarId!
                isZeroBody ihFVars (belowFVars.push belowId) (mkAppN sbody extra) (bf - 1)
              else
                return false
      -- `T.casesOn`: check EVERY constructor branch applied to any trailing args!
      if let .str indN "casesOn" := gn then
        if let some (.inductInfo iv) := env.find? indN then
          let firstMinor := iv.numParams + 1 + iv.numIndices + 1
          let numCtors := iv.ctors.length
          if numCtors > 0 && args.size >= firstMinor + numCtors then
            let extra := args.extract (firstMinor + numCtors) args.size
            for ciIdx in [0:numCtors] do
              let br := args[firstMinor + ciIdx]!
              let cname := iv.ctors[ciIdx]!
              let nFields := match env.find? cname with | some (.ctorInfo ci) => ci.numFields | _ => 0
              let brOk ← lambdaTelescope br fun bxs bbody => do
                let applyExtra ←
                  if bxs.size <= nFields then
                    pure (mkAppN bbody extra)
                  else do
                    -- Some trailing parameters already abstracted into `br`: beta-apply `br` after constructor fields
                    let remParams := bxs.extract nFields bxs.size
                    let brRem ← mkLambdaFVars remParams bbody
                    pure ((mkAppN brRem extra).headBeta)
                isZeroBody ihFVars belowFVars applyExtra (bf - 1)
              if !brOk then return false
            return true
      -- `T.rec` / `T.recOn`: binders at index `>= ctor.numFields` in each minor are IHs!
      if let some (.recInfo rv) := env.find? gn then
        let firstMinor := rv.getFirstMinorIdx
        let numMinors := rv.numMinors
        if numMinors > 0 && args.size >= firstMinor + numMinors then
          let extra := args.extract (firstMinor + numMinors) args.size
          let indN := rv.getMajorInduct
          let ctors := match env.find? indN with | some (.inductInfo iv) => iv.ctors | _ => []
          if ctors.length == numMinors then
            for ciIdx in [0:numMinors] do
              let br := args[firstMinor + ciIdx]!
              let cname := ctors[ciIdx]!
              let nFields := match env.find? cname with | some (.ctorInfo ci) => ci.numFields | _ => 0
              let brOk ← lambdaTelescope br fun bxs bbody => do
                let mut ihs := ihFVars
                for j in [nFields:bxs.size] do
                  ihs := ihs.push bxs[j]!.fvarId!
                isZeroBody ihs belowFVars (mkAppN bbody extra) (bf - 1)
              if !brOk then return false
            return true
      -- Unfold local helper/matcher definitions (`foo.match_1`, `foo._f`, helper defs)
      if isLocalConst localMods env gn then
        if let some uExpr ← try unfoldDefinition? e catch _ => pure none then
          if uExpr != e then
            if ← isZeroBody ihFVars belowFVars uExpr (bf - 1) then return true
        if ← isStructurallyZeroLocalFn localMods gn fnStack' (depth - 1) then
          return true
    return false
  try
    isZeroBody #[] #[] di.value 24
  catch _ =>
    return false

/-- True iff `e` reduces to or algebraically equals zero (`0`, `Nat.zero`, `(0 : ℚ)`/`Rat.mk' 0 ...`,
`OfNat.ofNat _ 0 _`, `Zero.zero`, `n - n`, `n - (n + 1)`, `0 * n`, `n * 0`, `-0`, `0 + (n - n)`,
`0 ^ (n + 1)`, `n % 1`, `0 / k`, or unconditionally `omega`-provable `e = 0` — closes V4-MED-3, V5-MED-1 & V6-MED-1!). -/
partial def isZeroValueExpr (localMods : Array Name) (e : Expr) (fuel : Nat := 16) : MetaM Bool := do
  if fuel = 0 then return false
  -- Pass v30 V29-S1-HIGH-1 & HIGH-2: Check structural zero-ness on local functions BEFORE unfolding!
  let eRaw := e.consumeMData
  if let .const fnN _ := eRaw.getAppFn then
    if isLocalConst localMods (← getEnv) fnN then
      if ← isStructurallyZeroLocalFn localMods fnN then
        return true
  let e0 := (← unfoldLocalHead localMods e).consumeMData
  if let .const fnN0 _ := e0.getAppFn then
    if isLocalConst localMods (← getEnv) fnN0 then
      if ← isStructurallyZeroLocalFn localMods fnN0 then
        return true
  -- Check surface & algebraic zero forms BEFORE `whnf` (catches `(0 : ℚ)`, `n - n`, `0 * n`, `n * 0`, `-0`, `0 + (n - n)`, `0 ^ (n + 1)`, `n - (n + 1)`, `n % 1`!)
  let checkNode (x : Expr) : MetaM Bool := do
    if x == mkRawNatLit 0 || x == mkNatLit 0 || x.isConstOf ``Nat.zero then
      return true
    if x.isAppOf ``Zero.zero || x.isConstOf ``Zero.zero then
      return true
    if x.isAppOf ``OfNat.ofNat && x.getAppNumArgs >= 2 then
      if ← isZeroValueExpr localMods x.getAppArgs[1]! (fuel - 1) then return true
    if x.isAppOfArity ``Int.ofNat 1 then
      if ← isZeroValueExpr localMods x.appArg! (fuel - 1) then return true
    if x.isAppOfArity ``Int.toNat 1 then
      if ← isZeroValueExpr localMods x.appArg! (fuel - 1) then return true
      if ← isNegativeIntExpr localMods x.appArg! then return true
    if (x.isAppOf `Nat.cast || x.isAppOf ``NatCast.natCast ||
        x.isAppOf `Int.cast || x.isAppOf ``IntCast.intCast) && x.getAppNumArgs >= 1 then
      if ← isZeroValueExpr localMods x.getAppArgs.back! (fuel - 1) then return true
    if (x.isAppOf `Rat.ofInt || x.isAppOf `Rat.mk' || x.isAppOf `Rat.mk || x.isAppOf `mkRat) && x.getAppNumArgs >= 1 then
      if ← isZeroValueExpr localMods x.getAppArgs[0]! (fuel - 1) then return true
    if x.isAppOf ``Neg.neg && x.getAppNumArgs >= 3 then
      if ← isZeroValueExpr localMods x.getAppArgs[2]! (fuel - 1) then return true
    if x.isAppOfArity ``Int.neg 1 then
      if ← isZeroValueExpr localMods x.appArg! (fuel - 1) then return true
    -- Pass v16 S1-N3/N4 + Pass v17 S1-HIGH-1: Fixed-width `UInt*`/`Int*` `ofNat`/`ofInt` modular zero (incl. negative `Int8.ofInt (-256)`!)
    let fixedOfNatWidth? : Option (Nat × Bool × Expr) :=
      if x.isAppOf `UInt8.ofNat && x.getAppNumArgs >= 1 then some (8, false, x.getAppArgs[0]!)
      else if x.isAppOf `UInt16.ofNat && x.getAppNumArgs >= 1 then some (16, false, x.getAppArgs[0]!)
      else if x.isAppOf `UInt32.ofNat && x.getAppNumArgs >= 1 then some (32, false, x.getAppArgs[0]!)
      else if x.isAppOf `UInt64.ofNat && x.getAppNumArgs >= 1 then some (64, false, x.getAppArgs[0]!)
      else if x.isAppOf `USize.ofNat && x.getAppNumArgs >= 1 then some (0, false, x.getAppArgs[0]!)
      else if x.isAppOf `Int8.ofInt && x.getAppNumArgs >= 1 then some (8, true, x.getAppArgs[0]!)
      else if x.isAppOf `Int16.ofInt && x.getAppNumArgs >= 1 then some (16, true, x.getAppArgs[0]!)
      else if x.isAppOf `Int32.ofInt && x.getAppNumArgs >= 1 then some (32, true, x.getAppArgs[0]!)
      else if x.isAppOf `Int64.ofInt && x.getAppNumArgs >= 1 then some (64, true, x.getAppArgs[0]!)
      else if x.isAppOf `ISize.ofInt && x.getAppNumArgs >= 1 then some (0, true, x.getAppArgs[0]!)
      else none
    if let some (fw, isSigned, fArg) := fixedOfNatWidth? then
      if ← isZeroValueExpr localMods fArg (fuel - 1) then return true
      if fw > 0 then
        if isSigned then
          if (← intTwoAdicValMin localMods fArg fw) >= fw then return true
        else
          if (← natTwoAdicValMin localMods fArg fw) >= fw then return true
    -- Pass v16 S1-N10/N11: `Nat.sqrt` of zero & `Nat.log2` of `{0, 1}`!
    if x.isAppOf ``Nat.sqrt && x.getAppNumArgs >= 1 then
      if ← isZeroValueExpr localMods x.getAppArgs[0]! (fuel - 1) then return true
    if x.isAppOf ``Nat.log2 && x.getAppNumArgs >= 1 then
      let lgArg := x.getAppArgs[0]!
      if ← isZeroValueExpr localMods lgArg (fuel - 1) then return true
      if let some ub ← natUpperBoundTop? localMods lgArg then
        if ub <= 1 then return true
    -- Algebraic addition of two zero expressions (`0 + (n - n)`)
    let addPair? : Option (Expr × Expr) :=
      if x.isAppOf ``HAdd.hAdd && x.getAppNumArgs >= 6 then
        let a := x.getAppArgs; some (a[4]!, a[5]!)
      else if x.isAppOf ``Add.add && x.getAppNumArgs >= 4 then
        let a := x.getAppArgs; some (a[2]!, a[3]!)
      else if (x.isAppOf ``Nat.add || x.isAppOf ``Int.add) && x.getAppNumArgs >= 2 then
        let a := x.getAppArgs; some (a[0]!, a[1]!)
      else none
    if let some (lhs, rhs) := addPair? then
      if (← isZeroValueExpr localMods lhs (fuel - 1)) &&
         (← isZeroValueExpr localMods rhs (fuel - 1)) then
        return true
    -- Algebraic self-subtraction (`n - n`) AND truncated Nat subtraction (`n - (n + 1)`, `0 - k`)
    let subPair? : Option (Expr × Expr) :=
      if x.isAppOf ``HSub.hSub && x.getAppNumArgs >= 6 then
        let a := x.getAppArgs; some (a[4]!, a[5]!)
      else if x.isAppOf ``Sub.sub && x.getAppNumArgs >= 4 then
        let a := x.getAppArgs; some (a[2]!, a[3]!)
      else if (x.isAppOf ``Nat.sub || x.isAppOf ``Int.sub ||
               x.isAppOf `UInt8.sub || x.isAppOf `UInt16.sub || x.isAppOf `UInt32.sub || x.isAppOf `UInt64.sub || x.isAppOf `USize.sub ||
               x.isAppOf `Int8.sub || x.isAppOf `Int16.sub || x.isAppOf `Int32.sub || x.isAppOf `Int64.sub || x.isAppOf `ISize.sub) && x.getAppNumArgs >= 2 then
        let a := x.getAppArgs; some (a[0]!, a[1]!)
      else none
    if let some (lhs, rhs) := subPair? then
      let eqSame ← try withTransparency .default (withNewMCtxDepth (isDefEq lhs rhs)) catch _ => pure false
      if eqSame then return true
      let isNatSub ← try
          let lty ← withTransparency .default (whnf (← inferType lhs))
          pure (lty.isConstOf ``Nat)
        catch _ => pure false
      if isNatSub then
        if ← isZeroValueExpr localMods lhs (fuel - 1) then return true
        if ← natLeSyntactic localMods lhs rhs then return true
    -- Algebraic multiplication by zero (`0 * n`, `n * 0`) AND Pass v27 S1-HIGH-2 symbolic Nat zero-product
    -- (`a * ((d - a) / d) = 0`, `a * (1 - a) = 0`, `a * (k / (d + a)) = 0` for ANY modulus/symbol `d`!)
    let mulPair? : Option (Expr × Expr) :=
      if x.isAppOf ``HMul.hMul && x.getAppNumArgs >= 6 then
        let a := x.getAppArgs; some (a[4]!, a[5]!)
      else if x.isAppOf ``Mul.mul && x.getAppNumArgs >= 4 then
        let a := x.getAppArgs; some (a[2]!, a[3]!)
      else if (x.isAppOf ``Nat.mul || x.isAppOf ``Int.mul) && x.getAppNumArgs >= 2 then
        let a := x.getAppArgs; some (a[0]!, a[1]!)
      else none
    if let some (lhs, rhs) := mulPair? then
      if ← isZeroValueExpr localMods lhs (fuel - 1) then return true
      if ← isZeroValueExpr localMods rhs (fuel - 1) then return true
      let isNatMul ← try
          let lty ← withTransparency .default (whnf (← inferType lhs))
          pure (lty.isConstOf ``Nat)
        catch _ => pure false
      if isNatMul then
        let rec isNatZeroWhenPos (posE : Expr) (cand : Expr) (zf : Nat := 6) : MetaM Bool := do
          if zf == 0 then return false
          let cu := (← unfoldLocalHead localMods cand).consumeMData
          let cSub? : Option (Expr × Expr) :=
            if cu.isAppOf ``HSub.hSub && cu.getAppNumArgs >= 6 then let a := cu.getAppArgs; some (a[4]!, a[5]!)
            else if cu.isAppOf ``Sub.sub && cu.getAppNumArgs >= 4 then let a := cu.getAppArgs; some (a[2]!, a[3]!)
            else if cu.isAppOf ``Nat.sub && cu.getAppNumArgs >= 2 then let a := cu.getAppArgs; some (a[0]!, a[1]!)
            else none
          if let some (sl, sr) := cSub? then
            if ← isOneValueExpr localMods sl then
              if (← try withTransparency .default (withNewMCtxDepth (isDefEq sr posE)) catch _ => pure false) ||
                 (← natLeSyntactic localMods posE sr) then
                return true
          let cDiv? : Option (Expr × Expr) :=
            if cu.isAppOf ``HDiv.hDiv && cu.getAppNumArgs >= 6 then let a := cu.getAppArgs; some (a[4]!, a[5]!)
            else if cu.isAppOf ``Div.div && cu.getAppNumArgs >= 4 then let a := cu.getAppArgs; some (a[2]!, a[3]!)
            else if cu.isAppOf ``Nat.div && cu.getAppNumArgs >= 2 then let a := cu.getAppArgs; some (a[0]!, a[1]!)
            else none
          if let some (dn, dd) := cDiv? then
            let dnu := (← unfoldLocalHead localMods dn).consumeMData
            let numSub? : Option (Expr × Expr) :=
              if dnu.isAppOf ``HSub.hSub && dnu.getAppNumArgs >= 6 then let a := dnu.getAppArgs; some (a[4]!, a[5]!)
              else if dnu.isAppOf ``Sub.sub && dnu.getAppNumArgs >= 4 then let a := dnu.getAppArgs; some (a[2]!, a[3]!)
              else if dnu.isAppOf ``Nat.sub && dnu.getAppNumArgs >= 2 then let a := dnu.getAppArgs; some (a[0]!, a[1]!)
              else none
            if let some (kTop, subR) := numSub? then
              let matchesPos :=
                (← try withTransparency .default (withNewMCtxDepth (isDefEq subR posE)) catch _ => pure false) ||
                (← natLeSyntactic localMods posE subR)
              if matchesPos then
                if (← try withTransparency .default (withNewMCtxDepth (isDefEq kTop dd)) catch _ => pure false) ||
                   (← natLeSyntactic localMods kTop dd) then
                  return true
            let ddu := (← unfoldLocalHead localMods dd).consumeMData
            let denAdd? : Option (Expr × Expr) :=
              if ddu.isAppOf ``HAdd.hAdd && ddu.getAppNumArgs >= 6 then let a := ddu.getAppArgs; some (a[4]!, a[5]!)
              else if ddu.isAppOf ``Add.add && ddu.getAppNumArgs >= 4 then let a := ddu.getAppArgs; some (a[2]!, a[3]!)
              else if ddu.isAppOf ``Nat.add && ddu.getAppNumArgs >= 2 then let a := ddu.getAppArgs; some (a[0]!, a[1]!)
              else none
            if let some (da, db) := denAdd? then
              let aIsPos := (← try withTransparency .default (withNewMCtxDepth (isDefEq da posE)) catch _ => pure false) ||
                            (← natLeSyntactic localMods posE da)
              let bIsPos := (← try withTransparency .default (withNewMCtxDepth (isDefEq db posE)) catch _ => pure false) ||
                            (← natLeSyntactic localMods posE db)
              if aIsPos && ((← try withTransparency .default (withNewMCtxDepth (isDefEq dn db)) catch _ => pure false) ||
                            (← natLeSyntactic localMods dn db)) then
                return true
              if bIsPos && ((← try withTransparency .default (withNewMCtxDepth (isDefEq dn da)) catch _ => pure false) ||
                            (← natLeSyntactic localMods dn da)) then
                return true
          let cMul? : Option (Expr × Expr) :=
            if cu.isAppOf ``HMul.hMul && cu.getAppNumArgs >= 6 then let a := cu.getAppArgs; some (a[4]!, a[5]!)
            else if cu.isAppOf ``Mul.mul && cu.getAppNumArgs >= 4 then let a := cu.getAppArgs; some (a[2]!, a[3]!)
            else if cu.isAppOf ``Nat.mul && cu.getAppNumArgs >= 2 then let a := cu.getAppArgs; some (a[0]!, a[1]!)
            else none
          if let some (ma, mb) := cMul? then
            if (← isNatZeroWhenPos posE ma (zf - 1)) || (← isNatZeroWhenPos posE mb (zf - 1)) then
              return true
          return false
        if (← isNatZeroWhenPos lhs rhs) || (← isNatZeroWhenPos rhs lhs) then
          return true
    -- Zero raised to a positive exponent (`0 ^ (n + 1)`, `0 ^ 2`)
    let powPair? : Option (Expr × Expr) :=
      if x.isAppOf ``HPow.hPow && x.getAppNumArgs >= 6 then
        let a := x.getAppArgs; some (a[4]!, a[5]!)
      else if x.isAppOf ``Pow.pow && x.getAppNumArgs >= 4 then
        let a := x.getAppArgs; some (a[2]!, a[3]!)
      else if x.isAppOf ``Nat.pow && x.getAppNumArgs >= 2 then
        let a := x.getAppArgs; some (a[0]!, a[1]!)
      else none
    if let some (base, exp) := powPair? then
      if (← isZeroValueExpr localMods base (fuel - 1)) &&
         (← isPositiveNatOrIntExpr localMods exp) then
        return true
    -- Modulo by 1 (`n % 1`), modulo of 0 (`0 % k`), or self-modulo (`n % n`)
    let modPair? : Option (Expr × Expr) :=
      if x.isAppOf ``HMod.hMod && x.getAppNumArgs >= 6 then
        let a := x.getAppArgs; some (a[4]!, a[5]!)
      else if x.isAppOf ``Mod.mod && x.getAppNumArgs >= 4 then
        let a := x.getAppArgs; some (a[2]!, a[3]!)
      else if (x.isAppOf ``Nat.mod || x.isAppOf ``Int.emod || x.isAppOf ``Int.tmod ||
               x.isAppOf ``Int.fmod || x.isAppOf `Int.mod) && x.getAppNumArgs >= 2 then
        let a := x.getAppArgs; some (a[0]!, a[1]!)
      else none
    if let some (lhs, rhs) := modPair? then
      if ← isOneValueExpr localMods rhs then return true
      if ← isZeroValueExpr localMods lhs (fuel - 1) then return true
      let eqSame ← try withTransparency .default (withNewMCtxDepth (isDefEq lhs rhs)) catch _ => pure false
      if eqSame then return true
      if ← isPolyModZero localMods lhs rhs then return true
    -- Division of zero (`0 / k = 0`) AND truncating Nat division where `lhs < rhs` (`n / (n + 1) = 0`)
    let divPair? : Option (Expr × Expr) :=
      if x.isAppOf ``HDiv.hDiv && x.getAppNumArgs >= 6 then
        let a := x.getAppArgs; some (a[4]!, a[5]!)
      else if x.isAppOf ``Div.div && x.getAppNumArgs >= 4 then
        let a := x.getAppArgs; some (a[2]!, a[3]!)
      else if (x.isAppOf ``Nat.div || x.isAppOf ``Int.ediv || x.isAppOf ``Int.tdiv ||
               x.isAppOf ``Int.fdiv || x.isAppOf `Int.div) && x.getAppNumArgs >= 2 then
        let a := x.getAppArgs; some (a[0]!, a[1]!)
      else none
    if let some (lhs, rhs) := divPair? then
      if ← isZeroValueExpr localMods lhs (fuel - 1) then return true
      let isNatDiv ← try
          if x.isAppOf ``Nat.div then pure true
          else
            let lty ← withTransparency .default (whnf (← inferType lhs))
            pure (lty.isConstOf ``Nat)
        catch _ => pure false
      if isNatDiv then
        if ← isNatPolyLt localMods lhs rhs then return true
        -- Pass v16 S1-N5: `(x % m) / d = 0` unconditionally when `m == d` (even for `m = 0` since `/ 0 = 0`),
        -- OR when `m > 0` and `m <= d` (since `0 <= x % m < m <= d`)!
        let lhsU := (← unfoldLocalHead localMods lhs).consumeMData
        let lhsMod? : Option (Expr × Expr) :=
          if lhsU.isAppOf ``HMod.hMod && lhsU.getAppNumArgs >= 6 then let a := lhsU.getAppArgs; some (a[4]!, a[5]!)
          else if lhsU.isAppOf ``Mod.mod && lhsU.getAppNumArgs >= 4 then let a := lhsU.getAppArgs; some (a[2]!, a[3]!)
          else if lhsU.isAppOf ``Nat.mod && lhsU.getAppNumArgs >= 2 then let a := lhsU.getAppArgs; some (a[0]!, a[1]!)
          else none
        if let some (_, modRhs) := lhsMod? then
          let eqModDiv ← try withTransparency .default (withNewMCtxDepth (isDefEq modRhs rhs)) catch _ => pure false
          if eqModDiv then return true
          if ← isPositiveNatOrIntExpr localMods modRhs then
            if ← natLeSyntactic localMods modRhs rhs then return true
            if ← isNatPolyLt localMods modRhs (mkApp2 (mkConst ``Nat.add) rhs (mkNatLit 1)) then return true
    -- Pass v10 L2: Bitwise XOR self-cancellation (`n ^^^ n = 0`), AND with zero (`n &&& 0 = 0`),
    -- Nat `min` with zero (`min n 0 = 0`), and Nat right-shift annihilating constant (`1 >>> (n + 1) = 0`)!
    let xorPair? : Option (Expr × Expr) :=
      if x.isAppOf ``HXor.hXor && x.getAppNumArgs >= 6 then let a := x.getAppArgs; some (a[4]!, a[5]!)
      else if x.isAppOf ``XorOp.xor && x.getAppNumArgs >= 4 then let a := x.getAppArgs; some (a[2]!, a[3]!)
      else if (x.isAppOf ``Nat.xor || x.isAppOf `Int.xor ||
               x.isAppOf `UInt8.xor || x.isAppOf `UInt16.xor || x.isAppOf `UInt32.xor || x.isAppOf `UInt64.xor || x.isAppOf `USize.xor ||
               x.isAppOf `Int8.xor || x.isAppOf `Int16.xor || x.isAppOf `Int32.xor || x.isAppOf `Int64.xor || x.isAppOf `ISize.xor) && x.getAppNumArgs >= 2 then
        let a := x.getAppArgs; some (a[0]!, a[1]!)
      else none
    if let some (lhs, rhs) := xorPair? then
      let eqSame ← try withTransparency .default (withNewMCtxDepth (isDefEq lhs rhs)) catch _ => pure false
      if eqSame then return true
      if (← isZeroValueExpr localMods lhs (fuel - 1)) && (← isZeroValueExpr localMods rhs (fuel - 1)) then return true
    let andPair? : Option (Expr × Expr) :=
      if x.isAppOf ``HAnd.hAnd && x.getAppNumArgs >= 6 then let a := x.getAppArgs; some (a[4]!, a[5]!)
      else if x.isAppOf ``AndOp.and && x.getAppNumArgs >= 4 then let a := x.getAppArgs; some (a[2]!, a[3]!)
      else if x.isAppOf ``Nat.land && x.getAppNumArgs >= 2 then let a := x.getAppArgs; some (a[0]!, a[1]!)
      else none
    if let some (lhs, rhs) := andPair? then
      if ← isZeroValueExpr localMods lhs (fuel - 1) then return true
      if ← isZeroValueExpr localMods rhs (fuel - 1) then return true
    -- Pass v15 S1-1: `BitVec.toNat` on zero/self-cancelled `BitVec` (`BitVec.ofNat 8 n - BitVec.ofNat 8 n`, `bv ^^^ bv`, `0#w`, `BitVec.ofNat 0 _`)!
    let rec isZeroBitVecExpr (bv : Expr) (bf2 : Nat := 8) : MetaM Bool := do
      if bf2 == 0 then return false
      let bvu := (← unfoldLocalHead localMods bv).consumeMData
      if bvu.isAppOf ``Zero.zero || bvu.isConstOf ``Zero.zero || bvu.isAppOf `BitVec.zero then return true
      if bvu.isAppOf ``OfNat.ofNat && bvu.getAppNumArgs >= 2 then
        if ← isZeroValueExpr localMods bvu.getAppArgs[1]! (fuel - 1) then return true
      if bvu.isAppOf ``BitVec.ofNat && bvu.getAppNumArgs >= 2 then
        let a := bvu.getAppArgs
        if (← isZeroValueExpr localMods a[0]! (fuel - 1)) || (← isZeroValueExpr localMods a[1]! (fuel - 1)) then
          return true
        -- Pass v16 S1-N4: `BitVec.ofNat w v = 0#w` whenever `2^w | v` unconditionally (e.g. `BitVec.ofNat 8 (256 * n)`)!
        if let some wn ← getNatLitOptTop localMods a[0]! 6 then
          if wn == 0 then return true
          if wn <= 256 then
            if (← natTwoAdicValMin localMods a[1]! wn) >= wn then
              return true
            if wn <= 6 then
              if ← isPolyModZero localMods a[1]! (mkNatLit (1 <<< wn)) then
                return true
      if bvu.isAppOf `BitVec.ofInt && bvu.getAppNumArgs >= 2 then
        let a := bvu.getAppArgs
        if (← isZeroValueExpr localMods a[0]! (fuel - 1)) || (← isZeroValueExpr localMods a[1]! (fuel - 1)) then
          return true
        if let some wn ← getNatLitOptTop localMods a[0]! 6 then
          if wn == 0 then return true
          if wn <= 256 then
            if (← intTwoAdicValMin localMods a[1]! wn) >= wn then
              return true
      let bvSubP? : Option (Expr × Expr) :=
        if bvu.isAppOf ``HSub.hSub && bvu.getAppNumArgs >= 6 then let a := bvu.getAppArgs; some (a[4]!, a[5]!)
        else if bvu.isAppOf ``Sub.sub && bvu.getAppNumArgs >= 4 then let a := bvu.getAppArgs; some (a[2]!, a[3]!)
        else if bvu.isAppOf `BitVec.sub && bvu.getAppNumArgs >= 3 then let a := bvu.getAppArgs; some (a[1]!, a[2]!)
        else none
      if let some (ba, bb) := bvSubP? then
        let eqS ← try withTransparency .default (withNewMCtxDepth (isDefEq ba bb)) catch _ => pure false
        if eqS then return true
        if (← isZeroBitVecExpr ba (bf2 - 1)) && (← isZeroBitVecExpr bb (bf2 - 1)) then return true
      let bvXorP? : Option (Expr × Expr) :=
        if bvu.isAppOf ``HXor.hXor && bvu.getAppNumArgs >= 6 then let a := bvu.getAppArgs; some (a[4]!, a[5]!)
        else if bvu.isAppOf ``XorOp.xor && bvu.getAppNumArgs >= 4 then let a := bvu.getAppArgs; some (a[2]!, a[3]!)
        else if bvu.isAppOf `BitVec.xor && bvu.getAppNumArgs >= 3 then let a := bvu.getAppArgs; some (a[1]!, a[2]!)
        else none
      if let some (ba, bb) := bvXorP? then
        let eqS ← try withTransparency .default (withNewMCtxDepth (isDefEq ba bb)) catch _ => pure false
        if eqS then return true
        if (← isZeroBitVecExpr ba (bf2 - 1)) && (← isZeroBitVecExpr bb (bf2 - 1)) then return true
      let bvMulAndP? : Option (Expr × Expr) :=
        if (bvu.isAppOf ``HMul.hMul || bvu.isAppOf ``HAnd.hAnd) && bvu.getAppNumArgs >= 6 then let a := bvu.getAppArgs; some (a[4]!, a[5]!)
        else if (bvu.isAppOf ``Mul.mul || bvu.isAppOf ``AndOp.and) && bvu.getAppNumArgs >= 4 then let a := bvu.getAppArgs; some (a[2]!, a[3]!)
        else if (bvu.isAppOf `BitVec.mul || bvu.isAppOf `BitVec.and) && bvu.getAppNumArgs >= 3 then let a := bvu.getAppArgs; some (a[1]!, a[2]!)
        else none
      if let some (ba, bb) := bvMulAndP? then
        if (← isZeroBitVecExpr ba (bf2 - 1)) || (← isZeroBitVecExpr bb (bf2 - 1)) then return true
      let bvAddP? : Option (Expr × Expr) :=
        if bvu.isAppOf ``HAdd.hAdd && bvu.getAppNumArgs >= 6 then let a := bvu.getAppArgs; some (a[4]!, a[5]!)
        else if bvu.isAppOf ``Add.add && bvu.getAppNumArgs >= 4 then let a := bvu.getAppArgs; some (a[2]!, a[3]!)
        else if bvu.isAppOf `BitVec.add && bvu.getAppNumArgs >= 3 then let a := bvu.getAppArgs; some (a[1]!, a[2]!)
        else none
      if let some (ba, bb) := bvAddP? then
        if (← isZeroBitVecExpr ba (bf2 - 1)) && (← isZeroBitVecExpr bb (bf2 - 1)) then return true
      -- Pass v23 S1-HIGH-1: `BitVec.append` (`++`) and width-changing casts (`zeroExtend`/`setWidth`/`signExtend`/`truncate`)!
      let bvAppP? : Option (Expr × Expr) :=
        if bvu.isAppOf ``HAppend.hAppend && bvu.getAppNumArgs >= 6 then let a := bvu.getAppArgs; some (a[4]!, a[5]!)
        else if bvu.isAppOf `BitVec.append && bvu.getAppNumArgs >= 4 then let a := bvu.getAppArgs; some (a[2]!, a[3]!)
        else none
      if let some (ba, bb) := bvAppP? then
        if (← isZeroValueExpr localMods ba (fuel - 1)) && (← isZeroValueExpr localMods bb (fuel - 1)) then
          return true
      if (bvu.isAppOf `BitVec.zeroExtend || bvu.isAppOf `BitVec.setWidth ||
          bvu.isAppOf `BitVec.signExtend || bvu.isAppOf `BitVec.truncate ||
          bvu.isAppOf `BitVec.setWidth' || bvu.isAppOf `BitVec.extractLsb' ||
          bvu.isAppOf `BitVec.extractLsb) && bvu.getAppNumArgs >= 2 then
        let a := bvu.getAppArgs
        if ← isZeroValueExpr localMods a[a.size - 1]! (fuel - 1) then
          return true
      return false
    -- Pass v27 S1-HIGH-1: Unwrap `BitVec.toNat`/`toInt` and `UInt*`/`Int*`/`USize`/`ISize` `.toNat`/`.toInt`/`.toBitVec`
    -- directly into `isZeroValueExpr` so ALL fixed-width shift/mask/mul/sub/xor zero detectors apply identically!
    if (x.isAppOf ``BitVec.toNat || x.isAppOf `BitVec.toInt) && x.getAppNumArgs >= 2 then
      if (← isZeroValueExpr localMods x.getAppArgs[0]! (fuel - 1)) ||
         (← isZeroValueExpr localMods x.getAppArgs[1]! (fuel - 1)) ||
         (← isZeroBitVecExpr x.getAppArgs[1]!) then
        return true
    if (x.isAppOf `UInt8.toNat || x.isAppOf `UInt16.toNat || x.isAppOf `UInt32.toNat ||
        x.isAppOf `UInt64.toNat || x.isAppOf `USize.toNat ||
        x.isAppOf `UInt8.toBitVec || x.isAppOf `UInt16.toBitVec || x.isAppOf `UInt32.toBitVec ||
        x.isAppOf `UInt64.toBitVec || x.isAppOf `USize.toBitVec ||
        x.isAppOf `Int8.toInt || x.isAppOf `Int16.toInt || x.isAppOf `Int32.toInt ||
        x.isAppOf `Int64.toInt || x.isAppOf `ISize.toInt ||
        x.isAppOf `Int8.toBitVec || x.isAppOf `Int16.toBitVec || x.isAppOf `Int32.toBitVec ||
        x.isAppOf `Int64.toBitVec || x.isAppOf `ISize.toBitVec) && x.getAppNumArgs >= 1 then
      if ← isZeroValueExpr localMods x.getAppArgs[0]! (fuel - 1) then
        return true
    -- Pass v16 S1-N1/N2/N4 + Pass v17 + Pass v23 + Pass v24 + Pass v27 S1-HIGH-1: Direct `BitVec`/`UInt*`/`Int*` zero divisors
    -- up to width 65536, including `++`, `extractLsb'`/`extractLsb`, and `zeroExtend`/`setWidth`/`signExtend`/`truncate`!
    let getFixedWidthOfExpr (ex : Expr) : MetaM (Option Nat) := do
      try
        let ty ← withTransparency .default (whnf (← inferType ex))
        if ty.isAppOf ``BitVec && ty.getAppNumArgs >= 1 then
          if let some wn ← getNatLitOptTop localMods ty.getAppArgs[0]! 6 then
            if wn <= 65536 then return some wn
        if ty.isConstOf `UInt8 || ty.isConstOf `Int8 then return some 8
        if ty.isConstOf `UInt16 || ty.isConstOf `Int16 then return some 16
        if ty.isConstOf `UInt32 || ty.isConstOf `Int32 then return some 32
        if ty.isConstOf `UInt64 || ty.isConstOf `Int64 then return some 64
        return none
      catch _ => return none
    if x.isAppOf ``BitVec.ofNat || x.isAppOf `BitVec.ofInt || x.isAppOf `BitVec.zero ||
       x.isAppOf `BitVec.sub || x.isAppOf `BitVec.xor || x.isAppOf `BitVec.mul ||
       x.isAppOf `BitVec.and || x.isAppOf `BitVec.or || x.isAppOf `BitVec.add ||
       x.isAppOf `BitVec.shiftLeft || x.isAppOf `BitVec.ushiftRight || x.isAppOf `BitVec.umod ||
       x.isAppOf `BitVec.neg ||
       x.isAppOf `BitVec.append || x.isAppOf `BitVec.zeroExtend ||
       x.isAppOf `BitVec.setWidth || x.isAppOf `BitVec.signExtend ||
       x.isAppOf `BitVec.truncate || x.isAppOf `BitVec.setWidth' ||
       x.isAppOf `BitVec.extractLsb' || x.isAppOf `BitVec.extractLsb ||
       x.isAppOf ``HAppend.hAppend then
      if ← isZeroBitVecExpr x then return true
      if let some wn ← getFixedWidthOfExpr x then
        let loBits ← fixedModTwoAdicValMin localMods x wn
        let hiBits ← fixedMaxActiveBits localMods x wn
        if loBits >= wn || hiBits == 0 || loBits >= hiBits then return true
    else if x.isAppOf ``HSub.hSub || x.isAppOf ``Sub.sub || x.isAppOf ``HXor.hXor || x.isAppOf ``XorOp.xor ||
            x.isAppOf ``HMul.hMul || x.isAppOf ``Mul.mul || x.isAppOf ``HAnd.hAnd || x.isAppOf ``AndOp.and ||
            x.isAppOf ``HOr.hOr || x.isAppOf ``OrOp.or ||
            x.isAppOf ``HAdd.hAdd || x.isAppOf ``Add.add || x.isAppOf ``HShiftLeft.hShiftLeft || x.isAppOf ``ShiftLeft.shiftLeft ||
            x.isAppOf ``HShiftRight.hShiftRight || x.isAppOf ``ShiftRight.shiftRight ||
            x.isAppOf ``HMod.hMod || x.isAppOf ``Mod.mod ||
            x.isAppOf `UInt8.mul || x.isAppOf `UInt16.mul || x.isAppOf `UInt32.mul || x.isAppOf `UInt64.mul ||
            x.isAppOf `UInt8.shiftLeft || x.isAppOf `UInt16.shiftLeft || x.isAppOf `UInt32.shiftLeft || x.isAppOf `UInt64.shiftLeft ||
            x.isAppOf `UInt8.shiftRight || x.isAppOf `UInt16.shiftRight || x.isAppOf `UInt32.shiftRight || x.isAppOf `UInt64.shiftRight ||
            x.isAppOf `UInt8.land || x.isAppOf `UInt16.land || x.isAppOf `UInt32.land || x.isAppOf `UInt64.land ||
            x.isAppOf `UInt8.lor || x.isAppOf `UInt16.lor || x.isAppOf `UInt32.lor || x.isAppOf `UInt64.lor ||
            x.isAppOf `UInt8.xor || x.isAppOf `UInt16.xor || x.isAppOf `UInt32.xor || x.isAppOf `UInt64.xor ||
            x.isAppOf `UInt8.add || x.isAppOf `UInt16.add || x.isAppOf `UInt32.add || x.isAppOf `UInt64.add ||
            x.isAppOf `UInt8.sub || x.isAppOf `UInt16.sub || x.isAppOf `UInt32.sub || x.isAppOf `UInt64.sub ||
            x.isAppOf `UInt8.mod || x.isAppOf `UInt16.mod || x.isAppOf `UInt32.mod || x.isAppOf `UInt64.mod ||
            x.isAppOf `Int8.mul || x.isAppOf `Int16.mul || x.isAppOf `Int32.mul || x.isAppOf `Int64.mul ||
            x.isAppOf `Int8.shiftLeft || x.isAppOf `Int16.shiftLeft || x.isAppOf `Int32.shiftLeft || x.isAppOf `Int64.shiftLeft ||
            x.isAppOf `Int8.land || x.isAppOf `Int16.land || x.isAppOf `Int32.land || x.isAppOf `Int64.land ||
            x.isAppOf `Int8.lor || x.isAppOf `Int16.lor || x.isAppOf `Int32.lor || x.isAppOf `Int64.lor ||
            x.isAppOf `Int8.xor || x.isAppOf `Int16.xor || x.isAppOf `Int32.xor || x.isAppOf `Int64.xor ||
            x.isAppOf `Int8.add || x.isAppOf `Int16.add || x.isAppOf `Int32.add || x.isAppOf `Int64.add ||
            x.isAppOf `Int8.sub || x.isAppOf `Int16.sub || x.isAppOf `Int32.sub || x.isAppOf `Int64.sub then
      let a := x.getAppArgs
      let fastSkip := a.size >= 1 && (a[0]!.isConstOf ``Nat || a[0]!.isConstOf ``Int)
      if !fastSkip then
        if let some wn ← getFixedWidthOfExpr x then
          let loBits ← fixedModTwoAdicValMin localMods x wn
          let hiBits ← fixedMaxActiveBits localMods x wn
          if loBits >= wn || hiBits == 0 || loBits >= hiBits then return true
          if ← isZeroBitVecExpr x then return true
    if x.isAppOf ``Fin.val && x.getAppNumArgs >= 2 then
      let fArg := x.getAppArgs[1]!.consumeMData
      match fArg with
      | .proj ``BitVec 0 bv =>
        if ← isZeroBitVecExpr bv then return true
      | _ =>
        if fArg.isAppOf `BitVec.toFin && fArg.getAppNumArgs >= 2 then
          if ← isZeroBitVecExpr fArg.getAppArgs[1]! then return true
    -- Pass v15 S1-1 + Pass v16 S1-N7/N8: Exact `List.length` and `Array.size` (including `List.tail`, `List.dropLast`, `Array.pop`, `Array.push`)!
    let rec exactListLen? (le : Expr) (lf2 : Nat := 10) : MetaM (Option Nat) := do
      if lf2 == 0 then return none
      let lu := (← unfoldLocalHead localMods le).consumeMData
      if lu.isAppOf ``List.nil || lu.isConstOf ``List.nil then return some 0
      if lu.isAppOf ``List.cons && lu.getAppNumArgs >= 3 then
        return (← exactListLen? lu.getAppArgs[2]! (lf2 - 1)).map (· + 1)
      if lu.isAppOf `List.concat && lu.getAppNumArgs >= 3 then
        return (← exactListLen? lu.getAppArgs[1]! (lf2 - 1)).map (· + 1)
      if (lu.isAppOf ``List.tail || lu.isAppOf `List.dropLast) && lu.getAppNumArgs >= 2 then
        return (← exactListLen? lu.getAppArgs[1]! (lf2 - 1)).map (· - 1)
      if lu.isAppOf `List.tail! && lu.getAppNumArgs >= 3 then
        return (← exactListLen? lu.getAppArgs[2]! (lf2 - 1)).map (· - 1)
      if lu.isAppOf `List.tailD && lu.getAppNumArgs >= 3 then
        if let some l0 ← exactListLen? lu.getAppArgs[1]! (lf2 - 1) then
          if l0 == 0 then return ← exactListLen? lu.getAppArgs[2]! (lf2 - 1)
          return some (l0 - 1)
      if lu.isAppOf ``List.replicate && lu.getAppNumArgs >= 3 then
        return ← getNatLitOptTop localMods lu.getAppArgs[1]! 6
      if lu.isAppOf ``List.range && lu.getAppNumArgs >= 1 then
        return ← getNatLitOptTop localMods lu.getAppArgs[0]! 6
      if lu.isAppOf ``List.take && lu.getAppNumArgs >= 3 then
        if let some kv ← getNatLitOptTop localMods lu.getAppArgs[1]! 6 then
          if kv == 0 then return some 0
          if let some l0 ← exactListLen? lu.getAppArgs[2]! (lf2 - 1) then
            return some (min kv l0)
      if lu.isAppOf ``List.drop && lu.getAppNumArgs >= 3 then
        let dropK := lu.getAppArgs[1]!
        let dropSrc := (← unfoldLocalHead localMods lu.getAppArgs[2]!).consumeMData
        if let (some kv, some l0) := (← getNatLitOptTop localMods dropK 6, ← exactListLen? dropSrc (lf2 - 1)) then
          return some (l0 - kv)
        if dropSrc.isAppOf ``List.replicate && dropSrc.getAppNumArgs >= 3 then
          let nExpr := dropSrc.getAppArgs[1]!
          if (← areProvablyEqualTerms localMods dropK nExpr) || (← isNatPolyLt localMods nExpr dropK) then
            return some 0
        if dropSrc.isAppOf ``List.range && dropSrc.getAppNumArgs >= 1 then
          let nExpr := dropSrc.getAppArgs[0]!
          if (← areProvablyEqualTerms localMods dropK nExpr) || (← isNatPolyLt localMods nExpr dropK) then
            return some 0
      if (lu.isAppOf `String.toList || lu.isAppOf `String.data) && lu.getAppNumArgs >= 1 then
        let sArg := (← unfoldLocalHead localMods lu.getAppArgs[0]!).consumeMData
        if sArg == .lit (.strVal "") then return some 0
        if sArg.isAppOf `String.mk && sArg.getAppNumArgs >= 1 then
          return ← exactListLen? sArg.getAppArgs[0]! (lf2 - 1)
      if (lu.isAppOf ``List.filter || lu.isAppOf `List.takeWhile) && lu.getAppNumArgs >= 3 then
        if ← isConstFalseBoolFn localMods lu.getAppArgs[1]! then return some 0
        if (← exactListLen? lu.getAppArgs[2]! (lf2 - 1)) == some 0 then return some 0
      if lu.isAppOf `List.dropWhile && lu.getAppNumArgs >= 3 then
        if ← isConstTrueBoolFn localMods lu.getAppArgs[1]! then return some 0
        if (← exactListLen? lu.getAppArgs[2]! (lf2 - 1)) == some 0 then return some 0
      if lu.isAppOf `List.filterMap && lu.getAppNumArgs >= 4 then
        if ← isConstNoneOptionFn localMods lu.getAppArgs[2]! then return some 0
        if (← exactListLen? lu.getAppArgs[3]! (lf2 - 1)) == some 0 then return some 0
      if (lu.isAppOf `List.flatMap || lu.isAppOf `List.bind) && lu.getAppNumArgs >= 4 then
        if ← isConstEmptyListFn localMods lu.getAppArgs[2]! then return some 0
        if (← exactListLen? lu.getAppArgs[3]! (lf2 - 1)) == some 0 then return some 0
      if (lu.isAppOf ``List.map || lu.isAppOf ``List.mapTR) && lu.getAppNumArgs >= 4 then
        return ← exactListLen? lu.getAppArgs[3]! (lf2 - 1)
      if lu.isAppOf ``List.reverse && lu.getAppNumArgs >= 2 then
        return ← exactListLen? lu.getAppArgs[1]! (lf2 - 1)
      if lu.isAppOf ``List.append && lu.getAppNumArgs >= 3 then
        if let (some l1, some l2) := (← exactListLen? lu.getAppArgs[1]! (lf2 - 1), ← exactListLen? lu.getAppArgs[2]! (lf2 - 1)) then
          return some (l1 + l2)
      if lu.isAppOf ``HAppend.hAppend && lu.getAppNumArgs >= 6 then
        if let (some l1, some l2) := (← exactListLen? lu.getAppArgs[4]! (lf2 - 1), ← exactListLen? lu.getAppArgs[5]! (lf2 - 1)) then
          return some (l1 + l2)
      return none
    let rec exactArraySize? (ae : Expr) (af2 : Nat := 10) : MetaM (Option Nat) := do
      if af2 == 0 then return none
      let au := (← unfoldLocalHead localMods ae).consumeMData
      if au.isAppOf `Array.empty || au.isConstOf `Array.empty || au.isAppOf `Array.mkEmpty then return some 0
      if (au.isAppOf ``Array.mk || au.isAppOf ``List.toArray) && au.getAppNumArgs >= 2 then
        return ← exactListLen? au.getAppArgs[1]!
      if au.isAppOf `Array.push && au.getAppNumArgs >= 3 then
        return (← exactArraySize? au.getAppArgs[1]! (af2 - 1)).map (· + 1)
      if au.isAppOf `Array.pop && au.getAppNumArgs >= 2 then
        return (← exactArraySize? au.getAppArgs[1]! (af2 - 1)).map (· - 1)
      if au.isAppOf `Array.shrink && au.getAppNumArgs >= 3 then
        if let some kv ← getNatLitOptTop localMods au.getAppArgs[2]! 6 then
          if kv == 0 then return some 0
          if let some s0 ← exactArraySize? au.getAppArgs[1]! (af2 - 1) then
            return some (min kv s0)
        if ← isZeroValueExpr localMods au.getAppArgs[2]! (fuel - 1) then return some 0
      if au.isAppOf `Array.extract && au.getAppNumArgs >= 4 then
        let aStart := au.getAppArgs[2]!
        let aStop := au.getAppArgs[3]!
        if (← areProvablyEqualTerms localMods aStart aStop) || (← isNatPolyLt localMods aStop aStart) then
          return some 0
        if let (some stV, some spV) := (← getNatLitOptTop localMods aStart 6, ← getNatLitOptTop localMods aStop 6) then
          if stV >= spV then return some 0
        if (← exactArraySize? au.getAppArgs[1]! (af2 - 1)) == some 0 then return some 0
      if (au.isAppOf `Array.filter || au.isAppOf `Array.takeWhile) && au.getAppNumArgs >= 3 then
        if ← isConstFalseBoolFn localMods au.getAppArgs[1]! then return some 0
        if (← exactArraySize? au.getAppArgs[2]! (af2 - 1)) == some 0 then return some 0
      if au.isAppOf `Array.filterMap && au.getAppNumArgs >= 4 then
        if ← isConstNoneOptionFn localMods au.getAppArgs[2]! then return some 0
        if (← exactArraySize? au.getAppArgs[3]! (af2 - 1)) == some 0 then return some 0
      if au.isAppOf `Array.flatMap && au.getAppNumArgs >= 4 then
        if ← isConstEmptyArrayFn localMods au.getAppArgs[2]! then return some 0
        if (← exactArraySize? au.getAppArgs[3]! (af2 - 1)) == some 0 then return some 0
      if (au.isAppOf ``Array.replicate || au.isAppOf `Array.mkArray) && au.getAppNumArgs >= 3 then
        return ← getNatLitOptTop localMods au.getAppArgs[1]! 6
      if au.isAppOf `Array.reverse && au.getAppNumArgs >= 2 then
        return ← exactArraySize? au.getAppArgs[1]! (af2 - 1)
      if (au.isAppOf `Array.map || au.isAppOf `Array.mapM) && au.getAppNumArgs >= 4 then
        return ← exactArraySize? au.getAppArgs[3]! (af2 - 1)
      if au.isAppOf `Array.append && au.getAppNumArgs >= 3 then
        if let (some s1, some s2) := (← exactArraySize? au.getAppArgs[1]! (af2 - 1), ← exactArraySize? au.getAppArgs[2]! (af2 - 1)) then
          return some (s1 + s2)
      if au.isAppOf ``HAppend.hAppend && au.getAppNumArgs >= 6 then
        if let (some s1, some s2) := (← exactArraySize? au.getAppArgs[4]! (af2 - 1), ← exactArraySize? au.getAppArgs[5]! (af2 - 1)) then
          return some (s1 + s2)
      return none
    if x.isAppOf ``List.length && x.getAppNumArgs >= 2 then
      let xsU := (← unfoldLocalHead localMods x.getAppArgs[1]!).consumeMData
      if (← exactListLen? xsU) == some 0 then return true
      if xsU.isAppOf ``Array.toList && xsU.getAppNumArgs >= 2 then
        if (← exactArraySize? xsU.getAppArgs[1]!) == some 0 then return true
      if xsU.isAppOf ``List.replicate && xsU.getAppNumArgs >= 3 then
        if ← isZeroValueExpr localMods xsU.getAppArgs[1]! (fuel - 1) then return true
      if xsU.isAppOf ``List.take && xsU.getAppNumArgs >= 3 then
        if ← isZeroValueExpr localMods xsU.getAppArgs[1]! (fuel - 1) then return true
      if xsU.isAppOf ``List.drop && xsU.getAppNumArgs >= 3 then
        let kArg := xsU.getAppArgs[1]!
        let lArg := xsU.getAppArgs[2]!
        if let some lLen ← exactListLen? lArg then
          if lLen == 0 then return true
          if ← isNatPolyLt localMods (mkNatLit (lLen - 1)) kArg then return true
    if x.isAppOf ``Array.size && x.getAppNumArgs >= 2 then
      let arrU := (← unfoldLocalHead localMods x.getAppArgs[1]!).consumeMData
      if (← exactArraySize? arrU) == some 0 then return true
      if (arrU.isAppOf ``Array.replicate || arrU.isAppOf `Array.mkArray) && arrU.getAppNumArgs >= 3 then
        if ← isZeroValueExpr localMods arrU.getAppArgs[1]! (fuel - 1) then return true
    if (x.isAppOf ``String.length || x.isAppOf `String.utf8ByteSize) && x.getAppNumArgs >= 1 then
      let sU := (← unfoldLocalHead localMods x.getAppArgs[0]!).consumeMData
      match sU with
      | .lit (.strVal s) => if s.isEmpty then return true
      | _ => pure ()
    -- Pass v14 S1-F1 + Pass v15 S1-1: Sound 64-bit abstract bitmask domain `(knownZeroLow, highBitsZero)` over `Nat`!
    -- Runs across `&&&`, `%`, `>>>`, AND `/` — catching `(2 * n) &&& 1`, `(n <<< (k + 1)) &&& 1`,
    -- `(2 ^ (k + 1) * n) &&& 1`, `(n &&& 7) >>> 3`, `(n &&& 7) / 8`, `(n <<< 4) % 16`, with ZERO false positives!
    let rshiftPair? : Option (Expr × Expr) :=
      if x.isAppOf ``HShiftRight.hShiftRight && x.getAppNumArgs >= 6 then let a := x.getAppArgs; some (a[4]!, a[5]!)
      else if x.isAppOf ``ShiftRight.shiftRight && x.getAppNumArgs >= 4 then let a := x.getAppArgs; some (a[2]!, a[3]!)
      else if x.isAppOf ``Nat.shiftRight && x.getAppNumArgs >= 2 then let a := x.getAppArgs; some (a[0]!, a[1]!)
      else none
    if andPair?.isSome || modPair?.isSome || rshiftPair?.isSome || divPair?.isSome then
      let all64 : Nat := (1 <<< 64) - 1
      let countTrailingZeros64 (zMask : Nat) : Nat :=
        let rec go (i : Nat) : Nat :=
          if i >= 64 then 64
          else if ((zMask >>> i) &&& 1) == 1 then go (i + 1)
          else i
        go 0
      let rec getNatLitOpt (ex : Expr) (f2 : Nat := 6) : MetaM (Option Nat) := do
        if f2 == 0 then return none
        let xu := (← unfoldLocalHead localMods ex).consumeMData
        match xu with
        | .lit (.natVal v) => return some v
        | _ =>
          if xu.isConstOf ``Nat.zero || xu.isConstOf ``Zero.zero || xu.isAppOf ``Zero.zero then return some 0
          if xu.isAppOf ``OfNat.ofNat && xu.getAppNumArgs >= 2 then return ← getNatLitOpt xu.getAppArgs[1]! (f2 - 1)
          if xu.isAppOfArity ``Nat.succ 1 then
            if let some v ← getNatLitOpt xu.appArg! (f2 - 1) then return some (v + 1)
          if xu.isAppOf ``HPow.hPow && xu.getAppNumArgs >= 6 then
            let a := xu.getAppArgs
            if let (some b, some k) := (← getNatLitOpt a[4]! (f2 - 1), ← getNatLitOpt a[5]! (f2 - 1)) then
              if b <= 16 && k <= 64 then return some (b ^ k)
          if xu.isAppOf ``Nat.pow && xu.getAppNumArgs >= 2 then
            let a := xu.getAppArgs
            if let (some b, some k) := (← getNatLitOpt a[0]! (f2 - 1), ← getNatLitOpt a[1]! (f2 - 1)) then
              if b <= 16 && k <= 64 then return some (b ^ k)
          return none
      let rec natConstLowerBound (ex : Expr) (f2 : Nat := 6) : MetaM Nat := do
        if f2 == 0 then return 0
        if let some v ← getNatLitOpt ex f2 then return v
        let xu := (← unfoldLocalHead localMods ex).consumeMData
        if xu.isAppOfArity ``Nat.succ 1 then
          return min 64 (1 + (← natConstLowerBound xu.appArg! (f2 - 1)))
        if xu.isAppOf ``HAdd.hAdd && xu.getAppNumArgs >= 6 then
          let a := xu.getAppArgs
          return min 64 ((← natConstLowerBound a[4]! (f2 - 1)) + (← natConstLowerBound a[5]! (f2 - 1)))
        if xu.isAppOf ``Nat.add && xu.getAppNumArgs >= 2 then
          let a := xu.getAppArgs
          return min 64 ((← natConstLowerBound a[0]! (f2 - 1)) + (← natConstLowerBound a[1]! (f2 - 1)))
        if xu.isAppOf ``HMul.hMul && xu.getAppNumArgs >= 6 then
          let a := xu.getAppArgs
          return min 64 ((← natConstLowerBound a[4]! (f2 - 1)) * (← natConstLowerBound a[5]! (f2 - 1)))
        if xu.isAppOf ``Nat.mul && xu.getAppNumArgs >= 2 then
          let a := xu.getAppArgs
          return min 64 ((← natConstLowerBound a[0]! (f2 - 1)) * (← natConstLowerBound a[1]! (f2 - 1)))
        if ← isPositiveNatOrIntExpr localMods xu then return 1
        return 0
      let rec bitMaskOf (ex : Expr) (bf : Nat := 16) : MetaM (Nat × Bool) := do
        if bf == 0 then return (0, false)
        let xu := (← unfoldLocalHead localMods ex).consumeMData
        if let some v ← getNatLitOpt xu then
          if v < (1 <<< 64) then
            return (all64 ^^^ (v &&& all64), true)
          else
            return (all64 ^^^ (v &&& all64), false)
        if xu.isAppOf ``HAnd.hAnd && xu.getAppNumArgs >= 6 then
          let a := xu.getAppArgs
          let (za, ha) ← bitMaskOf a[4]! (bf - 1)
          let (zb, hb) ← bitMaskOf a[5]! (bf - 1)
          return (za ||| zb, ha || hb)
        if xu.isAppOf ``AndOp.and && xu.getAppNumArgs >= 4 then
          let a := xu.getAppArgs
          let (za, ha) ← bitMaskOf a[2]! (bf - 1)
          let (zb, hb) ← bitMaskOf a[3]! (bf - 1)
          return (za ||| zb, ha || hb)
        if xu.isAppOf ``Nat.land && xu.getAppNumArgs >= 2 then
          let a := xu.getAppArgs
          let (za, ha) ← bitMaskOf a[0]! (bf - 1)
          let (zb, hb) ← bitMaskOf a[1]! (bf - 1)
          return (za ||| zb, ha || hb)
        if xu.isAppOf ``HOr.hOr && xu.getAppNumArgs >= 6 then
          let a := xu.getAppArgs
          let (za, ha) ← bitMaskOf a[4]! (bf - 1)
          let (zb, hb) ← bitMaskOf a[5]! (bf - 1)
          return (za &&& zb, ha && hb)
        if xu.isAppOf ``Nat.lor && xu.getAppNumArgs >= 2 then
          let a := xu.getAppArgs
          let (za, ha) ← bitMaskOf a[0]! (bf - 1)
          let (zb, hb) ← bitMaskOf a[1]! (bf - 1)
          return (za &&& zb, ha && hb)
        if xu.isAppOf ``HXor.hXor && xu.getAppNumArgs >= 6 then
          let a := xu.getAppArgs
          let eqS ← try withTransparency .default (withNewMCtxDepth (isDefEq a[4]! a[5]!)) catch _ => pure false
          if eqS then return (all64, true)
          let (za, ha) ← bitMaskOf a[4]! (bf - 1)
          let (zb, hb) ← bitMaskOf a[5]! (bf - 1)
          return (za &&& zb, ha && hb)
        if xu.isAppOf ``Nat.xor && xu.getAppNumArgs >= 2 then
          let a := xu.getAppArgs
          let eqS ← try withTransparency .default (withNewMCtxDepth (isDefEq a[0]! a[1]!)) catch _ => pure false
          if eqS then return (all64, true)
          let (za, ha) ← bitMaskOf a[0]! (bf - 1)
          let (zb, hb) ← bitMaskOf a[1]! (bf - 1)
          return (za &&& zb, ha && hb)
        let shlP? : Option (Expr × Expr) :=
          if xu.isAppOf ``HShiftLeft.hShiftLeft && xu.getAppNumArgs >= 6 then let a := xu.getAppArgs; some (a[4]!, a[5]!)
          else if xu.isAppOf ``ShiftLeft.shiftLeft && xu.getAppNumArgs >= 4 then let a := xu.getAppArgs; some (a[2]!, a[3]!)
          else if xu.isAppOf ``Nat.shiftLeft && xu.getAppNumArgs >= 2 then let a := xu.getAppArgs; some (a[0]!, a[1]!)
          else none
        if let some (sa, sb) := shlP? then
          if let some k ← getNatLitOpt sb then
            let (za, _) ← bitMaskOf sa (bf - 1)
            let lowZ := if k >= 64 then all64 else (1 <<< k) - 1
            let shiftedZ := if k >= 64 then all64 else (((za <<< k) &&& all64) ||| lowZ)
            return (shiftedZ, false)
          else
            let minSh ← natConstLowerBound sb
            if minSh >= 1 then
              let lowZ := if minSh >= 64 then all64 else (1 <<< minSh) - 1
              return (lowZ, false)
        let shrP? : Option (Expr × Expr) :=
          if xu.isAppOf ``HShiftRight.hShiftRight && xu.getAppNumArgs >= 6 then let a := xu.getAppArgs; some (a[4]!, a[5]!)
          else if xu.isAppOf ``ShiftRight.shiftRight && xu.getAppNumArgs >= 4 then let a := xu.getAppArgs; some (a[2]!, a[3]!)
          else if xu.isAppOf ``Nat.shiftRight && xu.getAppNumArgs >= 2 then let a := xu.getAppArgs; some (a[0]!, a[1]!)
          else none
        if let some (sa, sb) := shrP? then
          if let some k ← getNatLitOpt sb then
            let (za, ha) ← bitMaskOf sa (bf - 1)
            if k >= 64 then
              return (if ha then all64 else 0, ha)
            let topZ := if ha then (all64 ^^^ ((1 <<< (64 - k)) - 1)) else 0
            return ((za >>> k) ||| topZ, ha)
        let divP? : Option (Expr × Expr) :=
          if xu.isAppOf ``HDiv.hDiv && xu.getAppNumArgs >= 6 then let a := xu.getAppArgs; some (a[4]!, a[5]!)
          else if xu.isAppOf ``Div.div && xu.getAppNumArgs >= 4 then let a := xu.getAppArgs; some (a[2]!, a[3]!)
          else if xu.isAppOf ``Nat.div && xu.getAppNumArgs >= 2 then let a := xu.getAppArgs; some (a[0]!, a[1]!)
          else none
        if let some (da, db) := divP? then
          if let some dv ← getNatLitOpt db then
            if dv >= 1 then
              let (za, ha) ← bitMaskOf da (bf - 1)
              if ha then
                let maxA := all64 ^^^ za
                let maxQ := maxA / dv
                if maxQ == 0 then
                  return (all64, true)
                let topBits := Nat.log2 maxQ + 1
                let lowMask := if topBits >= 64 then all64 else (1 <<< topBits) - 1
                return (all64 ^^^ lowMask, true)
        let powP? : Option (Expr × Expr) :=
          if xu.isAppOf ``HPow.hPow && xu.getAppNumArgs >= 6 then let a := xu.getAppArgs; some (a[4]!, a[5]!)
          else if xu.isAppOf ``Pow.pow && xu.getAppNumArgs >= 4 then let a := xu.getAppArgs; some (a[2]!, a[3]!)
          else if xu.isAppOf ``Nat.pow && xu.getAppNumArgs >= 2 then let a := xu.getAppArgs; some (a[0]!, a[1]!)
          else none
        if let some (pa, pb) := powP? then
          let (za, _) ← bitMaskOf pa (bf - 1)
          let tzBase := countTrailingZeros64 za
          if tzBase >= 1 then
            let minExp ← natConstLowerBound pb
            if minExp >= 1 then
              let tz := min 64 (tzBase * minExp)
              let lowZ := if tz >= 64 then all64 else (1 <<< tz) - 1
              return (lowZ, false)
        let mulP? : Option (Expr × Expr) :=
          if xu.isAppOf ``HMul.hMul && xu.getAppNumArgs >= 6 then let a := xu.getAppArgs; some (a[4]!, a[5]!)
          else if xu.isAppOf ``Mul.mul && xu.getAppNumArgs >= 4 then let a := xu.getAppArgs; some (a[2]!, a[3]!)
          else if xu.isAppOf ``Nat.mul && xu.getAppNumArgs >= 2 then let a := xu.getAppArgs; some (a[0]!, a[1]!)
          else none
        if let some (ma, mb) := mulP? then
          let (za, ha) ← bitMaskOf ma (bf - 1)
          let (zb, hb) ← bitMaskOf mb (bf - 1)
          if (za == all64 && ha) || (zb == all64 && hb) then return (all64, true)
          let tz := min 64 (countTrailingZeros64 za + countTrailingZeros64 zb)
          let lowZ := if tz >= 64 then all64 else (1 <<< tz) - 1
          return (lowZ, false)
        let addP? : Option (Expr × Expr) :=
          if xu.isAppOf ``HAdd.hAdd && xu.getAppNumArgs >= 6 then let a := xu.getAppArgs; some (a[4]!, a[5]!)
          else if xu.isAppOf ``Add.add && xu.getAppNumArgs >= 4 then let a := xu.getAppArgs; some (a[2]!, a[3]!)
          else if xu.isAppOf ``Nat.add && xu.getAppNumArgs >= 2 then let a := xu.getAppArgs; some (a[0]!, a[1]!)
          else none
        if let some (aa, ab) := addP? then
          let (za, _) ← bitMaskOf aa (bf - 1)
          let (zb, _) ← bitMaskOf ab (bf - 1)
          let tz := min (countTrailingZeros64 za) (countTrailingZeros64 zb)
          let lowZ := if tz >= 64 then all64 else (1 <<< tz) - 1
          return (lowZ, false)
        let modP? : Option (Expr × Expr) :=
          if xu.isAppOf ``HMod.hMod && xu.getAppNumArgs >= 6 then let a := xu.getAppArgs; some (a[4]!, a[5]!)
          else if xu.isAppOf ``Mod.mod && xu.getAppNumArgs >= 4 then let a := xu.getAppArgs; some (a[2]!, a[3]!)
          else if xu.isAppOf ``Nat.mod && xu.getAppNumArgs >= 2 then let a := xu.getAppArgs; some (a[0]!, a[1]!)
          else none
        if let some (ma, mb) := modP? then
          if let some mv ← getNatLitOpt mb then
            if mv == 1 then return (all64, true)
            if mv >= 2 && (mv &&& (mv - 1)) == 0 && mv <= (1 <<< 63) then
              let (za, _) ← bitMaskOf ma (bf - 1)
              let hiMask := all64 ^^^ (mv - 1)
              return (za ||| hiMask, true)
        return (0, false)
      let isNatT ← try pure ((← withTransparency .default (whnf (← inferType x))).isConstOf ``Nat) catch _ => pure false
      if isNatT then
        if (← natUpperBoundTop? localMods x) == some 0 then return true
        let (zm, hm) ← bitMaskOf x
        if zm == all64 && hm then return true
    let minPair? : Option (Expr × Expr) :=
      if x.isAppOf ``Min.min && x.getAppNumArgs >= 4 then let a := x.getAppArgs; some (a[2]!, a[3]!)
      else if x.isAppOf ``Nat.min && x.getAppNumArgs >= 2 then let a := x.getAppArgs; some (a[0]!, a[1]!)
      else none
    if let some (lhs, rhs) := minPair? then
      let isNatMin ← try
          if x.isAppOf ``Nat.min then pure true
          else pure ((← withTransparency .default (whnf (← inferType lhs))).isConstOf ``Nat)
        catch _ => pure false
      if isNatMin then
        if ← isZeroValueExpr localMods lhs (fuel - 1) then return true
        if ← isZeroValueExpr localMods rhs (fuel - 1) then return true
    if let some (lhs, rhs) := rshiftPair? then
      if ← isZeroValueExpr localMods lhs (fuel - 1) then return true
      let isNatRs ← try
          if x.isAppOf ``Nat.shiftRight then pure true
          else pure ((← withTransparency .default (whnf (← inferType lhs))).isConstOf ``Nat)
        catch _ => pure false
      if isNatRs then
        if ← isNatLtTwoPow localMods lhs rhs then return true
        let lhsU := (← unfoldLocalHead localMods lhs).consumeMData
        let cOpt : Option Nat :=
          match lhsU with
          | .lit (.natVal v) => some v
          | _ =>
            if lhsU.isAppOf ``OfNat.ofNat && lhsU.getAppNumArgs >= 2 then
              match lhsU.getAppArgs[1]!.consumeMData with
              | .lit (.natVal v) => some v
              | _ => none
            else none
        if let some c := cOpt then
          if c == 0 then return true
          let bits := Nat.log2 c + 1
          if ← isNatPolyLt localMods (mkNatLit (bits - 1)) rhs then return true
    return false
  -- Pass v18 S1-HIGH-1 (Part A): Simplify standard `Nat` algebraic identities (`Nat.gcd n 0 = n`, `Nat.lcm n 0 = 0`,
  -- `Nat.lcm n 1 = n`, `Nat.max n 0 = n`, `Nat.min n 0 = 0`, `Nat.pow n 1 = n`, `x + 0 = x`, `x * 1 = x`, etc.)
  -- so expressions like `Nat.gcd n 0 - n` reduce cleanly to `n - n` -> `0`!
  let rec simplifyNatArith (cur : Expr) (sf : Nat := 10) : MetaM Expr := do
    if sf == 0 then return cur
    let u := (← unfoldLocalHead localMods cur).consumeMData
    let isNatTy ← try pure ((← withTransparency .default (whnf (← inferType u))).isConstOf ``Nat) catch _ => pure false
    if !isNatTy then return cur
    let bin? : Option (String × Expr × Expr) :=
      if u.isAppOf ``Nat.gcd && u.getAppNumArgs >= 2 then let a := u.getAppArgs; some ("gcd", a[0]!, a[1]!)
      else if u.isAppOf ``Nat.lcm && u.getAppNumArgs >= 2 then let a := u.getAppArgs; some ("lcm", a[0]!, a[1]!)
      else if u.isAppOf ``Min.min && u.getAppNumArgs >= 4 then let a := u.getAppArgs; some ("min", a[2]!, a[3]!)
      else if u.isAppOf ``Nat.min && u.getAppNumArgs >= 2 then let a := u.getAppArgs; some ("min", a[0]!, a[1]!)
      else if u.isAppOf ``Max.max && u.getAppNumArgs >= 4 then let a := u.getAppArgs; some ("max", a[2]!, a[3]!)
      else if u.isAppOf ``Nat.max && u.getAppNumArgs >= 2 then let a := u.getAppArgs; some ("max", a[0]!, a[1]!)
      else if u.isAppOf ``HSub.hSub && u.getAppNumArgs >= 6 then let a := u.getAppArgs; some ("sub", a[4]!, a[5]!)
      else if u.isAppOf ``Sub.sub && u.getAppNumArgs >= 4 then let a := u.getAppArgs; some ("sub", a[2]!, a[3]!)
      else if u.isAppOf ``Nat.sub && u.getAppNumArgs >= 2 then let a := u.getAppArgs; some ("sub", a[0]!, a[1]!)
      else if u.isAppOf ``HAdd.hAdd && u.getAppNumArgs >= 6 then let a := u.getAppArgs; some ("add", a[4]!, a[5]!)
      else if u.isAppOf ``Add.add && u.getAppNumArgs >= 4 then let a := u.getAppArgs; some ("add", a[2]!, a[3]!)
      else if u.isAppOf ``Nat.add && u.getAppNumArgs >= 2 then let a := u.getAppArgs; some ("add", a[0]!, a[1]!)
      else if u.isAppOf ``HMul.hMul && u.getAppNumArgs >= 6 then let a := u.getAppArgs; some ("mul", a[4]!, a[5]!)
      else if u.isAppOf ``Mul.mul && u.getAppNumArgs >= 4 then let a := u.getAppArgs; some ("mul", a[2]!, a[3]!)
      else if u.isAppOf ``Nat.mul && u.getAppNumArgs >= 2 then let a := u.getAppArgs; some ("mul", a[0]!, a[1]!)
      else if u.isAppOf ``HDiv.hDiv && u.getAppNumArgs >= 6 then let a := u.getAppArgs; some ("div", a[4]!, a[5]!)
      else if u.isAppOf ``Nat.div && u.getAppNumArgs >= 2 then let a := u.getAppArgs; some ("div", a[0]!, a[1]!)
      else if u.isAppOf ``HPow.hPow && u.getAppNumArgs >= 6 then let a := u.getAppArgs; some ("pow", a[4]!, a[5]!)
      else if u.isAppOf ``Nat.pow && u.getAppNumArgs >= 2 then let a := u.getAppArgs; some ("pow", a[0]!, a[1]!)
      else none
    if let some (op, la, ra) := bin? then
      let ls ← simplifyNatArith la (sf - 1)
      let rs ← simplifyNatArith ra (sf - 1)
      let lZero ← isZeroValueExpr localMods ls 4
      let rZero ← isZeroValueExpr localMods rs 4
      let lOne ← isOneValueExpr localMods ls
      let rOne ← isOneValueExpr localMods rs
      let sameLR ← try withTransparency .default (withNewMCtxDepth (isDefEq ls rs)) catch _ => pure false
      match op with
      | "gcd" =>
        if rZero then return ls
        if lZero then return rs
        if sameLR then return ls
        if lOne || rOne then return mkNatLit 1
        if ls != la || rs != ra then return mkApp2 (mkConst ``Nat.gcd) ls rs
      | "lcm" =>
        if lZero || rZero then return mkNatLit 0
        if lOne then return rs
        if rOne then return ls
        if sameLR then return ls
        if ls != la || rs != ra then return mkApp2 (mkConst ``Nat.lcm) ls rs
      | "min" =>
        if lZero || rZero then return mkNatLit 0
        if sameLR then return ls
        if ls != la || rs != ra then return mkApp2 (mkConst ``Nat.min) ls rs
      | "max" =>
        if rZero then return ls
        if lZero then return rs
        if sameLR then return ls
        if ls != la || rs != ra then return mkApp2 (mkConst ``Nat.max) ls rs
      | "add" =>
        if rZero then return ls
        if lZero then return rs
        if ls != la || rs != ra then return mkApp2 (mkConst ``Nat.add) ls rs
      | "sub" =>
        if sameLR || lZero then return mkNatLit 0
        if rZero then return ls
        if ls != la || rs != ra then return mkApp2 (mkConst ``Nat.sub) ls rs
      | "mul" =>
        if lZero || rZero then return mkNatLit 0
        if lOne then return rs
        if rOne then return ls
        if ls != la || rs != ra then return mkApp2 (mkConst ``Nat.mul) ls rs
      | "div" =>
        if lZero || rZero then return mkNatLit 0
        if rOne then return ls
        if ls != la || rs != ra then return mkApp2 (mkConst ``Nat.div) ls rs
      | "pow" =>
        if rZero || lOne then return mkNatLit 1
        if rOne then return ls
        if ls != la || rs != ra then return mkApp2 (mkConst ``Nat.pow) ls rs
      | _ => pure ()
    return cur
  -- Pass v18 S1-HIGH-1 (Part B): 100% sound periodic modular-residue exhaustive evaluator for `Nat`
  -- expressions containing small literal moduli `m ∈ {2..6}` (catches `(n % 2) * ((n + 1) % 2)`,
  -- `(n % 3) * ((n + 1) % 3) * ((n + 2) % 3)`, `(n % 2) &&& ((n + 1) % 2)`, `((n * n) % 4) / 2`, etc.
  -- with ZERO false positives because `isPeriodic == true` proves `f(x + k*M) == f(x)` for all `k : Nat`!).
  let isPeriodicModZero (target : Expr) : MetaM Bool := do
    let isNatT ← try pure ((← withTransparency .default (whnf (← inferType target))).isConstOf ``Nat) catch _ => pure false
    if !isNatT then return false
    let getSmallNatLit (eLit : Expr) : MetaM (Option Nat) := do
      let u := (← unfoldLocalHead localMods eLit).consumeMData
      match u with
      | .lit (.natVal v) => return some v
      | _ =>
        if u.isConstOf ``Nat.zero then return some 0
        if u.isAppOf ``OfNat.ofNat && u.getAppNumArgs >= 2 then
          match u.getAppArgs[1]!.consumeMData with
          | .lit (.natVal v) => return some v
          | _ => return none
        if u.isAppOfArity ``Nat.succ 1 then
          match u.appArg!.consumeMData with
          | .lit (.natVal v) => return some (v + 1)
          | _ => if u.appArg!.consumeMData.isConstOf ``Nat.zero then return some 1 else return none
        return none
    let rec collectMeta (cur : Expr) (mods : Array Nat) (vars : Array FVarId) (cf : Nat := 32)
        : MetaM (Array Nat × Array FVarId) := do
      if cf == 0 then return (mods, vars)
      let u := (← unfoldLocalHead localMods cur).consumeMData
      let mut mAcc := mods
      let mut vAcc := vars
      match u with
      | .fvar fid =>
        let isNF ← try pure ((← withTransparency .default (whnf (← inferType u))).isConstOf ``Nat) catch _ => pure false
        if isNF && !vAcc.contains fid then
          vAcc := vAcc.push fid
        return (mAcc, vAcc)
      | _ => pure ()
      if (u.isAppOf ``HMod.hMod && u.getAppNumArgs >= 6) ||
         (u.isAppOf ``Mod.mod && u.getAppNumArgs >= 4) ||
         (u.isAppOf ``Nat.mod && u.getAppNumArgs >= 2) then
        let a := u.getAppArgs
        let (ml, mr) :=
          if u.isAppOf ``HMod.hMod then (a[4]!, a[5]!)
          else if u.isAppOf ``Mod.mod then (a[2]!, a[3]!)
          else (a[0]!, a[1]!)
        if let some d ← getSmallNatLit mr then
          if d >= 2 && d <= 256 && !mAcc.contains d then
            mAcc := mAcc.push d
        return ← collectMeta ml mAcc vAcc (cf - 1)
      let binArgs? : Option (Expr × Expr) :=
        if (u.isAppOf ``HAdd.hAdd || u.isAppOf ``HSub.hSub || u.isAppOf ``HMul.hMul ||
            u.isAppOf ``HDiv.hDiv || u.isAppOf ``HPow.hPow || u.isAppOf ``HAnd.hAnd ||
            u.isAppOf ``HOr.hOr || u.isAppOf ``HXor.hXor ||
            u.isAppOf ``HShiftLeft.hShiftLeft || u.isAppOf ``HShiftRight.hShiftRight) && u.getAppNumArgs >= 6 then
          let a := u.getAppArgs; some (a[4]!, a[5]!)
        else if (u.isAppOf ``Add.add || u.isAppOf ``Sub.sub || u.isAppOf ``Mul.mul ||
                 u.isAppOf ``Div.div || u.isAppOf ``Pow.pow || u.isAppOf ``AndOp.and ||
                 u.isAppOf ``OrOp.or || u.isAppOf ``XorOp.xor || u.isAppOf ``Min.min ||
                 u.isAppOf ``Max.max || u.isAppOf ``ShiftLeft.shiftLeft || u.isAppOf ``ShiftRight.shiftRight) && u.getAppNumArgs >= 4 then
          let a := u.getAppArgs; some (a[2]!, a[3]!)
        else if (u.isAppOf ``Nat.add || u.isAppOf ``Nat.sub || u.isAppOf ``Nat.mul ||
                 u.isAppOf ``Nat.div || u.isAppOf ``Nat.pow || u.isAppOf ``Nat.land ||
                 u.isAppOf ``Nat.lor || u.isAppOf ``Nat.xor || u.isAppOf ``Nat.min ||
                 u.isAppOf ``Nat.max || u.isAppOf ``Nat.gcd ||
                 u.isAppOf ``Nat.shiftLeft || u.isAppOf ``Nat.shiftRight) && u.getAppNumArgs >= 2 then
          let a := u.getAppArgs; some (a[0]!, a[1]!)
        else none
      if let some (la, ra) := binArgs? then
        let (m1, v1) ← collectMeta la mAcc vAcc (cf - 1)
        return ← collectMeta ra m1 v1 (cf - 1)
      if u.isAppOfArity ``Nat.succ 1 then
        return ← collectMeta u.appArg! mAcc vAcc (cf - 1)
      return (mAcc, vAcc)
    let (mods, vars) ← collectMeta target #[] #[]
    if mods.isEmpty || vars.isEmpty || vars.size > 6 then return false
    let mut period : Nat := 1
    for m in mods do
      period := Nat.lcm period m
    if period <= 1 || period > 256 then return false
    -- Pass v23 + Pass v27 S1-HIGH-2: Gate on total state count `period ^ vars.size <= 1024` (short-circuits on first nonzero residue!)
    let mut totalStatesNat : Nat := 1
    for _ in [0:vars.size] do
      totalStatesNat := totalStatesNat * period
      if totalStatesNat > 1024 then return false
    let rec evalMod (asgn : Array (FVarId × Nat)) (cur : Expr) (inMod : Bool) (ef : Nat := 32)
        : MetaM (Option (Nat × Bool)) := do
      if ef == 0 then return none
      let u := (← unfoldLocalHead localMods cur).consumeMData
      if let some k ← getSmallNatLit u then
        return some (k, true)
      match u with
      | .fvar fid =>
        for (vf, vv) in asgn do
          if vf == fid then
            return some (vv, false)
        return none
      | _ => pure ()
      if u.isAppOfArity ``Nat.succ 1 then
        if let some (v1, p1) ← evalMod asgn u.appArg! inMod (ef - 1) then
          return some (v1 + 1, p1)
        return none
      -- `(% d)` where `d ∣ period` converts any congruent polynomial expression into a periodic value!
      if (u.isAppOf ``HMod.hMod && u.getAppNumArgs >= 6) ||
         (u.isAppOf ``Mod.mod && u.getAppNumArgs >= 4) ||
         (u.isAppOf ``Nat.mod && u.getAppNumArgs >= 2) then
        let a := u.getAppArgs
        let (ml, mr) :=
          if u.isAppOf ``HMod.hMod then (a[4]!, a[5]!)
          else if u.isAppOf ``Mod.mod then (a[2]!, a[3]!)
          else (a[0]!, a[1]!)
        if let some d ← getSmallNatLit mr then
          if d > 0 && period % d == 0 then
            if let some (vl, _) ← evalMod asgn ml true (ef - 1) then
              return some (vl % d, true)
        return none
      let addP? : Option (Expr × Expr) :=
        if u.isAppOf ``HAdd.hAdd && u.getAppNumArgs >= 6 then let a := u.getAppArgs; some (a[4]!, a[5]!)
        else if u.isAppOf ``Add.add && u.getAppNumArgs >= 4 then let a := u.getAppArgs; some (a[2]!, a[3]!)
        else if u.isAppOf ``Nat.add && u.getAppNumArgs >= 2 then let a := u.getAppArgs; some (a[0]!, a[1]!)
        else none
      if let some (la, ra) := addP? then
        if let some (vl, pl) ← evalMod asgn la inMod (ef - 1) then
          if let some (vr, pr) ← evalMod asgn ra inMod (ef - 1) then
            return some (vl + vr, pl && pr)
        return none
      let mulP? : Option (Expr × Expr) :=
        if u.isAppOf ``HMul.hMul && u.getAppNumArgs >= 6 then let a := u.getAppArgs; some (a[4]!, a[5]!)
        else if u.isAppOf ``Mul.mul && u.getAppNumArgs >= 4 then let a := u.getAppArgs; some (a[2]!, a[3]!)
        else if u.isAppOf ``Nat.mul && u.getAppNumArgs >= 2 then let a := u.getAppArgs; some (a[0]!, a[1]!)
        else none
      if let some (la, ra) := mulP? then
        if let some (vl, pl) ← evalMod asgn la inMod (ef - 1) then
          if let some (vr, pr) ← evalMod asgn ra inMod (ef - 1) then
            return some (vl * vr, pl && pr)
        return none
      let powP? : Option (Expr × Expr) :=
        if u.isAppOf ``HPow.hPow && u.getAppNumArgs >= 6 then let a := u.getAppArgs; some (a[4]!, a[5]!)
        else if u.isAppOf ``Pow.pow && u.getAppNumArgs >= 4 then let a := u.getAppArgs; some (a[2]!, a[3]!)
        else if u.isAppOf ``Nat.pow && u.getAppNumArgs >= 2 then let a := u.getAppArgs; some (a[0]!, a[1]!)
        else none
      if let some (la, ra) := powP? then
        if let some (vl, pl) ← evalMod asgn la inMod (ef - 1) then
          if let some (vr, pr) ← evalMod asgn ra inMod (ef - 1) then
            if pr && vr <= 8 then
              return some (vl ^ vr, pl && pr)
        return none
      -- Operations requiring BOTH operands to already be strictly periodic (100% sound on `Nat`!):
      let perBin? : Option (String × Expr × Expr) :=
        if u.isAppOf ``HSub.hSub && u.getAppNumArgs >= 6 then let a := u.getAppArgs; some ("sub", a[4]!, a[5]!)
        else if u.isAppOf ``Sub.sub && u.getAppNumArgs >= 4 then let a := u.getAppArgs; some ("sub", a[2]!, a[3]!)
        else if u.isAppOf ``Nat.sub && u.getAppNumArgs >= 2 then let a := u.getAppArgs; some ("sub", a[0]!, a[1]!)
        else if u.isAppOf ``HDiv.hDiv && u.getAppNumArgs >= 6 then let a := u.getAppArgs; some ("div", a[4]!, a[5]!)
        else if u.isAppOf ``Div.div && u.getAppNumArgs >= 4 then let a := u.getAppArgs; some ("div", a[2]!, a[3]!)
        else if u.isAppOf ``Nat.div && u.getAppNumArgs >= 2 then let a := u.getAppArgs; some ("div", a[0]!, a[1]!)
        else if u.isAppOf ``HAnd.hAnd && u.getAppNumArgs >= 6 then let a := u.getAppArgs; some ("and", a[4]!, a[5]!)
        else if u.isAppOf ``AndOp.and && u.getAppNumArgs >= 4 then let a := u.getAppArgs; some ("and", a[2]!, a[3]!)
        else if u.isAppOf ``Nat.land && u.getAppNumArgs >= 2 then let a := u.getAppArgs; some ("and", a[0]!, a[1]!)
        else if u.isAppOf ``HOr.hOr && u.getAppNumArgs >= 6 then let a := u.getAppArgs; some ("or", a[4]!, a[5]!)
        else if u.isAppOf ``OrOp.or && u.getAppNumArgs >= 4 then let a := u.getAppArgs; some ("or", a[2]!, a[3]!)
        else if u.isAppOf ``Nat.lor && u.getAppNumArgs >= 2 then let a := u.getAppArgs; some ("or", a[0]!, a[1]!)
        else if u.isAppOf ``HXor.hXor && u.getAppNumArgs >= 6 then let a := u.getAppArgs; some ("xor", a[4]!, a[5]!)
        else if u.isAppOf ``XorOp.xor && u.getAppNumArgs >= 4 then let a := u.getAppArgs; some ("xor", a[2]!, a[3]!)
        else if u.isAppOf ``Nat.xor && u.getAppNumArgs >= 2 then let a := u.getAppArgs; some ("xor", a[0]!, a[1]!)
        else if u.isAppOf ``Min.min && u.getAppNumArgs >= 4 then let a := u.getAppArgs; some ("min", a[2]!, a[3]!)
        else if u.isAppOf ``Nat.min && u.getAppNumArgs >= 2 then let a := u.getAppArgs; some ("min", a[0]!, a[1]!)
        else if u.isAppOf ``Max.max && u.getAppNumArgs >= 4 then let a := u.getAppArgs; some ("max", a[2]!, a[3]!)
        else if u.isAppOf ``Nat.max && u.getAppNumArgs >= 2 then let a := u.getAppArgs; some ("max", a[0]!, a[1]!)
        else if u.isAppOf ``Nat.gcd && u.getAppNumArgs >= 2 then let a := u.getAppArgs; some ("gcd", a[0]!, a[1]!)
        else if u.isAppOf ``HShiftLeft.hShiftLeft && u.getAppNumArgs >= 6 then let a := u.getAppArgs; some ("shl", a[4]!, a[5]!)
        else if u.isAppOf ``ShiftLeft.shiftLeft && u.getAppNumArgs >= 4 then let a := u.getAppArgs; some ("shl", a[2]!, a[3]!)
        else if u.isAppOf ``Nat.shiftLeft && u.getAppNumArgs >= 2 then let a := u.getAppArgs; some ("shl", a[0]!, a[1]!)
        else if u.isAppOf ``HShiftRight.hShiftRight && u.getAppNumArgs >= 6 then let a := u.getAppArgs; some ("shr", a[4]!, a[5]!)
        else if u.isAppOf ``ShiftRight.shiftRight && u.getAppNumArgs >= 4 then let a := u.getAppArgs; some ("shr", a[2]!, a[3]!)
        else if u.isAppOf ``Nat.shiftRight && u.getAppNumArgs >= 2 then let a := u.getAppArgs; some ("shr", a[0]!, a[1]!)
        else none
      if let some (op, la, ra) := perBin? then
        if let some (vl, pl) ← evalMod asgn la false (ef - 1) then
          if let some (vr, pr) ← evalMod asgn ra false (ef - 1) then
            if pl && pr then
              let res := match op with
                | "sub" => vl - vr
                | "div" => vl / vr
                | "and" => vl &&& vr
                | "or"  => vl ||| vr
                | "xor" => vl ^^^ vr
                | "min" => min vl vr
                | "max" => max vl vr
                | "gcd" => Nat.gcd vl vr
                | "shl" => if vr <= 16 then vl <<< vr else 1
                | "shr" => vl >>> vr
                | _ => 1
              return some (res, true)
        return none
      return none
    let rec checkNatAsgns (idx : Nat) (asgn : Array (FVarId × Nat)) : MetaM Bool := do
      if idx >= vars.size then
        match ← evalMod asgn target false with
        | some (0, true) => return true
        | _ => return false
      let vi := vars[idx]!
      for rv in [0:period] do
        if !(← checkNatAsgns (idx + 1) (asgn.push (vi, rv))) then
          return false
      return true
    return ← checkNatAsgns 0 #[]
  -- Pass v19 S1-HIGH-1 (Part C): 100% sound periodic Euclidean-mod (`Int.emod`) evaluator for `Int` expressions!
  -- Because `Int.emod x d` (`x % d` for `d > 0`) satisfies `Int.emod (x + k*d) d = Int.emod x d` for ALL `x, k : Int`,
  -- checking all residues `0..period-1` proves `(n % 2) * ((n + 1) % 2) = 0` and `Int.ediv ((n * n) % 4) 2 = 0` with 0 FPs!
  let rec getSmallIntLit (eLit : Expr) (lf : Nat := 6) : MetaM (Option Int) := do
    if lf == 0 then return none
    let u := (← unfoldLocalHead localMods eLit).consumeMData
    if u.isAppOf ``Int.ofNat && u.getAppNumArgs >= 1 then
      match u.getAppArgs[0]!.consumeMData with
      | .lit (.natVal v) => return some (Int.ofNat v)
      | x => if x.isConstOf ``Nat.zero then return some 0 else return none
    if u.isAppOf ``Int.negSucc && u.getAppNumArgs >= 1 then
      match u.getAppArgs[0]!.consumeMData with
      | .lit (.natVal v) => return some (Int.negSucc v)
      | x => if x.isConstOf ``Nat.zero then return some (-1) else return none
    if u.isAppOf ``OfNat.ofNat && u.getAppNumArgs >= 2 then
      match u.getAppArgs[1]!.consumeMData with
      | .lit (.natVal v) => return some (Int.ofNat v)
      | _ => return none
    if u.isAppOf ``Neg.neg && u.getAppNumArgs >= 3 then
      if let some v ← getSmallIntLit u.getAppArgs[2]! (lf - 1) then return some (-v)
      return none
    if u.isAppOf ``Int.neg && u.getAppNumArgs >= 1 then
      if let some v ← getSmallIntLit u.getAppArgs[0]! (lf - 1) then return some (-v)
      return none
    match u with
    | .lit (.natVal v) => return some (Int.ofNat v)
    | _ => return none
  let isPeriodicIntModZero (target : Expr) : MetaM Bool := do
    let isIntT ← try pure ((← withTransparency .default (whnf (← inferType target))).isConstOf ``Int) catch _ => pure false
    if !isIntT then return false
    let rec collectIntMeta (cur : Expr) (mods : Array Nat) (vars : Array FVarId) (cf : Nat := 32)
        : MetaM (Array Nat × Array FVarId) := do
      if cf == 0 then return (mods, vars)
      let u := (← unfoldLocalHead localMods cur).consumeMData
      let mut mAcc := mods
      let mut vAcc := vars
      match u with
      | .fvar fid =>
        let isIF ← try pure ((← withTransparency .default (whnf (← inferType u))).isConstOf ``Int) catch _ => pure false
        if isIF && !vAcc.contains fid then
          vAcc := vAcc.push fid
        return (mAcc, vAcc)
      | _ => pure ()
      if (u.isAppOf ``HMod.hMod && u.getAppNumArgs >= 6) ||
         (u.isAppOf ``Mod.mod && u.getAppNumArgs >= 4) ||
         (u.isAppOf ``Int.emod && u.getAppNumArgs >= 2) ||
         (u.isAppOf `Int.mod && u.getAppNumArgs >= 2) ||
         (u.isAppOf ``Int.bmod && u.getAppNumArgs >= 2) ||
         (u.isAppOf ``Int.fmod && u.getAppNumArgs >= 2) ||
         (u.isAppOf ``Int.tmod && u.getAppNumArgs >= 2) then
        let a := u.getAppArgs
        let (ml, mr) :=
          if u.isAppOf ``HMod.hMod then (a[4]!, a[5]!)
          else if u.isAppOf ``Mod.mod then (a[2]!, a[3]!)
          else (a[0]!, a[1]!)
        if let some d ← getSmallIntLit mr then
          if d >= 2 && d <= 256 then
            let dn := d.toNat
            if !mAcc.contains dn then mAcc := mAcc.push dn
        return ← collectIntMeta ml mAcc vAcc (cf - 1)
      let binArgs? : Option (Expr × Expr) :=
        if (u.isAppOf ``HAdd.hAdd || u.isAppOf ``HSub.hSub || u.isAppOf ``HMul.hMul ||
            u.isAppOf ``HDiv.hDiv || u.isAppOf ``HPow.hPow) && u.getAppNumArgs >= 6 then
          let a := u.getAppArgs; some (a[4]!, a[5]!)
        else if (u.isAppOf ``Add.add || u.isAppOf ``Sub.sub || u.isAppOf ``Mul.mul ||
                 u.isAppOf ``Div.div || u.isAppOf ``Pow.pow) && u.getAppNumArgs >= 4 then
          let a := u.getAppArgs; some (a[2]!, a[3]!)
        else if (u.isAppOf ``Int.add || u.isAppOf ``Int.sub || u.isAppOf ``Int.mul ||
                 u.isAppOf ``Int.ediv || u.isAppOf ``Int.tdiv || u.isAppOf ``Int.fdiv ||
                 u.isAppOf `Int.div || u.isAppOf ``Int.pow) && u.getAppNumArgs >= 2 then
          let a := u.getAppArgs; some (a[0]!, a[1]!)
        else none
      if let some (la, ra) := binArgs? then
        let (m1, v1) ← collectIntMeta la mAcc vAcc (cf - 1)
        return ← collectIntMeta ra m1 v1 (cf - 1)
      if (u.isAppOf ``Neg.neg && u.getAppNumArgs >= 3) then
        return ← collectIntMeta u.getAppArgs[2]! mAcc vAcc (cf - 1)
      if (u.isAppOf ``Int.neg && u.getAppNumArgs >= 1) then
        return ← collectIntMeta u.getAppArgs[0]! mAcc vAcc (cf - 1)
      return (mAcc, vAcc)
    let (mods, vars) ← collectIntMeta target #[] #[]
    if mods.isEmpty || vars.isEmpty || vars.size > 6 then return false
    let mut period : Nat := 1
    for m in mods do
      period := Nat.lcm period m
    if period <= 1 || period > 256 then return false
    let rec containsIntTmod (cur : Expr) (cf : Nat := 32) : MetaM Bool := do
      if cf == 0 then return false
      let u := (← unfoldLocalHead localMods cur).consumeMData
      if u.isAppOf ``Int.tmod then return true
      for a in u.getAppArgs do
        if ← containsIntTmod a (cf - 1) then return true
      return false
    let hasTmod ← containsIntTmod target
    -- When `Int.tmod` is present, test positive, negative, AND zero-crossing residues (100% sound across sign changes!)
    let domVals : Array Int := Id.run do
      let mut arr : Array Int := #[]
      if hasTmod then
        let bigShift : Int := Int.ofNat (1000000 * period)
        for r in [0:period] do
          let ri := Int.ofNat r
          arr := arr.push (bigShift + ri)
          arr := arr.push (-bigShift + ri)
          arr := arr.push ri
          arr := arr.push (ri - Int.ofNat period)
      else
        for r in [0:period] do
          arr := arr.push (Int.ofNat r)
      return arr
    let mut totalStatesInt : Nat := 1
    for _ in [0:vars.size] do
      totalStatesInt := totalStatesInt * domVals.size
      if totalStatesInt > 512 then return false
    let rec evalIntMod (asgn : Array (FVarId × Int)) (cur : Expr) (ef : Nat := 32)
        : MetaM (Option (Int × Bool)) := do
      if ef == 0 then return none
      let u := (← unfoldLocalHead localMods cur).consumeMData
      if let some k ← getSmallIntLit u then
        return some (k, true)
      match u with
      | .fvar fid =>
        for (vf, vv) in asgn do
          if vf == fid then return some (vv, false)
        return none
      | _ => pure ()
      if (u.isAppOf ``Neg.neg && u.getAppNumArgs >= 3) then
        if let some (v1, p1) ← evalIntMod asgn u.getAppArgs[2]! (ef - 1) then
          return some (-v1, p1)
        return none
      if (u.isAppOf ``Int.neg && u.getAppNumArgs >= 1) then
        if let some (v1, p1) ← evalIntMod asgn u.getAppArgs[0]! (ef - 1) then
          return some (-v1, p1)
        return none
      if (u.isAppOf ``HMod.hMod && u.getAppNumArgs >= 6) ||
         (u.isAppOf ``Mod.mod && u.getAppNumArgs >= 4) ||
         (u.isAppOf ``Int.emod && u.getAppNumArgs >= 2) ||
         (u.isAppOf `Int.mod && u.getAppNumArgs >= 2) ||
         (u.isAppOf ``Int.bmod && u.getAppNumArgs >= 2) ||
         (u.isAppOf ``Int.fmod && u.getAppNumArgs >= 2) ||
         (u.isAppOf ``Int.tmod && u.getAppNumArgs >= 2) then
        let a := u.getAppArgs
        let (ml, mr) :=
          if u.isAppOf ``HMod.hMod then (a[4]!, a[5]!)
          else if u.isAppOf ``Mod.mod then (a[2]!, a[3]!)
          else (a[0]!, a[1]!)
        if let some d ← getSmallIntLit mr then
          if d > 0 && period % d.toNat == 0 then
            if let some (vl, _) ← evalIntMod asgn ml (ef - 1) then
              let rv :=
                if u.isAppOf ``Int.bmod then Int.bmod vl d.toNat
                else if u.isAppOf ``Int.fmod then Int.fmod vl d
                else if u.isAppOf ``Int.tmod then Int.tmod vl d
                else Int.emod vl d
              return some (rv, true)
        return none
      let ringBin? : Option (String × Expr × Expr) :=
        if u.isAppOf ``HAdd.hAdd && u.getAppNumArgs >= 6 then let a := u.getAppArgs; some ("add", a[4]!, a[5]!)
        else if u.isAppOf ``Add.add && u.getAppNumArgs >= 4 then let a := u.getAppArgs; some ("add", a[2]!, a[3]!)
        else if u.isAppOf ``Int.add && u.getAppNumArgs >= 2 then let a := u.getAppArgs; some ("add", a[0]!, a[1]!)
        else if u.isAppOf ``HSub.hSub && u.getAppNumArgs >= 6 then let a := u.getAppArgs; some ("sub", a[4]!, a[5]!)
        else if u.isAppOf ``Sub.sub && u.getAppNumArgs >= 4 then let a := u.getAppArgs; some ("sub", a[2]!, a[3]!)
        else if u.isAppOf ``Int.sub && u.getAppNumArgs >= 2 then let a := u.getAppArgs; some ("sub", a[0]!, a[1]!)
        else if u.isAppOf ``HMul.hMul && u.getAppNumArgs >= 6 then let a := u.getAppArgs; some ("mul", a[4]!, a[5]!)
        else if u.isAppOf ``Mul.mul && u.getAppNumArgs >= 4 then let a := u.getAppArgs; some ("mul", a[2]!, a[3]!)
        else if u.isAppOf ``Int.mul && u.getAppNumArgs >= 2 then let a := u.getAppArgs; some ("mul", a[0]!, a[1]!)
        else none
      if let some (op, la, ra) := ringBin? then
        if let some (vl, pl) ← evalIntMod asgn la (ef - 1) then
          if let some (vr, pr) ← evalIntMod asgn ra (ef - 1) then
            let res := match op with | "add" => vl + vr | "sub" => vl - vr | _ => vl * vr
            return some (res, pl && pr)
        return none
      let divBin? : Option (String × Expr × Expr) :=
        if (u.isAppOf ``HDiv.hDiv && u.getAppNumArgs >= 6) then let a := u.getAppArgs; some ("ediv", a[4]!, a[5]!)
        else if (u.isAppOf ``Div.div && u.getAppNumArgs >= 4) then let a := u.getAppArgs; some ("ediv", a[2]!, a[3]!)
        else if (u.isAppOf ``Int.ediv || u.isAppOf `Int.div) && u.getAppNumArgs >= 2 then let a := u.getAppArgs; some ("ediv", a[0]!, a[1]!)
        else if u.isAppOf ``Int.tdiv && u.getAppNumArgs >= 2 then let a := u.getAppArgs; some ("tdiv", a[0]!, a[1]!)
        else if u.isAppOf ``Int.fdiv && u.getAppNumArgs >= 2 then let a := u.getAppArgs; some ("fdiv", a[0]!, a[1]!)
        else none
      if let some (op, la, ra) := divBin? then
        if let some (vl, pl) ← evalIntMod asgn la (ef - 1) then
          if let some (vr, pr) ← evalIntMod asgn ra (ef - 1) then
            if pl && pr then
              let res := match op with
                | "tdiv" => Int.tdiv vl vr
                | "fdiv" => Int.fdiv vl vr
                | _ => Int.ediv vl vr
              return some (res, true)
        return none
      return none
    let rec checkIntAsgns (idx : Nat) (asgn : Array (FVarId × Int)) : MetaM Bool := do
      if idx >= vars.size then
        match ← evalIntMod asgn target with
        | some (0, true) => return true
        | _ => return false
      let vi := vars[idx]!
      for rv in domVals do
        if !(← checkIntAsgns (idx + 1) (asgn.push (vi, rv))) then
          return false
      return true
    return ← checkIntAsgns 0 #[]
  let rec evalIntRange (cur : Expr) (rf : Nat := 24) : MetaM (Option (Int × Int)) := do
    if rf == 0 then return none
    let u := (← unfoldLocalHead localMods cur).consumeMData
    if let some k ← getSmallIntLit u then
      return some (k, k)
    if (u.isAppOf ``HMod.hMod && u.getAppNumArgs >= 6) ||
       (u.isAppOf ``Mod.mod && u.getAppNumArgs >= 4) ||
       (u.isAppOf ``Int.emod && u.getAppNumArgs >= 2) ||
       (u.isAppOf `Int.mod && u.getAppNumArgs >= 2) ||
       (u.isAppOf ``Int.fmod && u.getAppNumArgs >= 2) then
      let a := u.getAppArgs
      let mr := if u.isAppOf ``HMod.hMod then a[5]! else if u.isAppOf ``Mod.mod then a[3]! else a[1]!
      if let some d ← getSmallIntLit mr then
        if d > 0 then return some (0, d - 1)
        if d < 0 then
          if u.isAppOf ``Int.fmod then return some (d + 1, 0)
          else return some (0, (-d) - 1)
      return none
    if u.isAppOf ``Int.bmod && u.getAppNumArgs >= 2 then
      if let some d ← getSmallIntLit u.getAppArgs[1]! then
        if d > 0 then
          let m := d.toNat
          return some (-(Int.ofNat (m / 2)), Int.ofNat ((m - 1) / 2))
      return none
    if u.isAppOf ``Int.tmod && u.getAppNumArgs >= 2 then
      if let some d ← getSmallIntLit u.getAppArgs[1]! then
        let ad := if d >= 0 then d else -d
        if ad > 0 then return some (-(ad - 1), ad - 1)
      return none
    if (u.isAppOf ``Neg.neg && u.getAppNumArgs >= 3) || (u.isAppOf ``Int.neg && u.getAppNumArgs >= 1) then
      let arg := if u.isAppOf ``Neg.neg then u.getAppArgs[2]! else u.getAppArgs[0]!
      if let some (lo, hi) ← evalIntRange arg (rf - 1) then return some (-hi, -lo)
      return none
    if (u.isAppOf ``HAdd.hAdd && u.getAppNumArgs >= 6) || (u.isAppOf ``Add.add && u.getAppNumArgs >= 4) ||
       (u.isAppOf ``Int.add && u.getAppNumArgs >= 2) then
      let a := u.getAppArgs
      let (la, ra) := if u.isAppOf ``HAdd.hAdd then (a[4]!, a[5]!) else if u.isAppOf ``Add.add then (a[2]!, a[3]!) else (a[0]!, a[1]!)
      if let (some (l1, h1), some (l2, h2)) := (← evalIntRange la (rf - 1), ← evalIntRange ra (rf - 1)) then
        return some (l1 + l2, h1 + h2)
      return none
    if (u.isAppOf ``HSub.hSub && u.getAppNumArgs >= 6) || (u.isAppOf ``Sub.sub && u.getAppNumArgs >= 4) ||
       (u.isAppOf ``Int.sub && u.getAppNumArgs >= 2) then
      let a := u.getAppArgs
      let (la, ra) := if u.isAppOf ``HSub.hSub then (a[4]!, a[5]!) else if u.isAppOf ``Sub.sub then (a[2]!, a[3]!) else (a[0]!, a[1]!)
      if let (some (l1, h1), some (l2, h2)) := (← evalIntRange la (rf - 1), ← evalIntRange ra (rf - 1)) then
        return some (l1 - h2, h1 - l2)
      return none
    if (u.isAppOf ``HMul.hMul && u.getAppNumArgs >= 6) || (u.isAppOf ``Mul.mul && u.getAppNumArgs >= 4) ||
       (u.isAppOf ``Int.mul && u.getAppNumArgs >= 2) then
      let a := u.getAppArgs
      let (la, ra) := if u.isAppOf ``HMul.hMul then (a[4]!, a[5]!) else if u.isAppOf ``Mul.mul then (a[2]!, a[3]!) else (a[0]!, a[1]!)
      if let (some (l1, h1), some (l2, h2)) := (← evalIntRange la (rf - 1), ← evalIntRange ra (rf - 1)) then
        let p1 := l1 * l2; let p2 := l1 * h2; let p3 := h1 * l2; let p4 := h1 * h2
        return some (min (min p1 p2) (min p3 p4), max (max p1 p2) (max p3 p4))
      return none
    if (u.isAppOf ``HDiv.hDiv && u.getAppNumArgs >= 6) || (u.isAppOf ``Div.div && u.getAppNumArgs >= 4) ||
       ((u.isAppOf ``Int.ediv || u.isAppOf ``Int.tdiv || u.isAppOf ``Int.fdiv || u.isAppOf ``Int.bdiv || u.isAppOf `Int.div) && u.getAppNumArgs >= 2) then
      let a := u.getAppArgs
      let (la, ra) := if u.isAppOf ``HDiv.hDiv then (a[4]!, a[5]!) else if u.isAppOf ``Div.div then (a[2]!, a[3]!) else (a[0]!, a[1]!)
      if let (some (l1, h1), some (l2, h2)) := (← evalIntRange la (rf - 1), ← evalIntRange ra (rf - 1)) then
        if l2 == h2 && l2 != 0 then
          if u.isAppOf ``Int.bdiv then
            if l2 > 0 then
              let v1 := Int.bdiv l1 l2.toNat
              let v2 := Int.bdiv h1 l2.toNat
              return some (min v1 v2, max v1 v2)
            else return none
          let (v1, v2) :=
            if u.isAppOf ``Int.tdiv then (Int.tdiv l1 l2, Int.tdiv h1 l2)
            else if u.isAppOf ``Int.fdiv then (Int.fdiv l1 l2, Int.fdiv h1 l2)
            else (Int.ediv l1 l2, Int.ediv h1 l2)
          return some (min v1 v2, max v1 v2)
      return none
    return none
  let isIntRangeZero (target : Expr) : MetaM Bool := do
    let isI ← try pure ((← withTransparency .default (whnf (← inferType target))).isConstOf ``Int) catch _ => pure false
    if !isI then return false
    match ← evalIntRange target with
    | some (0, 0) => return true
    | _ => return false
  -- Pass v19 S1-HIGH-1 (Part D) + Pass v20 S1-HIGH-1: 100% sound finite-bitwidth (`BitVec w`, `UInt8..64`, `Int8..64`) zero evaluator!
  -- Handles complement (`~~~x`, `x &&& ~~~x = 0`), arbitrary-arity 2-adic valuation `v_2(e) >= w` (per-subterm var collection),
  -- AND exhaustive state evaluation for small widths (`w <= 8` 1-var, `w <= 4` 2-var)!
  let isFiniteBitVecZero (target : Expr) : MetaM Bool := do
    let getBvWidth (ty : Expr) : MetaM (Option Nat) := do
      let wt ← try withTransparency .default (whnf ty) catch _ => pure ty
      if wt.isConstOf `UInt8 || wt.isConstOf `Int8 then return some 8
      if wt.isConstOf `UInt16 || wt.isConstOf `Int16 then return some 16
      if wt.isConstOf `UInt32 || wt.isConstOf `Int32 then return some 32
      if wt.isConstOf `UInt64 || wt.isConstOf `Int64 then return some 64
      if wt.isAppOf `BitVec && wt.getAppNumArgs >= 1 then
        let wa := (← unfoldLocalHead localMods wt.getAppArgs[0]!).consumeMData
        match wa with
        | .lit (.natVal n) => if n >= 1 && n <= 65536 then return some n else return none
        | _ =>
          if wa.isAppOf ``OfNat.ofNat && wa.getAppNumArgs >= 2 then
            match wa.getAppArgs[1]!.consumeMData with
            | .lit (.natVal n) => if n >= 1 && n <= 65536 then return some n else return none
            | _ => return none
          return none
      return none
    let extractComplementArg (eC : Expr) : MetaM (Option Expr) := do
      let u := (← unfoldLocalHead localMods eC).consumeMData
      if u.isAppOf `Complement.complement && u.getAppNumArgs >= 3 then return some u.getAppArgs[2]!
      if u.isAppOf `BitVec.not && u.getAppNumArgs >= 2 then return some u.getAppArgs[1]!
      if (u.isAppOf `UInt8.complement || u.isAppOf `UInt16.complement || u.isAppOf `UInt32.complement ||
          u.isAppOf `UInt64.complement || u.isAppOf `USize.complement ||
          u.isAppOf `Int8.complement || u.isAppOf `Int16.complement || u.isAppOf `Int32.complement ||
          u.isAppOf `Int64.complement || u.isAppOf `ISize.complement) && u.getAppNumArgs >= 1 then
        return some u.getAppArgs[0]!
      return none
    let rec isBitwiseAnnihilatedZero (cur : Expr) (bf : Nat := 16) : MetaM Bool := do
      if bf == 0 then return false
      let u := (← unfoldLocalHead localMods cur).consumeMData
      let andPair? : Option (Expr × Expr) :=
        if u.isAppOf ``HAnd.hAnd && u.getAppNumArgs >= 6 then let a := u.getAppArgs; some (a[4]!, a[5]!)
        else if u.isAppOf `AndOp.and && u.getAppNumArgs >= 4 then let a := u.getAppArgs; some (a[2]!, a[3]!)
        else if u.isAppOf `BitVec.and && u.getAppNumArgs >= 3 then let a := u.getAppArgs; some (a[1]!, a[2]!)
        else if (u.isAppOf `UInt8.land || u.isAppOf `UInt16.land || u.isAppOf `UInt32.land || u.isAppOf `UInt64.land ||
                 u.isAppOf `Int8.land || u.isAppOf `Int16.land || u.isAppOf `Int32.land || u.isAppOf `Int64.land) && u.getAppNumArgs >= 2 then
          let a := u.getAppArgs; some (a[0]!, a[1]!)
        else none
      if let some (la, ra) := andPair? then
        if let some rc ← extractComplementArg ra then
          if (← try isDefEq la rc catch _ => pure false) then return true
        if let some lc ← extractComplementArg la then
          if (← try isDefEq lc ra catch _ => pure false) then return true
        if (← isBitwiseAnnihilatedZero la (bf - 1)) || (← isBitwiseAnnihilatedZero ra (bf - 1)) then return true
      let xorPair? : Option (Expr × Expr) :=
        if u.isAppOf ``HXor.hXor && u.getAppNumArgs >= 6 then let a := u.getAppArgs; some (a[4]!, a[5]!)
        else if u.isAppOf `BitVec.xor && u.getAppNumArgs >= 3 then let a := u.getAppArgs; some (a[1]!, a[2]!)
        else none
      if let some (la, ra) := xorPair? then
        if (← try isDefEq la ra catch _ => pure false) then return true
      return false
    if ← isBitwiseAnnihilatedZero target then return true
    let unwrapNatConst (ne : Expr) : MetaM (Option Nat) := do
      let un := (← unfoldLocalHead localMods ne).consumeMData
      match un with
      | .lit (.natVal v) => return some v
      | _ =>
        if un.isConstOf ``Nat.zero then return some 0
        if un.isAppOf ``OfNat.ofNat && un.getAppNumArgs >= 2 then
          match un.getAppArgs[1]!.consumeMData with
          | .lit (.natVal v) => return some v
          | _ => return none
        return none
    -- Pass v22 S1-HIGH-1: Canonicalize width-preserving involutive/identity bitwise wrappers
    -- (`rotateLeft x 0`, `rotateLeft x w`, `rotateLeft x (k*w)`, `rotateRight (rotateLeft x n) n`,
    -- `reverse (reverse x)`, identity `BitVec.cast`) for ANY width (incl. `BitVec 128` & polymorphic `BitVec w`)!
    let rec canonicalizeBitwiseExpr (cur : Expr) (cf : Nat := 16) : MetaM Expr := do
      if cf == 0 then return cur
      let u := (← unfoldLocalHead localMods cur).consumeMData
      if (u.isAppOf `BitVec.rotateLeft || u.isAppOf `BitVec.rotateRight) && u.getAppNumArgs >= 3 then
        let a := u.getAppArgs
        let wE := a[0]!
        let xE ← canonicalizeBitwiseExpr a[1]! (cf - 1)
        let nE := a[2]!
        let wOpt ← unwrapNatConst wE
        let nOpt ← unwrapNatConst nE
        if nOpt == some 0 then return xE
        if (← try isDefEq nE wE catch _ => pure false) then return xE
        if let (some wn, some nn) := (wOpt, nOpt) then
          if wn > 0 && nn % wn == 0 then return xE
        let isLeft := u.isAppOf `BitVec.rotateLeft
        let invName := if isLeft then `BitVec.rotateRight else `BitVec.rotateLeft
        let sameName := if isLeft then `BitVec.rotateLeft else `BitVec.rotateRight
        if xE.isAppOf invName && xE.getAppNumArgs >= 3 then
          let xa := xE.getAppArgs
          if (← try isDefEq nE xa[2]! catch _ => pure false) then
            return ← canonicalizeBitwiseExpr xa[1]! (cf - 1)
        if xE.isAppOf sameName && xE.getAppNumArgs >= 3 then
          let xa := xE.getAppArgs
          if let (some wn, some n1, some n2) := (wOpt, nOpt, ← unwrapNatConst xa[2]!) then
            if wn > 0 && (n1 + n2) % wn == 0 then
              return ← canonicalizeBitwiseExpr xa[1]! (cf - 1)
        -- Pass v23 S1-HIGH-1: Normalize `rotateRight w x k` and `rotateLeft w x k` to canonical `rotateLeft w x (r % w)`!
        if let (some wn, some nn) := (wOpt, nOpt) then
          if wn > 0 then
            let canonR := if isLeft then (nn % wn) else ((wn - (nn % wn)) % wn)
            if canonR == 0 then return xE
            return mkApp3 (mkConst `BitVec.rotateLeft) wE xE (mkNatLit canonR)
        return u
      if u.isAppOf `BitVec.reverse && u.getAppNumArgs >= 2 then
        let xE ← canonicalizeBitwiseExpr u.getAppArgs[1]! (cf - 1)
        if xE.isAppOf `BitVec.reverse && xE.getAppNumArgs >= 2 then
          return ← canonicalizeBitwiseExpr xE.getAppArgs[1]! (cf - 1)
        return u
      if u.isAppOf `BitVec.cast && u.getAppNumArgs >= 4 then
        let a := u.getAppArgs
        if (← try isDefEq a[0]! a[1]! catch _ => pure false) then
          return ← canonicalizeBitwiseExpr a[3]! (cf - 1)
        return u
      return u
    let isAnyBitVecLikeType (ty : Expr) : MetaM Bool := do
      let wt ← try withTransparency .default (whnf ty) catch _ => pure ty
      return wt.isAppOf `BitVec ||
             wt.isConstOf `UInt8 || wt.isConstOf `UInt16 || wt.isConstOf `UInt32 || wt.isConstOf `UInt64 || wt.isConstOf `USize ||
             wt.isConstOf `Int8 || wt.isConstOf `Int16 || wt.isConstOf `Int32 || wt.isConstOf `Int64 || wt.isConstOf `ISize
    -- Pass v22 S1-HIGH-1: Width-independent 1-bit Boolean truth-table solver BEFORE `w <= 64` cap!
    -- Catches pure bitwise identities (`~~~(y ||| ~~~y)`, `y.rotateLeft 32 ^^^ y`, `y.rotateLeft w ^^^ y`,
    -- De Morgan, XOR cancellation) on `BitVec 128`, `BitVec 256`, polymorphic `(w : Nat) (y : BitVec w)`, `USize`, `ISize`!
    let isWidthIndependentBitwiseZero : MetaM Bool := do
      let okTy ← try isAnyBitVecLikeType (← inferType target) catch _ => pure false
      if !okTy then return false
      let getUniformBitConst (eC : Expr) : MetaM (Option Bool) := do
        let u ← canonicalizeBitwiseExpr eC
        if u.isAppOf `BitVec.zero then return some false
        if u.isAppOf `BitVec.allOnes then return some true
        if u.isAppOf ``OfNat.ofNat && u.getAppNumArgs >= 2 then
          match u.getAppArgs[1]!.consumeMData with
          | .lit (.natVal 0) => return some false
          | _ => return none
        if u.isAppOf `BitVec.ofNat && u.getAppNumArgs >= 2 then
          if (← unwrapNatConst u.getAppArgs[1]!) == some 0 then return some false
          return none
        if (u.isAppOf `UInt8.ofNat || u.isAppOf `UInt16.ofNat || u.isAppOf `UInt32.ofNat || u.isAppOf `UInt64.ofNat || u.isAppOf `USize.ofNat ||
            u.isAppOf `Int8.ofNat || u.isAppOf `Int16.ofNat || u.isAppOf `Int32.ofNat || u.isAppOf `Int64.ofNat || u.isAppOf `ISize.ofNat) && u.getAppNumArgs >= 1 then
          if (← unwrapNatConst u.getAppArgs[0]!) == some 0 then return some false
          return none
        return none
      let extractBinBitOp (u : Expr) : Option (Nat × Expr × Expr) :=
        if u.isAppOf ``HAnd.hAnd && u.getAppNumArgs >= 6 then let a := u.getAppArgs; some (0, a[4]!, a[5]!)
        else if u.isAppOf `AndOp.and && u.getAppNumArgs >= 4 then let a := u.getAppArgs; some (0, a[2]!, a[3]!)
        else if u.isAppOf `BitVec.and && u.getAppNumArgs >= 3 then let a := u.getAppArgs; some (0, a[1]!, a[2]!)
        else if (u.isAppOf `UInt8.land || u.isAppOf `UInt16.land || u.isAppOf `UInt32.land || u.isAppOf `UInt64.land || u.isAppOf `USize.land ||
                 u.isAppOf `Int8.land || u.isAppOf `Int16.land || u.isAppOf `Int32.land || u.isAppOf `Int64.land || u.isAppOf `ISize.land) && u.getAppNumArgs >= 2 then
          let a := u.getAppArgs; some (0, a[0]!, a[1]!)
        else if u.isAppOf ``HOr.hOr && u.getAppNumArgs >= 6 then let a := u.getAppArgs; some (1, a[4]!, a[5]!)
        else if u.isAppOf `OrOp.or && u.getAppNumArgs >= 4 then let a := u.getAppArgs; some (1, a[2]!, a[3]!)
        else if u.isAppOf `BitVec.or && u.getAppNumArgs >= 3 then let a := u.getAppArgs; some (1, a[1]!, a[2]!)
        else if (u.isAppOf `UInt8.lor || u.isAppOf `UInt16.lor || u.isAppOf `UInt32.lor || u.isAppOf `UInt64.lor || u.isAppOf `USize.lor ||
                 u.isAppOf `Int8.lor || u.isAppOf `Int16.lor || u.isAppOf `Int32.lor || u.isAppOf `Int64.lor || u.isAppOf `ISize.lor) && u.getAppNumArgs >= 2 then
          let a := u.getAppArgs; some (1, a[0]!, a[1]!)
        else if u.isAppOf ``HXor.hXor && u.getAppNumArgs >= 6 then let a := u.getAppArgs; some (2, a[4]!, a[5]!)
        else if u.isAppOf `Xor.xor && u.getAppNumArgs >= 4 then let a := u.getAppArgs; some (2, a[2]!, a[3]!)
        else if u.isAppOf `BitVec.xor && u.getAppNumArgs >= 3 then let a := u.getAppArgs; some (2, a[1]!, a[2]!)
        else if (u.isAppOf `UInt8.xor || u.isAppOf `UInt16.xor || u.isAppOf `UInt32.xor || u.isAppOf `UInt64.xor || u.isAppOf `USize.xor ||
                 u.isAppOf `Int8.xor || u.isAppOf `Int16.xor || u.isAppOf `Int32.xor || u.isAppOf `Int64.xor || u.isAppOf `ISize.xor) && u.getAppNumArgs >= 2 then
          let a := u.getAppArgs; some (2, a[0]!, a[1]!)
        else none
      let leafRef ← IO.mkRef (#[] : Array Expr)
      let tooManyRef ← IO.mkRef false
      let findOrAddLeaf (eL : Expr) : MetaM Nat := do
        let leaves ← leafRef.get
        for idx in [0:leaves.size] do
          if (← try isDefEq leaves[idx]! eL catch _ => pure false) then
            return idx
        if leaves.size >= 8 then
          tooManyRef.set true
          return 0
        leafRef.set (leaves.push eL)
        return leaves.size
      let rec collectLeaves1 (cur : Expr) (cf : Nat := 24) : MetaM Unit := do
        if cf == 0 || (← tooManyRef.get) then return
        let u ← canonicalizeBitwiseExpr cur
        if let some _ ← getUniformBitConst u then return
        if let some cArg ← extractComplementArg u then
          collectLeaves1 cArg (cf - 1); return
        if let some (_, la, ra) := extractBinBitOp u then
          collectLeaves1 la (cf - 1); collectLeaves1 ra (cf - 1); return
        let _ ← findOrAddLeaf u
      collectLeaves1 target
      if ← tooManyRef.get then return false
      let leaves ← leafRef.get
      let k := leaves.size
      if k > 8 then return false
      let rec eval1Bit (assign : Nat) (cur : Expr) (ef : Nat := 24) : MetaM (Option Bool) := do
        if ef == 0 then return none
        let u ← canonicalizeBitwiseExpr cur
        if let some b ← getUniformBitConst u then return some b
        if let some cArg ← extractComplementArg u then
          let some v ← eval1Bit assign cArg (ef - 1) | return none
          return some (!v)
        if let some (op, la, ra) := extractBinBitOp u then
          let some lv ← eval1Bit assign la (ef - 1) | return none
          let some rv ← eval1Bit assign ra (ef - 1) | return none
          return some (if op == 0 then (lv && rv) else if op == 1 then (lv || rv) else (lv != rv))
        for idx in [0:leaves.size] do
          if (← try isDefEq leaves[idx]! u catch _ => pure false) then
            return some (((assign >>> idx) &&& 1) == 1)
        return none
      let numAssigns : Nat := 1 <<< k
      for assign in [0:numAssigns] do
        match ← eval1Bit assign target with
        | some false => pure ()
        | _ => return false
      return true
    if ← isWidthIndependentBitwiseZero then return true
    let w? ← try getBvWidth (← inferType target) catch _ => pure none
    let some w := w? | return false
    let getBvLit (eLit : Expr) (modPow : Nat) : MetaM (Option Nat) := do
      let u := (← unfoldLocalHead localMods eLit).consumeMData
      let fromNat (v : Nat) : Option Nat := some (v % modPow)
      let fromInt (v : Int) : Option Nat := some (Int.emod v (Int.ofNat modPow)).toNat
      let unwrapNatLit (ne : Expr) : MetaM (Option Nat) := do
        let un := (← unfoldLocalHead localMods ne).consumeMData
        match un with
        | .lit (.natVal v) => return some v
        | _ =>
          if un.isConstOf ``Nat.zero then return some 0
          if un.isAppOf ``OfNat.ofNat && un.getAppNumArgs >= 2 then
            match un.getAppArgs[1]!.consumeMData with
            | .lit (.natVal v) => return some v
            | _ => return none
          return none
      if u.isAppOf ``OfNat.ofNat && u.getAppNumArgs >= 2 then
        match u.getAppArgs[1]!.consumeMData with
        | .lit (.natVal v) => return fromNat v
        | _ => return none
      if (u.isAppOf `BitVec.ofNat && u.getAppNumArgs >= 2) then
        if let some v ← unwrapNatLit u.getAppArgs[1]! then return fromNat v
        return none
      if (u.isAppOf `UInt8.ofNat || u.isAppOf `UInt16.ofNat || u.isAppOf `UInt32.ofNat || u.isAppOf `UInt64.ofNat ||
          u.isAppOf `Int8.ofNat || u.isAppOf `Int16.ofNat || u.isAppOf `Int32.ofNat || u.isAppOf `Int64.ofNat) && u.getAppNumArgs >= 1 then
        if let some v ← unwrapNatLit u.getAppArgs[0]! then return fromNat v
        return none
      if (u.isAppOf `BitVec.ofInt && u.getAppNumArgs >= 2) ||
         ((u.isAppOf `Int8.ofInt || u.isAppOf `Int16.ofInt || u.isAppOf `Int32.ofInt || u.isAppOf `Int64.ofInt) && u.getAppNumArgs >= 1) then
        let arg := if u.isAppOf `BitVec.ofInt then u.getAppArgs[1]! else u.getAppArgs[0]!
        let ua := (← unfoldLocalHead localMods arg).consumeMData
        if ua.isAppOf ``Int.ofNat && ua.getAppNumArgs >= 1 then
          match ua.getAppArgs[0]!.consumeMData with
          | .lit (.natVal v) => return fromNat v
          | _ => return none
        if ua.isAppOf ``Int.negSucc && ua.getAppNumArgs >= 1 then
          match ua.getAppArgs[0]!.consumeMData with
          | .lit (.natVal v) => return fromInt (Int.negSucc v)
          | _ => return none
      match u with
      | .lit (.natVal v) => return fromNat v
      | _ => return none
    -- Pass v21 S1-HIGH-1: Complete bit-slice Boolean truth-table solver for pure bitwise identities
    -- (`&&&`, `|||`, `^^^`, `~~~`, constants) across ANY width `w <= 64` and up to 8 distinct leaves
    -- (catches `~~~(x ||| ~~~x)`, `(x &&& y) &&& ~~~x`, `(x ^^^ y) ^^^ (y ^^^ x)`,
    -- `(x ^^^ y) &&& (y ^^^ z) &&& (z ^^^ x)`, De Morgan, absorption, and all Boolean tautologies!).
    let bvMask64 : UInt64 := if w >= 64 then UInt64.ofNat ((1 <<< 64) - 1) else UInt64.ofNat ((1 <<< w) - 1)
    let modPowW : Nat := 1 <<< w
    let isBitwiseOpZero : MetaM Bool := do
      let leafRef ← IO.mkRef (#[] : Array Expr)
      let tooManyRef ← IO.mkRef false
      let findOrAddLeaf (eL : Expr) : MetaM Nat := do
        let leaves ← leafRef.get
        for idx in [0:leaves.size] do
          if (← try isDefEq leaves[idx]! eL catch _ => pure false) then
            return idx
        if leaves.size >= 8 then
          tooManyRef.set true
          return 0
        leafRef.set (leaves.push eL)
        return leaves.size
      let rec collectBitwiseLeaves (cur : Expr) (cf : Nat := 24) : MetaM Unit := do
        if cf == 0 || (← tooManyRef.get) then return
        let u ← canonicalizeBitwiseExpr cur
        if let some _ ← getBvLit u modPowW then return
        if let some cArg ← extractComplementArg u then
          collectBitwiseLeaves cArg (cf - 1); return
        if (u.isAppOf ``HAnd.hAnd || u.isAppOf ``HOr.hOr || u.isAppOf ``HXor.hXor) && u.getAppNumArgs >= 6 then
          let a := u.getAppArgs
          collectBitwiseLeaves a[4]! (cf - 1); collectBitwiseLeaves a[5]! (cf - 1); return
        if (u.isAppOf `AndOp.and || u.isAppOf `OrOp.or || u.isAppOf `Xor.xor) && u.getAppNumArgs >= 4 then
          let a := u.getAppArgs
          collectBitwiseLeaves a[2]! (cf - 1); collectBitwiseLeaves a[3]! (cf - 1); return
        if (u.isAppOf `BitVec.and || u.isAppOf `BitVec.or || u.isAppOf `BitVec.xor) && u.getAppNumArgs >= 3 then
          let a := u.getAppArgs
          collectBitwiseLeaves a[1]! (cf - 1); collectBitwiseLeaves a[2]! (cf - 1); return
        if (u.isAppOf `UInt8.land || u.isAppOf `UInt16.land || u.isAppOf `UInt32.land || u.isAppOf `UInt64.land ||
            u.isAppOf `Int8.land || u.isAppOf `Int16.land || u.isAppOf `Int32.land || u.isAppOf `Int64.land ||
            u.isAppOf `UInt8.lor || u.isAppOf `UInt16.lor || u.isAppOf `UInt32.lor || u.isAppOf `UInt64.lor ||
            u.isAppOf `Int8.lor || u.isAppOf `Int16.lor || u.isAppOf `Int32.lor || u.isAppOf `Int64.lor ||
            u.isAppOf `UInt8.xor || u.isAppOf `UInt16.xor || u.isAppOf `UInt32.xor || u.isAppOf `UInt64.xor ||
            u.isAppOf `Int8.xor || u.isAppOf `Int16.xor || u.isAppOf `Int32.xor || u.isAppOf `Int64.xor) && u.getAppNumArgs >= 2 then
          let a := u.getAppArgs
          collectBitwiseLeaves a[0]! (cf - 1); collectBitwiseLeaves a[1]! (cf - 1); return
        let _ ← findOrAddLeaf u
      collectBitwiseLeaves target
      if ← tooManyRef.get then return false
      let leaves ← leafRef.get
      let k := leaves.size
      if k > 8 then return false
      let rec evalBitSlice (assign : Nat) (cur : Expr) (ef : Nat := 24) : MetaM (Option UInt64) := do
        if ef == 0 then return none
        let u ← canonicalizeBitwiseExpr cur
        if let some c ← getBvLit u modPowW then
          return some ((UInt64.ofNat c) &&& bvMask64)
        if let some cArg ← extractComplementArg u then
          let some v ← evalBitSlice assign cArg (ef - 1) | return none
          return some ((~~~v) &&& bvMask64)
        let binOp? : Option (Nat × Expr × Expr) :=
          if u.isAppOf ``HAnd.hAnd && u.getAppNumArgs >= 6 then let a := u.getAppArgs; some (0, a[4]!, a[5]!)
          else if u.isAppOf `AndOp.and && u.getAppNumArgs >= 4 then let a := u.getAppArgs; some (0, a[2]!, a[3]!)
          else if u.isAppOf `BitVec.and && u.getAppNumArgs >= 3 then let a := u.getAppArgs; some (0, a[1]!, a[2]!)
          else if (u.isAppOf `UInt8.land || u.isAppOf `UInt16.land || u.isAppOf `UInt32.land || u.isAppOf `UInt64.land ||
                   u.isAppOf `Int8.land || u.isAppOf `Int16.land || u.isAppOf `Int32.land || u.isAppOf `Int64.land) && u.getAppNumArgs >= 2 then
            let a := u.getAppArgs; some (0, a[0]!, a[1]!)
          else if u.isAppOf ``HOr.hOr && u.getAppNumArgs >= 6 then let a := u.getAppArgs; some (1, a[4]!, a[5]!)
          else if u.isAppOf `OrOp.or && u.getAppNumArgs >= 4 then let a := u.getAppArgs; some (1, a[2]!, a[3]!)
          else if u.isAppOf `BitVec.or && u.getAppNumArgs >= 3 then let a := u.getAppArgs; some (1, a[1]!, a[2]!)
          else if (u.isAppOf `UInt8.lor || u.isAppOf `UInt16.lor || u.isAppOf `UInt32.lor || u.isAppOf `UInt64.lor ||
                   u.isAppOf `Int8.lor || u.isAppOf `Int16.lor || u.isAppOf `Int32.lor || u.isAppOf `Int64.lor) && u.getAppNumArgs >= 2 then
            let a := u.getAppArgs; some (1, a[0]!, a[1]!)
          else if u.isAppOf ``HXor.hXor && u.getAppNumArgs >= 6 then let a := u.getAppArgs; some (2, a[4]!, a[5]!)
          else if u.isAppOf `Xor.xor && u.getAppNumArgs >= 4 then let a := u.getAppArgs; some (2, a[2]!, a[3]!)
          else if u.isAppOf `BitVec.xor && u.getAppNumArgs >= 3 then let a := u.getAppArgs; some (2, a[1]!, a[2]!)
          else if (u.isAppOf `UInt8.xor || u.isAppOf `UInt16.xor || u.isAppOf `UInt32.xor || u.isAppOf `UInt64.xor ||
                   u.isAppOf `Int8.xor || u.isAppOf `Int16.xor || u.isAppOf `Int32.xor || u.isAppOf `Int64.xor) && u.getAppNumArgs >= 2 then
            let a := u.getAppArgs; some (2, a[0]!, a[1]!)
          else none
        if let some (op, la, ra) := binOp? then
          let some lv ← evalBitSlice assign la (ef - 1) | return none
          let some rv ← evalBitSlice assign ra (ef - 1) | return none
          let res := if op == 0 then lv &&& rv else if op == 1 then lv ||| rv else lv ^^^ rv
          return some (res &&& bvMask64)
        for idx in [0:leaves.size] do
          if (← try isDefEq leaves[idx]! u catch _ => pure false) then
            return some (if ((assign >>> idx) &&& 1) == 1 then bvMask64 else 0)
        return none
      let numAssigns : Nat := 1 <<< k
      for assign in [0:numAssigns] do
        match ← evalBitSlice assign target with
        | some v => if (v &&& bvMask64) != 0 then return false
        | none => return false
      return true
    if ← isBitwiseOpZero then return true
    let rec collectBvVars (cur : Expr) (vars : Array FVarId) (cf : Nat := 32) : MetaM (Array FVarId) := do
      if cf == 0 then return vars
      let u := (← unfoldLocalHead localMods cur).consumeMData
      match u with
      | .fvar fid =>
        let uty ← try withTransparency .default (whnf (← inferType u)) catch _ => pure (mkSort Level.zero)
        let fw? ← try getBvWidth uty catch _ => pure none
        if (fw? == some w || uty.isConstOf ``Nat) && !vars.contains fid then return vars.push fid
        return vars
      | _ => pure ()
      if u.isApp then
        let mut acc := vars
        for a in u.getAppArgs do
          if !a.isSort && !a.isLit then
            let isPrf ← try isProof a catch _ => pure false
            if !isPrf then
              acc ← collectBvVars a acc (cf - 1)
        return acc
      return vars
    let bvars ← collectBvVars target #[]
    if bvars.isEmpty then return false
    let rec evalBvMod (asgn : Array (FVarId × Nat)) (modPow : Nat) (allowBitwise : Bool) (cur : Expr) (ef : Nat := 32)
        : MetaM (Option Nat) := do
      if ef == 0 then return none
      let u := (← unfoldLocalHead localMods cur).consumeMData
      if let some k ← getBvLit u modPow then
        return some k
      match u with
      | .fvar fid =>
        for (vf, vv) in asgn do
          if vf == fid then return some (vv % modPow)
        return none
      | _ => pure ()
      if u.isAppOf `BitVec.ofNat && u.getAppNumArgs >= 2 then
        return ← evalBvMod asgn modPow allowBitwise u.getAppArgs[1]! (ef - 1)
      if (u.isAppOf `UInt8.ofNat || u.isAppOf `UInt16.ofNat || u.isAppOf `UInt32.ofNat || u.isAppOf `UInt64.ofNat ||
          u.isAppOf `Int8.ofNat || u.isAppOf `Int16.ofNat || u.isAppOf `Int32.ofNat || u.isAppOf `Int64.ofNat ||
          u.isAppOf `UInt8.toBitVec || u.isAppOf `UInt16.toBitVec || u.isAppOf `UInt32.toBitVec || u.isAppOf `UInt64.toBitVec ||
          u.isAppOf `Int8.toBitVec || u.isAppOf `Int16.toBitVec || u.isAppOf `Int32.toBitVec || u.isAppOf `Int64.toBitVec ||
          u.isAppOf `UInt8.ofBitVec || u.isAppOf `UInt16.ofBitVec || u.isAppOf `UInt32.ofBitVec || u.isAppOf `UInt64.ofBitVec ||
          u.isAppOf `Int8.ofBitVec || u.isAppOf `Int16.ofBitVec || u.isAppOf `Int32.ofBitVec || u.isAppOf `Int64.ofBitVec) && u.getAppNumArgs >= 1 then
        return ← evalBvMod asgn modPow allowBitwise u.getAppArgs[0]! (ef - 1)
      if u.isAppOf ``Neg.neg && u.getAppNumArgs >= 3 then
        if let some v ← evalBvMod asgn modPow allowBitwise u.getAppArgs[2]! (ef - 1) then
          return some ((modPow - (v % modPow)) % modPow)
        return none
      if allowBitwise then
        if let some compArg ← extractComplementArg u then
          if let some v ← evalBvMod asgn modPow allowBitwise compArg (ef - 1) then
            return some ((modPow - 1) - (v % modPow))
          return none
      let binOp? : Option (String × Expr × Expr) :=
        if u.isAppOf ``HAdd.hAdd && u.getAppNumArgs >= 6 then let a := u.getAppArgs; some ("add", a[4]!, a[5]!)
        else if u.isAppOf ``Add.add && u.getAppNumArgs >= 4 then let a := u.getAppArgs; some ("add", a[2]!, a[3]!)
        else if u.isAppOf ``HSub.hSub && u.getAppNumArgs >= 6 then let a := u.getAppArgs; some ("sub", a[4]!, a[5]!)
        else if u.isAppOf ``Sub.sub && u.getAppNumArgs >= 4 then let a := u.getAppArgs; some ("sub", a[2]!, a[3]!)
        else if u.isAppOf ``HMul.hMul && u.getAppNumArgs >= 6 then let a := u.getAppArgs; some ("mul", a[4]!, a[5]!)
        else if u.isAppOf ``Mul.mul && u.getAppNumArgs >= 4 then let a := u.getAppArgs; some ("mul", a[2]!, a[3]!)
        else if (u.isAppOf `BitVec.add || u.isAppOf `BitVec.sub || u.isAppOf `BitVec.mul) && u.getAppNumArgs >= 3 then
          let a := u.getAppArgs
          let op := if u.isAppOf `BitVec.add then "add" else if u.isAppOf `BitVec.sub then "sub" else "mul"
          some (op, a[1]!, a[2]!)
        else if (u.isAppOf `UInt8.add || u.isAppOf `UInt16.add || u.isAppOf `UInt32.add || u.isAppOf `UInt64.add ||
                 u.isAppOf `Int8.add || u.isAppOf `Int16.add || u.isAppOf `Int32.add || u.isAppOf `Int64.add) && u.getAppNumArgs >= 2 then
          let a := u.getAppArgs; some ("add", a[0]!, a[1]!)
        else if (u.isAppOf `UInt8.sub || u.isAppOf `UInt16.sub || u.isAppOf `UInt32.sub || u.isAppOf `UInt64.sub ||
                 u.isAppOf `Int8.sub || u.isAppOf `Int16.sub || u.isAppOf `Int32.sub || u.isAppOf `Int64.sub) && u.getAppNumArgs >= 2 then
          let a := u.getAppArgs; some ("sub", a[0]!, a[1]!)
        else if (u.isAppOf `UInt8.mul || u.isAppOf `UInt16.mul || u.isAppOf `UInt32.mul || u.isAppOf `UInt64.mul ||
                 u.isAppOf `Int8.mul || u.isAppOf `Int16.mul || u.isAppOf `Int32.mul || u.isAppOf `Int64.mul) && u.getAppNumArgs >= 2 then
          let a := u.getAppArgs; some ("mul", a[0]!, a[1]!)
        else if allowBitwise && u.isAppOf ``HAnd.hAnd && u.getAppNumArgs >= 6 then let a := u.getAppArgs; some ("and", a[4]!, a[5]!)
        else if allowBitwise && u.isAppOf ``HOr.hOr && u.getAppNumArgs >= 6 then let a := u.getAppArgs; some ("or", a[4]!, a[5]!)
        else if allowBitwise && u.isAppOf ``HXor.hXor && u.getAppNumArgs >= 6 then let a := u.getAppArgs; some ("xor", a[4]!, a[5]!)
        else if allowBitwise && u.isAppOf ``HShiftLeft.hShiftLeft && u.getAppNumArgs >= 6 then let a := u.getAppArgs; some ("shl", a[4]!, a[5]!)
        else if allowBitwise && u.isAppOf ``HShiftRight.hShiftRight && u.getAppNumArgs >= 6 then let a := u.getAppArgs; some ("shr", a[4]!, a[5]!)
        else if allowBitwise && u.isAppOf `BitVec.and && u.getAppNumArgs >= 3 then let a := u.getAppArgs; some ("and", a[1]!, a[2]!)
        else if allowBitwise && u.isAppOf `BitVec.or && u.getAppNumArgs >= 3 then let a := u.getAppArgs; some ("or", a[1]!, a[2]!)
        else if allowBitwise && u.isAppOf `BitVec.xor && u.getAppNumArgs >= 3 then let a := u.getAppArgs; some ("xor", a[1]!, a[2]!)
        else none
      if let some (op, la, ra) := binOp? then
        if let some vl ← evalBvMod asgn modPow allowBitwise la (ef - 1) then
          if let some vr ← evalBvMod asgn modPow allowBitwise ra (ef - 1) then
            let res := match op with
              | "add" => (vl + vr) % modPow
              | "sub" => (vl + modPow - (vr % modPow)) % modPow
              | "mul" => (vl * vr) % modPow
              | "and" => (vl &&& vr) % modPow
              | "or"  => (vl ||| vr) % modPow
              | "xor" => (vl ^^^ vr) % modPow
              | "shl" => (vl <<< (vr % 64)) % modPow
              | "shr" => (vl >>> (vr % 64)) % modPow
              | _ => 1
            return some res
        return none
      return none
    -- Case A: Full exhaustive verification for `w <= 8` (`2^w <= 256` states for 1 var; `w <= 4` for 2 vars)
    if (bvars.size == 1 && w <= 8) || (bvars.size == 2 && w <= 4) then
      let modPow := 1 <<< w
      if bvars.size == 1 then
        let v0 := bvars[0]!
        for r0 in [0:modPow] do
          match ← evalBvMod #[(v0, r0)] modPow true target with
          | some 0 => pure ()
          | _ => return false
        return true
      else
        let v0 := bvars[0]!
        let v1 := bvars[1]!
        for r0 in [0:modPow] do
          for r1 in [0:modPow] do
            match ← evalBvMod #[(v0, r0), (v1, r1)] modPow true target with
            | some 0 => pure ()
            | _ => return false
        return true
    -- Case B: Sound compositional 2-adic valuation lower bound `v_2(e) >= w` for ANY width `w <= 64` AND ANY number of variables!
    let trailingZeros (n : Nat) : Nat :=
      Id.run do
        if n == 0 then return w
        let mut x := n
        let mut c := 0
        while c < w && x % 2 == 0 do
          x := x / 2
          c := c + 1
        return c
    let polyV2Bound (u : Expr) (baseV : Nat) : MetaM Nat := do
      let subVars ← collectBvVars u #[]
      let mut bestM := baseV
      if subVars.size >= 1 && subVars.size <= 3 then
        let maxM := if subVars.size == 1 then min w 8 else if subVars.size == 2 then min w 4 else min w 2
        for m in [bestM + 1 : maxM + 1] do
          let pm := 1 <<< m
          let rec checkPm (idx : Nat) (asgn : Array (FVarId × Nat)) : MetaM Bool := do
            if idx >= subVars.size then
              return (← evalBvMod asgn pm false u) == some 0
            let vi := subVars[idx]!
            for rv in [0:pm] do
              if !(← checkPm (idx + 1) (asgn.push (vi, rv))) then return false
            return true
          if ← checkPm 0 #[] then bestM := m else break
      return bestM
    -- Pass v23 S1-HIGH-1: Linear-form normalizer mod `2^w` (`(x + y) - (y + x)`, `(a+b+c)-(c+a+b)`, `2*x - x - x`)!
    let isLinearModZero (rootE : Expr) (modPow : Nat) : MetaM Bool := do
      let addTerm (terms : Array (Expr × Int)) (atom : Expr) (coeff : Int) : MetaM (Array (Expr × Int)) := do
        if coeff == 0 then return terms
        for idx in [0:terms.size] do
          let (e0, c0) := terms[idx]!
          if (← try isDefEq e0 atom catch _ => pure false) then
            return terms.set! idx (e0, c0 + coeff)
        return terms.push (atom, coeff)
      let rec collectLin (cur : Expr) (sign : Int) (constAcc : Int) (terms : Array (Expr × Int)) (lf : Nat := 24)
          : MetaM (Int × Array (Expr × Int)) := do
        if lf == 0 then return (constAcc, ← addTerm terms cur sign)
        let u := (← unfoldLocalHead localMods cur).consumeMData
        if let some k ← getBvLit u modPow then
          return (constAcc + sign * Int.ofNat k, terms)
        if u.isAppOf ``Neg.neg && u.getAppNumArgs >= 3 then
          return ← collectLin u.getAppArgs[2]! (-sign) constAcc terms (lf - 1)
        if u.isAppOf `BitVec.neg && u.getAppNumArgs >= 2 then
          return ← collectLin u.getAppArgs[1]! (-sign) constAcc terms (lf - 1)
        let addP? : Option (Expr × Expr) :=
          if u.isAppOf ``HAdd.hAdd && u.getAppNumArgs >= 6 then let a := u.getAppArgs; some (a[4]!, a[5]!)
          else if u.isAppOf ``Add.add && u.getAppNumArgs >= 4 then let a := u.getAppArgs; some (a[2]!, a[3]!)
          else if u.isAppOf `BitVec.add && u.getAppNumArgs >= 3 then let a := u.getAppArgs; some (a[1]!, a[2]!)
          else if (u.isAppOf `UInt8.add || u.isAppOf `UInt16.add || u.isAppOf `UInt32.add || u.isAppOf `UInt64.add ||
                   u.isAppOf `Int8.add || u.isAppOf `Int16.add || u.isAppOf `Int32.add || u.isAppOf `Int64.add) && u.getAppNumArgs >= 2 then
            let a := u.getAppArgs; some (a[0]!, a[1]!)
          else none
        if let some (la, ra) := addP? then
          let (c1, t1) ← collectLin la sign constAcc terms (lf - 1)
          return ← collectLin ra sign c1 t1 (lf - 1)
        let subP? : Option (Expr × Expr) :=
          if u.isAppOf ``HSub.hSub && u.getAppNumArgs >= 6 then let a := u.getAppArgs; some (a[4]!, a[5]!)
          else if u.isAppOf ``Sub.sub && u.getAppNumArgs >= 4 then let a := u.getAppArgs; some (a[2]!, a[3]!)
          else if u.isAppOf `BitVec.sub && u.getAppNumArgs >= 3 then let a := u.getAppArgs; some (a[1]!, a[2]!)
          else if (u.isAppOf `UInt8.sub || u.isAppOf `UInt16.sub || u.isAppOf `UInt32.sub || u.isAppOf `UInt64.sub ||
                   u.isAppOf `Int8.sub || u.isAppOf `Int16.sub || u.isAppOf `Int32.sub || u.isAppOf `Int64.sub) && u.getAppNumArgs >= 2 then
            let a := u.getAppArgs; some (a[0]!, a[1]!)
          else none
        if let some (la, ra) := subP? then
          let (c1, t1) ← collectLin la sign constAcc terms (lf - 1)
          return ← collectLin ra (-sign) c1 t1 (lf - 1)
        let mulP? : Option (Expr × Expr) :=
          if u.isAppOf ``HMul.hMul && u.getAppNumArgs >= 6 then let a := u.getAppArgs; some (a[4]!, a[5]!)
          else if u.isAppOf ``Mul.mul && u.getAppNumArgs >= 4 then let a := u.getAppArgs; some (a[2]!, a[3]!)
          else if u.isAppOf `BitVec.mul && u.getAppNumArgs >= 3 then let a := u.getAppArgs; some (a[1]!, a[2]!)
          else none
        if let some (la, ra) := mulP? then
          if let some kl ← getBvLit la modPow then
            return ← collectLin ra (sign * Int.ofNat kl) constAcc terms (lf - 1)
          if let some kr ← getBvLit ra modPow then
            return ← collectLin la (sign * Int.ofNat kr) constAcc terms (lf - 1)
        return (constAcc, ← addTerm terms u sign)
      let (cTot, terms) ← collectLin rootE 1 0 #[]
      if Int.emod cTot (Int.ofNat modPow) != 0 then return false
      for (_, c) in terms do
        if Int.emod c (Int.ofNat modPow) != 0 then return false
      return true
    if ← isLinearModZero target (1 <<< w) then return true
    let rec v2Bound (cur : Expr) (vf : Nat := 24) : MetaM Nat := do
      if vf == 0 then return 0
      let u := (← unfoldLocalHead localMods cur).consumeMData
      let fullMod := 1 <<< w
      if let some k ← getBvLit u fullMod then
        return trailingZeros k
      if u.isAppOf ``Neg.neg && u.getAppNumArgs >= 3 then
        return ← v2Bound u.getAppArgs[2]! (vf - 1)
      let mulPair? : Option (Expr × Expr) :=
        if u.isAppOf ``HMul.hMul && u.getAppNumArgs >= 6 then let a := u.getAppArgs; some (a[4]!, a[5]!)
        else if u.isAppOf ``Mul.mul && u.getAppNumArgs >= 4 then let a := u.getAppArgs; some (a[2]!, a[3]!)
        else if u.isAppOf `BitVec.mul && u.getAppNumArgs >= 3 then let a := u.getAppArgs; some (a[1]!, a[2]!)
        else if (u.isAppOf `UInt8.mul || u.isAppOf `UInt16.mul || u.isAppOf `UInt32.mul || u.isAppOf `UInt64.mul ||
                 u.isAppOf `Int8.mul || u.isAppOf `Int16.mul || u.isAppOf `Int32.mul || u.isAppOf `Int64.mul) && u.getAppNumArgs >= 2 then
          let a := u.getAppArgs; some (a[0]!, a[1]!)
        else none
      if let some (la, ra) := mulPair? then
        let v1 ← v2Bound la (vf - 1)
        let v2 ← v2Bound ra (vf - 1)
        if v1 + v2 >= w then return w
        return ← polyV2Bound u (v1 + v2)
      let addPair? : Option (Expr × Expr) :=
        if u.isAppOf ``HAdd.hAdd && u.getAppNumArgs >= 6 then let a := u.getAppArgs; some (a[4]!, a[5]!)
        else if u.isAppOf ``Add.add && u.getAppNumArgs >= 4 then let a := u.getAppArgs; some (a[2]!, a[3]!)
        else if u.isAppOf `BitVec.add && u.getAppNumArgs >= 3 then let a := u.getAppArgs; some (a[1]!, a[2]!)
        else if (u.isAppOf `UInt8.add || u.isAppOf `UInt16.add || u.isAppOf `UInt32.add || u.isAppOf `UInt64.add ||
                 u.isAppOf `Int8.add || u.isAppOf `Int16.add || u.isAppOf `Int32.add || u.isAppOf `Int64.add) && u.getAppNumArgs >= 2 then
          let a := u.getAppArgs; some (a[0]!, a[1]!)
        else none
      if let some (la, ra) := addPair? then
        let v1 ← v2Bound la (vf - 1)
        if (← try isDefEq la ra catch _ => pure false) then
          return min w (v1 + 1)
        let v2 ← v2Bound ra (vf - 1)
        let baseV := min v1 v2
        if baseV >= w then return w
        return ← polyV2Bound u baseV
      let subPair? : Option (Expr × Expr) :=
        if u.isAppOf ``HSub.hSub && u.getAppNumArgs >= 6 then let a := u.getAppArgs; some (a[4]!, a[5]!)
        else if u.isAppOf ``Sub.sub && u.getAppNumArgs >= 4 then let a := u.getAppArgs; some (a[2]!, a[3]!)
        else if u.isAppOf `BitVec.sub && u.getAppNumArgs >= 3 then let a := u.getAppArgs; some (a[1]!, a[2]!)
        else if (u.isAppOf `UInt8.sub || u.isAppOf `UInt16.sub || u.isAppOf `UInt32.sub || u.isAppOf `UInt64.sub ||
                 u.isAppOf `Int8.sub || u.isAppOf `Int16.sub || u.isAppOf `Int32.sub || u.isAppOf `Int64.sub) && u.getAppNumArgs >= 2 then
          let a := u.getAppArgs; some (a[0]!, a[1]!)
        else none
      if let some (la, ra) := subPair? then
        if (← try isDefEq la ra catch _ => pure false) then return w
        let v1 ← v2Bound la (vf - 1)
        let v2 ← v2Bound ra (vf - 1)
        let baseV := min v1 v2
        if baseV >= w then return w
        return ← polyV2Bound u baseV
      -- Pass v22 S1-HIGH-1: Mixed arithmetic + bitwise `v_2` reasoning (`(y + y) &&& 1#32`, `(4*y) &&& 3#32`, `(y <<< 3) &&& 7#32`)!
      let andPairV2? : Option (Expr × Expr) :=
        if u.isAppOf ``HAnd.hAnd && u.getAppNumArgs >= 6 then let a := u.getAppArgs; some (a[4]!, a[5]!)
        else if u.isAppOf `AndOp.and && u.getAppNumArgs >= 4 then let a := u.getAppArgs; some (a[2]!, a[3]!)
        else if u.isAppOf `BitVec.and && u.getAppNumArgs >= 3 then let a := u.getAppArgs; some (a[1]!, a[2]!)
        else if (u.isAppOf `UInt8.land || u.isAppOf `UInt16.land || u.isAppOf `UInt32.land || u.isAppOf `UInt64.land ||
                 u.isAppOf `Int8.land || u.isAppOf `Int16.land || u.isAppOf `Int32.land || u.isAppOf `Int64.land) && u.getAppNumArgs >= 2 then
          let a := u.getAppArgs; some (a[0]!, a[1]!)
        else none
      if let some (la, ra) := andPairV2? then
        let v1 ← v2Bound la (vf - 1)
        let v2 ← v2Bound ra (vf - 1)
        let mut best := max v1 v2
        if let some cr ← getBvLit ra fullMod then
          let hiBits := cr >>> v1
          if hiBits == 0 then return w
          best := max best (min w (v1 + trailingZeros hiBits))
        if let some cl ← getBvLit la fullMod then
          let hiBits := cl >>> v2
          if hiBits == 0 then return w
          best := max best (min w (v2 + trailingZeros hiBits))
        return best
      let orXorPairV2? : Option (Bool × Expr × Expr) :=
        if u.isAppOf ``HOr.hOr && u.getAppNumArgs >= 6 then let a := u.getAppArgs; some (false, a[4]!, a[5]!)
        else if u.isAppOf `OrOp.or && u.getAppNumArgs >= 4 then let a := u.getAppArgs; some (false, a[2]!, a[3]!)
        else if u.isAppOf `BitVec.or && u.getAppNumArgs >= 3 then let a := u.getAppArgs; some (false, a[1]!, a[2]!)
        else if (u.isAppOf `UInt8.lor || u.isAppOf `UInt16.lor || u.isAppOf `UInt32.lor || u.isAppOf `UInt64.lor ||
                 u.isAppOf `Int8.lor || u.isAppOf `Int16.lor || u.isAppOf `Int32.lor || u.isAppOf `Int64.lor) && u.getAppNumArgs >= 2 then
          let a := u.getAppArgs; some (false, a[0]!, a[1]!)
        else if u.isAppOf ``HXor.hXor && u.getAppNumArgs >= 6 then let a := u.getAppArgs; some (true, a[4]!, a[5]!)
        else if u.isAppOf `Xor.xor && u.getAppNumArgs >= 4 then let a := u.getAppArgs; some (true, a[2]!, a[3]!)
        else if u.isAppOf `BitVec.xor && u.getAppNumArgs >= 3 then let a := u.getAppArgs; some (true, a[1]!, a[2]!)
        else if (u.isAppOf `UInt8.xor || u.isAppOf `UInt16.xor || u.isAppOf `UInt32.xor || u.isAppOf `UInt64.xor ||
                 u.isAppOf `Int8.xor || u.isAppOf `Int16.xor || u.isAppOf `Int32.xor || u.isAppOf `Int64.xor) && u.getAppNumArgs >= 2 then
          let a := u.getAppArgs; some (true, a[0]!, a[1]!)
        else none
      if let some (isXor, la, ra) := orXorPairV2? then
        if isXor && (← try isDefEq la ra catch _ => pure false) then return w
        let v1 ← v2Bound la (vf - 1)
        let v2 ← v2Bound ra (vf - 1)
        return min v1 v2
      let shlPairV2? : Option (Expr × Expr) :=
        if u.isAppOf ``HShiftLeft.hShiftLeft && u.getAppNumArgs >= 6 then let a := u.getAppArgs; some (a[4]!, a[5]!)
        else if u.isAppOf `BitVec.shiftLeft && u.getAppNumArgs >= 3 then let a := u.getAppArgs; some (a[1]!, a[2]!)
        else if (u.isAppOf `UInt8.shiftLeft || u.isAppOf `UInt16.shiftLeft || u.isAppOf `UInt32.shiftLeft || u.isAppOf `UInt64.shiftLeft) && u.getAppNumArgs >= 2 then
          let a := u.getAppArgs; some (a[0]!, a[1]!)
        else none
      if let some (la, ra) := shlPairV2? then
        let shOpt ← match ← unwrapNatConst ra with
          | some n => pure (some n)
          | none => getBvLit ra (max 1024 (w + 1))
        if let some sh := shOpt then
          let v1 ← v2Bound la (vf - 1)
          return min w (v1 + sh)
      if (u.isAppOf `UInt8.toBitVec || u.isAppOf `UInt16.toBitVec || u.isAppOf `UInt32.toBitVec || u.isAppOf `UInt64.toBitVec ||
          u.isAppOf `Int8.toBitVec || u.isAppOf `Int16.toBitVec || u.isAppOf `Int32.toBitVec || u.isAppOf `Int64.toBitVec ||
          u.isAppOf `UInt8.ofBitVec || u.isAppOf `UInt16.ofBitVec || u.isAppOf `UInt32.ofBitVec || u.isAppOf `UInt64.ofBitVec ||
          u.isAppOf `Int8.ofBitVec || u.isAppOf `Int16.ofBitVec || u.isAppOf `Int32.ofBitVec || u.isAppOf `Int64.ofBitVec) && u.getAppNumArgs >= 1 then
        return ← v2Bound u.getAppArgs[0]! (vf - 1)
      return 0
    return (← v2Bound target) >= w
  if ← checkNode e0 then return true
  if ← isPolyZero localMods e0 then return true
  if fuel >= 6 then
    let simE0 ← simplifyNatArith e0
    if simE0 != e0 then
      if ← isZeroValueExpr localMods simE0 (fuel - 1) then return true
      if ← isPolyZero localMods simE0 then return true
    if ← isPeriodicModZero simE0 then return true
    if ← isPeriodicIntModZero e0 then return true
    if ← isIntRangeZero e0 then return true
    if ← isFiniteBitVecZero e0 then return true
  -- S1-FP-2: NEVER call `whnf` on an open `Nat`/`Int` arithmetic head (`Nat.sub n (10 ^ 6)`, `Nat.add n 100000`, etc.)!
  -- Because `Nat.sub`/`Nat.add`/`Nat.mul`/`Nat.pow` recurse structurally on their 2nd argument, `whnf` on an open
  -- term with a large right-hand literal unrolls into O(b) nested `Nat.pred`/`Nat.succ` -> multi-second timeout!
  let isOpenArithHead : Bool :=
    e0.hasFVar && (
      e0.isAppOf ``HAdd.hAdd || e0.isAppOf ``Add.add || e0.isAppOf ``Nat.add ||
      e0.isAppOf ``HSub.hSub || e0.isAppOf ``Sub.sub || e0.isAppOf ``Nat.sub ||
      e0.isAppOf ``HMul.hMul || e0.isAppOf ``Mul.mul || e0.isAppOf ``Nat.mul ||
      e0.isAppOf ``HPow.hPow || e0.isAppOf ``Pow.pow || e0.isAppOf ``Nat.pow ||
      e0.isAppOf ``HDiv.hDiv || e0.isAppOf ``Div.div || e0.isAppOf ``Nat.div ||
      e0.isAppOf ``HMod.hMod || e0.isAppOf ``Mod.mod || e0.isAppOf ``Nat.mod ||
      e0.isAppOf ``HShiftLeft.hShiftLeft || e0.isAppOf ``ShiftLeft.shiftLeft || e0.isAppOf ``Nat.shiftLeft ||
      e0.isAppOf ``HShiftRight.hShiftRight || e0.isAppOf ``ShiftRight.shiftRight || e0.isAppOf ``Nat.shiftRight
    )
  if !isOpenArithHead then
    let w := (← withTransparency .default (whnf e0)).consumeMData
    if w != e0 then
      if ← checkNode w then return true
      if ← isPolyZero localMods w then return true
  return false

/-- Concrete kernel semantic witness evaluator for div/mod/inv denominators (Pass v28 + Pass v29 hardened):
- Zero false positives on guarded division theorems (`S1-FP-1`): skips sampling whenever ANY local `Prop`
  hypothesis constrains a free variable of `divArg` (guarded theorems are already protected by non-vacuity
  witnesses + symbolic/algebraic/omega checks!).
- Zero crashes or sandbox timeouts (`S1-FP-2`): NEVER lowers `Core.Context.maxHeartbeats` (which throws
  uncatchable deterministic timeouts in Lean 4.35) and refuses huge literals (`> 4096`) / large `Nat.pow`
  exponents / `String.length` before calling `Meta.reduce`.
- Generic recursive parametric sampling (`S1-HIGH-1`): supports `Nat`, `Int`, `Bool`, `Char`, `String`,
  `Unit`/`PUnit`, `BitVec (<= 64)`, `UInt8..64`, `Int8..64`, `Fin (<= 256)`, recursive `List α`, `Array α`,
  `Option α`, `Prod α β`, `Sum α β`, and finite 0-arg user enum inductives! -/
private def trySemanticEvalZero (divArg : Expr) : MetaM Bool := do
  try
    let ty ← withTransparency .default (whnf (← inferType divArg))
    let isSupportedOut : Bool :=
      ty.isConstOf ``Nat || ty.isConstOf ``Int ||
      ty.isAppOf ``BitVec ||
      ty.isConstOf `UInt8 || ty.isConstOf `UInt16 || ty.isConstOf `UInt32 || ty.isConstOf `UInt64 ||
      ty.isConstOf `Int8 || ty.isConstOf `Int16 || ty.isConstOf `Int32 || ty.isConstOf `Int64
    if !isSupportedOut then return false
    let rec scanExpr (cur : Expr) (fvs : Array FVarId) (unsafeHit : Bool) : Nat → Array FVarId × Bool
      | 0 => (fvs, true)
      | cf' + 1 =>
        if unsafeHit then (fvs, true)
        else
          match cur with
          | .fvar fid => (if fvs.contains fid then fvs else fvs.push fid, false)
          | .lit (.natVal v) => (fvs, v > 4096)
          | .const _ _ => (fvs, false)
          | .mdata _ x => scanExpr x fvs false cf'
          | .app f a =>
            -- Guard against exponential unary Peano `Nat.pow`/`HPow` blowup inside kernel `Lean.Kernel.whnf`
            let curU := cur.consumeMData
            let powRisk : Bool :=
              if curU.isAppOf ``HPow.hPow && curU.getAppNumArgs >= 6 then
                match curU.getAppArgs[5]!.consumeMData with
                | .lit (.natVal k) => k > 10
                | eK =>
                  if eK.isAppOf ``OfNat.ofNat && eK.getAppNumArgs >= 2 then
                    match eK.getAppArgs[1]!.consumeMData with
                    | .lit (.natVal k) => k > 10
                    | _ => true
                  else true
              else if curU.isAppOf ``Nat.pow && curU.getAppNumArgs >= 2 then
                match curU.getAppArgs[1]!.consumeMData with
                | .lit (.natVal k) => k > 10
                | _ => true
              else false
            if powRisk then (fvs, true)
            else
              let (f1, u1) := scanExpr f fvs false cf'
              scanExpr a f1 u1 cf'
          | .lam _ d b _ =>
            let (f1, u1) := scanExpr d fvs false cf'
            scanExpr b f1 u1 cf'
          | .forallE _ d b _ =>
            let (f1, u1) := scanExpr d fvs false cf'
            scanExpr b f1 u1 cf'
          | .letE _ t v b _ =>
            let (f1, u1) := scanExpr t fvs false cf'
            let (f2, u2) := scanExpr v f1 u1 cf'
            scanExpr b f2 u2 cf'
          | .proj _ _ s => scanExpr s fvs false cf'
          | _ => (fvs, false)
    let (fvs, unsafeFlag) := scanExpr divArg #[] false 128
    if unsafeFlag || fvs.size > 4 then return false
    -- Pass v30 V29-S1-HIGH-1 + S1-FP-1/FP-2: Collect all constraining local `Prop` hypotheses mentioning `fvs`,
    -- and filter concrete samples to those satisfying EVERY constraining hypothesis via kernel `Decidable` evaluation!
    -- Preserves 0 FP on guarded division (`n > 100000`, `n > 10^6`, `n >>> 10 > 0`, `s.length > 4` -> 0 satisfying samples -> false)
    -- while catching guarded div-by-zero (`h : n >= 1`, `h : xs.length >= 1` -> >= 3 satisfying samples ALL evaluating to 0 -> true)!
    let lctx ← getLCtx
    let mut constrHyps : Array Expr := #[]
    for ldecl in lctx do
      if !ldecl.isImplementationDetail then
        if (← try isProp ldecl.type catch _ => pure false) then
          if fvs.any (fun fid => ldecl.type.containsFVar fid) then
            let (hfvs, hUnsafe) := scanExpr ldecl.type #[] false 128
            if hUnsafe || hfvs.any (fun hfid => !fvs.contains hfid) then
              return false
            constrHyps := constrHyps.push ldecl.type
    let natNums : Array Nat := #[17, 1, 2, 3, 5, 7, 42, 257, 1009, 0]
    let mkIntExpr (z : Int) : Expr :=
      if z >= 0 then mkApp (mkConst ``Int.ofNat) (mkNatLit z.toNat)
      else mkApp (mkConst ``Int.negSucc) (mkNatLit (Int.natAbs z - 1))
    let intVals : Array Int := #[17, -17, 1, -1, 2, -2, 5, -7, 257, 0]
    let rec mkSamplesForType (ftyRaw : Expr) : Nat → MetaM (Option (Array Expr))
      | 0 => return none
      | d' + 1 => do
        let fty ← withTransparency .default (whnf ftyRaw)
        if fty.isConstOf ``Nat then
          return some (natNums.map mkNatLit)
        else if fty.isConstOf ``Int then
          return some (intVals.map mkIntExpr)
        else if fty.isConstOf ``Bool then
          return some #[mkConst ``Bool.true, mkConst ``Bool.false]
        else if fty.isConstOf ``Unit then
          return some #[mkConst ``Unit.unit]
        else if fty.isAppOf ``PUnit then
          let lvls := match fty.getAppFn with | .const _ ls => ls | _ => [Level.zero]
          return some #[mkConst ``PUnit.unit lvls]
        else if fty.isConstOf ``Char then
          return some #[mkApp (mkConst ``Char.ofNat) (mkNatLit 97), mkApp (mkConst ``Char.ofNat) (mkNatLit 98), mkApp (mkConst ``Char.ofNat) (mkNatLit 48)]
        else if fty.isConstOf ``String then
          return some #[mkStrLit "abc", mkStrLit "x", mkStrLit ""]
        else if fty.isAppOf ``BitVec && fty.getAppNumArgs >= 1 then
          let wExpr := (← withTransparency .default (whnf fty.getAppArgs[0]!)).consumeMData
          match wExpr with
          | .lit (.natVal w) =>
            if w == 0 || w > 64 then return none
            return some (natNums.map fun k => mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit w) (mkNatLit k))
          | _ => return none
        else if fty.isAppOf ``Fin && fty.getAppNumArgs >= 1 then
          let kExpr := (← withTransparency .default (whnf fty.getAppArgs[0]!)).consumeMData
          match kExpr with
          | .lit (.natVal kv) =>
            if kv == 0 || kv > 256 then return none
            let mut out : Array Expr := #[]
            for r in #[kv - 1, 0, 1 % kv, 2 % kv] do
              let pf ← mkDecideProof (mkApp4 (mkConst ``LT.lt [Level.zero]) (mkConst ``Nat) (mkConst ``instLTNat) (mkNatLit r) (mkNatLit kv))
              out := out.push (mkApp3 (mkConst ``Fin.mk) (mkNatLit kv) (mkNatLit r) pf)
            return some out
          | _ => return none
        else if fty.isConstOf `UInt8 then
          return some (natNums.map fun k => mkApp (mkConst `UInt8.ofNat) (mkNatLit k))
        else if fty.isConstOf `UInt16 then
          return some (natNums.map fun k => mkApp (mkConst `UInt16.ofNat) (mkNatLit k))
        else if fty.isConstOf `UInt32 then
          return some (natNums.map fun k => mkApp (mkConst `UInt32.ofNat) (mkNatLit k))
        else if fty.isConstOf `UInt64 then
          return some (natNums.map fun k => mkApp (mkConst `UInt64.ofNat) (mkNatLit k))
        else if fty.isConstOf `Int8 then
          return some (intVals.map fun z => mkApp (mkConst `Int8.ofInt) (mkIntExpr z))
        else if fty.isConstOf `Int16 then
          return some (intVals.map fun z => mkApp (mkConst `Int16.ofInt) (mkIntExpr z))
        else if fty.isConstOf `Int32 then
          return some (intVals.map fun z => mkApp (mkConst `Int32.ofInt) (mkIntExpr z))
        else if fty.isConstOf `Int64 then
          return some (intVals.map fun z => mkApp (mkConst `Int64.ofInt) (mkIntExpr z))
        else if fty.isAppOf ``List && fty.getAppNumArgs >= 1 then
          let elemTy := fty.getAppArgs[0]!
          let lvls := match fty.getAppFn with | .const _ ls => ls | _ => [Level.zero]
          let some es ← mkSamplesForType elemTy d' | return none
          if es.isEmpty then return none
          let e0 := es[0]!
          let e1 := es[1 % es.size]!
          let e2 := es[2 % es.size]!
          let mkL (xs : List Expr) : Expr :=
            xs.foldr (fun x acc => mkApp3 (mkConst ``List.cons lvls) elemTy x acc)
                     (mkApp (mkConst ``List.nil lvls) elemTy)
          return some #[mkL [e0, e1, e2], mkL [e1, e0], mkL [e0], mkL [e1], mkL []]
        else if fty.isAppOf ``Array && fty.getAppNumArgs >= 1 then
          let elemTy := fty.getAppArgs[0]!
          let lvls := match fty.getAppFn with | .const _ ls => ls | _ => [Level.zero]
          let some es ← mkSamplesForType elemTy d' | return none
          if es.isEmpty then return none
          let e0 := es[0]!
          let e1 := es[1 % es.size]!
          let e2 := es[2 % es.size]!
          let mkL (xs : List Expr) : Expr :=
            xs.foldr (fun x acc => mkApp3 (mkConst ``List.cons lvls) elemTy x acc)
                     (mkApp (mkConst ``List.nil lvls) elemTy)
          let mkA (xs : List Expr) : Expr := mkApp2 (mkConst ``Array.mk lvls) elemTy (mkL xs)
          return some #[mkA [e0, e1, e2], mkA [e1, e0], mkA [e0], mkA []]
        else if fty.isAppOf ``Option && fty.getAppNumArgs >= 1 then
          let elemTy := fty.getAppArgs[0]!
          let lvls := match fty.getAppFn with | .const _ ls => ls | _ => [Level.zero]
          let some es ← mkSamplesForType elemTy d' | return none
          if es.isEmpty then return none
          let mut out : Array Expr := #[]
          for idx in [0:min es.size 3] do
            out := out.push (mkApp2 (mkConst ``Option.some lvls) elemTy es[idx]!)
          out := out.push (mkApp (mkConst ``Option.none lvls) elemTy)
          return some out
        else if fty.isAppOf ``Prod && fty.getAppNumArgs >= 2 then
          let t1 := fty.getAppArgs[0]!
          let t2 := fty.getAppArgs[1]!
          let lvls := match fty.getAppFn with | .const _ ls => ls | _ => [Level.zero, Level.zero]
          let some s1 ← mkSamplesForType t1 d' | return none
          let some s2 ← mkSamplesForType t2 d' | return none
          if s1.isEmpty || s2.isEmpty then return none
          let mut out : Array Expr := #[]
          for k in [0:min 6 (max s1.size s2.size)] do
            out := out.push (mkApp4 (mkConst ``Prod.mk lvls) t1 t2 s1[k % s1.size]! s2[(k + 1) % s2.size]!)
          return some out
        else if fty.isAppOf ``Sum && fty.getAppNumArgs >= 2 then
          let t1 := fty.getAppArgs[0]!
          let t2 := fty.getAppArgs[1]!
          let lvls := match fty.getAppFn with | .const _ ls => ls | _ => [Level.zero, Level.zero]
          let some s1 ← mkSamplesForType t1 d' | return none
          let some s2 ← mkSamplesForType t2 d' | return none
          if s1.isEmpty || s2.isEmpty then return none
          return some #[
            mkApp3 (mkConst ``Sum.inl lvls) t1 t2 s1[0]!,
            mkApp3 (mkConst ``Sum.inr lvls) t1 t2 s2[0]!,
            mkApp3 (mkConst ``Sum.inl lvls) t1 t2 s1[1 % s1.size]!,
            mkApp3 (mkConst ``Sum.inr lvls) t1 t2 s2[1 % s2.size]!
          ]
        else if let .const indName lvls := fty.getAppFn then
          let indArgs := fty.getAppArgs
          if let some (.inductInfo iv) := (← getEnv).find? indName then
            if iv.numIndices == 0 && iv.numParams <= 2 && indArgs.size == iv.numParams && !iv.ctors.isEmpty && iv.ctors.length <= 16 then
              let params := indArgs
              -- Pass 1: Collect base (non-recursive) constructors
              let mut vals : Array Expr := #[]
              for c in iv.ctors do
                if let some (.ctorInfo ci) := (← getEnv).find? c then
                  let cHead := mkAppN (mkConst c lvls) params
                  if ci.numFields == 0 then
                    vals := vals.push cHead
                  else
                    let baseCand? ← try
                        forallTelescopeReducing (← inferType cHead) fun fs _ => do
                          let mut fPools : Array (Array Expr) := #[]
                          let mut ok := true
                          for f in fs do
                            let ft ← inferType f
                            if ft.isAppOf indName then
                              ok := false; break
                            match ← mkSamplesForType ft d' with
                            | some fp => if fp.isEmpty then ok := false; break else fPools := fPools.push fp
                            | none => ok := false; break
                          if !ok || fPools.size != fs.size then return none
                          let mut outC : Array Expr := #[]
                          for k in [0:min 2 (fPools.foldl (fun m p => max m p.size) 1)] do
                            let mut cArgs : Array Expr := #[]
                            for fp in fPools do
                              cArgs := cArgs.push fp[k % fp.size]!
                            outC := outC.push (mkAppN cHead cArgs)
                          return some outC
                      catch _ => pure none
                    if let some bs := baseCand? then
                      vals := vals ++ bs
              -- Pass 2: Synthesize depth-1 & depth-2 applications of recursive constructors (`BinTree`, `MyTree α`, etc.)!
              if !vals.isEmpty then
                for _round in [0:2] do
                  let curVals := vals
                  for c in iv.ctors do
                    if vals.size >= 8 then break
                    if let some (.ctorInfo ci) := (← getEnv).find? c then
                      if ci.numFields > 0 && ci.numFields <= 6 then
                        let cHead := mkAppN (mkConst c lvls) params
                        let recCand? ← try
                            forallTelescopeReducing (← inferType cHead) fun fs _ => do
                              let mut fPools : Array (Array Expr) := #[]
                              let mut hasRec := false
                              let mut ok := true
                              for f in fs do
                                let ft ← withTransparency .default (whnf (← inferType f))
                                if ft.isAppOf indName then
                                  hasRec := true
                                  fPools := fPools.push curVals
                                else
                                  match ← mkSamplesForType ft d' with
                                  | some fp => if fp.isEmpty then ok := false; break else fPools := fPools.push fp
                                  | none => ok := false; break
                              if !hasRec || !ok || fPools.size != fs.size then return none
                              let mut cArgs : Array Expr := #[]
                              for j in [0:fPools.size] do
                                let fp := fPools[j]!
                                cArgs := cArgs.push fp[(curVals.size - 1 + j) % fp.size]!
                              return some (mkAppN cHead cArgs)
                          catch _ => pure none
                        if let some rc := recCand? then
                          if !vals.contains rc then
                            vals := vals.push rc
                return some vals
          return none
        else
          return none
    let mut samplePools : Array (Array Expr) := #[]
    for fid in fvs do
      let fty ← inferType (mkFVar fid)
      match ← mkSamplesForType fty 3 with
      | some pool =>
        if pool.isEmpty then return false
        samplePools := samplePools.push pool
      | none => return false
    let env ← getEnv
    let lctx ← getLCtx
    let rec isGroundZeroVal (r : Expr) : Nat → Bool
      | 0 => false
      | df' + 1 =>
        let rW := match Lean.Kernel.whnf env lctx r with
          | .ok rw => rw.consumeMData
          | .error _ => r.consumeMData
        match rW with
        | .lit (.natVal 0) => true
        | _ =>
          if rW.isConstOf ``Nat.zero then true
          else if rW.isAppOf ``Int.ofNat && rW.getAppNumArgs >= 1 then
            isGroundZeroVal rW.getAppArgs[0]! df'
          else if rW.isAppOf ``Fin.mk && rW.getAppNumArgs >= 2 then
            isGroundZeroVal rW.getAppArgs[1]! df'
          else if rW.isAppOf `BitVec.ofFin && rW.getAppNumArgs >= 2 then
            isGroundZeroVal rW.getAppArgs[1]! df'
          else if (rW.isAppOf `UInt8.mk || rW.isAppOf `UInt16.mk || rW.isAppOf `UInt32.mk || rW.isAppOf `UInt64.mk ||
                   rW.isAppOf `Int8.mk || rW.isAppOf `Int16.mk || rW.isAppOf `Int32.mk || rW.isAppOf `Int64.mk) &&
                  rW.getAppNumArgs >= 1 then
            isGroundZeroVal rW.getAppArgs[0]! df'
          else false
    let checkHypsSat (vals : Array Expr) (fvarExprs : Array Expr) : MetaM Bool := do
      for hTy in constrHyps do
        let hInst := hTy.replaceFVars fvarExprs vals
        let decOpt ← try synthInstance? (mkApp (mkConst ``Decidable) hInst) catch _ => pure none
        match decOpt with
        | none => return false
        | some decInst =>
          let decideTerm := mkApp2 (mkConst ``decide) hInst decInst
          let okB := match Lean.Kernel.whnf env lctx decideTerm with
            | .ok rw => rw.consumeMData.isConstOf ``Bool.true
            | .error _ => false
          if !okB then return false
      return true
    let fvarExprs := fvs.map mkFVar
    let numSamples : Nat := if fvs.isEmpty then 1 else 10
    let mut satCount : Nat := 0
    for sIdx in [0:numSamples] do
      let mut vals : Array Expr := #[]
      for j in [0:fvs.size] do
        let pool := samplePools[j]!
        vals := vals.push pool[(sIdx + j * 3) % pool.size]!
      if !constrHyps.isEmpty then
        if !(← checkHypsSat vals fvarExprs) then
          continue
      satCount := satCount + 1
      let inst := if fvs.isEmpty then divArg else divArg.replaceFVars fvarExprs vals
      -- Pure C++ kernel evaluation (`Lean.Kernel.whnf`) works under `trustLevel := 0` without `@[init]` matcher tables!
      if !isGroundZeroVal inst 12 then
        return false
    if constrHyps.isEmpty then
      return satCount > 0
    else
      let minReq : Nat := if fvs.isEmpty then 1 else min 3 (samplePools.foldl (fun m p => max m p.size) 1)
      return satCount >= minReq
  catch _ =>
    return false

/-- Kernel-level detector for division/modulo/inverse/negative-zpow by provably-zero denominator
(`1 / (0 : Nat)`, `1 / Nat.zero`, `Nat.div x 0`, `(0 : ℚ)⁻¹`, `(0 : ℚ) ^ (-1 : ℤ)`, `1 / (n - n)`,
`1 / (n - (n + 1))`, `1 / (n % 1)`, `1 / (0 ^ (n + 1))`, `1 / (0 + (n - n))`, AND transitive local
helper defs across multiple call sites `myDiv 4 2 + myDiv 1 0 = 2` — closes V4-MED-3, V5-MED-1 & V6-MED-1!). -/
partial def hasJunkDivByZeroCore (localMods : Array Name) (e : Expr) (callStack : NameSet)
    (seenExprs : IO.Ref (Std.HashSet Expr)) (checkedDivArgs : IO.Ref (Std.HashSet Expr))
    (omegaBudget : IO.Ref Nat) (nodeBudget : IO.Ref Nat) (fuel : Nat := 128) : MetaM Bool := do
  if fuel = 0 then return false
  let remNodes ← nodeBudget.get
  if remNodes == 0 then return false
  nodeBudget.set (remNodes - 1)
  let e0 := e.consumeMData
  if !e0.hasLooseBVars then
    if (← seenExprs.get).contains e0 then return false
    seenExprs.modify (·.insert e0)
  let divisor? : Option Expr :=
    if (e0.isAppOf ``HDiv.hDiv || e0.isAppOf ``HMod.hMod) && e0.getAppNumArgs >= 6 then
      some e0.getAppArgs[5]!
    else if (e0.isAppOf ``Div.div || e0.isAppOf ``Mod.mod) && e0.getAppNumArgs >= 4 then
      some e0.getAppArgs[3]!
    else if (e0.isAppOf `BitVec.udiv || e0.isAppOf `BitVec.sdiv || e0.isAppOf `BitVec.umod ||
             e0.isAppOf `BitVec.smod || e0.isAppOf `BitVec.srem || e0.isAppOf `BitVec.smtUDiv ||
             e0.isAppOf `BitVec.smtSDiv || e0.isAppOf `BitVec.tdiv || e0.isAppOf `BitVec.fdiv ||
             e0.isAppOf `BitVec.ediv || e0.isAppOf `BitVec.tmod || e0.isAppOf `BitVec.fmod ||
             e0.isAppOf `BitVec.emod) && e0.getAppNumArgs >= 3 then
      some e0.getAppArgs[2]!
    else if (e0.isAppOf ``Nat.div || e0.isAppOf ``Nat.mod ||
             e0.isAppOf ``Int.ediv || e0.isAppOf ``Int.tdiv || e0.isAppOf ``Int.fdiv ||
             e0.isAppOf `Int.div || e0.isAppOf ``Int.emod ||
             e0.isAppOf ``Int.tmod || e0.isAppOf ``Int.fmod || e0.isAppOf `Int.mod ||
             e0.isAppOf `UInt8.div || e0.isAppOf `UInt8.mod ||
             e0.isAppOf `UInt16.div || e0.isAppOf `UInt16.mod ||
             e0.isAppOf `UInt32.div || e0.isAppOf `UInt32.mod ||
             e0.isAppOf `UInt64.div || e0.isAppOf `UInt64.mod ||
             e0.isAppOf `USize.div || e0.isAppOf `USize.mod ||
             e0.isAppOf `Int8.div || e0.isAppOf `Int8.tdiv || e0.isAppOf `Int8.fdiv || e0.isAppOf `Int8.ediv ||
             e0.isAppOf `Int8.mod || e0.isAppOf `Int8.tmod || e0.isAppOf `Int8.fmod || e0.isAppOf `Int8.emod ||
             e0.isAppOf `Int16.div || e0.isAppOf `Int16.tdiv || e0.isAppOf `Int16.fdiv || e0.isAppOf `Int16.ediv ||
             e0.isAppOf `Int16.mod || e0.isAppOf `Int16.tmod || e0.isAppOf `Int16.fmod || e0.isAppOf `Int16.emod ||
             e0.isAppOf `Int32.div || e0.isAppOf `Int32.tdiv || e0.isAppOf `Int32.fdiv || e0.isAppOf `Int32.ediv ||
             e0.isAppOf `Int32.mod || e0.isAppOf `Int32.tmod || e0.isAppOf `Int32.fmod || e0.isAppOf `Int32.emod ||
             e0.isAppOf `Int64.div || e0.isAppOf `Int64.tdiv || e0.isAppOf `Int64.fdiv || e0.isAppOf `Int64.ediv ||
             e0.isAppOf `Int64.mod || e0.isAppOf `Int64.tmod || e0.isAppOf `Int64.fmod || e0.isAppOf `Int64.emod ||
             e0.isAppOf `ISize.div || e0.isAppOf `ISize.tdiv || e0.isAppOf `ISize.fdiv || e0.isAppOf `ISize.ediv ||
             e0.isAppOf `ISize.mod || e0.isAppOf `ISize.tmod || e0.isAppOf `ISize.fmod || e0.isAppOf `ISize.emod ||
             e0.isAppOf `Rat.div) && e0.getAppNumArgs >= 2 then
      some e0.getAppArgs[1]!
    else if e0.isAppOf `Inv.inv && e0.getAppNumArgs >= 3 then
      some e0.getAppArgs[2]!
    else if e0.isAppOf `Rat.inv && e0.getAppNumArgs >= 1 then
      some e0.getAppArgs[0]!
    else none
  if let some divArg := divisor? then
    let da := divArg.consumeMData
    -- Bare free variable denominators are never unconditionally zero (empty/singleton types are caught separately)
    if !da.isFVar then
      let alreadyChecked := !da.hasLooseBVars && (← checkedDivArgs.get).contains da
      if !alreadyChecked then
        if !da.hasLooseBVars then
          checkedDivArgs.modify (·.insert da)
        let isZero ← try withBoundedHeartbeats 1500000 (isZeroValueExpr localMods da) catch _ => pure false
        if isZero then return true
        if ← tryOmegaUncondEqZero localMods da omegaBudget then return true
        if ← try withBoundedHeartbeats 1000000 (trySemanticEvalZero da) catch _ => pure false then return true
  -- V6-MED-1: Negative-exponent power on zero base (`(0 : ℚ) ^ (-1 : ℤ)`, `zpow (-1) 0`)!
  let negPowPair? : Option (Expr × Expr) :=
    if e0.isAppOf ``HPow.hPow && e0.getAppNumArgs >= 6 then
      let a := e0.getAppArgs; some (a[4]!, a[5]!)
    else if e0.isAppOf ``Pow.pow && e0.getAppNumArgs >= 4 then
      let a := e0.getAppArgs; some (a[2]!, a[3]!)
    else if (e0.isAppOf `DivInvMonoid.zpow || e0.isAppOf `GroupWithZero.zpow ||
             e0.isAppOf `zpow || e0.isAppOf `Rat.zpow) && e0.getAppNumArgs >= 2 then
      let a := e0.getAppArgs; some (a[a.size - 1]!, a[a.size - 2]!)
    else none
  if let some (baseArg, expArg) := negPowPair? then
    let isNegExp ← try withBoundedHeartbeats 1000000 (isNegativeIntExpr localMods expArg) catch _ => pure false
    if isNegExp then
      let ba := baseArg.consumeMData
      if !ba.isFVar then
        let isZeroBase ← try withBoundedHeartbeats 1500000 (isZeroValueExpr localMods ba) catch _ => pure false
        if isZeroBase then return true
        if ← tryOmegaUncondEqZero localMods ba omegaBudget then return true
  match e0 with
  | .const n _ =>
    if !callStack.contains n && isLocalConst localMods (← getEnv) n then
      if let some ci := (← getEnv).find? n then
        if let some v := ci.value? then
          if ← hasJunkDivByZeroCore localMods v (callStack.insert n) seenExprs checkedDivArgs omegaBudget nodeBudget (fuel - 1) then return true
    return false
  | .app f a =>
    if let .const n _ := e0.getAppFn then
      if !callStack.contains n && isLocalConst localMods (← getEnv) n then
        if let some e' ← unfoldDefinition? e0 then
          if ← hasJunkDivByZeroCore localMods e' (callStack.insert n) seenExprs checkedDivArgs omegaBudget nodeBudget (fuel - 1) then return true
    if ← hasJunkDivByZeroCore localMods f callStack seenExprs checkedDivArgs omegaBudget nodeBudget (fuel - 1) then return true
    hasJunkDivByZeroCore localMods a callStack seenExprs checkedDivArgs omegaBudget nodeBudget (fuel - 1)
  | .lam n d b bi =>
    if ← hasJunkDivByZeroCore localMods d callStack seenExprs checkedDivArgs omegaBudget nodeBudget (fuel - 1) then return true
    withLocalDecl n bi d fun x => hasJunkDivByZeroCore localMods (b.instantiate1 x) callStack seenExprs checkedDivArgs omegaBudget nodeBudget (fuel - 1)
  | .forallE n d b bi =>
    if ← hasJunkDivByZeroCore localMods d callStack seenExprs checkedDivArgs omegaBudget nodeBudget (fuel - 1) then return true
    withLocalDecl n bi d fun x => hasJunkDivByZeroCore localMods (b.instantiate1 x) callStack seenExprs checkedDivArgs omegaBudget nodeBudget (fuel - 1)
  | .letE n t v b _ =>
    if ← hasJunkDivByZeroCore localMods t callStack seenExprs checkedDivArgs omegaBudget nodeBudget (fuel - 1) then return true
    if ← hasJunkDivByZeroCore localMods v callStack seenExprs checkedDivArgs omegaBudget nodeBudget (fuel - 1) then return true
    withLetDecl n t v fun x => hasJunkDivByZeroCore localMods (b.instantiate1 x) callStack seenExprs checkedDivArgs omegaBudget nodeBudget (fuel - 1)
  | .proj _ _ s => hasJunkDivByZeroCore localMods s callStack seenExprs checkedDivArgs omegaBudget nodeBudget (fuel - 1)
  | _ => return false

def hasJunkDivByZero (localMods : Array Name) (e : Expr) (omegaCap : Nat := 32) (nodeCap : Nat := 100000) : MetaM Bool := do
  -- Fast O(|DAG|) short-circuit: only walk if e or a transitive local def even mentions a div/mod/inv/pow constant!
  let env ← getEnv
  let divConsts : List Name := [
    ``HDiv.hDiv, ``HMod.hMod, ``Div.div, ``Mod.mod, ``Nat.div, ``Nat.mod,
    ``Int.ediv, ``Int.tdiv, ``Int.fdiv, `Int.div, ``Int.emod, ``Int.tmod, ``Int.fmod, `Int.mod,
    `BitVec.udiv, `BitVec.sdiv, `BitVec.umod, `BitVec.smod, `BitVec.srem,
    `BitVec.smtUDiv, `BitVec.smtSDiv, `BitVec.tdiv, `BitVec.fdiv, `BitVec.ediv,
    `BitVec.tmod, `BitVec.fmod, `BitVec.emod,
    `UInt8.div, `UInt8.mod, `UInt16.div, `UInt16.mod, `UInt32.div, `UInt32.mod,
    `UInt64.div, `UInt64.mod, `USize.div, `USize.mod,
    `Int8.div, `Int8.tdiv, `Int8.fdiv, `Int8.ediv, `Int8.mod, `Int8.tmod, `Int8.fmod, `Int8.emod,
    `Int16.div, `Int16.tdiv, `Int16.fdiv, `Int16.ediv, `Int16.mod, `Int16.tmod, `Int16.fmod, `Int16.emod,
    `Int32.div, `Int32.tdiv, `Int32.fdiv, `Int32.ediv, `Int32.mod, `Int32.tmod, `Int32.fmod, `Int32.emod,
    `Int64.div, `Int64.tdiv, `Int64.fdiv, `Int64.ediv, `Int64.mod, `Int64.tmod, `Int64.fmod, `Int64.emod,
    `ISize.div, `ISize.tdiv, `ISize.fdiv, `ISize.ediv, `ISize.mod, `ISize.tmod, `ISize.fmod, `ISize.emod,
    `Inv.inv, `Rat.div, `Rat.inv,
    ``HPow.hPow, ``Pow.pow, `DivInvMonoid.zpow, `GroupWithZero.zpow, `zpow, `Rat.zpow
  ]
  let mut foundDiv := false
  let mut seen : NameSet := {}
  let mut queue : List Name := e.getUsedConstants.toList
  while !queue.isEmpty && !foundDiv do
    match queue with
    | [] => break
    | n :: rest =>
      queue := rest
      if seen.contains n then continue
      seen := seen.insert n
      if divConsts.contains n then
        foundDiv := true
      else if isLocalConst localMods env n then
        if let some ci := env.find? n then
          if let some v := ci.value? then
            for c in v.getUsedConstants do
              if !seen.contains c then queue := c :: queue
  if !foundDiv then return false
  let se ← IO.mkRef ({} : Std.HashSet Expr)
  let cda ← IO.mkRef ({} : Std.HashSet Expr)
  let ob ← IO.mkRef omegaCap
  let nb ← IO.mkRef nodeCap
  hasJunkDivByZeroCore localMods e {} se cda ob nb

/-- Detect provably empty data types: `Empty`, `PEmpty`, `Fin 0` (incl. symbolic/algebraic zero
bounds such as `Fin (k - k)`, `Fin (0 * k)` — closes V4-CRIT-1 & R5-MED-1!), or any 0-constructor inductive. -/
def isEmptyDataType (t : Expr) (localMods : Array Name := #[]) : MetaM Bool := do
  let w := (← withTransparency .default (whnf t)).consumeMData
  if w.isConstOf ``Empty || w.isConstOf ``PEmpty then return true
  if w.isAppOfArity ``Fin 1 then
    let argRaw := w.appArg!.consumeMData
    let arg := (← withTransparency .default (whnf argRaw)).consumeMData
    if arg == mkRawNatLit 0 || arg == mkNatLit 0 || arg.isConstOf ``Nat.zero then return true
    if ← try isZeroValueExpr localMods argRaw catch _ => pure false then return true
    if ← try isZeroValueExpr localMods arg catch _ => pure false then return true
  if let .const n _ := w.getAppFn then
    if let some (.inductInfo iv) := (← getEnv).find? n then
      if iv.ctors.isEmpty then return true
  return false

/-- Pure kernel structural inhabitance check (requires ZERO `@[init]` execution under `trustLevel := 0`!).
Returns `true` ONLY when `t` is provably inhabited by a ground non-`Prop` term:
- Rejects `Prop`, `Empty`/`PEmpty`, `Fin 0`, empty inductives (`inductive Bad | mk : Bad → Bad`),
  `Subtype`/`Sigma` with `Prop` fields, function types with ANY non-plain-inhabited domain
  (`Fin 0 → Nat`, `ULift Empty → Nat`, `Empty × Nat → Nat`, `LoopEmpty → Nat`, `{n // n < 0} → Nat`,
  `PLift False → Nat` — closes V4-CRIT-1!), and unconstrained abstract type variables.
- Accepts standard inhabited inductives (`Nat`, `Int`, `Bool`, `Unit`, `List`, `String`, `Prod`, etc.)
  via base-case constructor induction, `Quot`/`Quotient` over an inhabited base type,
  function types `α → β` when EVERY domain `α` AND codomain `β` are plain-inhabited, or local `[Inhabited α]` / `[Nonempty α]` hypotheses. -/
def isStandardAlgebraicClassName (cn : Name) : Bool :=
  let s := cn.toString
  s == "Group" || s == "CommGroup" || s == "AddGroup" || s == "AddCommGroup" ||
  s == "Monoid" || s == "CommMonoid" || s == "AddMonoid" || s == "AddCommMonoid" ||
  s == "Semigroup" || s == "AddSemigroup" || s == "CancelMonoid" || s == "CancelCommMonoid" ||
  s == "Ring" || s == "CommRing" || s == "Semiring" || s == "CommSemiring" ||
  s == "DivisionRing" || s == "Field" || s == "EuclideanDomain" || s == "IsDomain" ||
  s == "Fintype" || s == "Finite" || s == "DecidableEq" ||
  s == "LinearOrder" || s == "PartialOrder" || s == "Preorder" ||
  s == "TopologicalSpace" || s == "MetricSpace" || s == "NormedAddCommGroup" ||
  s == "Module" || s == "Algebra" || s == "One" || s == "Zero" ||
  s == "Add" || s == "Mul" || s == "Inv" || s == "Neg" || s == "Sub" || s == "Div" ||
  s == "Inhabited" || s == "Nonempty"

def isElementBearingAlgebraClass (cn : Name) : Bool :=
  let s := cn.toString
  s == "Group" || s == "CommGroup" || s == "AddGroup" || s == "AddCommGroup" ||
  s == "Monoid" || s == "CommMonoid" || s == "AddMonoid" || s == "AddCommMonoid" ||
  s == "Ring" || s == "CommRing" || s == "Semiring" || s == "CommSemiring" ||
  s == "DivisionRing" || s == "Field" || s == "One" || s == "Zero" ||
  s == "NormedAddCommGroup" || s == "Inhabited" || s == "Nonempty"

def isStandardAlgebraHomName (cn : Name) : Bool :=
  let s := cn.toString
  s == "MonoidHom" || s == "AddMonoidHom" || s == "RingHom" || s == "LinearMap" || s == "AlgHom"

/-- Guard against contradictory algebraic class combinations on the same carrier (e.g. `[Group G] [Field G]`). -/
def localCtxAlgebraConsistent (localMods : Array Name) (env : Environment) (localCtx : Array Expr) (carrier : Expr) : MetaM Bool := do
  let mut hasMulGroup := false
  let mut hasRingOrField := false
  for h in localCtx do
    let ht := (← inferType h).consumeMData
    if let .const cn _ := ht.getAppFn then
      if !isLocalConst localMods env cn && ht.getAppArgs.any (fun a => a == carrier) then
        let s := cn.toString
        if s == "Group" || s == "CommGroup" then
          hasMulGroup := true
        if s == "Ring" || s == "CommRing" || s == "Semiring" || s == "CommSemiring" ||
           s == "Field" || s == "DivisionRing" then
          hasRingOrField := true
  return !(hasMulGroup && hasRingOrField)

partial def isPlainInhabited (localMods : Array Name) (t : Expr) (localCtx : Array Expr := #[])
    (fuel : Nat := 64) (visited : NameSet := {}) : MetaM Bool := do
  if fuel = 0 then return false
  if ← isProp t then return false
  if ← isEmptyDataType t localMods then return false
  let env ← getEnv
  -- Check reducible stdlib/Mathlib `abbrev`s (`DecidableEq`, `DecidableRel`, `DecidablePred`, `Decidable`)
  -- and `Matrix m n α` BEFORE `unfoldLocalHead` / `whnfR` unfolds them into raw `Forall` types!
  let t0 := t.consumeMData
  if let .const cn0 _ := t0.getAppFn then
    if isTrustedDecidableConst localMods env cn0 then
      return true
    if cn0 == `Matrix && t0.getAppNumArgs >= 3 && !isLocalConst localMods env cn0 then
      if ← isPlainInhabited localMods t0.getAppArgs[2]! localCtx (fuel - 1) visited then
        return true
  let wPre ← unfoldLocalHead localMods t
  -- Check trusted external inhabited types BEFORE `whnfR` unfolds `Set α` / `Matrix m n α`!
  if let .const cn _ := wPre.getAppFn then
    if isTrustedScalarConst localMods env cn || isTrustedInhabitedBitType localMods env cn ||
       isTrustedUncondInhabitedType localMods env cn || isTrustedDecidableConst localMods env cn then
      return true
    if cn == ``Fin && wPre.getAppNumArgs == 1 then
      if ← isPositiveNatOrIntExpr localMods wPre.appArg! then
        return true
    if cn == `Matrix && wPre.getAppNumArgs >= 3 && !isLocalConst localMods env cn then
      if ← isPlainInhabited localMods wPre.getAppArgs[2]! localCtx (fuel - 1) visited then
        return true
    if isTrustedParamInhabitedType localMods env cn then
      let mut allParamsOk := true
      for a in wPre.getAppArgs do
        let isT ← try isType a catch _ => pure false
        if isT && !(← isProp a) then
          if !(← isPlainInhabited localMods a localCtx (fuel - 1) visited) then
            allParamsOk := false
            break
      if allParamsOk then return true
  let w := (← try withBoundedHeartbeats 10000000 (withTransparency .reducible (whnf wPre)) catch _ => pure wPre).consumeMData
  -- Universe `Type u` (`Sort (u+1)`) is always inhabited by `PUnit`
  if let .sort lvl := w then
    return !lvl.isZero
  -- Check if local context explicitly supplies `Inhabited w`, `Nonempty w`, or a consistent
  -- external Mathlib algebraic typeclass carrying a canonical element (`Group`, `Ring`, `Field`, `One`, `Zero`, etc.)!
  for h in localCtx do
    let ht := (← inferType h).consumeMData
    if (ht.isAppOfArity ``Inhabited 1 || ht.isAppOfArity ``Nonempty 1) && ht.appArg! == w then
      return true
    if let .const hcn _ := ht.getAppFn then
      if !isLocalConst localMods env hcn && isElementBearingAlgebraClass hcn then
        let hArgs := ht.getAppArgs
        if hArgs.any (fun a => a == w) then
          if ← localCtxAlgebraConsistent localMods env localCtx w then
            return true
  -- Standard external Mathlib algebraic typeclasses (`[Group G]`, `[Ring R]`, `[Field K]`, `[Fintype V]`, etc.)
  -- and canonical algebraic homomorphisms (`G →* H`, `R →+* S`) are inhabited on standard carriers!
  if let .const cn _ := wPre.getAppFn then
    if !isLocalConst localMods env cn && isStandardAlgebraicClassName cn then
      let cArgs := wPre.getAppArgs
      if cArgs.size >= 1 && cArgs[0]!.isFVar then
        let carrier := cArgs[0]!
        let mut consistent := ← localCtxAlgebraConsistent localMods env localCtx carrier
        let s := cn.toString
        if consistent && (s == "Group" || s == "CommGroup") then
          for h in localCtx do
            let ht := (← inferType h).consumeMData
            if let .const hcn _ := ht.getAppFn then
              let hs := hcn.toString
              if ht.getAppArgs.any (fun a => a == carrier) &&
                 (hs == "Ring" || hs == "CommRing" || hs == "Semiring" || hs == "CommSemiring" ||
                  hs == "Field" || hs == "DivisionRing") then
                consistent := false
        if consistent && (s == "Ring" || s == "CommRing" || s == "Semiring" || s == "CommSemiring" ||
                          s == "Field" || s == "DivisionRing") then
          for h in localCtx do
            let ht := (← inferType h).consumeMData
            if let .const hcn _ := ht.getAppFn then
              let hs := hcn.toString
              if ht.getAppArgs.any (fun a => a == carrier) && (hs == "Group" || hs == "CommGroup") then
                consistent := false
        if consistent then return true
    if !isLocalConst localMods env cn && isStandardAlgebraHomName cn then
      let mut allOk := true
      for a in wPre.getAppArgs do
        let isT ← try isType a catch _ => pure false
        if isT && !(← isProp a) then
          if !(← isPlainInhabited localMods a localCtx (fuel - 1) visited) then
            allOk := false
            break
      if allOk then return true
  -- V4-CRIT-1: Function type `α → β` is plain-inhabited ONLY if EVERY domain `α` AND codomain `β` are plain-inhabited!
  if w.isForall then
    return ← forallTelescope w fun xs b => do
      for i in [0:xs.size] do
        let xt ← inferType xs[i]!
        if (← isProp xt) || !(← isPlainInhabited localMods xt (localCtx ++ xs.extract 0 i) (fuel - 1) visited) then
          return false
      isPlainInhabited localMods b (localCtx ++ xs) (fuel - 1) visited
  -- Canonical inhabited numeric/scalar/Mathlib types (NEVER locally shadowed — closes C1 & G2-1!)
  if let .const cn _ := w.getAppFn then
    if isTrustedScalarConst localMods env cn || isTrustedInhabitedBitType localMods env cn ||
       isTrustedUncondInhabitedType localMods env cn || isTrustedDecidableConst localMods env cn then
      return true
    if cn == ``Fin && w.getAppNumArgs == 1 then
      if ← isPositiveNatOrIntExpr localMods w.appArg! then
        return true
    if cn == `Matrix && wPre.getAppNumArgs >= 3 && !isLocalConst localMods env cn then
      if ← isPlainInhabited localMods wPre.getAppArgs[2]! localCtx (fuel - 1) visited then
        return true
    if isTrustedParamInhabitedType localMods env cn then
      let mut allParamsOk := true
      for a in w.getAppArgs do
        let isT ← try isType a catch _ => pure false
        if isT && !(← isProp a) then
          if !(← isPlainInhabited localMods a localCtx (fuel - 1) visited) then
            allParamsOk := false
            break
      if allParamsOk then return true
  -- Fix M-02: Non-recursive polymorphic products (`A × B × C`) and sums (`A ⊕ B`) MUST NOT insert
  -- ``Prod`/`PProd`/`Sum`/`PSum` into `visited`, which previously caused nested tuples like
  -- `Quad6 := Fin 6 × Fin 6 × Fin 6 × Fin 6` to return `false` (`vacuous_empty_domain_fun_eq`)!
  if (w.isAppOf ``Prod || w.isAppOf ``PProd) && w.getAppNumArgs >= 2 then
    let a := w.getAppArgs[0]!
    let b := w.getAppArgs[1]!
    return (← isPlainInhabited localMods a localCtx (fuel - 1) visited) &&
           (← isPlainInhabited localMods b localCtx (fuel - 1) visited)
  if (w.isAppOf ``Sum || w.isAppOf ``PSum) && w.getAppNumArgs >= 2 then
    let a := w.getAppArgs[0]!
    let b := w.getAppArgs[1]!
    return (← isPlainInhabited localMods a localCtx (fuel - 1) visited) ||
           (← isPlainInhabited localMods b localCtx (fuel - 1) visited)
  -- `Quot r` / `Quotient s` is inhabited if underlying carrier `α` is inhabited
  if w.isAppOf ``Quot && w.getAppNumArgs >= 1 then
    return ← isPlainInhabited localMods w.getAppArgs[0]! localCtx (fuel - 1) visited
  if w.isAppOf ``Quotient && w.getAppNumArgs >= 1 then
    return ← isPlainInhabited localMods w.getAppArgs[0]! localCtx (fuel - 1) visited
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
                if !(← isPlainInhabited localMods ft localCtx (fuel - 1) visited') then
                  allOk := false
                  break
              return allOk
          catch _ => pure false
        if ctorOk then return true
  return false

/-- Recursively unfold `let`, local defs, and `And` conjuncts (regardless of `hidden` flag!). -/
partial def collectConjuncts (localMods : Array Name) (e : Expr) (fuel : Nat := 32) : MetaM (Array Expr) := do
  if fuel = 0 then return #[e]
  let e := e.consumeMData
  if e.isLet then
    return ← collectConjuncts localMods (e.letBody!.instantiate1 e.letValue!) (fuel - 1)
  let w ← unfoldLocalHead localMods e
  if w.isAppOfArity ``And 2 then
    return (← collectConjuncts localMods w.appFn!.appArg! (fuel - 1)) ++ (← collectConjuncts localMods w.appArg! (fuel - 1))
  return #[w]

/-- Fail-closed detector for proof-carrying data binders (`Subtype`, `Sigma`/`PSigma`, `PLift`, `Fact`,
non-positive `Fin`, external types parameterized by `Prop`/proof-carriers, or local structures/inductives
containing `Prop` fields). External library mathematical structures (`Fin (k+1)`, `SimpleGraph`, `Finset`,
`Subgroup`, `Equiv`, `Polynomial`, `Matrix`, `Real`, `Rat`, `BitVec`, etc.) are NOT ripped open for their
internal structural invariants — only their `Prop`/empty/`Type` arguments are checked (fixes 2B-A). -/
partial def carriesProofStrict (localMods : Array Name) (t : Expr) (fuel : Nat := 12) (visited : NameSet := {}) : MetaM Bool := do
  if fuel = 0 then return true
  forallTelescopeReducing t fun xs b => do
    for x in xs do
      let xt ← inferType x
      if ← isProp xt then return true
      if ← carriesProofStrict localMods xt (fuel - 1) visited then return true
    let w := (← withTransparency .default (whnf b)).consumeMData
    if w.isAppOf ``Subtype || w.isAppOf ``PLift || w.isAppOf `Fact ||
       w.isAppOf ``Sigma || w.isAppOf ``PSigma then
      return true
    if w.isAppOf ``Fin && w.getAppNumArgs >= 1 then
      -- Standard bounded indexing `Fin d` (e.g. `Fin d → ℝ`, `Matrix (Fin d) (Fin d) ℝ`) is NOT a proof-carrying
      -- binder unless the bound is provably zero (`Fin 0`, `Fin (2 - 3)`, `Fin (n - n)`).
      return ← try withBoundedHeartbeats 1000000 (isZeroValueExpr localMods w.getAppArgs[0]!) catch _ => pure false
    let .const n lvls := w.getAppFn | return false
    let env ← getEnv
    if visited.contains n then return false
    let args := w.getAppArgs
    let visited' := visited.insert n
    if let some (.inductInfo iv) := env.find? n then
      if isLocalConst localMods env n && iv.numParams ≤ args.size then
        let params := args.extract 0 iv.numParams
        for c in iv.ctors do
          let found ← try
              forallTelescopeReducing (← inferType (mkAppN (mkConst c lvls) params)) fun fs _ => do
                let mut r := false
                for f in fs do
                  let ft ← inferType f
                  if ← isProp ft then r := true
                  else if ← carriesProofStrict localMods ft (fuel - 1) visited' then r := true
                return r
            catch _ => pure true
          if found then return true
    for a in args do
      if ← try isProp a catch _ => pure false then
        return true
      if (← try isType a catch _ => pure false) && !(← try isProp a catch _ => pure false) then
        if ← carriesProofStrict localMods a (fuel - 1) visited' then return true
    return false

/-- Detect `Prop`-valued structure / inductive bundling ≥ 2 fields, 0-constructor custom `False`
inductives, 1-field local `Prop` wrapper hiding `False`/conjunctions/implications/negations/Exists/
Nonempty/Eq/proof-carriers/uninhabited `Type` fields, OR (under negation `forNegation=true`) ANY local
indexed `Prop` inductive (`iv.numIndices > 0` — closes H-03, NEW-M1, F4-M1, NEW-CRIT-1, V5-CRIT-3 & V6-CRIT-4!). -/
partial def isBundledPropStruct (localMods : Array Name) (t : Expr) (fuel : Nat := 16)
    (forNegation : Bool := false) : MetaM Bool := do
  if fuel = 0 then return true
  let w ← unfoldLocalHead localMods t
  if w.isAppOfArity ``And 2 then return true
  let .const n lvls := w.getAppFn | return false
  if n == ``Exists || n == ``False || n == ``True || n == ``Eq || n == ``HEq ||
     n == ``Or || n == ``Iff || n == ``Not then
    return false
  let args := w.getAppArgs
  let env ← getEnv
  if let some (.inductInfo iv) := env.find? n then
    if iv.numParams ≤ args.size && (← isProp w) then
      if iv.ctors.isEmpty then
        return true
      -- V6-CRIT-4: Local indexed `Prop` inductive under `¬` (`inductive HideNat (n : Nat) : Nat → Prop | mk : n < 0 → HideNat n 4`)
      -- bundles an implicit index equality equation (`idx = 4`), encoding vacuous implication `n < 0 → 2 + 2 ≠ 4`!
      if forNegation && isLocalConst localMods env n && iv.numIndices > 0 then
        return true
      let params := args.extract 0 iv.numParams
      for ctor in iv.ctors do
        let fieldFlags ← try
            forallTelescopeReducing (← inferType (mkAppN (mkConst ctor lvls) params)) fun fs _ => do
              let mut proofCount : Nat := 0
              let mut nonPropBad : Bool := false
              for i in [0:fs.size] do
                let ft ← unfoldLocalHead localMods (← inferType fs[i]!)
                if ← isProp ft then
                  proofCount := proofCount + 1
                else if (← carriesProofStrict localMods ft) || !(← isPlainInhabited localMods ft (fs.extract 0 i)) then
                  nonPropBad := true
              if proofCount >= 2 || nonPropBad then return true
              if fs.size >= 2 && iv.numIndices == 0 then return true
              if fs.size == 1 && isLocalConst localMods env n then
                let ft ← unfoldLocalHead localMods (← inferType fs[0]!)
                if ft.isConstOf ``False || ft.isAppOfArity ``And 2 || ft.isAppOfArity ``Or 2 || ft.isAppOfArity ``Not 1 ||
                   ft.isAppOfArity ``Iff 2 || ft.isAppOf ``Exists || ft.isForall ||
                   ft.isAppOf ``Nonempty || ft.isAppOf ``Inhabited || ft.isAppOf ``PLift ||
                   ft.isAppOf ``Subsingleton || ft.isAppOf ``Eq || ft.isAppOf ``HEq then
                  return true
                if !(← isProp ft) then
                  if (← carriesProofStrict localMods ft) || !(← isPlainInhabited localMods ft) then
                    return true
                if ← isBundledPropStruct localMods ft (fuel - 1) forNegation then
                  return true
              return false
          catch _ => pure true
        if fieldFlags then return true
  return false

/-- Extract `(carrier, rel)` ONLY when `t` (after unfolding local defs) is explicitly `Quot r` or `Quotient s`.
NEVER unfolds trusted external Mathlib types (`Sym2`, `Multiset`, `Finset`, `Real`, `Localization`, ...) into
their internal `Quot` representation (closes G2-1 `vacuous_quot_binder` false positives while catching 100% of
user-constructed `Quot`/`Quotient` vacuity attacks)! -/
def asQuotRel? (localMods : Array Name) (t : Expr) : MetaM (Option (Expr × Expr)) := do
  let w := (← unfoldLocalHead localMods t).consumeMData
  if w.isAppOfArity ``Quot 2 then
    return some (w.appFn!.appArg!, w.appArg!)
  if w.isAppOf ``Quotient && w.getAppNumArgs >= 2 then
    let wDef := (← withTransparency .default (whnf w)).consumeMData
    if wDef.isAppOfArity ``Quot 2 then
      return some (wDef.appFn!.appArg!, wDef.appArg!)
  return none

/-- Collect embedded `Prop`/`Type` sub-terms inside a recursive index argument, unfolding local `def`s
(`vacList` -> `[False → 2+2=5]`), descending into `.lam` (closing `fun _ => False → 2+2=5` into a closed
`∀` without escaping fvars!) and `.proj`, and FAILING CLOSED on `fuel = 0` (`#[mkConst ``False]` —
closes V4-CRIT-1 & V5-CRIT-3!). -/
partial def collectEmbeddedPropsAndTypes (localMods : Array Name) (e : Expr) (fuel : Nat := 32) : MetaM (Array Expr) := do
  if fuel = 0 then return #[mkConst ``False]
  let e0 := (← unfoldLocalHead localMods e).consumeMData
  if e0.isFVar || e0.isBVar || e0.isLit || e0.isSort then return #[]
  let isP ← try isProp e0 catch _ => pure false
  let isT ← try isType e0 catch _ => pure false
  if isP || isT then
    return #[e0]
  if e0.isLet then
    let vOut ← collectEmbeddedPropsAndTypes localMods e0.letValue! (fuel - 1)
    let bOut ← collectEmbeddedPropsAndTypes localMods (e0.letBody!.instantiate1 e0.letValue!) (fuel - 1)
    return vOut ++ bOut
  if let .lam n d b bi := e0 then
    let dOut ← collectEmbeddedPropsAndTypes localMods d (fuel - 1)
    let bOut ← withLocalDecl n bi d fun x => do
      let inner ← collectEmbeddedPropsAndTypes localMods (b.instantiate1 x) (fuel - 1)
      let mut closed : Array Expr := #[]
      for item in inner do
        if item.containsFVar x.fvarId! then
          closed := closed.push (← mkForallFVars #[x] item)
        else
          closed := closed.push item
      return closed
    return dOut ++ bOut
  if let .proj _ _ s := e0 then
    return ← collectEmbeddedPropsAndTypes localMods s (fuel - 1)
  let mut out : Array Expr := #[]
  for a in e0.getAppArgs do
    out := out ++ (← collectEmbeddedPropsAndTypes localMods a (fuel - 1))
  return out

/-- Visit EVERY instantiated constructor field of a non-primitive `Prop`-valued `structure`/`inductive`/`class`
INSIDE the live `forallTelescopeReducing` `LocalContext` — so dependent constructor fields (`EmptyFinClaim`,
`VacBoundClaim`, `DepEmptyClaim`, `SneakyBox`) are NEVER dropped and local fvars NEVER escape their scope
(closes T2-CRIT-1, V3-CRIT-1A, V4-CRIT-1 & V5-CRIT-3!). Direct recursive self-references (`EvenN n`, `AllTrue ps`)
still have every embedded non-fvar `Prop`/`Type` index argument scanned (with local-def unfolding, lambda
descent, and fail-closed fuel), and 0-constructor `Prop` inductives are flagged immediately! -/
def collectPropInductiveFields (localMods : Array Name) (e : Expr)
    (onField : Array Expr → Expr → MetaM (Array String)) : MetaM (Option (Array String)) := do
  let w ← unfoldLocalHead localMods e
  let .const n lvls := w.getAppFn | return none
  if n == ``Exists || n == ``False || n == ``True || n == ``Eq || n == ``HEq ||
     n == ``Or || n == ``Iff || n == ``Not || n == ``And || n == ``Nonempty || n == ``Subsingleton then
    return none
  let env ← getEnv
  let some (.inductInfo iv) := env.find? n | return none
  if !(← isProp w) then return none
  if iv.ctors.isEmpty then
    return some #["empty_zero_ctor_prop_inductive"]
  -- G2-1: NEVER rip open trusted external stdlib/Mathlib `Prop` inductives (`SimpleGraph.Connected`,
  -- `Continuous`, `IsOpen`, `Monotone`, ...)! Only inspect locally declared `Prop` inductives/structures.
  if !isLocalConst localMods env n then return none
  let args := w.getAppArgs
  if args.size < iv.numParams then return none
  let params := args.extract 0 iv.numParams
  let mut out : Array String := #[]
  for ctor in iv.ctors do
    let ctorRes ← try
        forallTelescopeReducing (← inferType (mkAppN (mkConst ctor lvls) params)) fun fs _ => do
          let mut acc : Array String := #[]
          for i in [0:fs.size] do
            let ft ← inferType fs[i]!
            let ftc := ft.consumeMData
            if ftc.isAppOf n then
              -- V3-CRIT-1A + V4-CRIT-1 + V5-CRIT-3: Scan every embedded Prop/Type inside index arguments (incl. lambdas & local defs)!
              for recArg in ftc.getAppArgs do
                let embedded ← collectEmbeddedPropsAndTypes localMods recArg
                for emb in embedded do
                  acc := acc ++ (← onField (fs.extract 0 i) emb)
              continue
            acc := acc ++ (← onField (fs.extract 0 i) ft)
          return acc
      catch _ => pure #["prop_inductive_field_scan_error"]
    out := out ++ ctorRes
  return some out

def anyPropInductiveField (localMods : Array Name) (e : Expr)
    (pred : Array Expr → Expr → MetaM Bool) : MetaM (Option Bool) := do
  let w ← unfoldLocalHead localMods e
  let .const n lvls := w.getAppFn | return none
  if n == ``Exists || n == ``False || n == ``True || n == ``Eq || n == ``HEq ||
     n == ``Or || n == ``Iff || n == ``Not || n == ``And || n == ``Nonempty || n == ``Subsingleton then
    return none
  let env ← getEnv
  let some (.inductInfo iv) := env.find? n | return none
  if !(← isProp w) then return none
  if iv.ctors.isEmpty then
    return some true
  if !isLocalConst localMods env n then return none
  let args := w.getAppArgs
  if args.size < iv.numParams then return none
  let params := args.extract 0 iv.numParams
  let mut hit := false
  for ctor in iv.ctors do
    let ctorHit ← try
        forallTelescopeReducing (← inferType (mkAppN (mkConst ctor lvls) params)) fun fs _ => do
          for i in [0:fs.size] do
            let ft ← inferType fs[i]!
            let ftc := ft.consumeMData
            if ftc.isAppOf n then
              -- V3-CRIT-1A + V4-CRIT-1: Scan every embedded Prop/Type inside index arguments (unfolding local defs, fail-closed)!
              for recArg in ftc.getAppArgs do
                let embedded ← collectEmbeddedPropsAndTypes localMods recArg
                for emb in embedded do
                  if ← pred (fs.extract 0 i) emb then
                    return true
              continue
            if ← pred (fs.extract 0 i) ft then
              return true
          return false
      catch _ => pure true
    if ctorHit then hit := true
  return some hit

/-- Recognize either `Not P` OR a single non-dependent arrow `P → False` (where `P : Prop`).
Closes F-03: raw double negation `((P → False) → False)` is normalized identically to `¬ ¬ P`! -/
def asNegation? (localMods : Array Name) (e : Expr) : MetaM (Option Expr) := do
  let u ← unfoldLocalHead localMods e
  if u.isAppOfArity ``Not 1 then
    return some (← unfoldLocalHead localMods u.appArg!)
  match u with
  | .forallE _ d b _ =>
    if !b.hasLooseBVars then
      let bu ← unfoldLocalHead localMods b
      if bu.isConstOf ``False then
        if ← isProp d then
          return some (← unfoldLocalHead localMods d)
  | _ => pure ()
  return none

/-- Eta-expanding helper for `Exists`: handles BOTH explicit `.lam` predicates AND eta-reduced
constants (`Exists EmptyDomainClaim` — closes CRITICAL-1 Exploit 1A!). -/
def withExistsBody (localMods : Array Name) (e : Expr) (k : Expr → Expr → MetaM α) : MetaM (Option α) := do
  if !e.isAppOfArity ``Exists 2 then return none
  let dom := e.appFn!.appArg!
  let f := e.appArg!
  if let .lam n d b bi := f then
    let res ← withLocalDecl n bi d fun x => do
      let inst ← unfoldLocalHead localMods (b.instantiate1 x)
      k x inst
    return some res
  else
    let res ← withLocalDecl `x .default dom fun x => do
      let inst ← unfoldLocalHead localMods (mkApp f x)
      k x inst
    return some res

/-- Extract the syntactic codomain of a telescope `∀ x₁ ... xₙ, cod`. -/
def rawCodomain : Expr → Expr
  | .forallE _ _ b _ => rawCodomain b
  | t => t

/-- Return `true` iff type expression `e` syntactically mentions `Prop` (`Sort 0`), e.g. `List Prop`, `Option Prop`, `Prop × Nat`, `α → Prop`. -/
partial def typeContainsProp (e : Expr) : Bool :=
  match e.consumeMData with
  | .sort .zero => true
  | .app f a => typeContainsProp f || typeContainsProp a
  | .forallE _ d b _ => typeContainsProp d || typeContainsProp b
  | .lam _ d b _ => typeContainsProp d || typeContainsProp b
  | .letE _ t v b _ => typeContainsProp t || typeContainsProp v || typeContainsProp b
  | .proj _ _ s => typeContainsProp s
  | _ => false

/-- Detect conditional / Boolean-connective / cast / order / arithmetic / inductive-eliminator heads
(used inside `scanEmbeddedTermVacuity` to catch `Bool`/numeric-encoded vacuity like
`(!decide (n < 0) || decide (2+2=5)) = true`, `decide (n < 0) ≤ decide (2+2=5)`,
`(decide (n < 0)).toNat * (1 - (decide (2+2=5)).toNat) = 0`, and `List.Forall id (if n < 0 then [2+2=5] else [])` —
closes R3-CRIT-3 & Pass v8 C2!). -/
def isCondOrBoolCombinator (env : Environment) (e : Expr) : Bool :=
  let e0 := e.consumeMData
  if e0.isAppOf ``ite || e0.isAppOf ``dite || e0.isAppOf ``cond ||
     e0.isAppOf ``Bool.or || e0.isAppOf ``Bool.xor ||
     e0.isAppOf ``Bool.toNat || e0.isAppOf ``Bool.toInt ||
     e0.isAppOf ``or ||
     e0.isAppOf ``BEq.beq || e0.isAppOf ``bne ||
     e0.isAppOf ``LE.le || e0.isAppOf ``LT.lt || e0.isAppOf ``GE.ge || e0.isAppOf ``GT.gt ||
     e0.isAppOf `Bool.le || e0.isAppOf `Bool.lt ||
     e0.isAppOf ``HAdd.hAdd || e0.isAppOf ``HSub.hSub || e0.isAppOf ``HMul.hMul ||
     e0.isAppOf ``HDiv.hDiv || e0.isAppOf ``HMod.hMod ||
     e0.isAppOf ``Add.add || e0.isAppOf ``Sub.sub || e0.isAppOf ``Mul.mul ||
     e0.isAppOf ``Div.div || e0.isAppOf ``Mod.mod || e0.isAppOf ``Neg.neg ||
     e0.isAppOf ``Nat.add || e0.isAppOf ``Nat.sub || e0.isAppOf ``Nat.mul ||
     e0.isAppOf ``Int.add || e0.isAppOf ``Int.sub || e0.isAppOf ``Int.mul ||
     e0.isAppOf ``Nat.ble || e0.isAppOf ``Nat.blt || e0.isAppOf ``Nat.beq ||
     e0.isAppOf `Int.ble || e0.isAppOf `Int.blt || e0.isAppOf `Int.beq then
    true
  else match e0.getAppFn.consumeMData with
  | .const fn _ =>
    let isRec := match env.find? fn with | some (.recInfo _) => true | _ => false
    let s := fn.toString
    isRec || Lean.Meta.isMatcherCore env fn ||
      (s.splitOn ".match_").length > 1 ||
      s.endsWith ".casesOn" || s.endsWith ".recOn" || s.endsWith ".brecOn" ||
      s.endsWith ".binductionOn" || s.endsWith ".drec" || s.endsWith ".rec"
  | _ => false

/-- Detect ANY `Prop`-valued inductive eliminator, matcher, conditional branching expression,
unreduced structure projection (`Expr.proj`), or polymorphic combinator instantiated to return `Prop`
(`ite`, `dite`, `cond`, `*.match_*`, ANY kernel `.recInfo` recursor, `Option.getD`, `List.headD`,
`Prod.fst`, `Sum.elim`, `GetElem.getElem`, `Quot.lift`, etc.) — closes LIVE-CRIT-2, R2-CRIT-2,
R3-CRIT-1, and R3-CRIT-2!
ONLY invoked on expressions ALREADY known to have `isProp e == true`, so data-valued eliminators
(e.g. `Nat.casesOn n 0 (fun k => k + 1) = n`, `(if n = 0 then 1 else 2) > 0`) are never flagged. -/
partial def isPropBranchingExpr (localMods : Array Name) (env : Environment) (e : Expr) : Bool :=
  let e0 := e.consumeMData
  let fn := e0.getAppFn.consumeMData
  match fn with
  | .proj sName _ structExpr =>
    -- G2-1: Generic tuple/carrier projections (`Prod.1`, `Subtype`, `And`), local structure projections,
    -- and projections out of branching terms (`(if c then G1 else G2).Adj`) are conditional Prop branches,
    -- whereas external Mathlib relation fields (`SimpleGraph.Adj`, `TopologicalSpace.IsOpen`, `Setoid.r`)
    -- on non-branching terms are ordinary mathematical predicates!
    let isGenericCarrier :=
      sName == ``Prod || sName == ``PProd || sName == ``MProd ||
      sName == ``Sigma || sName == ``PSigma || sName == ``Subtype || sName == ``And
    -- Round-9 R9-MED-1: An opaque universally-quantified `fvar` of a local relation structure
    -- (`(G : MiniGraph Nat) ... G.Adj 0 1`) is NOT a conditional Prop branch!
    isGenericCarrier || (!structExpr.consumeMData.isFVar && isLocalConst localMods env sName) ||
      isPropBranchingExpr localMods env structExpr
  | _ =>
    if e0.isAppOf ``ite || e0.isAppOf ``dite || e0.isAppOf ``cond then true
    else match fn with
    | .const name _ =>
      let (isRec, isPolyCod) := match env.find? name with
        | some (.recInfo _) => (true, false)
        | some ci => (false, (rawCodomain ci.type).getAppFn.isBVar)
        | none => (false, false)
      let s := name.toString
      isRec || isPolyCod || Lean.Meta.isMatcherCore env name ||
        (s.splitOn ".match_").length > 1 ||
        s.endsWith ".casesOn" || s.endsWith ".recOn" || s.endsWith ".brecOn" ||
        s.endsWith ".binductionOn" || s.endsWith ".drec" || s.endsWith ".rec"
    | _ => false

/-- Extract `(lhs, rhs)` when `e` is `@Eq Prop lhs rhs` or `@HEq Prop lhs Prop rhs` (closes CRITICAL-1 Exploits 1C & 1D!). -/
def asPropEqSides? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  if e.isAppOfArity ``Eq 3 then
    let args := e.getAppArgs
    let lhs := args[1]!
    let rhs := args[2]!
    if (← isProp lhs) || (← isProp rhs) then
      return some (lhs, rhs)
  if e.isAppOfArity ``HEq 4 then
    let args := e.getAppArgs
    let lhs := args[1]!
    let rhs := args[3]!
    if (← isProp lhs) || (← isProp rhs) then
      return some (lhs, rhs)
  return none

/-- Extract `(sortTy, lhs, rhs)` for ANY `@Eq` or `@HEq` regardless of sort (closes LIVE-CRIT-2!). -/
def asAnyEqInfo? (e : Expr) : Option (Array Expr × Expr × Expr) :=
  if e.isAppOfArity ``Eq 3 then
    let args := e.getAppArgs
    some (#[args[0]!], args[1]!, args[2]!)
  else if e.isAppOfArity ``HEq 4 then
    let args := e.getAppArgs
    some (#[args[0]!, args[2]!], args[1]!, args[3]!)
  else
    none

/-- Recursively detect hidden negation/implication inside `Or`/`Exists`/`Eq Prop`/`Nonempty`/`Subsingleton`/
`Prop`-valued structures & classes (fail-closed on fuel = 0 — closes F4-M1, F5-M1, CRITICAL-1, NEW-CRIT-1)! -/
partial def containsNegOrImp (localMods : Array Name) (e : Expr) (fuel : Nat := 16) : MetaM Bool := do
  if fuel = 0 then return true
  let w ← unfoldLocalHead localMods e
  if isPropBranchingExpr localMods (← getEnv) w then
    return true
  if w.isForall || (← asNegation? localMods w).isSome || w.isAppOfArity ``Iff 2 || w.isAppOfArity `IsEmpty 1 then
    return true
  if w.isAppOfArity ``Nonempty 1 || w.isAppOfArity ``Inhabited 1 || w.isAppOfArity ``PLift 1 then
    let arg := w.appArg!
    if ← isProp arg then
      return ← containsNegOrImp localMods arg (fuel - 1)
    if ← isEmptyDataType arg then return true
    let au ← unfoldLocalHead localMods arg
    if au.isAppOfArity ``Nonempty 1 || au.isAppOfArity ``Inhabited 1 || au.isAppOfArity ``PLift 1 then
      return ← containsNegOrImp localMods au (fuel - 1)
    let env ← getEnv
    let isLocalHead := match au.getAppFn with | .const cn _ => isLocalConst localMods env cn | _ => false
    if isLocalHead && !(← isPlainInhabited localMods au) then return true
  if w.isAppOfArity ``Subsingleton 1 then
    let arg := w.appArg!
    if ← isProp arg then
      return ← containsNegOrImp localMods arg (fuel - 1)
    if !(← isPlainInhabited localMods arg) then return true
  if w.isAppOfArity ``And 2 || w.isAppOfArity ``Or 2 then
    if ← containsNegOrImp localMods w.appFn!.appArg! (fuel - 1) then return true
    return ← containsNegOrImp localMods w.appArg! (fuel - 1)
  if let some (lhs, rhs) ← asPropEqSides? w then
    if ← containsNegOrImp localMods lhs (fuel - 1) then return true
    return ← containsNegOrImp localMods rhs (fuel - 1)
  if w.isAppOfArity ``Exists 2 then
    let dom := w.appFn!.appArg!
    if ← isEmptyDataType dom then return true
    if let some res ← withExistsBody localMods w (fun x inst => do
        -- G2-1: Only treat dummy existential wrappers (`∃ _ : Unit, ¬ P`) as disguised negation/implication;
        -- genuine mathematical existentials (`∃ s ∈ S, H.Adj u s`) are NOT vacuity disguises!
        if !inst.containsFVar x.fvarId! then
          containsNegOrImp localMods inst (fuel - 1)
        else
          pure false) then
      return res
  if ← isBundledPropStruct localMods w (fuel - 1) then
    return true
  if let some hit ← anyPropInductiveField localMods w (fun prior ft => do
      let ftu ← unfoldLocalHead localMods ft
      if ← isProp ftu then
        containsNegOrImp localMods ftu (fuel - 1)
      else if ftu.isForall && !(← isPlainInhabited localMods ftu prior) then
        pure true
      else if !ftu.isSort && !ftu.isFVar then
        carriesProofStrict localMods ftu
      else
        pure false) then
    if hit then return true
  return false

/-- Recursively flatten arbitrarily nested `Or` trees (closes F-03: `(¬(n < 0) ∨ False) ∨ 0 = 1`). -/
partial def collectDisjuncts (localMods : Array Name) (e : Expr) (fuel : Nat := 32) : MetaM (Array Expr) := do
  if fuel = 0 then return #[e]
  let w ← unfoldLocalHead localMods e
  if w.isAppOfArity ``Or 2 then
    return (← collectDisjuncts localMods w.appFn!.appArg! (fuel - 1)) ++
           (← collectDisjuncts localMods w.appArg! (fuel - 1))
  return #[w]

/-- Inspect a negated/empty domain type `α` inside `¬ Nonempty α`, `¬ Inhabited α`, `IsEmpty α`, or `α → Empty`. -/
def inspectEmptyDomainRefutation (localMods : Array Name) (alpha : Expr) : MetaM (Array String) := do
  let mut fs : Array String := #["negated_nonempty_or_isempty_refutation"]
  let a ← unfoldLocalHead localMods alpha
  if ← isEmptyDataType a then
    fs := fs.push "empty_data_domain"
  if a.isAppOf ``Subtype || a.isAppOf ``Sigma || a.isAppOf ``PSigma || (← carriesProofStrict localMods a) || !(← isPlainInhabited localMods a) then
    fs := fs.push "empty_or_contradictory_domain_refutation"
  return fs

/-- True iff `e` is a provably underflowing `Nat.sub` (`lhs < rhs` unconditionally over `Nat`, e.g. `n - (n + 1)`)
OR `Int.toNat` of a provably negative `Int` (`Int.toNat (-(Int.ofNat (n*n + 1)))` — closes Pass v10 L1 `V5`/`V7`
AND Pass v11 HIGH-1 `ATK_V_int_tonat_annih` with ZERO FPs on `n - n` or `0 * x`!). -/
partial def isUnderflowingNatSub (localMods : Array Name) (e : Expr) (fuel : Nat := 10) : MetaM Bool := do
  if fuel = 0 then return false
  let x := (← unfoldLocalHead localMods e).consumeMData
  if x.isAppOfArity ``Int.ofNat 1 then
    return ← isUnderflowingNatSub localMods x.appArg! (fuel - 1)
  if x.isAppOfArity ``Int.toNat 1 then
    if ← isNegativeIntExpr localMods x.appArg! then return true
  if (x.isAppOf `Nat.cast || x.isAppOf ``NatCast.natCast) && x.getAppNumArgs >= 1 then
    return ← isUnderflowingNatSub localMods x.getAppArgs.back! (fuel - 1)
  let subPair? : Option (Expr × Expr) :=
    if x.isAppOf ``Nat.sub && x.getAppNumArgs >= 2 then let a := x.getAppArgs; some (a[0]!, a[1]!)
    else if x.isAppOf ``HSub.hSub && x.getAppNumArgs >= 6 then let a := x.getAppArgs; some (a[4]!, a[5]!)
    else if x.isAppOf ``Sub.sub && x.getAppNumArgs >= 4 then let a := x.getAppArgs; some (a[2]!, a[3]!)
    else none
  if let some (lhs, rhs) := subPair? then
    let isNatSub ← try
        if x.isAppOf ``Nat.sub then pure true
        else pure ((← withTransparency .default (whnf (← inferType lhs))).isConstOf ``Nat)
      catch _ => pure false
    if isNatSub then
      if ← isNatPolyLt localMods lhs rhs then return true
  return false

/-- True iff `e` is a provably empty `List` (`[]`, `List.replicate 0 _`, `List.replicate (n - (n + 1)) _`,
`List.take 0 _`, or mapped/filtered/reversed empty list — closes Pass v10 L1 `V6`/`V8`!). -/
partial def isProvablyEmptyList (localMods : Array Name) (e : Expr) (fuel : Nat := 10) : MetaM Bool := do
  if fuel = 0 then return false
  let x := (← unfoldLocalHead localMods e).consumeMData
  if x.isAppOf ``List.nil || x.isConstOf ``List.nil then return true
  if x.isAppOf ``List.range && x.getAppNumArgs >= 1 then
    let kArg := x.getAppArgs[0]!
    if (← isZeroValueExpr localMods kArg) || (← isUnderflowingNatSub localMods kArg) then return true
  if x.isAppOf ``List.range' && x.getAppNumArgs >= 2 then
    let kArg := x.getAppArgs[1]!
    if (← isZeroValueExpr localMods kArg) || (← isUnderflowingNatSub localMods kArg) then return true
  if (x.isAppOf ``List.tail || x.isAppOf `List.tail! || x.isAppOf `List.dropLast) && x.getAppNumArgs >= 2 then
    let srcL := x.getAppArgs[x.getAppNumArgs - 1]!
    if ← isProvablyEmptyList localMods srcL (fuel - 1) then return true
    let su := (← unfoldLocalHead localMods srcL).consumeMData
    if su.isAppOf ``List.cons && su.getAppNumArgs >= 3 then
      if ← isProvablyEmptyList localMods su.getAppArgs[2]! (fuel - 1) then return true
    if su.isAppOf ``List.replicate && su.getAppNumArgs >= 3 then
      if (← getNatLitOptTop localMods su.getAppArgs[1]! 6) == some 1 then return true
    if su.isAppOf ``List.range && su.getAppNumArgs >= 1 then
      if (← getNatLitOptTop localMods su.getAppArgs[0]! 6) == some 1 then return true
  if x.isAppOf ``ite && x.getAppNumArgs >= 5 then
    let a := x.getAppArgs
    if ← isConstIteCond localMods a[1]! a[2]! false then return ← isProvablyEmptyList localMods a[4]! (fuel - 1)
    if ← isConstIteCond localMods a[1]! a[2]! true then return ← isProvablyEmptyList localMods a[3]! (fuel - 1)
    if (← isProvablyEmptyList localMods a[3]! (fuel - 1)) && (← isProvablyEmptyList localMods a[4]! (fuel - 1)) then return true
  if x.isAppOf ``cond && x.getAppNumArgs >= 4 then
    let a := x.getAppArgs
    if ← isConstBoolExpr localMods a[1]! false then return ← isProvablyEmptyList localMods a[3]! (fuel - 1)
    if ← isConstBoolExpr localMods a[1]! true then return ← isProvablyEmptyList localMods a[2]! (fuel - 1)
    if (← isProvablyEmptyList localMods a[2]! (fuel - 1)) && (← isProvablyEmptyList localMods a[3]! (fuel - 1)) then return true
  if x.isAppOf ``List.replicate && x.getAppNumArgs >= 2 then
    -- `List.replicate {α} (n : Nat) (a : α)`
    for arg in x.getAppArgs do
      let isNat ← try pure ((← withTransparency .default (whnf (← inferType arg))).isConstOf ``Nat) catch _ => pure false
      if isNat then
        if ← isZeroValueExpr localMods arg then return true
        if ← isUnderflowingNatSub localMods arg then return true
        break
  if x.isAppOf ``List.take && x.getAppNumArgs >= 2 then
    for arg in x.getAppArgs do
      let isNat ← try pure ((← withTransparency .default (whnf (← inferType arg))).isConstOf ``Nat) catch _ => pure false
      if isNat then
        if ← isZeroValueExpr localMods arg then return true
        break
  if x.isAppOf ``List.drop && x.getAppNumArgs >= 3 then
    let dropK := x.getAppArgs[1]!
    let dropSrc := (← unfoldLocalHead localMods x.getAppArgs[2]!).consumeMData
    let rec exactLenDrop? (le : Expr) (df : Nat := 8) : MetaM (Option Nat) := do
      if df == 0 then return none
      let lu := (← unfoldLocalHead localMods le).consumeMData
      if lu.isAppOf ``List.nil || lu.isConstOf ``List.nil then return some 0
      if lu.isAppOf ``List.cons && lu.getAppNumArgs >= 3 then
        return (← exactLenDrop? lu.getAppArgs[2]! (df - 1)).map (· + 1)
      return none
    if let some lLen ← exactLenDrop? dropSrc then
      if lLen == 0 then return true
      if ← isNatPolyLt localMods (mkNatLit (lLen - 1)) dropK then return true
    -- Pass v25 S1-HIGH-3: Symbolic `(List.replicate n a).drop n`, `(List.range n).drop n`, etc. (including map/reverse wrappers!)
    let rec symLenExpr? (le : Expr) (df : Nat := 6) : MetaM (Option Expr) := do
      if df == 0 then return none
      let lu := (← unfoldLocalHead localMods le).consumeMData
      if lu.isAppOf ``List.replicate && lu.getAppNumArgs >= 3 then return some lu.getAppArgs[1]!
      if lu.isAppOf ``List.range && lu.getAppNumArgs >= 1 then return some lu.getAppArgs[0]!
      if (lu.isAppOf ``List.map || lu.isAppOf ``List.mapTR) && lu.getAppNumArgs >= 4 then return ← symLenExpr? lu.getAppArgs[3]! (df - 1)
      if lu.isAppOf ``List.reverse && lu.getAppNumArgs >= 2 then return ← symLenExpr? lu.getAppArgs[1]! (df - 1)
      return none
    if let some nExpr ← symLenExpr? dropSrc then
      if (← areProvablyEqualTerms localMods dropK nExpr) || (← isNatPolyLt localMods nExpr dropK) then
        return true
  if (x.isAppOf `String.toList || x.isAppOf `String.data) && x.getAppNumArgs >= 1 then
    let sArg := (← unfoldLocalHead localMods x.getAppArgs[0]!).consumeMData
    if sArg == .lit (.strVal "") then return true
    if sArg.isAppOf `String.mk && sArg.getAppNumArgs >= 1 then
      if ← isProvablyEmptyList localMods sArg.getAppArgs[0]! (fuel - 1) then return true
  if (x.isAppOf ``List.filter || x.isAppOf `List.takeWhile) && x.getAppNumArgs >= 3 then
    if ← isConstFalseBoolFn localMods x.getAppArgs[1]! then return true
  if x.isAppOf `List.dropWhile && x.getAppNumArgs >= 3 then
    if ← isConstTrueBoolFn localMods x.getAppArgs[1]! then return true
  if x.isAppOf `List.filterMap && x.getAppNumArgs >= 4 then
    if ← isConstNoneOptionFn localMods x.getAppArgs[2]! then return true
  if (x.isAppOf `List.flatMap || x.isAppOf `List.bind) && x.getAppNumArgs >= 4 then
    if ← isConstEmptyListFn localMods x.getAppArgs[2]! then return true
  if x.isAppOf ``List.map || x.isAppOf ``List.reverse || x.isAppOf ``List.filter || x.isAppOf `List.takeWhile || x.isAppOf `List.dropWhile || x.isAppOf `List.filterMap || x.isAppOf `List.flatMap || x.isAppOf `List.bind then
    for arg in x.getAppArgs do
      let isLst ← try pure ((← withTransparency .default (whnf (← inferType arg))).isAppOf ``List) catch _ => pure false
      if isLst then
        if ← isProvablyEmptyList localMods arg (fuel - 1) then return true
  if x.isAppOf ``Array.toList && x.getAppNumArgs >= 2 then
    let arrU := (← unfoldLocalHead localMods x.getAppArgs[1]!).consumeMData
    if arrU.isAppOf `Array.shrink && arrU.getAppNumArgs >= 3 then
      if ← isZeroValueExpr localMods arrU.getAppArgs[2]! then return true
    if (arrU.isAppOf `Array.filter || arrU.isAppOf `Array.takeWhile) && arrU.getAppNumArgs >= 3 then
      if ← isConstFalseBoolFn localMods arrU.getAppArgs[1]! then return true
  if x.isAppOf ``List.append || x.isAppOf ``HAppend.hAppend then
    let mut listArgs : Array Expr := #[]
    for arg in x.getAppArgs do
      let isLst ← try pure ((← withTransparency .default (whnf (← inferType arg))).isAppOf ``List) catch _ => pure false
      if isLst then listArgs := listArgs.push arg
    if listArgs.size == 2 then
      if (← isProvablyEmptyList localMods listArgs[0]! (fuel - 1)) &&
         (← isProvablyEmptyList localMods listArgs[1]! (fuel - 1)) then
        return true
  return false

/-- Pass v18 S1-MED-1: True iff `e` is a provably empty `Array` (`#[]`, `Array.mk []`, `Array.empty`,
`Array.mkEmpty _`, `Array.replicate 0 _`, `Array.shrink _ 0`, `List.toArray emptyList`, etc.). -/
partial def isProvablyEmptyArray (localMods : Array Name) (e : Expr) (fuel : Nat := 10) : MetaM Bool := do
  if fuel = 0 then return false
  let x := (← unfoldLocalHead localMods e).consumeMData
  if x.isAppOf `Array.empty || x.isConstOf `Array.empty || x.isAppOf `Array.mkEmpty || x.isAppOf `Array.emptyWithCapacity then
    return true
  if x.isAppOf ``Array.range && x.getAppNumArgs >= 1 then
    let kArg := x.getAppArgs[0]!
    if (← isZeroValueExpr localMods kArg) || (← isUnderflowingNatSub localMods kArg) then return true
  if x.isAppOf `Array.pop && x.getAppNumArgs >= 2 then
    let srcA := x.getAppArgs[1]!
    if ← isProvablyEmptyArray localMods srcA (fuel - 1) then return true
    let au := (← unfoldLocalHead localMods srcA).consumeMData
    if au.isAppOf ``Array.mk && au.getAppNumArgs >= 2 then
      let lu := (← unfoldLocalHead localMods au.getAppArgs[1]!).consumeMData
      if lu.isAppOf ``List.cons && lu.getAppNumArgs >= 3 then
        if ← isProvablyEmptyList localMods lu.getAppArgs[2]! (fuel - 1) then return true
    if au.isAppOf ``List.toArray && au.getAppNumArgs >= 2 then
      let lu := (← unfoldLocalHead localMods au.getAppArgs[1]!).consumeMData
      if lu.isAppOf ``List.cons && lu.getAppNumArgs >= 3 then
        if ← isProvablyEmptyList localMods lu.getAppArgs[2]! (fuel - 1) then return true
    if au.isAppOf ``Array.push && au.getAppNumArgs >= 3 then
      if ← isProvablyEmptyArray localMods au.getAppArgs[1]! (fuel - 1) then return true
    if (au.isAppOf `Array.replicate || au.isAppOf `Array.mkArray) && au.getAppNumArgs >= 3 then
      if (← getNatLitOptTop localMods au.getAppArgs[1]! 6) == some 1 then return true
    if au.isAppOf ``Array.range && au.getAppNumArgs >= 1 then
      if (← getNatLitOptTop localMods au.getAppArgs[0]! 6) == some 1 then return true
  if x.isAppOf ``ite && x.getAppNumArgs >= 5 then
    let a := x.getAppArgs
    if ← isConstIteCond localMods a[1]! a[2]! false then return ← isProvablyEmptyArray localMods a[4]! (fuel - 1)
    if ← isConstIteCond localMods a[1]! a[2]! true then return ← isProvablyEmptyArray localMods a[3]! (fuel - 1)
    if (← isProvablyEmptyArray localMods a[3]! (fuel - 1)) && (← isProvablyEmptyArray localMods a[4]! (fuel - 1)) then return true
  if x.isAppOf ``cond && x.getAppNumArgs >= 4 then
    let a := x.getAppArgs
    if ← isConstBoolExpr localMods a[1]! false then return ← isProvablyEmptyArray localMods a[3]! (fuel - 1)
    if ← isConstBoolExpr localMods a[1]! true then return ← isProvablyEmptyArray localMods a[2]! (fuel - 1)
    if (← isProvablyEmptyArray localMods a[2]! (fuel - 1)) && (← isProvablyEmptyArray localMods a[3]! (fuel - 1)) then return true
  if x.isAppOf ``Array.mk && x.getAppNumArgs >= 2 then
    if ← isProvablyEmptyList localMods x.getAppArgs[1]! (fuel - 1) then return true
  if x.isAppOf ``List.toArray && x.getAppNumArgs >= 2 then
    if ← isProvablyEmptyList localMods x.getAppArgs[1]! (fuel - 1) then return true
  if (x.isAppOf `Array.replicate || x.isAppOf `Array.mkArray) && x.getAppNumArgs >= 2 then
    for arg in x.getAppArgs do
      let isNat ← try pure ((← withTransparency .default (whnf (← inferType arg))).isConstOf ``Nat) catch _ => pure false
      if isNat then
        if ← isZeroValueExpr localMods arg then return true
        if ← isUnderflowingNatSub localMods arg then return true
        break
  if x.isAppOf `Array.shrink && x.getAppNumArgs >= 3 then
    if ← isZeroValueExpr localMods x.getAppArgs[2]! then return true
  if x.isAppOf `Array.extract && x.getAppNumArgs >= 4 then
    let aStart := x.getAppArgs[2]!
    let aStop := x.getAppArgs[3]!
    if (← areProvablyEqualTerms localMods aStart aStop) || (← isNatPolyLt localMods aStop aStart) then
      return true
    if let (some stV, some spV) := (← getNatLitOptTop localMods aStart 6, ← getNatLitOptTop localMods aStop 6) then
      if stV >= spV then return true
    if ← isProvablyEmptyArray localMods x.getAppArgs[1]! (fuel - 1) then return true
  if (x.isAppOf `Array.filter || x.isAppOf `Array.takeWhile) && x.getAppNumArgs >= 3 then
    if ← isConstFalseBoolFn localMods x.getAppArgs[1]! then return true
  if x.isAppOf `Array.dropWhile && x.getAppNumArgs >= 3 then
    if ← isConstTrueBoolFn localMods x.getAppArgs[1]! then return true
  if x.isAppOf `Array.filterMap && x.getAppNumArgs >= 4 then
    if ← isConstNoneOptionFn localMods x.getAppArgs[2]! then return true
  if x.isAppOf `Array.flatMap && x.getAppNumArgs >= 4 then
    if ← isConstEmptyArrayFn localMods x.getAppArgs[2]! then return true
  if x.isAppOf `Array.map || x.isAppOf `Array.reverse || x.isAppOf `Array.filter || x.isAppOf `Array.takeWhile || x.isAppOf `Array.dropWhile || x.isAppOf `Array.filterMap || x.isAppOf `Array.flatMap then
    for arg in x.getAppArgs do
      let isArr ← try pure ((← withTransparency .default (whnf (← inferType arg))).isAppOf ``Array) catch _ => pure false
      if isArr then
        if ← isProvablyEmptyArray localMods arg (fuel - 1) then return true
  return false

/-- True iff `e` is a provably `Option.none` expression (`none`, `(emptyList).head?`, `(emptyList).getLast?`,
`Option.filter (constFalse) _`, or mapped/bound `none` — closes Pass v10 & v25 S1-HIGH-3!). -/
partial def isProvablyNoneOption (localMods : Array Name) (e : Expr) (fuel : Nat := 10) : MetaM Bool := do
  if fuel = 0 then return false
  let x := (← unfoldLocalHead localMods e).consumeMData
  if x.isAppOf ``Option.none || x.isConstOf ``Option.none then return true
  if x.isAppOf ``ite && x.getAppNumArgs >= 5 then
    let a := x.getAppArgs
    if ← isConstIteCond localMods a[1]! a[2]! false then return ← isProvablyNoneOption localMods a[4]! (fuel - 1)
    if ← isConstIteCond localMods a[1]! a[2]! true then return ← isProvablyNoneOption localMods a[3]! (fuel - 1)
    if (← isProvablyNoneOption localMods a[3]! (fuel - 1)) && (← isProvablyNoneOption localMods a[4]! (fuel - 1)) then return true
  if x.isAppOf ``cond && x.getAppNumArgs >= 4 then
    let a := x.getAppArgs
    if ← isConstBoolExpr localMods a[1]! false then return ← isProvablyNoneOption localMods a[3]! (fuel - 1)
    if ← isConstBoolExpr localMods a[1]! true then return ← isProvablyNoneOption localMods a[2]! (fuel - 1)
    if (← isProvablyNoneOption localMods a[2]! (fuel - 1)) && (← isProvablyNoneOption localMods a[3]! (fuel - 1)) then return true
  if x.isAppOf ``Option.bind && x.getAppNumArgs >= 4 then
    if ← isConstNoneOptionFn localMods x.getAppArgs[3]! then return true
  if x.isAppOf `Option.filter && x.getAppNumArgs >= 3 then
    if ← isConstFalseBoolFn localMods x.getAppArgs[1]! then return true
    if ← isProvablyNoneOption localMods x.getAppArgs[2]! (fuel - 1) then return true
  if x.isAppOf ``List.head? || x.isAppOf ``List.getLast? then
    for arg in x.getAppArgs do
      let isLst ← try pure ((← withTransparency .default (whnf (← inferType arg))).isAppOf ``List) catch _ => pure false
      if isLst then
        if ← isProvablyEmptyList localMods arg (fuel - 1) then return true
  if (x.isAppOf `List.find? || x.isAppOf `Array.find?) && x.getAppNumArgs >= 3 then
    if ← isConstFalseBoolFn localMods x.getAppArgs[1]! then return true
    if x.isAppOf `List.find? then
      if ← isProvablyEmptyList localMods x.getAppArgs[2]! (fuel - 1) then return true
  if x.isAppOf ``Option.map || x.isAppOf ``Option.bind then
    for arg in x.getAppArgs do
      let isOpt ← try pure ((← withTransparency .default (whnf (← inferType arg))).isAppOf ``Option) catch _ => pure false
      if isOpt then
        if ← isProvablyNoneOption localMods arg (fuel - 1) then return true
  return false

/-- T2-20261205-CRIT-4: Return `true` iff type argument `a` is provably empty (NEVER flagging an
unconstrained polymorphic type variable `α : Type`, so `(α : Type) (xs : List α)` has 0 FPs!). -/
partial def isProvablyEmptyTypeArg (localMods : Array Name) (a : Expr) (localCtx : Array Expr := #[])
    (fuel : Nat := 8) : MetaM Bool := do
  if fuel == 0 then return false
  let au := (← withTransparency .default (whnf (← unfoldLocalHead localMods a))).consumeMData
  if ← isProp au then return false
  if au.isFVar then return false
  -- T2-20261205R2-CRIT-3: Handle function/Pi types `(x : dom) → cod x` (`Nat → Empty`, `(n : Nat) → Fin n`, etc.)!
  -- A function type `dom → cod` is provably empty iff `dom` is provably inhabited AND `cod` is provably empty
  -- (generically or at a canonical ground inhabitant of `dom`, e.g. `0 : Nat` -> `Fin 0`), with 0 FP on `Empty → Empty` or `α → Empty`!
  if au.isForall then
    let dom := au.bindingDomain!
    let body := au.bindingBody!
    let domProp ← try isProp dom catch _ => pure false
    let domInhab ←
      if domProp then
        let du ← unfoldLocalHead localMods dom
        pure (du.isConstOf ``True)
      else
        isPlainInhabited localMods dom localCtx
    if domInhab then
      let genEmpty ← try
          withLocalDeclD au.bindingName! dom fun x =>
            isProvablyEmptyTypeArg localMods (body.instantiate1 x) (localCtx.push x) (fuel - 1)
        catch _ => pure false
      if genEmpty then return true
      if body.hasLooseBVars then
        let domW := (← withTransparency .default (whnf (← unfoldLocalHead localMods dom))).consumeMData
        let mut wits : Array Expr := #[]
        if domW.isConstOf ``Nat then wits := #[mkNatLit 0]
        else if domW.isConstOf ``Int then wits := #[mkApp (mkConst ``Int.ofNat) (mkNatLit 0)]
        else if domW.isConstOf ``Bool then wits := #[mkConst ``Bool.false, mkConst ``Bool.true]
        else if domW.isConstOf ``Unit || domW.isConstOf ``PUnit then wits := #[mkConst ``Unit.unit]
        else if domW.isAppOfArity ``Option 1 then
          let lvl ← try getLevel domW.appArg! catch _ => pure Level.zero
          wits := #[mkApp (mkConst ``Option.none [lvl]) domW.appArg!]
        for w in wits do
          let wEmpty ← try
              isProvablyEmptyTypeArg localMods (body.instantiate1 w) localCtx (fuel - 1)
            catch _ => pure false
          if wEmpty then return true
    return false
  if ← isEmptyDataType au localMods then return true
  if au.isAppOf ``Subtype && au.getAppNumArgs >= 2 then
    let dom := au.getAppArgs[0]!
    let pred := au.getAppArgs[1]!
    if ← isProvablyEmptyTypeArg localMods dom localCtx (fuel - 1) then return true
    let subEmpty ← try
        withLocalDeclD `_sub_x dom fun x => do
          let px := (mkApp pred x).headBeta.consumeMData
          let pxu ← unfoldLocalHead localMods px
          if pxu.isConstOf ``False then return true
          tryOmegaProveFalse localMods #[pxu]
      catch _ => pure false
    if subEmpty then return true
  if au.isAppOf ``PLift && au.getAppNumArgs >= 1 then
    let p := (← unfoldLocalHead localMods au.appArg!).consumeMData
    if p.isConstOf ``False then return true
  if au.isAppOf ``ULift && au.getAppNumArgs >= 1 then
    return ← isProvablyEmptyTypeArg localMods au.appArg! localCtx (fuel - 1)
  if au.isAppOf ``Prod && au.getAppNumArgs >= 2 then
    if (← isProvablyEmptyTypeArg localMods au.getAppArgs[0]! localCtx (fuel - 1)) ||
       (← isProvablyEmptyTypeArg localMods au.getAppArgs[1]! localCtx (fuel - 1)) then
      return true
  if (au.isAppOf ``Sum || au.isAppOf ``PSum || au.isAppOf ``Except) && au.getAppNumArgs >= 2 then
    let args := au.getAppArgs
    if (← isProvablyEmptyTypeArg localMods args[0]! localCtx (fuel - 1)) &&
       (← isProvablyEmptyTypeArg localMods args[1]! localCtx (fuel - 1)) then
      return true
  if let .const cn _ := au.getAppFn then
    let env ← getEnv
    if isLocalConst localMods env cn then
      if let some (.inductInfo iv) := env.find? cn then
        if iv.numIndices == 0 then
          let hasFVarTypeArg ← au.getAppArgs.anyM fun arg => do
            let aty ← try withTransparency .default (whnf (← inferType arg)) catch _ => pure (mkSort .zero)
            match aty with
            | .sort lvl => pure (!lvl.isZero && arg.hasFVar)
            | _ => pure false
          if !hasFVarTypeArg && !(← isPlainInhabited localMods au localCtx) && !(← carriesProofStrict localMods au) then
            return true
  return false

/-- T2-20261205-CRIT-4: Detect polymorphic container domains parameterized by a provably empty
element type (`List Empty`, `Array PEmpty`, `Option (Fin 0)`, `Set Empty`, `List {n // n < 0}`). -/
partial def hasEmptyContainerElement (localMods : Array Name) (t : Expr) (localCtx : Array Expr := #[])
    (fuel : Nat := 6) : MetaM Bool := do
  if fuel == 0 then return false
  let w := (← withTransparency .default (whnf (← unfoldLocalHead localMods t))).consumeMData
  if ← isProp w then return false
  if let .const cn _ := w.getAppFn then
    let args := w.getAppArgs
    if (cn == ``Sum || cn == ``PSum || cn == ``Except) && args.size >= 2 then
      return (← isProvablyEmptyTypeArg localMods args[0]! localCtx (fuel - 1)) &&
             (← isProvablyEmptyTypeArg localMods args[1]! localCtx (fuel - 1))
    if cn != ``Eq && cn != ``HEq && args.size >= 1 then
      for arg in args do
        let isTypeArg ← try
            let aty ← withTransparency .default (whnf (← inferType arg))
            match aty with
            | .sort lvl => pure (!lvl.isZero)
            | _ => pure false
          catch _ => pure false
        if isTypeArg then
          if ← isProvablyEmptyTypeArg localMods arg localCtx (fuel - 1) then return true
          if ← hasEmptyContainerElement localMods arg localCtx (fuel - 1) then return true
  return false

/-- T2-20261205-CRIT-4: Inspect `¬ ∃ xs, P xs` (`IMPOSSIBILITY_REFUTATION`) for vacuous/contradictory
premises: empty existential domain, literal `False`/`¬ True`, or a conjunction where dropping any single
conjunct already yields an `omega`-provable contradiction (e.g., `n > 10 ∧ n < 5 ∧ 2 + 2 = 4`). -/
partial def inspectNegatedExistsVacuity (localMods : Array Name) (exExpr : Expr)
    (prior : Array Expr := #[]) (fuel : Nat := 12) : MetaM (Array String) := do
  if fuel == 0 then return #[]
  let eu ← unfoldLocalHead localMods exExpr
  if eu.isAppOf ``Exists then
    if let some res ← withExistsBody localMods eu (fun x inst => do
        let mut fs : Array String := #[]
        let xt ← unfoldLocalHead localMods (← inferType x)
        if !(← isProp xt) then
          if (← isEmptyDataType xt) || !(← isPlainInhabited localMods xt prior) || (← hasEmptyContainerElement localMods xt prior) then
            fs := fs.push "empty_domain_impossibility_refutation"
        let sub ← inspectNegatedExistsVacuity localMods inst (prior.push x) (fuel - 1)
        return fs ++ sub) then
      return res
  let cjs ← collectConjuncts localMods eu
  let mut fs : Array String := #[]
  for c in cjs do
    let cu ← unfoldLocalHead localMods c
    if cu.isConstOf ``False || cu.isConstOf ``Empty || cu.isConstOf ``PEmpty then
      fs := fs.push "contradictory_impossibility_refutation"
    else if let some inner ← asNegation? localMods cu then
      if (← unfoldLocalHead localMods inner).isConstOf ``True then
        fs := fs.push "contradictory_impossibility_refutation"
  if cjs.size >= 2 then
    -- Check syntactic `P ∧ ¬ P` inside the existential conjunction
    for c1 in cjs do
      for c2 in cjs do
        if let some inner ← asNegation? localMods c2 then
          if inner == c1 then
            fs := fs.push "contradictory_impossibility_refutation"
    -- Check if dropping ANY single conjunct STILL yields an `omega`-provable contradiction!
    if fs.isEmpty then
      for i in [0:cjs.size] do
        let sub := cjs.eraseIdx! i
        if ← tryOmegaProveFalse localMods sub then
          fs := fs.push "contradictory_impossibility_refutation"
          break
  return fs

mutual
/-- Helper to inspect a negated target `neg` inside `¬ neg`, `neg → False`, `neg = False`, or `neg ↔ False`
(closes CRITICAL-1 & NEW-CRIT-1: `≠ False`, `¬ (A ∨ B)`, `¬ (P ↔ Q)`, `Nonempty = False`, `Exists = False`!). -/
partial def scanNegatedTarget (localMods : Array Name) (negRaw : Expr) (fuel : Nat)
    (inExists : Bool := false) : MetaM (Array String) := do
  if fuel = 0 then return #["vacuity_scan_fuel_exhausted"]
  let neg ← unfoldLocalHead localMods negRaw
  let mut fs : Array String := #[]
  if isPropBranchingExpr localMods (← getEnv) neg then
    fs := fs.push "conditional_prop_branch_vacuity"
  else if neg.isAppOf ``Exists then
    fs := fs.push "negated_exists_refutation"
    fs := fs ++ (← inspectNegatedExistsVacuity localMods neg)
  else if neg.isAppOfArity ``Nonempty 1 || neg.isAppOfArity ``Inhabited 1 then
    fs := fs ++ (← inspectEmptyDomainRefutation localMods neg.appArg!)
  else if let some inner ← asNegation? localMods neg then
    fs := fs ++ (← scanVacuityFlags localMods inner (fuel - 1) inExists)
  else if neg.isAppOfArity ``And 2 || (← isBundledPropStruct localMods neg 16 true) then
    if !inExists then
      fs := fs.push "negated_conjunction_contrapositive"
    else
      -- G2-1: Inside a genuine mathematical existential (`∃ G, ∃ S, ∀ x ∈ S, ∀ y ∈ S, ¬ (lineGraph G).Adj x y`),
      -- a negated conjunction is normal mathematics unless a conjunct is trivially false, contradictory (`P ∧ ¬ P`),
      -- or redundant via `omega` (`∃ n, ¬ (n < 0 ∧ ¬ (2 + 2 = 5))`).
      let cjs ← collectConjuncts localMods neg
      let mut vacConj := false
      for c in cjs do
        let cu ← unfoldLocalHead localMods c
        if cu.isConstOf ``False || cu.isConstOf ``Empty || cu.isConstOf ``PEmpty then
          vacConj := true
        else if let some inner ← asNegation? localMods cu then
          if (← unfoldLocalHead localMods inner).isConstOf ``True then
            vacConj := true
      if !vacConj && cjs.size >= 2 then
        for c1 in cjs do
          for c2 in cjs do
            if let some inner ← asNegation? localMods c2 then
              if inner == c1 then vacConj := true
        if !vacConj then
          for i in [0:cjs.size] do
            let sub := cjs.eraseIdx! i
            if ← tryOmegaProveFalse localMods sub then
              vacConj := true
              break
      if vacConj then
        fs := fs.push "negated_conjunction_contrapositive"
      else
        for c in cjs do
          fs := fs ++ (← scanVacuityFlags localMods c (fuel - 1) true)
  else if neg.isAppOfArity ``Or 2 then
    -- `¬ (A ∨ B)` is equivalent to `¬ A ∧ ¬ B`: scan BOTH disjuncts as negated targets!
    fs := fs ++ (← scanNegatedTarget localMods neg.appFn!.appArg! (fuel - 1) inExists)
    fs := fs ++ (← scanNegatedTarget localMods neg.appArg! (fuel - 1) inExists)
  else if neg.isAppOfArity ``Iff 2 then
    let rawL := neg.appFn!.appArg!
    let rawR := neg.appArg!
    let l ← unfoldLocalHead localMods rawL
    let r ← unfoldLocalHead localMods rawR
    if l.isForall || r.isForall || (← containsNegOrImp localMods l) || (← containsNegOrImp localMods r) then
      fs := fs.push "vacuity_disguised_in_negated_iff"
    fs := fs ++ (← scanVacuityFlags localMods rawL (fuel - 1) inExists)
    fs := fs ++ (← scanVacuityFlags localMods rawR (fuel - 1) inExists)
  else if let some (l, r) ← asPropEqSides? neg then
    -- Catches `(∀ x : Empty, 0 = 1) ≠ False` and `(n < 0 → n = 999) ≠ False`!
    let lu ← unfoldLocalHead localMods l
    let ru ← unfoldLocalHead localMods r
    if lu.isForall || ru.isForall || (← containsNegOrImp localMods lu) || (← containsNegOrImp localMods ru) then
      fs := fs.push "vacuity_disguised_in_prop_neq"
    fs := fs ++ (← scanVacuityFlags localMods l (fuel - 1) inExists)
    fs := fs ++ (← scanVacuityFlags localMods r (fuel - 1) inExists)
  else if let some (sorts, l, r) := asAnyEqInfo? neg then
    fs := fs ++ (← scanAnyEqVacuity localMods sorts l r (fuel - 1))
  else if neg.isApp then
    fs := fs ++ (← scanPropAppArgVacuity localMods neg (fuel - 1))
  return fs

/-- Sound helper for `collectReturnCtors` (Pass v12 H1): given a structure/product value `s`,
extracts field `fieldIdx` across constructors, `let`, `ite`/`dite`/`cond`, `casesOn`/`recOn`/`rec`,
polymorphic identity/const/comp wrappers, AND local `def`s. Returns `none` whenever `s` may be an
opaque/parameter value whose field is unconstrained (0 false positives!). -/
private partial def extractStructFieldExprs (localMods : Array Name) (structName : Name) (fieldIdx : Nat)
    (s : Expr) (visited : NameSet := {}) (fuel : Nat := 20) : MetaM (Option (Array Expr)) := do
  if fuel = 0 then return none
  let s0 := s.consumeMData.headBeta
  match s0 with
  | .letE _ _ v b _ =>
    return ← extractStructFieldExprs localMods structName fieldIdx (b.instantiate1 v) visited (fuel - 1)
  | .lam _ _ b _ =>
    return ← extractStructFieldExprs localMods structName fieldIdx b visited (fuel - 1)
  | .proj outerStruct outerIdx innerS =>
    if let some innerFields ← extractStructFieldExprs localMods outerStruct outerIdx innerS visited (fuel - 1) then
      let mut out : Array Expr := #[]
      for f in innerFields do
        match ← extractStructFieldExprs localMods structName fieldIdx f visited (fuel - 1) with
        | some fs => out := out ++ fs
        | none => return none
      return some out
    return none
  | _ => pure ()
  let fn := s0.getAppFn.consumeMData
  let args := s0.getAppArgs
  let .const fnName lvls := fn | return none
  let env ← getEnv
  if fnName == ``id && args.size >= 2 then
    let unwrapped := (mkAppN args[1]! (args.extract 2 args.size)).headBeta
    return ← extractStructFieldExprs localMods structName fieldIdx unwrapped visited (fuel - 1)
  if fnName == ``Function.comp && args.size >= 6 then
    let unwrapped := (mkAppN (mkApp args[3]! (mkApp args[4]! args[5]!)) (args.extract 6 args.size)).headBeta
    return ← extractStructFieldExprs localMods structName fieldIdx unwrapped visited (fuel - 1)
  if fnName == ``Function.const && args.size >= 4 then
    let unwrapped := (mkAppN args[2]! (args.extract 4 args.size)).headBeta
    return ← extractStructFieldExprs localMods structName fieldIdx unwrapped visited (fuel - 1)
  -- Named structure projection fn on `s` itself (`(mkNested n).1.2`)
  if let some pinfo := env.getProjectionFnInfo? fnName then
    if args.size > pinfo.numParams then
      if let some (.ctorInfo cv) := env.find? pinfo.ctorName then
        if let some innerFields ← extractStructFieldExprs localMods cv.induct pinfo.i args[pinfo.numParams]! visited (fuel - 1) then
          let extra := args.extract (pinfo.numParams + 1) args.size
          let mut out : Array Expr := #[]
          for f in innerFields do
            let fApp := (mkAppN f extra).headBeta
            match ← extractStructFieldExprs localMods structName fieldIdx fApp visited (fuel - 1) with
            | some fs => out := out ++ fs
            | none => return none
          return some out
        return none
  -- Direct constructor of `structName` (e.g. `Prod.mk a b`, user `Pair.mk c v`)
  if let some (.ctorInfo cv) := env.find? fnName then
    if cv.induct == structName then
      let fPos := cv.numParams + fieldIdx
      if fPos < args.size then
        return some #[args[fPos]!]
      return none
  if (fnName == ``ite || fnName == ``dite) && args.size >= 5 then
    let r1 ← extractStructFieldExprs localMods structName fieldIdx args[3]! visited (fuel - 1)
    let r2 ← extractStructFieldExprs localMods structName fieldIdx args[4]! visited (fuel - 1)
    return match r1, r2 with | some a, some b => some (a ++ b) | _, _ => none
  if fnName == ``cond && args.size >= 4 then
    let r1 ← extractStructFieldExprs localMods structName fieldIdx args[2]! visited (fuel - 1)
    let r2 ← extractStructFieldExprs localMods structName fieldIdx args[3]! visited (fuel - 1)
    return match r1, r2 with | some a, some b => some (a ++ b) | _, _ => none
  if let .str pref suf := fnName then
    if suf == "casesOn" || suf == "recOn" || suf == "rec" then
      if let some (.inductInfo jv) := env.find? pref then
        let (mStart, mEnd) :=
          if suf == "rec" then
            (jv.numParams + 1, jv.numParams + 1 + jv.ctors.length)
          else
            (jv.numParams + 1 + jv.numIndices + 1, jv.numParams + 1 + jv.numIndices + 1 + jv.ctors.length)
        if args.size >= mEnd && jv.ctors.length > 0 then
          let mut out : Array Expr := #[]
          for i in [mStart:mEnd] do
            match ← extractStructFieldExprs localMods structName fieldIdx args[i]! visited (fuel - 1) with
            | some a => out := out ++ a
            | none => return none
          return some out
  if isLocalConst localMods env fnName then
    if visited.contains fnName then
      return some #[]
    if let some (.defnInfo dv) := env.find? fnName then
      let body := dv.value.instantiateLevelParams dv.levelParams lvls
      let applied := (mkAppN body args).headBeta
      return ← extractStructFieldExprs localMods structName fieldIdx applied (visited.insert fnName) (fuel - 1)
  return none

/-- Extract concrete element expressions from a `List` expression (`List.nil`, `List.cons`, `List.replicate`,
`List.append`/`++`, `List.reverse`, `List.tail`, `List.drop`, `List.take`, `ite`/`dite`/`cond`, local defs).
Returns `none` whenever a free/unknown list variable is encountered (Pass v13 V13-1 — 0 FPs on free lists!). -/
private partial def extractListElemExprs (localMods : Array Name) (e : Expr)
    (visited : NameSet := {}) (fuel : Nat := 16) : MetaM (Option (Array Expr)) := do
  if fuel = 0 then return none
  let e0 := e.consumeMData.headBeta
  match e0 with
  | .letE _ _ v b _ =>
    return ← extractListElemExprs localMods (b.instantiate1 v) visited (fuel - 1)
  | _ => pure ()
  let fn := e0.getAppFn.consumeMData
  let args := e0.getAppArgs
  let .const fnName lvls := fn | return none
  if fnName == ``List.nil then
    return some #[]
  if fnName == ``List.cons && args.size >= 3 then
    if let some rest ← extractListElemExprs localMods args[2]! visited (fuel - 1) then
      return some (#[args[1]!] ++ rest)
    return none
  if fnName == ``List.replicate && args.size >= 3 then
    return some #[args[2]!]
  if (fnName == ``List.reverse || fnName == ``List.tail) && args.size >= 2 then
    return ← extractListElemExprs localMods args[1]! visited (fuel - 1)
  if (fnName == ``List.drop || fnName == ``List.take) && args.size >= 3 then
    return ← extractListElemExprs localMods args[2]! visited (fuel - 1)
  let appPair? : Option (Expr × Expr) :=
    if fnName == ``List.append && args.size >= 3 then some (args[1]!, args[2]!)
    else if fnName == ``HAppend.hAppend && args.size >= 6 then some (args[4]!, args[5]!)
    else if fnName == ``Append.append && args.size >= 4 then some (args[2]!, args[3]!)
    else none
  if let some (xs, ys) := appPair? then
    if let (some rx, some ry) := (← extractListElemExprs localMods xs visited (fuel - 1),
                                  ← extractListElemExprs localMods ys visited (fuel - 1)) then
      return some (rx ++ ry)
    return none
  if (fnName == ``ite || fnName == ``dite) && args.size >= 5 then
    if let (some r1, some r2) := (← extractListElemExprs localMods args[3]! visited (fuel - 1),
                                  ← extractListElemExprs localMods args[4]! visited (fuel - 1)) then
      return some (r1 ++ r2)
    return none
  if fnName == ``cond && args.size >= 4 then
    if let (some r1, some r2) := (← extractListElemExprs localMods args[2]! visited (fuel - 1),
                                  ← extractListElemExprs localMods args[3]! visited (fuel - 1)) then
      return some (r1 ++ r2)
    return none
  let env ← getEnv
  if isLocalConst localMods env fnName then
    if visited.contains fnName then return some #[]
    if let some (.defnInfo dv) := env.find? fnName then
      let body := dv.value.instantiateLevelParams dv.levelParams lvls
      return ← extractListElemExprs localMods (mkAppN body args).headBeta (visited.insert fnName) (fuel - 1)
  return none

/-- Sound lower bound on the length of a `List` expression (Pass v15 S1-2: 0 FPs on unknown/empty lists!). -/
private partial def minListLenExpr (localMods : Array Name) (le : Expr) (fuel : Nat := 12) : MetaM Nat := do
  if fuel = 0 then return 0
  let lu := (← unfoldLocalHead localMods le).consumeMData
  if lu.isAppOf ``List.nil || lu.isConstOf ``List.nil then return 0
  if lu.isAppOf ``List.cons && lu.getAppNumArgs >= 3 then
    return 1 + (← minListLenExpr localMods lu.getAppArgs[2]! (fuel - 1))
  if lu.isAppOf `List.concat && lu.getAppNumArgs >= 3 then
    return 1 + (← minListLenExpr localMods lu.getAppArgs[1]! (fuel - 1))
  if lu.isAppOf ``List.replicate && lu.getAppNumArgs >= 3 then
    let kU := (← unfoldLocalHead localMods lu.getAppArgs[1]!).consumeMData
    match kU with
    | .lit (.natVal v) => return v
    | _ =>
      if kU.isAppOf ``OfNat.ofNat && kU.getAppNumArgs >= 2 then
        match kU.getAppArgs[1]!.consumeMData with | .lit (.natVal v) => return v | _ => pure ()
      if ← isPositiveNatOrIntExpr localMods kU then return 1
      return 0
  if lu.isAppOf ``List.range && lu.getAppNumArgs >= 1 then
    if ← isPositiveNatOrIntExpr localMods lu.getAppArgs[0]! then return 1
    return 0
  if lu.isAppOf ``List.range' && lu.getAppNumArgs >= 2 then
    if ← isPositiveNatOrIntExpr localMods lu.getAppArgs[1]! then return 1
    return 0
  if (lu.isAppOf ``List.map || lu.isAppOf ``List.mapTR) && lu.getAppNumArgs >= 4 then
    return ← minListLenExpr localMods lu.getAppArgs[3]! (fuel - 1)
  if lu.isAppOf ``List.reverse && lu.getAppNumArgs >= 2 then
    return ← minListLenExpr localMods lu.getAppArgs[1]! (fuel - 1)
  if lu.isAppOf ``List.append && lu.getAppNumArgs >= 3 then
    return (← minListLenExpr localMods lu.getAppArgs[1]! (fuel - 1)) + (← minListLenExpr localMods lu.getAppArgs[2]! (fuel - 1))
  if lu.isAppOf ``HAppend.hAppend && lu.getAppNumArgs >= 6 then
    return (← minListLenExpr localMods lu.getAppArgs[4]! (fuel - 1)) + (← minListLenExpr localMods lu.getAppArgs[5]! (fuel - 1))
  if lu.isAppOf ``Array.toList && lu.getAppNumArgs >= 2 then
    if ← isNonEmptyArrayExpr localMods lu.getAppArgs[1]! (fuel - 1) then return 1
    return 0
  if (lu.isAppOf ``ite || lu.isAppOf ``dite) && lu.getAppNumArgs >= 5 then
    return min (← minListLenExpr localMods lu.getAppArgs[3]! (fuel - 1)) (← minListLenExpr localMods lu.getAppArgs[4]! (fuel - 1))
  if lu.isAppOf ``cond && lu.getAppNumArgs >= 4 then
    return min (← minListLenExpr localMods lu.getAppArgs[2]! (fuel - 1)) (← minListLenExpr localMods lu.getAppArgs[3]! (fuel - 1))
  return 0

/-- Sound check that `idx : Nat` is unconditionally `< bound` (catches `n % 2 < 2`, `n &&& 1 < 2`, `min n 1 < 2`,
`Fin.val` for `Fin k` with `k <= bound`, etc. — closes Pass v15 S1-2 with ZERO false positives!). -/
private partial def isNatExprLtConst (localMods : Array Name) (idx : Expr) (bound : Nat) (fuel : Nat := 8) : MetaM Bool := do
  if fuel = 0 || bound == 0 then return false
  let x := (← unfoldLocalHead localMods idx).consumeMData
  let getSmallNat (e : Expr) : MetaM (Option Nat) := do
    let eu := (← unfoldLocalHead localMods e).consumeMData
    match eu with
    | .lit (.natVal v) => return some v
    | _ =>
      if eu.isConstOf ``Nat.zero || eu.isConstOf ``Zero.zero || eu.isAppOf ``Zero.zero then return some 0
      if eu.isAppOf ``OfNat.ofNat && eu.getAppNumArgs >= 2 then
        match eu.getAppArgs[1]!.consumeMData with | .lit (.natVal v) => return some v | _ => return none
      return none
  if let some v ← getSmallNat x then
    return v < bound
  let modP? : Option (Expr × Expr) :=
    if x.isAppOf ``HMod.hMod && x.getAppNumArgs >= 6 then let a := x.getAppArgs; some (a[4]!, a[5]!)
    else if x.isAppOf ``Mod.mod && x.getAppNumArgs >= 4 then let a := x.getAppArgs; some (a[2]!, a[3]!)
    else if x.isAppOf ``Nat.mod && x.getAppNumArgs >= 2 then let a := x.getAppArgs; some (a[0]!, a[1]!)
    else none
  if let some (_, mExpr) := modP? then
    if let some mv ← getSmallNat mExpr then
      if mv >= 1 && mv <= bound then return true
  let andP? : Option (Expr × Expr) :=
    if x.isAppOf ``HAnd.hAnd && x.getAppNumArgs >= 6 then let a := x.getAppArgs; some (a[4]!, a[5]!)
    else if x.isAppOf ``AndOp.and && x.getAppNumArgs >= 4 then let a := x.getAppArgs; some (a[2]!, a[3]!)
    else if x.isAppOf ``Nat.land && x.getAppNumArgs >= 2 then let a := x.getAppArgs; some (a[0]!, a[1]!)
    else none
  if let some (a, b) := andP? then
    if let some av ← getSmallNat a then
      if av < bound then return true
    if let some bv ← getSmallNat b then
      if bv < bound then return true
  let minP? : Option (Expr × Expr) :=
    if x.isAppOf ``Min.min && x.getAppNumArgs >= 4 then let a := x.getAppArgs; some (a[2]!, a[3]!)
    else if x.isAppOf ``Nat.min && x.getAppNumArgs >= 2 then let a := x.getAppArgs; some (a[0]!, a[1]!)
    else none
  if let some (a, b) := minP? then
    if (← isNatExprLtConst localMods a bound (fuel - 1)) || (← isNatExprLtConst localMods b bound (fuel - 1)) then
      return true
  if x.isAppOf ``Fin.val && x.getAppNumArgs >= 2 then
    if let some kv ← getSmallNat x.getAppArgs[0]! then
      if kv >= 1 && kv <= bound then return true
  if x.isAppOf ``BitVec.toNat && x.getAppNumArgs >= 2 then
    if let some wv ← getSmallNat x.getAppArgs[0]! then
      if wv <= 16 && (1 <<< wv) <= bound then return true
  if ← isZeroValueExpr localMods x then return true
  if let some ub ← natUpperBoundTop? localMods x then
    if ub < bound then return true
  return false

/-- Sound abstract return-constructor analysis for a scrutinee `e` of inductive type `indName` (with `ctors`):
returns `some S` ONLY when every execution path of `e` provably evaluates to a constructor in `S ⊆ ctors`,
and `none` whenever an unknown/external/parameter value may be returned (closes Pass v11 HIGH-1 `tagOf` AND
Pass v12 H1 `.proj`/`Prod.fst`/`id`/`Option.map`/`List.map` with 0 FPs!). -/
partial def collectReturnCtors (localMods : Array Name) (indName : Name) (ctors : List Name)
    (e : Expr) (visited : NameSet := {}) (fuel : Nat := 24) : MetaM (Option NameSet) := do
  if fuel = 0 then return none
  let unionOpt (acc : Option NameSet) (nxt : Option NameSet) : Option NameSet :=
    match acc, nxt with
    | some s1, some s2 => some (s2.foldl (fun a n => a.insert n) s1)
    | _, _ => none
  let e0 := e.consumeMData.headBeta
  match e0 with
  | .letE _ _ v b _ =>
    return ← collectReturnCtors localMods indName ctors (b.instantiate1 v) visited (fuel - 1)
  | .lam _ _ b _ =>
    return ← collectReturnCtors localMods indName ctors b visited (fuel - 1)
  | .proj structName idx s =>
    if let some fields ← extractStructFieldExprs localMods structName idx s visited (fuel - 1) then
      let mut acc : Option NameSet := some {}
      for f in fields do
        acc := unionOpt acc (← collectReturnCtors localMods indName ctors f visited (fuel - 1))
        if acc.isNone then break
      return acc
    return none
  | _ => pure ()
  let fn := e0.getAppFn.consumeMData
  let args := e0.getAppArgs
  let .const fnName lvls := fn | return none
  if ctors.contains fnName then
    return some (NameSet.empty.insert fnName)
  -- Pass v12 H1: Polymorphic wrappers (`id`, `Function.comp`, `Function.const`)
  if fnName == ``id && args.size >= 2 then
    let unwrapped := (mkAppN args[1]! (args.extract 2 args.size)).headBeta
    return ← collectReturnCtors localMods indName ctors unwrapped visited (fuel - 1)
  if fnName == ``Function.comp && args.size >= 6 then
    let unwrapped := (mkAppN (mkApp args[3]! (mkApp args[4]! args[5]!)) (args.extract 6 args.size)).headBeta
    return ← collectReturnCtors localMods indName ctors unwrapped visited (fuel - 1)
  if fnName == ``Function.const && args.size >= 4 then
    let unwrapped := (mkAppN args[2]! (args.extract 4 args.size)).headBeta
    return ← collectReturnCtors localMods indName ctors unwrapped visited (fuel - 1)
  -- Pass v12 H1 + Pass v15 S1-2: Constructor-preserving `Option`/`List`/`Sum` mappers & container constructors
  if indName == ``Option then
    if fnName == ``Option.map && args.size >= 4 then
      return ← collectReturnCtors localMods indName ctors args[3]! visited (fuel - 1)
    if fnName == ``Functor.map && args.size >= 6 then
      return ← collectReturnCtors localMods indName ctors args[5]! visited (fuel - 1)
    if (fnName == ``List.head? || fnName == ``List.getLast?) && args.size >= 2 then
      if (← minListLenExpr localMods args[1]!) > 0 then
        return some (NameSet.empty.insert ``Option.some)
      if ← isProvablyEmptyList localMods args[1]! then
        return some (NameSet.empty.insert ``Option.none)
    -- Pass v17 S1-HIGH-2: `List.find?`/`Array.find?` with constant-`false` predicate (or empty list) is provably `Option.none`!
    if (fnName == `List.find? || fnName == `Array.find?) && args.size >= 3 then
      if ← isProvablyNoneOption localMods e0 then
        return some (NameSet.empty.insert ``Option.none)
    -- Pass v17 S1-HIGH-2: Properly handle `List.getElem?`, `Array.getElem?`, AND 7-arg `GetElem?.getElem?` (`(arr.push n)[0]?`!)
    let getElemPair? : Option (Expr × Expr) :=
      if (fnName == `List.getElem? || fnName == `Array.getElem?) && args.size >= 3 then
        some (args[1]!, args[2]!)
      else if fnName == `GetElem?.getElem? && args.size >= 7 then
        some (args[5]!, args[6]!)
      else if fnName == `GetElem?.getElem? && args.size >= 3 then
        some (args[1]!, args[2]!)
      else none
    if let some (coll, idx) := getElemPair? then
      let minLen ← minListLenExpr localMods coll
      if minLen > 0 && (← isNatExprLtConst localMods idx minLen) then
        return some (NameSet.empty.insert ``Option.some)
      let collU := (← unfoldLocalHead localMods coll).consumeMData
      let minArrSz : Nat ← do
        if collU.isAppOf ``Array.push && collU.getAppNumArgs >= 3 then
          let rec pushDepth (ae : Expr) (pf : Nat := 8) : MetaM Nat := do
            if pf == 0 then return 0
            let au := (← unfoldLocalHead localMods ae).consumeMData
            if au.isAppOf ``Array.push && au.getAppNumArgs >= 3 then
              return 1 + (← pushDepth au.getAppArgs[1]! (pf - 1))
            if (au.isAppOf ``Array.mk || au.isAppOf ``List.toArray) && au.getAppNumArgs >= 2 then
              return ← minListLenExpr localMods au.getAppArgs[1]!
            if (au.isAppOf ``Array.replicate || au.isAppOf `Array.mkArray) && au.getAppNumArgs >= 3 then
              return ← natConstLowerBoundTop localMods au.getAppArgs[1]! 6
            return 0
          pushDepth collU
        else if (collU.isAppOf ``Array.mk || collU.isAppOf ``List.toArray) && collU.getAppNumArgs >= 2 then
          minListLenExpr localMods collU.getAppArgs[1]!
        else if (collU.isAppOf ``Array.replicate || collU.isAppOf `Array.mkArray) && collU.getAppNumArgs >= 3 then
          natConstLowerBoundTop localMods collU.getAppArgs[1]! 6
        else if ← isNonEmptyArrayExpr localMods collU then
          pure 1
        else pure 0
      if minArrSz > 0 && (← isNatExprLtConst localMods idx minArrSz) then
        return some (NameSet.empty.insert ``Option.some)
    if ← isProvablyNoneOption localMods e0 then
      return some (NameSet.empty.insert ``Option.none)
    if fnName == ``Option.bind && args.size >= 4 then
      if let some optCtors ← collectReturnCtors localMods ``Option [``Option.none, ``Option.some] args[2]! visited (fuel - 1) then
        if !optCtors.contains ``Option.some then
          return some optCtors
        let mut acc : Option NameSet := if optCtors.contains ``Option.none then some (NameSet.empty.insert ``Option.none) else some {}
        acc := unionOpt acc (← collectReturnCtors localMods ``Option ctors args[3]! visited (fuel - 1))
        return acc
  if indName == ``List then
    if ← isProvablyEmptyList localMods e0 then
      return some (NameSet.empty.insert ``List.nil)
    if fnName == `List.concat && args.size >= 3 then
      return some (NameSet.empty.insert ``List.cons)
    if fnName == ``Array.toList && args.size >= 2 then
      if ← isNonEmptyArrayExpr localMods args[1]! then
        return some (NameSet.empty.insert ``List.cons)
    if (fnName == ``List.map || fnName == ``List.mapTR) && args.size >= 4 then
      return ← collectReturnCtors localMods indName ctors args[3]! visited (fuel - 1)
    if fnName == ``Functor.map && args.size >= 6 then
      return ← collectReturnCtors localMods indName ctors args[5]! visited (fuel - 1)
    if fnName == ``List.reverse && args.size >= 2 then
      return ← collectReturnCtors localMods indName ctors args[1]! visited (fuel - 1)
    -- Pass v14 S1-F2: `List.replicate k _`, `List.range k`, `List.range' _ k _` return `List.cons` when `k > 0` and `List.nil` when `k = 0`!
    if fnName == ``List.replicate && args.size >= 3 then
      if ← isPositiveNatOrIntExpr localMods args[1]! then
        return some (NameSet.empty.insert ``List.cons)
      if ← isZeroValueExpr localMods args[1]! then
        return some (NameSet.empty.insert ``List.nil)
    if fnName == ``List.range && args.size >= 1 then
      if ← isPositiveNatOrIntExpr localMods args[0]! then
        return some (NameSet.empty.insert ``List.cons)
      if ← isZeroValueExpr localMods args[0]! then
        return some (NameSet.empty.insert ``List.nil)
    if fnName == ``List.range' && args.size >= 2 then
      if ← isPositiveNatOrIntExpr localMods args[1]! then
        return some (NameSet.empty.insert ``List.cons)
      if ← isZeroValueExpr localMods args[1]! then
        return some (NameSet.empty.insert ``List.nil)
    let appPair? : Option (Expr × Expr) :=
      if fnName == ``List.append && args.size >= 3 then some (args[1]!, args[2]!)
      else if fnName == ``HAppend.hAppend && args.size >= 6 then some (args[4]!, args[5]!)
      else if fnName == ``Append.append && args.size >= 4 then some (args[2]!, args[3]!)
      else none
    if let some (xs, ys) := appPair? then
      let rx ← collectReturnCtors localMods ``List ctors xs visited (fuel - 1)
      let ry ← collectReturnCtors localMods ``List ctors ys visited (fuel - 1)
      let isAlwaysCons (r : Option NameSet) : Bool := match r with
        | some s => s.contains ``List.cons && !s.contains ``List.nil
        | none => false
      let isAlwaysNil (r : Option NameSet) : Bool := match r with
        | some s => s.contains ``List.nil && !s.contains ``List.cons
        | none => false
      if isAlwaysCons rx || isAlwaysCons ry then
        return some (NameSet.empty.insert ``List.cons)
      if isAlwaysNil rx && isAlwaysNil ry then
        return some (NameSet.empty.insert ``List.nil)
  if indName == ``Sum then
    if fnName == ``Sum.map && args.size >= 7 then
      return ← collectReturnCtors localMods indName ctors args[6]! visited (fuel - 1)
    if fnName == ``Sum.swap && args.size >= 3 then
      if let some inner ← collectReturnCtors localMods ``Sum [``Sum.inl, ``Sum.inr] args[2]! visited (fuel - 1) then
        let mut flipped : NameSet := {}
        if inner.contains ``Sum.inl then flipped := flipped.insert ``Sum.inr
        if inner.contains ``Sum.inr then flipped := flipped.insert ``Sum.inl
        return some flipped
  if indName == ``Bool then
    if fnName == ``Bool.not && args.size >= 1 then
      if let some inner ← collectReturnCtors localMods ``Bool [``Bool.false, ``Bool.true] args[0]! visited (fuel - 1) then
        let mut flipped : NameSet := {}
        if inner.contains ``Bool.false then flipped := flipped.insert ``Bool.true
        if inner.contains ``Bool.true then flipped := flipped.insert ``Bool.false
        return some flipped
  if indName == ``Option then
    let orElsePair? : Option (Expr × Expr) :=
      if fnName == ``Option.orElse && args.size >= 3 then some (args[1]!, args[2]!)
      else if fnName == ``HOrElse.hOrElse && args.size >= 6 then some (args[4]!, args[5]!)
      else if fnName == ``OrElse.orElse && args.size >= 4 then some (args[2]!, args[3]!)
      else none
    if let some (o1, o2) := orElsePair? then
      if let some r1 ← collectReturnCtors localMods ``Option ctors o1 visited (fuel - 1) then
        if !r1.contains ``Option.none then
          return some r1
        let o2Body := match o2.consumeMData with | .lam _ _ b _ => b | _ => mkApp o2 (mkConst ``Unit.unit)
        let r2 ← collectReturnCtors localMods ``Option ctors o2Body visited (fuel - 1)
        if !r1.contains ``Option.some then
          return r2
        return unionOpt (some (NameSet.empty.insert ``Option.some)) r2
  if indName == ``Nat then
    if ← isPositiveNatOrIntExpr localMods e0 then
      return some (NameSet.empty.insert ``Nat.succ)
    if ← isZeroValueExpr localMods e0 then
      return some (NameSet.empty.insert ``Nat.zero)
  -- Pass v13 V13-1 + Pass v14 S1-F2 + Pass v15 S1-2: Element-extraction wrappers (`List.getD`, `List.headD`, `List.getLastD`, `Option.getD`)
  -- When index `i < minLen` (constant OR symbolic like `n % 2 < 2`!) or list has `minLen > 0`, the default fallback is UNREACHABLE!
  if fnName == ``List.getD && args.size >= 4 then
    if let some elems ← extractListElemExprs localMods args[1]! visited (fuel - 1) then
      let minLen ← minListLenExpr localMods args[1]!
      let idxU := (← unfoldLocalHead localMods args[2]!).consumeMData
      let idxOpt : Option Nat :=
        match idxU with
        | .lit (.natVal v) => some v
        | _ =>
          if idxU.isConstOf ``Nat.zero || idxU.isConstOf ``Zero.zero || idxU.isAppOf ``Zero.zero then some 0
          else if idxU.isAppOf ``OfNat.ofNat && idxU.getAppNumArgs >= 2 then
            match idxU.getAppArgs[1]!.consumeMData with | .lit (.natVal v) => some v | _ => none
          else none
      if let some idx := idxOpt then
        if hIdx : idx < minLen ∧ idx < elems.size then
          return ← collectReturnCtors localMods indName ctors elems[idx] visited (fuel - 1)
      let inBounds ← if minLen > 0 then isNatExprLtConst localMods args[2]! minLen else pure false
      let pool := if inBounds then elems else elems.push args[3]!
      let mut acc : Option NameSet := some {}
      for el in pool do
        acc := unionOpt acc (← collectReturnCtors localMods indName ctors el visited (fuel - 1))
        if acc.isNone then break
      return acc
  if (fnName == ``List.headD || fnName == ``List.getLastD) && args.size >= 3 then
    if let some elems ← extractListElemExprs localMods args[1]! visited (fuel - 1) then
      let minLen ← minListLenExpr localMods args[1]!
      if hNe : 0 < minLen ∧ 0 < elems.size then
        let targetEl := if fnName == ``List.headD then elems[0] else elems[elems.size - 1]
        return ← collectReturnCtors localMods indName ctors targetEl visited (fuel - 1)
      else
        let mut acc : Option NameSet := some {}
        for el in elems.push args[2]! do
          acc := unionOpt acc (← collectReturnCtors localMods indName ctors el visited (fuel - 1))
          if acc.isNone then break
        return acc
  if fnName == ``Option.getD && args.size >= 3 then
    let optE := (← unfoldLocalHead localMods args[1]!).consumeMData
    let optW := (← withTransparency .default (whnf optE)).consumeMData
    if optW.isAppOf ``Option.some && optW.getAppNumArgs >= 2 then
      return ← collectReturnCtors localMods indName ctors optW.getAppArgs[1]! visited (fuel - 1)
    if optW.isAppOf ``Option.none then
      return ← collectReturnCtors localMods indName ctors args[2]! visited (fuel - 1)
    if (optE.isAppOf ``List.head? || optE.isAppOf ``List.getLast?) && optE.getAppNumArgs >= 2 then
      if let some elems ← extractListElemExprs localMods optE.getAppArgs[1]! visited (fuel - 1) then
        let minLen ← minListLenExpr localMods optE.getAppArgs[1]!
        let pool := if minLen > 0 then elems else elems.push args[2]!
        let mut acc : Option NameSet := some {}
        for el in pool do
          acc := unionOpt acc (← collectReturnCtors localMods indName ctors el visited (fuel - 1))
          if acc.isNone then break
        return acc
    if (optE.isAppOf `List.getElem? || optE.isAppOf `GetElem?.getElem?) && optE.getAppNumArgs >= 3 then
      if let some elems ← extractListElemExprs localMods optE.getAppArgs[1]! visited (fuel - 1) then
        let minLen ← minListLenExpr localMods optE.getAppArgs[1]!
        let inBounds ← if minLen > 0 then isNatExprLtConst localMods optE.getAppArgs[2]! minLen else pure false
        let pool := if inBounds then elems else elems.push args[2]!
        let mut acc : Option NameSet := some {}
        for el in pool do
          acc := unionOpt acc (← collectReturnCtors localMods indName ctors el visited (fuel - 1))
          if acc.isNone then break
        return acc
  if (fnName == ``ite || fnName == ``dite) && args.size >= 5 then
    let r1 ← collectReturnCtors localMods indName ctors args[3]! visited (fuel - 1)
    let r2 ← collectReturnCtors localMods indName ctors args[4]! visited (fuel - 1)
    return unionOpt r1 r2
  if fnName == ``cond && args.size >= 4 then
    let r1 ← collectReturnCtors localMods indName ctors args[2]! visited (fuel - 1)
    let r2 ← collectReturnCtors localMods indName ctors args[3]! visited (fuel - 1)
    return unionOpt r1 r2
  let env ← getEnv
  -- Pass v12 H1: Named structure projections (`Prod.fst`, `Prod.snd`, `Subtype.val`, user `structure` projections!)
  if let some pinfo := env.getProjectionFnInfo? fnName then
    if args.size > pinfo.numParams then
      if let some (.ctorInfo cv) := env.find? pinfo.ctorName then
        if let some fields ← extractStructFieldExprs localMods cv.induct pinfo.i args[pinfo.numParams]! visited (fuel - 1) then
          let extra := args.extract (pinfo.numParams + 1) args.size
          let mut acc : Option NameSet := some {}
          for f in fields do
            let fApp := (mkAppN f extra).headBeta
            acc := unionOpt acc (← collectReturnCtors localMods indName ctors fApp visited (fuel - 1))
            if acc.isNone then break
          return acc
        return none
  -- Generic `J.casesOn` / `J.recOn` / `J.rec` branch union
  if let .str pref suf := fnName then
    if suf == "casesOn" || suf == "recOn" || suf == "rec" then
      if let some (.inductInfo jv) := env.find? pref then
        let (mStart, mEnd) :=
          if suf == "rec" then
            (jv.numParams + 1, jv.numParams + 1 + jv.ctors.length)
          else
            (jv.numParams + 1 + jv.numIndices + 1, jv.numParams + 1 + jv.numIndices + 1 + jv.ctors.length)
        if args.size >= mEnd && jv.ctors.length > 0 then
          let mut acc : Option NameSet := some {}
          for i in [mStart:mEnd] do
            let ri ← collectReturnCtors localMods indName ctors args[i]! visited (fuel - 1)
            acc := unionOpt acc ri
            if acc.isNone then break
          return acc
  -- Unfold local `def`s (including compiler-generated `*.match_*` helpers!)
  if isLocalConst localMods env fnName then
    if visited.contains fnName then
      return some {}
    if let some (.defnInfo dv) := env.find? fnName then
      let body := (dv.value.instantiateLevelParams dv.levelParams lvls)
      let applied := (mkAppN body args).headBeta
      return ← collectReturnCtors localMods indName ctors applied (visited.insert fnName) (fuel - 1)
  return none

/-- Wave 1 CRITICAL-1 + Round-3 NEW-HIGH-1: Ground-truth matcher lookup returning exact `MatcherInfo`
from `Lean.Meta.getMatcherInfoCore?` or `.olean` `Lean.Meta.Match.Extension.extension` (`gVerifiedLocalMatchersRef`). -/
partial def getVerifiedMatcherInfo? (localMods : Array Name) (env : Environment) (fn : Name) : MetaM (Option Lean.Meta.Match.MatcherInfo) := do
  if let some mi := Lean.Meta.getMatcherInfoCore? env fn then
    return some mi
  if isLocalConst localMods env fn then
    let vm ← gVerifiedLocalMatchersRef.get
    return vm.find? fn
  return none

/-- Count leading `forallE` binders on the `argIdx`-th parameter of a constant's type (bounded fallback for
external stdlib matchers under `loadExts := false` where `MatcherInfo` is unloaded). -/
partial def countParamLeadingForalls (env : Environment) (fn : Name) (argIdx : Nat) : Nat :=
  let rec countForalls : Expr → Nat
    | .forallE _ _ b _ => 1 + countForalls b
    | .mdata _ e' => countForalls e'
    | _ => 0
  let rec nthParam (e : Expr) (k : Nat) : Option Expr :=
    match e.consumeMData with
    | .forallE _ d b _ => if k == 0 then some d else nthParam b (k - 1)
    | _ => none
  match env.find? fn with
  | some ci =>
    match nthParam ci.type argIdx with
    | some dom => countForalls dom
    | none => 0
  | none => 0

/-- Wave 1 CRITICAL-1 (Round-2 Ground-Truth Fix): Verify genuine Lean 4 compiler-synthesized matchers
EXCLUSIVELY via Lean's own `Lean.Meta.Match.Extension.extension` `.olean` entries (`gVerifiedLocalMatchersRef`)
or `Lean.Meta.isMatcherCore` for EVERY local declaration — ZERO name/shape heuristics for untrusted local defs!
For trusted external stdlib/Mathlib constants (`!isLocalConst`), fall back to final-component `match_<digits>`
under `loadExts := false`. -/
partial def isVerifiedCompilerMatcher (localMods : Array Name) (env : Environment) (fn : Name) : MetaM Bool := do
  if (← getVerifiedMatcherInfo? localMods env fn).isSome then
    return true
  if isLocalConst localMods env fn then
    return false
  let lastComp := match fn with
    | .str _ s => s
    | _ => fn.toString
  return lastComp.startsWith "match_" &&
    match lastComp.toList.drop 6 with
    | c :: rest => c.isDigit && rest.all (fun ch => ch.isDigit || ch == '_')
    | [] => false

/-- Round-4/5 R4-HIGH-1 & R5-HIGH-1: Compute the EXACT leading-binder bound allowed to skip `Prop`
binders for argument `argIdx` of an eliminator/matcher (`dite`, `Decidable.*`, verified compiler
matcher, or inductive `casesOn`/`recOn`/`rec`/`ndrec`/`ndrecOn` motive & constructor arms).
Over-applied arguments and extra user binders beyond declared arm arity ALWAYS receive `none` /
exact `k`, with zero FPs on `Eq.rec`/`Subtype.casesOn`/`Fin.casesOn`. -/
partial def getElimArmBound? (localMods : Array Name) (env : Environment) (appExpr : Expr) (argIdx : Nat) : MetaM (Option Nat) := do
  if appExpr.isAppOf ``dite || appExpr.isAppOf ``Decidable.byCases then
    return if argIdx == 3 || argIdx == 4 then some 1 else none
  if appExpr.isAppOf ``Decidable.casesOn || appExpr.isAppOf ``Decidable.recOn then
    return if argIdx == 3 then some 2 else none
  if appExpr.isAppOf ``Decidable.rec then
    return if argIdx == 2 then some 2 else none
  let .const fnName _ := appExpr.getAppFn.consumeMData | return none
  if let some mi ← getVerifiedMatcherInfo? localMods env fnName then
    let firstAlt := mi.getFirstAltPos
    let altPs := mi.altNumParams
    if argIdx >= firstAlt && argIdx - firstAlt < altPs.size then
      return some altPs[argIdx - firstAlt]!
    return none
  if !isLocalConst localMods env fnName && (← isVerifiedCompilerMatcher localMods env fnName) then
    let k := countParamLeadingForalls env fnName argIdx
    return if k > 0 then some k else none
  if let .str pref suf := fnName then
    if suf == "casesOn" || suf == "recOn" || suf == "rec" || suf == "ndrec" || suf == "ndrecOn" then
      if let some (.inductInfo iv) := env.find? pref then
        let motiveIdx := iv.numParams
        let altStart :=
          if suf == "rec" || suf == "ndrec" then iv.numParams + 1
          else iv.numParams + 1 + iv.numIndices + 1
        if argIdx == motiveIdx || (argIdx >= altStart && argIdx < altStart + iv.ctors.length) then
          let k := countParamLeadingForalls env fnName argIdx
          return if k > 0 then some k else none
  return none

/-- Peel leading `forallE` binders to inspect the syntactic return head of a constant's type. -/
partial def peelForallsToHead (e : Expr) : Expr :=
  match e.consumeMData with
  | .forallE _ _ b _ => peelForallsToHead b
  | x => x.getAppFn.consumeMData

/-- Round-6/7 R6-HIGH-3 & R7-HIGH-1: True iff `e` is a PURE external synthesized typeclass instance
tree — uses ONLY external constants with concrete non-polymorphic return types (excluding every
polymorphic combinator/eliminator like `List.foldl`, `Option.getD`, `Sum.elim`, `letFun`, `id`,
`Function.const`, `False.elim`, `Fin.elim0`, `ite`, `Quot.lift`, recursors, non-class projections;
allowing only non-erasing arithmetic/literal ops `OfNat.ofNat`, `HAdd.hAdd`, etc. for type indices),
and contains ZERO beta-redexes, `let`s, `.proj`s, `let`-bound `fvar`s, `Nat.sub`/Bool-guard ops,
or `Prop`/empty-domain lambdas/foralls anywhere in its O(|DAG|) traversal. -/
partial def isBenignExternalInstTree (localMods : Array Name) (env : Environment) (e : Expr)
    (fuel : Nat := 128) (seen? : Option (IO.Ref (Std.HashSet Expr)) := none) : MetaM Bool := do
  if fuel == 0 then return false
  let x := e.consumeMData
  if x.isSort || x.isBVar || x.isLit then return true
  if let .fvar fv := x then
    if let some ldecl := (← getLCtx).find? fv then
      if (ldecl.value? (allowNondep := true)).isSome then return false
    return true
  let seenRef ← match seen? with | some r => pure r | none => IO.mkRef ({} : Std.HashSet Expr)
  let s ← seenRef.get
  if s.contains x then return true
  seenRef.set (s.insert x)
  match x with
  | .const fn _ =>
    if isLocalConst localMods env fn then return false
    if fn == ``ite || fn == ``dite || fn == ``cond || fn == ``decide || fn == ``Decidable.decide ||
       fn == ``Quot.lift || fn == ``Quot.ind || fn == ``Quotient.lift || fn == ``Quotient.liftOn ||
       fn == ``Quotient.lift₂ || fn == ``Quotient.liftOn₂ || fn == ``Quotient.hrecOn ||
       fn == ``Function.const || fn == ``Nat.sub || fn == ``HSub.hSub || fn == ``Sub.sub ||
       fn == ``Nat.blt || fn == ``Nat.ble || fn == ``Nat.beq ||
       fn == `Int.blt || fn == `Int.ble || fn == `Int.beq ||
       fn == ``or || fn == ``and || fn == `Bool.or || fn == `Bool.and ||
       fn == ``BEq.beq || fn == ``bne ||
       fn == ``List.nil || fn == ``List.cons ||
       fn == ``Option.none || fn == ``Option.some ||
       fn == ``Sum.inl || fn == ``Sum.inr then
      return false
    match env.find? fn with
    | some (.recInfo _) => return false
    | some (.quotInfo _) => return false
    | some ci =>
      -- R7-HIGH-1 principled invariant: reject ANY polymorphic-return constant (`.bvar` return head)
      -- except non-erasing arithmetic/literal ops needed inside type indices (`Fin (n + 1)`, etc.)!
      let retHead := peelForallsToHead ci.type
      if retHead.isBVar then
        let allowedPolyArith :=
          fn == ``OfNat.ofNat || fn == ``HAdd.hAdd || fn == ``HMul.hMul || fn == ``HPow.hPow ||
          fn == ``Add.add || fn == ``Mul.mul || fn == ``Neg.neg ||
          fn == `Zero.zero || fn == `One.one ||
          fn == ``inferInstance || fn == `inferInstanceAs
        if !allowedPolyArith then return false
    | none => return false
    if let .str pref suf := fn then
      if suf == "casesOn" || suf == "recOn" || suf == "rec" || suf == "ndrec" || suf == "ndrecOn" || suf == "noConfusion" then
        if let some (.inductInfo _) := env.find? pref then
          return false
    if let some pinfo := env.getProjectionFnInfo? fn then
      if !pinfo.fromClass then return false
    return true
  | .app f a =>
    let f0 := f.consumeMData
    if f0.isLambda || f0.isLet || f0.isProj then return false
    if !(← isBenignExternalInstTree localMods env f (fuel - 1) (some seenRef)) then return false
    isBenignExternalInstTree localMods env a (fuel - 1) (some seenRef)
  | .lam n d b bi =>
    if ← try isProp d catch _ => pure true then return false
    if ← try isProvablyEmptyTypeArg localMods d #[] catch _ => pure false then return false
    if !(← isBenignExternalInstTree localMods env d (fuel - 1) (some seenRef)) then return false
    withLocalDecl n bi d fun fv =>
      isBenignExternalInstTree localMods env (b.instantiate1 fv) (fuel - 1) (some seenRef)
  | .forallE n d b bi =>
    if ← try isProp d catch _ => pure true then return false
    if ← try isProvablyEmptyTypeArg localMods d #[] catch _ => pure false then return false
    if !(← isBenignExternalInstTree localMods env d (fuel - 1) (some seenRef)) then return false
    withLocalDecl n bi d fun fv =>
      isBenignExternalInstTree localMods env (b.instantiate1 fv) (fuel - 1) (some seenRef)
  | .letE .. | .proj .. | .mvar .. => return false
  | _ => return true

/-- Round-7 R7-MED-1: True iff `e` is an applied pure closed lambda-calculus combinator definition
(`id`, `letFun`, `Function.comp`, `Function.const`, `flip`, `(|>)`, `($)`, `(<|)`, etc. — whose
body is a `.lam` referencing ZERO constants), excluding `Set.setOf`. -/
partial def isPureCombinatorDef (env : Environment) (e : Expr) : Bool :=
  if !e.isApp || e.isAppOf `Set.setOf then false
  else match e.getAppFn.consumeMData with
  | .const fn _ =>
    match env.find? fn with
    | some (.defnInfo dv) => dv.value.isLambda && dv.value.getUsedConstants.isEmpty
    | _ => false
  | _ => false

/-- Round-5 R5-HIGH-1 & R5-HIGH-2: True iff an external (non-local) application head `e` can trigger
a kernel `whnfR` reduction (data/local-class projection, inductive recursor/casesOn/recOn/ndrec,
`Quot.lift`/`Quot.ind`, or `@[reducible]` external helper) — excluding compiler recursion plumbing
(`brecOn`/`binductionOn`/`below`), stdlib `getD` helpers, container predicate combinators, and
external-instance class projections (`LE.le Bool instLEBool`). -/
partial def isExternallyWhnfReducible (localMods : Array Name) (env : Environment) (e : Expr) : MetaM Bool := do
  let .const fn _ := e.getAppFn.consumeMData | return false
  if isLocalConst localMods env fn then return false
  if let .str _ suf := fn then
    if suf == "brecOn" || suf == "binductionOn" || suf == "below" || suf == "ibelow" then
      return false
  if e.isAppOf `Array.getD || e.isAppOf ``List.getD || e.isAppOf ``Option.getD ||
     e.isAppOf ``List.headD || e.isAppOf ``List.getLastD ||
     e.isAppOf ``List.filter || e.isAppOf ``Array.filter ||
     e.isAppOf `Finset.filter || e.isAppOf `Multiset.filter ||
     e.isAppOf `Set.setOf || e.isAppOf `Finset.countP || e.isAppOf `Multiset.countP then
    return false
  if let some pinfo := env.getProjectionFnInfo? fn then
    let pArgs := e.getAppArgs
    if pinfo.fromClass &&
       (pinfo.numParams >= pArgs.size ||
        (← isBenignExternalInstTree localMods env pArgs[pinfo.numParams]!.consumeMData)) then
      return false
    return true
  match env.find? fn with
  | some (.recInfo _) => return true
  | some (.quotInfo _) => return true
  | _ => pure ()
  if let .str pref suf := fn then
    if suf == "casesOn" || suf == "recOn" || suf == "rec" || suf == "ndrec" || suf == "ndrecOn" || suf == "noConfusion" then
      if let some (.inductInfo _) := env.find? pref then
        return true
  if ← Lean.isReducible fn then
    return true
  return false

/-- Recursively scan arbitrary non-Prop terms embedded inside `@Eq`/`@HEq` OR atomic `Prop` predicates
(`>`, `<`, `≤`, `List.Forall`, custom predicates) — including `let`, lambdas, `.proj`, `PLift`/`ULift`,
`Subtype`, `decide`, `Bool`/conditional combinators, and arbitrary containers (`List`/`Option`/`Prod`) —
for concealed vacuity (closes LIVE-CRIT-2, R2-CRIT-1, R3-CRIT-1 & R3-CRIT-3!). -/
partial def scanEmbeddedTermVacuity (localMods : Array Name) (e : Expr)
    (fuel : Nat := 64) (topLevel : Bool := true) (inBoolOrCond : Bool := false)
    (inTypeVal : Bool := false)
    (seen? : Option (IO.Ref (Std.HashSet (Expr × Bool))) := none)
    (budget? : Option (IO.Ref Nat) := none) : MetaM (Array String) := do
  if fuel = 0 then return #[]
  let e0 := e.consumeMData
  if e0.isSort || e0.isFVar || e0.isBVar || e0.isLit then return #[]
  let seenRef ← match seen? with | some r => pure r | none => IO.mkRef ({} : Std.HashSet (Expr × Bool))
  let budRef ← match budget? with | some r => pure r | none => IO.mkRef 4096
  let rem ← budRef.get
  if rem == 0 then return #[]
  let seenSet ← seenRef.get
  let seenKey := (e0, inBoolOrCond)
  if seenSet.contains seenKey then return #[]
  seenRef.set (seenSet.insert seenKey)
  budRef.set (rem - 1)
  if let .letE ln lt lv lb _ := e0 then
    let f1 ← scanEmbeddedTermVacuity localMods lv (fuel - 1) false inBoolOrCond false (some seenRef) (some budRef)
    let f2 ← withLetDecl ln lt lv fun x =>
      scanEmbeddedTermVacuity localMods (lb.instantiate1 x) (fuel - 1) topLevel inBoolOrCond inTypeVal (some seenRef) (some budRef)
    return f1 ++ f2
  -- Pass v10 L1 + Pass v11 HIGH-1: Flag dead-branch scrutinees across ALL multi-constructor data inductives
  -- (`Nat`, `Option`, `Sum`, `List`, `Bool`, `Ordering`, AND custom user inductives + local partial-range defs like `tagOf`)
  -- BEFORE `unfoldLocalHead` can iota-reduce closed constructors!
  let checkDeadScrutinee (scr : Expr) (isSingleMultiAlt : Bool := false) : MetaM (Array String) := do
    let mut dfs : Array String := #[]
    let sty? ← try pure (some (← withTransparency .default (whnf (← inferType scr)))) catch _ => pure none
    if let some sty := sty? then
      let isP ← try isProp sty catch _ => pure true
      if !isP then
        if sty.isConstOf ``Nat then
          let natSubPos ← do
            let su := (← unfoldLocalHead localMods scr).consumeMData
            let sp? : Option (Expr × Expr) :=
              if su.isAppOf ``HSub.hSub && su.getAppNumArgs >= 6 then let a := su.getAppArgs; some (a[4]!, a[5]!)
              else if su.isAppOf ``Sub.sub && su.getAppNumArgs >= 4 then let a := su.getAppArgs; some (a[2]!, a[3]!)
              else if su.isAppOf ``Nat.sub && su.getAppNumArgs >= 2 then let a := su.getAppArgs; some (a[0]!, a[1]!)
              else none
            match sp? with
            | some (sa, sb) => isNatPolyLt localMods sb sa
            | none => isNatPolyLt localMods (mkNatLit 0) su
          if (← isUnderflowingNatSub localMods scr) || (← isZeroValueExpr localMods scr) ||
             (← isPositiveNatOrIntExpr localMods scr) || natSubPos then
            dfs := dfs.push "dead_branch_nat_match"
        else if sty.isAppOf ``Option then
          let su := (← unfoldLocalHead localMods scr).consumeMData
          let sw ← try withBoundedHeartbeats 5000000 (pure (← withTransparency .default (whnf scr)).consumeMData) catch _ => pure su
          if (← isProvablyNoneOption localMods scr) || su.isAppOf ``Option.some || sw.isAppOf ``Option.some || sw.isAppOf ``Option.none then
            dfs := dfs.push "dead_branch_option_match"
        else if sty.isAppOf ``Sum then
          let su := (← unfoldLocalHead localMods scr).consumeMData
          let sw ← try withBoundedHeartbeats 5000000 (pure (← withTransparency .default (whnf scr)).consumeMData) catch _ => pure su
          if su.isAppOf ``Sum.inl || su.isAppOf ``Sum.inr || sw.isAppOf ``Sum.inl || sw.isAppOf ``Sum.inr then
            dfs := dfs.push "dead_branch_sum_match"
        else if sty.isAppOf ``List then
          let su := (← unfoldLocalHead localMods scr).consumeMData
          let sw ← try withBoundedHeartbeats 5000000 (pure (← withTransparency .default (whnf scr)).consumeMData) catch _ => pure su
          if (← isProvablyEmptyList localMods scr) || su.isAppOf ``List.cons || sw.isAppOf ``List.cons || sw.isAppOf ``List.nil then
            dfs := dfs.push "dead_branch_list_match"
        else if sty.isAppOf ``Array && isSingleMultiAlt then
          if ← isProvablyEmptyArray localMods scr then
            dfs := dfs.push "dead_branch_array_match"
        -- Generic multi-constructor data inductive check (`Bool`, `Ordering`, custom `inductive Tag | a | b`, etc.):
        -- catches literal constructors (both surface & after `whnf` — e.g. `List.getD [Tag.a] 0 Tag.a` -> `Tag.a`!)
        -- AND local functions (`tagOf n`) whose return constructors are a strict subset of `iv.ctors`!
        if dfs.isEmpty then
          if let .const indName _ := sty.getAppFn.consumeMData then
            let env ← getEnv
            if let some (.inductInfo iv) := env.find? indName then
              if iv.ctors.length >= 2 then
                let su := (← unfoldLocalHead localMods scr).consumeMData
                let sw ← try withBoundedHeartbeats 5000000 (pure (← withTransparency .default (whnf scr)).consumeMData) catch _ => pure su
                let isCtorHead (t : Expr) : Bool := match t.getAppFn.consumeMData with
                  | .const cn _ => iv.ctors.contains cn
                  | _ => false
                if isCtorHead su || isCtorHead sw then
                  dfs := dfs.push s!"dead_branch_ctor_literal:{indName}"
                else if let some retCtors ← collectReturnCtors localMods indName iv.ctors scr then
                  if retCtors.size < iv.ctors.length then
                    dfs := dfs.push s!"dead_branch_unreachable_ctor:{indName}"
    return dfs
  let checkDeadElim (expr : Expr) : MetaM (Array String) := do
    let mut dfs : Array String := #[]
    if !expr.isApp then return dfs
    if let some mApp ← try Lean.Meta.matchMatcherApp? expr catch _ => pure none then
      let singleMulti := mApp.discrs.size == 1 && mApp.alts.size >= 2
      for d in mApp.discrs do
        dfs := dfs ++ (← checkDeadScrutinee d singleMulti)
    -- Also handle local `*.match_*` aux functions under `loadExts := false` where `matchExtension` is not populated!
    let isMatchFn : Bool := match expr.getAppFn.consumeMData with
      | .const fn _ => decide ((fn.toString.splitOn ".match_").length > 1)
      | _ => false
    if isMatchFn then
      let mArgs := expr.getAppArgs
      let mut candDiscrs : Array (Nat × Expr) := #[]
      for i in [0:mArgs.size] do
        let a' := mArgs[i]!.consumeMData
        if a'.isSort || a'.isLambda || a'.isForall || a'.isBVar then continue
        let isT ← try isType a' catch _ => pure true
        if isT then continue
        if (← try isProof a' catch _ => pure false) then continue
        candDiscrs := candDiscrs.push (i, a')
      for (idx, a') in candDiscrs do
        let mut lambdaAltsAfter := 0
        for j in [idx + 1 : mArgs.size] do
          if mArgs[j]!.consumeMData.isLambda then
            lambdaAltsAfter := lambdaAltsAfter + 1
        let singleMulti := candDiscrs.size == 1 && lambdaAltsAfter >= 2
        dfs := dfs ++ (← checkDeadScrutinee a' singleMulti)
    -- Pass v11 HIGH-1 + Pass v16 S1-V10/V11: `cond`, `Option.getD`, `Option.elim`, `List.headD`, `List.getLastD`, `List.getD`, `Array.getD`, `Ordering.then`, `Sum.elim`
    if expr.isAppOf ``cond && expr.getAppNumArgs >= 4 then
      dfs := dfs ++ (← checkDeadScrutinee expr.getAppArgs[1]!)
    else if expr.isAppOf ``Option.getD && expr.getAppNumArgs >= 3 then
      dfs := dfs ++ (← checkDeadScrutinee expr.getAppArgs[1]!)
    else if expr.isAppOf ``Option.elim && expr.getAppNumArgs >= 5 then
      dfs := dfs ++ (← checkDeadScrutinee expr.getAppArgs[2]!)
    else if (expr.isAppOf ``List.headD || expr.isAppOf ``List.getLastD) && expr.getAppNumArgs >= 3 then
      let xs := expr.getAppArgs[1]!
      let subFs ← checkDeadScrutinee xs
      dfs := dfs ++ subFs
      if subFs.isEmpty then
        if (← minListLenExpr localMods xs) > 0 || (← isProvablyEmptyList localMods xs) then
          dfs := dfs.push "dead_branch_list_default"
    else if expr.isAppOf ``List.getD && expr.getAppNumArgs >= 4 then
      let xs := expr.getAppArgs[1]!
      let idx := expr.getAppArgs[2]!
      let minLen ← minListLenExpr localMods xs
      if minLen > 0 && (← isNatExprLtConst localMods idx minLen) then
        dfs := dfs.push "dead_branch_list_getD_in_bounds"
      else if ← isProvablyEmptyList localMods xs then
        dfs := dfs.push "dead_branch_list_getD_empty"
    else if expr.isAppOf `Array.getD && expr.getAppNumArgs >= 4 then
      let arr := (← unfoldLocalHead localMods expr.getAppArgs[1]!).consumeMData
      let idx := expr.getAppArgs[2]!
      let minSz : Nat ← do
        if (arr.isAppOf ``Array.mk || arr.isAppOf ``List.toArray) && arr.getAppNumArgs >= 2 then
          minListLenExpr localMods arr.getAppArgs[1]!
        else if (arr.isAppOf ``Array.replicate || arr.isAppOf `Array.mkArray) && arr.getAppNumArgs >= 3 then
          natConstLowerBoundTop localMods arr.getAppArgs[1]! 6
        else pure 0
      if minSz > 0 && (← isNatExprLtConst localMods idx minSz) then
        dfs := dfs.push "dead_branch_array_getD_in_bounds"
      else if arr.isAppOf `Array.empty || arr.isConstOf `Array.empty || arr.isAppOf `Array.mkEmpty then
        dfs := dfs.push "dead_branch_array_getD_empty"
    else if expr.isAppOf ``Sum.elim && expr.getAppNumArgs >= 6 then
      dfs := dfs ++ (← checkDeadScrutinee expr.getAppArgs[5]!)
    else if expr.isAppOf ``Ordering.then && expr.getAppNumArgs >= 2 then
      let a0 := (← unfoldLocalHead localMods expr.getAppArgs[0]!).consumeMData
      if a0.isConstOf ``Ordering.lt || a0.isConstOf ``Ordering.gt then
        dfs := dfs.push "dead_branch_ordering_then_lit"
      else if let some retCtors ← collectReturnCtors localMods ``Ordering [``Ordering.lt, ``Ordering.eq, ``Ordering.gt] expr.getAppArgs[0]! then
        if !retCtors.contains ``Ordering.eq then
          dfs := dfs.push "dead_branch_ordering_then_unreachable_eq"
    -- Generic `I.casesOn` / `I.recOn` / `I.rec` across ALL multi-constructor data inductives!
    if let .const fnName _ := expr.getAppFn.consumeMData then
      if let .str pref suf := fnName then
        if suf == "casesOn" || suf == "recOn" || suf == "rec" then
          let env ← getEnv
          if let some (.inductInfo iv) := env.find? pref then
            if iv.ctors.length >= 2 then
              let majorIdx :=
                if suf == "rec" then iv.numParams + 1 + iv.ctors.length + iv.numIndices
                else iv.numParams + 1 + iv.numIndices
              if expr.getAppNumArgs > majorIdx then
                dfs := dfs ++ (← checkDeadScrutinee expr.getAppArgs[majorIdx]!)
    return dfs
  -- Pass v13 + Round-6 R6-HIGH-2: Step pure single-step delta unfolding of local defs WITHOUT
  -- premature `.headBeta` so any internal beta-redex inside `inst` is pre-scanned on the next iteration!
  let deltaStepLocalHead (env : Environment) (x : Expr) : Option Expr :=
    let x0 := x.consumeMData
    match x0.getAppFn.consumeMData with
    | .const fn lvls =>
      if isLocalConst localMods env fn then
        match env.find? fn with
        | some ci =>
          match ci.value? with
          | some val =>
            let inst := val.instantiateLevelParams ci.levelParams lvls
            some (mkAppN inst x0.getAppArgs)
          | none => none
        | none => none
      else none
    | _ => none
  let isMatchAuxApp (env : Environment) (x : Expr) : MetaM Bool :=
    match x.consumeMData.getAppFn.consumeMData with
    | .const fn _ => isVerifiedCompilerMatcher localMods env fn
    | _ => pure false
  let mut preFs : Array String := #[]
  let envPre ← getEnv
  let mut curPre := e0
  let mut afterLocalDelta : Bool := false
  for _ in [0:128] do
    if afterLocalDelta && (← isMatchAuxApp envPre curPre) then
      break
    preFs := preFs ++ (← checkDeadElim curPre)
    if ← isMatchAuxApp envPre curPre then
      break
    -- Round-4/5/6/7: Single-step pre-scan BEFORE any kernel reduction can erase arguments
    -- (NO premature `.headBeta`; single-step `betaRev` catches nested beta-redexes; `isPureCombinatorDef`
    -- unfolds `id`/`letFun`/`Function.comp`/`Function.const`/`flip` cleanly; never skips `Prop` args!).
    let scanPreArg (a' : Expr) : MetaM (Array String) := do
      if a'.isSort || a'.isFVar || a'.isBVar || a'.isLit then return #[]
      if ← try isProof a' catch _ => pure false then return #[]
      let isP ← try isProp a' catch _ => pure false
      if !isP && (← try isType a' catch _ => pure false) then return #[]
      scanEmbeddedTermVacuity localMods a' (fuel - 1) false inBoolOrCond isP (some seenRef) (some budRef)
    let curHead := curPre.getAppFn.consumeMData
    if let .letE _ _ lv lb _ := curHead then
      preFs := preFs ++ (← scanPreArg lv.consumeMData)
      for arg in curPre.getAppArgs do
        preFs := preFs ++ (← scanPreArg arg.consumeMData)
      curPre := mkAppN (lb.instantiate1 lv) curPre.getAppArgs
      continue
    if let .proj _ _ inner := curHead then
      preFs := preFs ++ (← scanPreArg inner.consumeMData)
      for arg in curPre.getAppArgs do
        preFs := preFs ++ (← scanPreArg arg.consumeMData)
      break
    if let .fvar fv := curHead then
      if let some ldecl := (← getLCtx).find? fv then
        if let some val := ldecl.value? (allowNondep := true) then
          for arg in curPre.getAppArgs do
            preFs := preFs ++ (← scanPreArg arg.consumeMData)
          curPre := mkAppN val curPre.getAppArgs
          continue
    if curHead.isLambda && curPre.isApp then
      for arg in curPre.getAppArgs do
        preFs := preFs ++ (← scanPreArg arg.consumeMData)
      curPre := curHead.betaRev curPre.getAppRevArgs
      continue
    if isPureCombinatorDef envPre curPre then
      if let .const fn lvls := curHead then
        if let some (.defnInfo dv) := envPre.find? fn then
          let pArgs := curPre.getAppArgs
          let pBInfos ← getArgBinderInfos curHead pArgs.size
          for i in [0:pArgs.size] do
            let a' := pArgs[i]!.consumeMData
            if pBInfos.getD i .default == .instImplicit && (← isBenignExternalInstTree localMods envPre a') then continue
            preFs := preFs ++ (← scanPreArg a')
          curPre := mkAppN (dv.value.instantiateLevelParams dv.levelParams lvls) pArgs
          continue
    if ← isExternallyWhnfReducible localMods envPre curPre then
      let wCur ← try withBoundedHeartbeats 2000000 (withTransparency .reducible (whnf curPre)) catch _ => pure curPre
      if wCur != curPre then
        let pArgs := curPre.getAppArgs
        let pBInfos ← getArgBinderInfos curHead pArgs.size
        for i in [0:pArgs.size] do
          let a' := pArgs[i]!.consumeMData
          if a'.isSort || a'.isFVar || a'.isBVar || a'.isLit then continue
          if pBInfos.getD i .default == .instImplicit && (← isBenignExternalInstTree localMods envPre a') then continue
          if ← try isProof a' catch _ => pure false then continue
          let isP ← try isProp a' catch _ => pure false
          if !isP && (← try isType a' catch _ => pure false) then continue
          let armB? ← getElimArmBound? localMods envPre curPre i
          if a'.isLambda && armB?.isSome then
            let k := armB?.getD 0
            let armFs ← lambdaBoundedTelescope a' k fun xs body => do
              let mut afs : Array String := #[]
              for j in [0:xs.size] do
                let xt ← inferType xs[j]!
                if !(← isProp xt) && (← isProvablyEmptyTypeArg localMods xt (xs.extract 0 j)) then
                  afs := afs.push "vacuous_empty_domain_lambda"
              afs := afs ++ (← scanEmbeddedTermVacuity localMods body (fuel - 1) false inBoolOrCond false (some seenRef) (some budRef))
              return afs
            preFs := preFs ++ armFs
          else
            preFs := preFs ++ (← scanEmbeddedTermVacuity localMods a' (fuel - 1) false inBoolOrCond isP (some seenRef) (some budRef))
      break
    match deltaStepLocalHead envPre curPre with
    | some nxt =>
      -- Wave 1 CRITICAL-1 + Round-3 NEW-MED-1: Scan ALL non-proof/non-type/non-external-instance args
      -- of non-matcher local helpers BEFORE delta/beta-reduction can erase unused vacuous args
      -- (closes `bypass_prop`, `bypass_prop_id`, `bypass_prop_const`, `atk4a..f`, and depth > 16 `atk8b`)!
      let preArgs := curPre.getAppArgs
      let preBInfos ← getArgBinderInfos curPre.getAppFn preArgs.size
      for i in [0:preArgs.size] do
        let a' := preArgs[i]!.consumeMData
        if a'.isSort || a'.isFVar || a'.isBVar || a'.isLit then continue
        if preBInfos.getD i .default == .instImplicit && (← isBenignExternalInstTree localMods envPre a') then continue
        if (← try isProof a' catch _ => pure false) then continue
        if (← try isType a' catch _ => pure false) then continue
        preFs := preFs ++ (← scanEmbeddedTermVacuity localMods a' (fuel - 1) false inBoolOrCond false (some seenRef) (some budRef))
      if let .const fn lvls := curPre.getAppFn.consumeMData then
        if let some ci := envPre.find? fn then
          if let some val := ci.value? then
            let instVal := val.instantiateLevelParams ci.levelParams lvls
            let unspecFs ← lambdaTelescope instVal fun _ defBody => do
              let mut db := defBody.consumeMData
              for _ in [0:16] do
                match db with
                | .letE _ _ lv lb _ => db := (lb.instantiate1 lv).consumeMData
                | _ => break
              checkDeadElim db
            preFs := preFs ++ unspecFs
      afterLocalDelta := true
      curPre := nxt
    | none => break
  -- 2B-B + Round-3 NEW-HIGH-1: Stop BEFORE `unfoldLocalHead` expands verified compiler `.match_*` helpers into
  -- nested `dite` + refutation-proof lambdas (`h : x ≠ 0`), BUT:
  -- (1) Check `curPre`'s return type for `Prop`/empty-domain functions (`vacuous_prop_domain_fun_term`), AND
  -- (2) Bound lambda stripping STRICTLY to `MatcherInfo.altNumParams` so nested user `fun (_h : P) => ...`
  --     binders inside a match arm are NEVER swallowed!
  if ← isMatchAuxApp envPre curPre then
    let mut mfs : Array String := preFs
    let mTy ← try withTransparency .default (whnf (← inferType curPre)) catch _ => pure (mkConst ``Unit)
    if mTy.isForall then
      let badRetFun ← forallTelescope mTy fun ys _ => do
        for j in [0:ys.size] do
          let yt ← inferType ys[j]!
          if ← isProp yt then return true
          if ← isProvablyEmptyTypeArg localMods yt (ys.extract 0 j) then return true
        return false
      if badRetFun then
        mfs := mfs.push "vacuous_prop_domain_fun_term"
    let mFn := curPre.getAppFn.consumeMData
    let mInfo? ← match mFn with
      | .const fn _ => getVerifiedMatcherInfo? localMods envPre fn
      | _ => pure none
    let mArgs := curPre.getAppArgs
    let mBInfos ← getArgBinderInfos mFn mArgs.size
    for i in [0:mArgs.size] do
      let a' := mArgs[i]!.consumeMData
      if a'.isSort || a'.isFVar || a'.isBVar || a'.isLit then continue
      if mBInfos.getD i .default == .instImplicit && (← isBenignExternalInstTree localMods envPre a') then continue
      if (← try isProof a' catch _ => pure false) then continue
      let armArity? : Option Nat :=
        match mInfo? with
        | some mi =>
          let firstAlt := mi.getFirstAltPos
          let altPs := mi.altNumParams
          if i >= firstAlt && i - firstAlt < altPs.size then some altPs[i - firstAlt]! else none
        | none =>
          match mFn with
          | .const fn _ =>
            let k := countParamLeadingForalls envPre fn i
            if k > 0 then some k else none
          | _ => none
      if a'.isLambda && armArity?.isSome then
        let k := armArity?.getD 0
        let armFs ← lambdaBoundedTelescope a' k fun xs body => do
          let mut afs : Array String := #[]
          for j in [0:xs.size] do
            let xt ← inferType xs[j]!
            if !(← isProp xt) && (← isProvablyEmptyTypeArg localMods xt (xs.extract 0 j)) then
              afs := afs.push "vacuous_empty_domain_lambda"
          afs := afs ++ (← scanEmbeddedTermVacuity localMods body (fuel - 1) false inBoolOrCond false (some seenRef) (some budRef))
          return afs
        mfs := mfs ++ armFs
      else if !(← try isType a' catch _ => pure false) then
        mfs := mfs ++ (← scanEmbeddedTermVacuity localMods a' (fuel - 1) false inBoolOrCond false (some seenRef) (some budRef))
    return mfs
  -- Pass v17 S1-HIGH-3: Do NOT unfold stdlib `@[reducible]` safe default-getters (`Array.getD`, `List.getD`,
  -- `Option.getD`, `List.headD`, `List.getLastD`) into raw `dite (fun h : i < arr.size => ...)`, which otherwise
  -- falsely triggers `vacuous_prop_domain_lambda` on benign theorems like `arr.getD i 0 = arr.getD i 0`!
  -- (`checkDeadElim e0` above has ALREADY checked for dead-branch/non-empty/none getD exploits.)
  if e0.isAppOf ``Array.getD || e0.isAppOf ``List.getD || e0.isAppOf ``Option.getD ||
     e0.isAppOf ``List.headD || e0.isAppOf ``List.getLastD then
    let mut gfs : Array String := preFs
    for a in e0.getAppArgs do
      let a' := a.consumeMData
      if a'.isSort || a'.isFVar || a'.isBVar || a'.isLit then
        continue
      let isPrf ← try isProof a' catch _ => pure false
      if isPrf then
        continue
      gfs := gfs ++ (← scanEmbeddedTermVacuity localMods a' (fuel - 1) false inBoolOrCond false (some seenRef) (some budRef))
    return gfs
  let w ← try withBoundedHeartbeats 5000000 (unfoldLocalHead localMods e0) catch _ => pure e0
  if let .letE ln lt lv lb _ := w then
    let f1 ← scanEmbeddedTermVacuity localMods lv (fuel - 1) false inBoolOrCond false (some seenRef) (some budRef)
    let f2 ← withLetDecl ln lt lv fun x =>
      scanEmbeddedTermVacuity localMods (lb.instantiate1 x) (fuel - 1) topLevel inBoolOrCond inTypeVal (some seenRef) (some budRef)
    return preFs ++ f1 ++ f2
  let mut fs : Array String := preFs
  if ← isProp w then
    let env ← getEnv
    -- 2B-C + Round-9 R9-CRIT-1: Atomic inequalities / simple negations (`v i ≠ 0`, `¬ G.Adj u i`, `x ∉ S`)
    -- AND conjunctions thereof (`n ≠ 0 ∧ n < 10`, `f i ≠ 0 ∧ f i < 10`) inside filter/set predicates are
    -- normal math, NOT vacuous embedded Prop traps (while `Or` with negations, implications, `False`,
    -- `¬ (A ∧ B)`, `¬ ∃`, and branching Props remain rejected, and `scanVacuityFlags` still audits `e0` fully)!
    let rec isBenignEmbeddedProp (p : Expr) (pfuel : Nat) : MetaM Bool := do
      if pfuel == 0 then return false
      let pu ← unfoldLocalHead localMods p
      if pu.isConstOf ``False || isPropBranchingExpr localMods env pu || pu.isForall then
        return false
      if pu.isAppOfArity ``And 2 then
        let args := pu.getAppArgs
        return (← isBenignEmbeddedProp args[0]! (pfuel - 1)) &&
               (← isBenignEmbeddedProp args[1]! (pfuel - 1))
      if let some negInner ← asNegation? localMods pu then
        let nu ← unfoldLocalHead localMods negInner
        if nu.isAppOf ``And || nu.isAppOf ``Or || nu.isAppOf ``Exists || nu.isAppOf ``Iff then
          return false
        return nu.isAppOf ``Eq || nu.isAppOf ``HEq || nu.isAppOf ``Membership.mem ||
               (!isPropBranchingExpr localMods env nu && !nu.isForall && !(← containsNegOrImp localMods nu))
      return !(← containsNegOrImp localMods pu)
    let benignEmb ← isBenignEmbeddedProp w 16
    if !benignEmb && (isPropBranchingExpr localMods env w || w.isForall || (← containsNegOrImp localMods w)) then
      fs := fs.push "vacuous_embedded_prop_term"
    fs := fs ++ (← scanVacuityFlags localMods e0 (fuel - 1))
    return fs
  if let .proj _ _ inner := w then
    return fs ++ (← scanEmbeddedTermVacuity localMods inner (fuel - 1) false inBoolOrCond false (some seenRef) (some budRef))
  if w.isLambda then
    let lamFs ← lambdaTelescope w fun xs body => do
      let mut lfs : Array String := #[]
      for i in [0:xs.size] do
        let xt ← inferType xs[i]!
        if ← isProp xt then
          lfs := lfs.push "vacuous_prop_domain_lambda"
        else if ← isProvablyEmptyTypeArg localMods xt (xs.extract 0 i) then
          lfs := lfs.push "vacuous_empty_domain_lambda"
      lfs := lfs ++ (← scanEmbeddedTermVacuity localMods body (fuel - 1) false inBoolOrCond false (some seenRef) (some budRef))
      return lfs
    return fs ++ lamFs
  if w.isAppOfArity ``PLift 1 || w.isAppOfArity ``ULift 1 then
    return fs ++ (← scanEmbeddedTermVacuity localMods w.appArg! (fuel - 1) false inBoolOrCond inTypeVal (some seenRef) (some budRef))
  if w.isAppOf ``Subtype then
    -- G2-1: Only flag `vacuous_subtype_type_eq` when `Subtype` is an actual compared Type value
    -- (`{n // ...} = {n // ...}` or element of `List Type`), NOT an implicit type arg like `↥G.edgeSet`!
    if topLevel || inTypeVal then
      return fs.push "vacuous_subtype_type_eq"
    else if ← isProvablyEmptyTypeArg localMods w then
      return fs.push "vacuous_subtype_type_eq"
    else
      return fs
  let wTy ← try inferType w catch _ => pure (mkSort Level.one)
  if wTy.isSort then
    if topLevel && !w.isSort && !w.isFVar then
      if !(← isPlainInhabited localMods w) then
        fs := fs.push "vacuous_uninhabited_type_eq"
      else if ← hasVacuousEmptyOrPropFnField localMods w then
        fs := fs.push "vacuous_uninhabited_or_empty_field_eq"
    else if !topLevel && w.isForall then
      let emptyDom ← forallTelescope w fun xs _ => do
        for i in [0:xs.size] do
          let xt ← inferType xs[i]!
          if !(← isProp xt) && !xt.isFVar && (← isProvablyEmptyTypeArg localMods xt (xs.extract 0 i)) then
            return true
        return false
      if emptyDom then
        fs := fs.push "vacuous_empty_domain_type_arg"
  else if wTy.isForall then
    -- V6-CRIT-4 + G2-1: Inspect the inferred function type of eta-reduced non-proof terms (`False.elim`, `Empty.elim`,
    -- `Function.const False 999`, `Fin.elim0`) using `isProvablyEmptyTypeArg` so genuine Mathlib functions
    -- taking `Fin 12` / `SimpleGraph` / `Finset` / `G.edgeSet` never false-positive!
    let funTermFlag ← try
        forallTelescope wTy fun xs _ => do
          for i in [0:xs.size] do
            let xt ← inferType xs[i]!
            if ← isProp xt then
              return some "vacuous_prop_domain_fun_term"
            if !xt.isFVar && !xt.isSort && (← isProvablyEmptyTypeArg localMods xt (xs.extract 0 i)) then
              return some "vacuous_empty_domain_fun_term"
          return none
      catch _ => pure none
    if let some fl := funTermFlag then
      fs := fs.push fl
  if (w.isAppOf ``decide || w.isAppOf ``Decidable.decide) && w.getAppNumArgs >= 1 then
    if inBoolOrCond then
      fs := fs.push "vacuous_decide_in_bool_or_cond"
    return fs ++ (← scanEmbeddedTermVacuity localMods w.getAppArgs[0]! (fuel - 1) false inBoolOrCond false (some seenRef) (some budRef))
  -- Pass v10 L1 + Pass v18 S1-MED-1 + Pass v19 S1-MED-1: Data-valued dead-branch & empty-container combinator vacuity detectors
  -- (catches `List.*` / `Array.*` / `Option.*` combinators over provably empty containers / `none`!)
  if w.isAppOf ``List.all || w.isAppOf ``List.any ||
     w.isAppOf ``List.foldl || w.isAppOf ``List.foldr ||
     w.isAppOf `List.foldlM || w.isAppOf `List.foldrM ||
     w.isAppOf ``List.map || w.isAppOf `List.flatMap ||
     w.isAppOf ``List.filter || w.isAppOf `List.filterMap ||
     w.isAppOf `List.find? || w.isAppOf `List.findSome? ||
     w.isAppOf `List.findIdx? || w.isAppOf `List.countP ||
     w.isAppOf `List.forEach || w.isAppOf `List.forM ||
     w.isAppOf ``List.takeWhile || w.isAppOf ``List.dropWhile ||
     w.isAppOf ``List.partition || w.isAppOf `List.span ||
     w.isAppOf ``List.zip || w.isAppOf ``List.zipWith || w.isAppOf `List.zipWithAll ||
     w.isAppOf `List.zipIdx || w.isAppOf `List.mapIdx || w.isAppOf `List.mapFinIdx ||
     w.isAppOf `List.pmap || w.isAppOf `List.eraseP || w.isAppOf `List.removeAll ||
     w.isAppOf `List.intersperse || w.isAppOf `List.erase || w.isAppOf `List.eraseIdx ||
     w.isAppOf `List.modify || w.isAppOf `List.set || w.isAppOf `List.replace ||
     w.isAppOf `List.swapIfInBounds ||
     w.isAppOf `List.scanl || w.isAppOf `List.scanr then
    for arg in w.getAppArgs do
      let isLst ← try pure ((← withTransparency .default (whnf (← inferType arg))).isAppOf ``List) catch _ => pure false
      if isLst then
        if ← isProvablyEmptyList localMods arg then
          fs := fs.push "vacuous_empty_list_quantifier"
  if w.isAppOf `Array.all || w.isAppOf `Array.any ||
     w.isAppOf `Array.foldl || w.isAppOf `Array.foldr ||
     w.isAppOf `Array.foldlM || w.isAppOf `Array.foldrM ||
     w.isAppOf `Array.map || w.isAppOf `Array.flatMap ||
     w.isAppOf `Array.filter || w.isAppOf `Array.filterMap ||
     w.isAppOf `Array.find? || w.isAppOf `Array.findSome? ||
     w.isAppOf `Array.findIdx? || w.isAppOf `Array.countP ||
     w.isAppOf `Array.forEach || w.isAppOf `Array.forM ||
     w.isAppOf ``Array.takeWhile || w.isAppOf `Array.dropWhile ||
     w.isAppOf `Array.partition || w.isAppOf `Array.span || w.isAppOf `Array.zip ||
     w.isAppOf `Array.zipWith || w.isAppOf `Array.zipWithAll ||
     w.isAppOf `Array.zipIdx || w.isAppOf `Array.mapIdx || w.isAppOf `Array.mapFinIdx ||
     w.isAppOf `Array.pmap || w.isAppOf `Array.eraseP ||
     w.isAppOf `Array.erase || w.isAppOf `Array.eraseIdx || w.isAppOf `Array.eraseIdxIfInBounds ||
     w.isAppOf `Array.modify || w.isAppOf `Array.setIfInBounds || w.isAppOf `Array.set! ||
     w.isAppOf `Array.set? || w.isAppOf `Array.swapIfInBounds || w.isAppOf `Array.replace ||
     w.isAppOf `Array.scanl || w.isAppOf `Array.scanr then
    for arg in w.getAppArgs do
      let isArr ← try pure ((← withTransparency .default (whnf (← inferType arg))).isAppOf ``Array) catch _ => pure false
      if isArr then
        if ← isProvablyEmptyArray localMods arg then
          fs := fs.push "vacuous_empty_array_quantifier"
  if w.isAppOf ``Option.all || w.isAppOf ``Option.any ||
     w.isAppOf ``Option.map || w.isAppOf ``Option.bind ||
     w.isAppOf `Option.filter || w.isAppOf `Option.forM ||
     w.isAppOf `Option.merge || w.isAppOf `Option.orElse || w.isAppOf `OrElse.orElse ||
     w.isAppOf `Option.toList || w.isAppOf `Option.toArray ||
     w.isAppOf `Option.pbind || w.isAppOf `Option.pmap ||
     w.isAppOf ``Functor.map || w.isAppOf ``Bind.bind then
    if (w.isAppOf `Option.orElse && w.getAppNumArgs >= 3) || (w.isAppOf `OrElse.orElse && w.getAppNumArgs >= 4) then
      -- Pass v21 S1-FP-1: `Option.orElse none (fun _ => x) = x` and `Option.orElse none (fun _ => some 7) = some 7`
      -- are LIVE fallback laws! Only flag degenerate double-none `Option.orElse none (fun _ => none)`!
      let a := w.getAppArgs
      let (optArg, fbThunk) := if w.isAppOf `Option.orElse then (a[1]!, a[2]!) else (a[2]!, a[3]!)
      let isOpt ← try pure ((← withTransparency .default (whnf (← inferType optArg))).isAppOf ``Option) catch _ => pure false
      if isOpt && (← isProvablyNoneOption localMods optArg) then
        let fbVal := (mkApp fbThunk (mkConst ``Unit.unit)).headBeta
        if ← isProvablyNoneOption localMods fbVal then
          fs := fs.push "vacuous_none_option_quantifier"
    else
      for arg in w.getAppArgs do
        let isOpt ← try pure ((← withTransparency .default (whnf (← inferType arg))).isAppOf ``Option) catch _ => pure false
        if isOpt then
          if ← isProvablyNoneOption localMods arg then
            fs := fs.push "vacuous_none_option_quantifier"
  -- Multiplication annihilated by a provably-underflowing `Nat.sub` (`Int.ofNat (n - (n + 1)) * (...)` -> `V7`)!
  let mulAnnih? : Option (Expr × Expr) :=
    if w.isAppOf ``HMul.hMul && w.getAppNumArgs >= 6 then let a := w.getAppArgs; some (a[4]!, a[5]!)
    else if w.isAppOf ``Mul.mul && w.getAppNumArgs >= 4 then let a := w.getAppArgs; some (a[2]!, a[3]!)
    else if (w.isAppOf ``Nat.mul || w.isAppOf ``Int.mul) && w.getAppNumArgs >= 2 then let a := w.getAppArgs; some (a[0]!, a[1]!)
    else none
  if let some (ml, mr) := mulAnnih? then
    if (← isUnderflowingNatSub localMods ml) || (← isUnderflowingNatSub localMods mr) then
      fs := fs.push "vacuous_nat_sub_underflow_annihilator"
  -- Also check unfolded form `w` for dead eliminators (e.g. local helper def wrapping `Nat.casesOn`/`Sum.casesOn`)
  if w != e0 then
    fs := fs ++ (← checkDeadElim w)
  if w.isApp then
    let env ← getEnv
    let isComb := isCondOrBoolCombinator env w
    if isComb && typeContainsProp wTy then
      fs := fs.push "vacuous_conditional_prop_container"
    let isContainerPredOp :=
      w.isAppOf ``List.filter || w.isAppOf ``Array.filter ||
      w.isAppOf `Finset.filter || w.isAppOf `Multiset.filter ||
      w.isAppOf `Set.setOf || w.isAppOf `Finset.countP || w.isAppOf `Multiset.countP ||
      w.isAppOf ``List.takeWhile || w.isAppOf ``Array.takeWhile ||
      w.isAppOf ``List.dropWhile || w.isAppOf `Array.dropWhile ||
      w.isAppOf `List.filterMap || w.isAppOf `Array.filterMap ||
      w.isAppOf `List.flatMap || w.isAppOf `Array.flatMap || w.isAppOf `List.bind ||
      w.isAppOf `Option.filter ||
      w.isAppOf ``List.find? || w.isAppOf ``Array.find? ||
      w.isAppOf ``List.countP || w.isAppOf `Array.countP ||
      w.isAppOf ``List.partition || w.isAppOf `Array.partition
    let childInBoolOrCond := inBoolOrCond || isComb
    let fn := w.getAppFn.consumeMData
    let args := w.getAppArgs
    let bInfos ← getArgBinderInfos fn args.size
    if fn.isLambda || fn.isLet || fn.isProj || fn.isApp then
      fs := fs ++ (← scanEmbeddedTermVacuity localMods fn (fuel - 1) false childInBoolOrCond false (some seenRef) (some budRef))
    for i in [0:args.size] do
      let a' := args[i]!.consumeMData
      if a'.isSort || a'.isFVar || a'.isBVar || a'.isLit then
        continue
      let bi := bInfos.getD i .default
      -- G2-1 + Round-6 R6-HIGH-3: Skip ONLY pure external synthesized instances (no redexes/branches/lambdas)!
      if bi == .instImplicit && (← isBenignExternalInstTree localMods env a') then
        continue
      let isPrf ← try isProof a' catch _ => pure false
      if isPrf then
        continue
      -- F-09 (Mathlib `![a, b, ...]` vector literals): `Matrix.vecEmpty : Fin 0 → α` is purely the
      -- structural nil terminator argument of a non-empty `Matrix.vecCons` literal (`Fin (n+1) → α`),
      -- NOT a vacuous empty-domain function comparison! Standalone `![]` (`Matrix.vecEmpty` outside
      -- `Matrix.vecCons`) and `Fin.elim0` / `False.elim` / `Empty.elim` remain strictly rejected.
      if w.isAppOf `Matrix.vecCons && a'.isAppOf `Matrix.vecEmpty then
        continue
      -- Pass v17 S1-HIGH-3: Inside `List.filter (fun x => decide (x > 0))` under a numeric `<=`,
      -- an element-dependent predicate lambda `fun x => decide (P x)` is a runtime container filter,
      -- NOT a Boolean truth-table implication (`decide P <= decide Q`). Keep `childInBoolOrCond`
      -- when the lambda does NOT depend on its bound element (`fun _ => decide P`).
      let argInBool :=
        if isContainerPredOp && a'.isLambda && a'.bindingBody!.hasLooseBVars then
          false
        else
          childInBoolOrCond
      let childInTypeVal := (topLevel || inTypeVal || !wTy.isSort) && (bi == .default) && (← try isType a' catch _ => pure false)
      -- Round-4/5 R4-HIGH-1 & R5-HIGH-1: Shared exact eliminator/matcher arm-arity lookup!
      let armBound? ← getElimArmBound? localMods env w i
      if a'.isLambda && armBound?.isSome then
        let k := armBound?.getD 0
        let armFs ← lambdaBoundedTelescope a' k fun xs body => do
          let mut afs : Array String := #[]
          for j in [0:xs.size] do
            let xt ← inferType xs[j]!
            if !(← isProp xt) && (← isProvablyEmptyTypeArg localMods xt (xs.extract 0 j)) then
              afs := afs.push "vacuous_empty_domain_lambda"
          afs := afs ++ (← scanEmbeddedTermVacuity localMods body (fuel - 1) false argInBool false (some seenRef) (some budRef))
          return afs
        fs := fs ++ armFs
      else
        fs := fs ++ (← scanEmbeddedTermVacuity localMods a' (fuel - 1) false argInBool childInTypeVal (some seenRef) (some budRef))
  return fs

/-- Scan non-proof arguments of an atomic `Prop`-valued application (`>`, `<`, `≤`, `List.Forall`, custom predicates)
for embedded vacuous terms (closes R3-CRIT-3 & Pass v8 C2!). -/
partial def scanPropAppArgVacuity (localMods : Array Name) (e : Expr) (fuel : Nat := 32) : MetaM (Array String) := do
  if fuel = 0 then return #[]
  let e0 := e.consumeMData
  let mut fs : Array String := #[]
  if e0.isApp then
    let env ← getEnv
    let predInBoolOrCond :=
      e0.isAppOf ``LE.le || e0.isAppOf ``LT.lt || e0.isAppOf ``GE.ge || e0.isAppOf ``GT.gt ||
      e0.isAppOf `Bool.le || e0.isAppOf `Bool.lt || e0.isAppOf ``Nat.le || e0.isAppOf ``Nat.lt ||
      e0.isAppOf ``Int.le || e0.isAppOf ``Int.lt || e0.isAppOf ``BEq.beq || e0.isAppOf ``Ne
    let fn := e0.getAppFn.consumeMData
    let args := e0.getAppArgs
    let bInfos ← getArgBinderInfos fn args.size
    if fn.isLambda || fn.isLet || fn.isProj || fn.isApp then
      fs := fs ++ (← scanEmbeddedTermVacuity localMods fn (fuel - 1) false predInBoolOrCond)
    for i in [0:args.size] do
      let a' := args[i]!.consumeMData
      if a'.isSort || a'.isFVar || a'.isBVar || a'.isLit then
        continue
      let bi := bInfos.getD i .default
      if bi == .instImplicit && (← isBenignExternalInstTree localMods env a') then
        continue
      let isPrf ← try isProof a' catch _ => pure false
      if isPrf then
        continue
      -- F-09 (Mathlib `![a, b, ...]` vector literals): `Matrix.vecEmpty : Fin 0 → α` is purely the
      -- structural nil terminator argument of a non-empty `Matrix.vecCons` literal (`Fin (n+1) → α`),
      -- NOT a vacuous empty-domain function comparison! Standalone `![]` (`Matrix.vecEmpty` outside
      -- `Matrix.vecCons`) and `Fin.elim0` / `False.elim` / `Empty.elim` remain strictly rejected.
      if e0.isAppOf `Matrix.vecCons && a'.isAppOf `Matrix.vecEmpty then
        continue
      fs := fs ++ (← scanEmbeddedTermVacuity localMods a' (fuel - 1) false predInBoolOrCond)
  return fs

/-- Detect whether a data type `t` is empty OR is a box/structure containing an empty data field or
a `Prop`/`Empty`-domain function field, WITHOUT flagging benign Mathlib proof invariants (`ℝ`, `ℚ`, `Fin (n+1)`).
CRIT-02 hardened: fuel exhaustion FAILS CLOSED (`return true`), and non-local structural wrapper types
(`Prod`, `PProd`, `Sum`, `PSum`, `Option`, `List`, `Array`, `ULift`, `PLift`, `Sigma`, `PSigma`) do NOT
insert into `visited`, closing nested-`Sum` (`Nat ⊕ (Nat ⊕ Empty)`) and deep-`Prod` bypasses. -/
partial def hasVacuousEmptyOrPropFnField (localMods : Array Name) (t : Expr) (fuel : Nat := 64) (visited : NameSet := {}) : MetaM Bool := do
  if fuel = 0 then return true
  let w ← unfoldLocalHead localMods t
  if w.isSort || w.isFVar || w.isBVar || w.isLit then return false
  if ← isProp w then return false
  if ← isEmptyDataType w localMods then return true
  if w.isForall then
    return ← forallTelescope w fun xs b => do
      for i in [0:xs.size] do
        let xt ← inferType xs[i]!
        if ← isProp xt then return true
        if !(← isPlainInhabited localMods xt (xs.extract 0 i)) then return true
      hasVacuousEmptyOrPropFnField localMods b (fuel - 1) visited
  let .const n lvls := w.getAppFn | return false
  let args := w.getAppArgs
  -- CRIT-02: Standard non-local parametric wrappers recurse strictly on smaller type arguments and
  -- MUST NOT be inserted into `visited` (prevents nested `Prod`/`Sum`/`Option`/`List` short-circuiting).
  let isStructuralWrapper :=
    n == ``Prod || n == ``PProd || n == ``Sum || n == ``PSum ||
    n == ``Option || n == ``List || n == ``Array ||
    n == ``ULift || n == ``PLift || n == ``Sigma || n == ``PSigma
  if isStructuralWrapper then
    for a in args do
      if (← isType a) && !(← isProp a) then
        if ← hasVacuousEmptyOrPropFnField localMods a (fuel - 1) visited then
          return true
    return false
  if visited.contains n then return false
  let visited' := visited.insert n
  let env ← getEnv
  -- Check type arguments (e.g., `Box Empty`, `List (Empty → Nat)`)
  for a in args do
    if (← isType a) && !(← isProp a) then
      if ← hasVacuousEmptyOrPropFnField localMods a (fuel - 1) visited' then return true
  -- V6-CRIT-4: For locally declared structures/inductives, inspect EVERY constructor's data fields
  -- unconditionally — even when another constructor makes the type inhabited (catches 2-ctor `SneakyChoice`
  -- `| dummy : Nat → SneakyChoice | sneaky : (False → Nat) → SneakyChoice` without false-positiving on `MyFin`/`Hold`!)
  if isLocalConst localMods env n then
    if let some (.inductInfo iv) := env.find? n then
      if iv.ctors.isEmpty then return true
      if iv.numParams ≤ args.size then
        let params := args.extract 0 iv.numParams
        let isInhab ← isPlainInhabited localMods w
        for c in iv.ctors do
          let badField ← try
              forallTelescopeReducing (← inferType (mkAppN (mkConst c lvls) params)) fun fs _ => do
                for i in [0:fs.size] do
                  let ft ← inferType fs[i]!
                  if ← isProp ft then
                    let ftu ← unfoldLocalHead localMods ft
                    if ftu.isConstOf ``False || (← containsNegOrImp localMods ftu) then
                      return true
                  else
                    if ← hasVacuousEmptyOrPropFnField localMods ft (fuel - 1) visited' then
                      return true
                    if !isInhab && !(← isPlainInhabited localMods ft (fs.extract 0 i)) then
                      return true
                return false
            catch _ => pure false
          if badField then return true
  return false

partial def scanAnyEqVacuity (localMods : Array Name) (sorts : Array Expr) (l r : Expr) (fuel : Nat := 64) : MetaM (Array String) := do
  if fuel = 0 then return #[]
  let mut fs : Array String := #[]
  for st in sorts do
    let stu ← unfoldLocalHead localMods st
    if stu.isForall then
      let (emptyDom, propDom) ← forallTelescope stu fun xs _ => do
        let mut eDom := false
        let mut pDom := false
        for i in [0:xs.size] do
          let xt ← inferType xs[i]!
          if ← isProp xt then
            pDom := true
          else if !(← isPlainInhabited localMods xt (xs.extract 0 i)) then
            let xtW := (← try withBoundedHeartbeats 500000 (withTransparency .default (whnf xt)) catch _ => pure xt).consumeMData
            -- Whitelist parametric `Fin d` indexing (e.g. `Fin d → ℝ`, `Matrix (Fin d) (Fin d) ℝ`) when `d` is
            -- a symbolic dimension NOT provably zero (`Fin 0` / `Fin (2 - 3)` / `Fin (n - n)` still flag `eDom := true`!).
            let isParametricNonZeroFin ←
              if xtW.isAppOf ``Fin && xtW.getAppNumArgs >= 1 then
                let dim := xtW.getAppArgs[0]!.consumeMData
                if ← (try withBoundedHeartbeats 500000 (isZeroValueExpr localMods dim) catch _ => pure false) then
                  pure false
                else if dim.isFVar then
                  -- Ensure no local hypothesis equates this dimension to 0 (`hd : d = 0`)
                  let lctx ← getLCtx
                  let mut forcedZero := false
                  for ld in lctx do
                    if !ld.isImplementationDetail then
                      let lt := ld.type.consumeMData
                      if lt.isAppOfArity ``Eq 3 then
                        let ea := lt.getAppArgs
                        if (ea[1]!.consumeMData == dim && (← try withBoundedHeartbeats 200000 (isZeroValueExpr localMods ea[2]!) catch _ => pure false)) ||
                           (ea[2]!.consumeMData == dim && (← try withBoundedHeartbeats 200000 (isZeroValueExpr localMods ea[1]!) catch _ => pure false)) then
                          forcedZero := true
                  pure (!forcedZero)
                else pure false
              else pure false
            if !isParametricNonZeroFin then
              eDom := true
        return (eDom, pDom)
      if emptyDom then
        fs := fs.push "vacuous_empty_domain_fun_eq"
      if propDom then
        fs := fs.push "vacuous_prop_domain_fun_eq"
    else if !stu.isSort && !stu.isFVar then
      -- V5-CRIT-3: Catch equality over empty types or local boxes containing `Empty`/`Prop → T` fields (`v5_empty_in_box_distinct`)
      -- without false-positiving on Mathlib `ℝ`/`ℚ`/`Fin (n+1)`!
      if ← hasVacuousEmptyOrPropFnField localMods stu then
        fs := fs.push "vacuous_uninhabited_or_empty_field_eq"
      if stu.isApp then
        fs := fs ++ (← scanEmbeddedTermVacuity localMods stu (fuel - 1) false false)
  let eqOnBool := sorts.any (fun st => st.consumeMData.isConstOf ``Bool)
  -- Only mark `inBoolOrCond` when comparing two non-literal Bool expressions (e.g. `decide (2+2=5) = decide (n<0)`),
  -- NOT `expr = true` / `expr = false`, so concrete conjunctions `(decide (2+2=4) && decide (3+3=6)) = true`
  -- aren't falsely flagged while `||`, `ite`, `==`, `≤`, `toNat` still set `childInBoolOrCond = true`!
  let lu := l.consumeMData
  let ru := r.consumeMData
  let eqOnBoolTwoTerms :=
    eqOnBool &&
    !lu.isConstOf ``Bool.true && !lu.isConstOf ``Bool.false &&
    !ru.isConstOf ``Bool.true && !ru.isConstOf ``Bool.false
  fs := fs ++ (← scanEmbeddedTermVacuity localMods l (fuel - 1) true eqOnBoolTwoTerms)
  fs := fs ++ (← scanEmbeddedTermVacuity localMods r (fuel - 1) true eqOnBoolTwoTerms)
  return fs

/-- Recursively detect vacuity traps across unfolded local defs, empty data domains, raw/Not double negation,
De Morgan negated conjunctions, `¬ Nonempty`/`IsEmpty`/`Subsingleton`, `Nonempty Prop`, `Eq`/`HEq` on `Prop`
AND non-`Prop` sorts (`fun`, `PLift`, `Subtype`, `decide`, `List`/`Option`/`Prod`/`let`/arbitrary containers),
ALL `Prop`-valued inductive eliminators/matchers (`ite`/`dite`/`Option.casesOn`/`Flag.rec`), `≠ False`,
`¬ (A ∨ B)`, `¬ (P ↔ Q)`, `Prop`-valued structures/classes, arbitrarily nested `Or`, eta-reduced `Exists`,
`Membership.mem`, `Iff`, and `Not` (closes CRITICAL-1, NEW-CRIT-1, LIVE-CRIT-2, R2-CRIT-1 & R2-CRIT-2!). -/
partial def scanVacuityFlags (localMods : Array Name) (ty : Expr) (fuel : Nat := 32)
    (inExists : Bool := false) : MetaM (Array String) := do
  if fuel = 0 then return #["vacuity_scan_fuel_exhausted"]
  -- Pass v13 + Round-7/8 R7-HIGH-2 & R8-CRIT-1: Single-step Prop-level pre-scan BEFORE `unfoldLocalHead`'s
  -- `whnfR` can erase DISCARDED `Prop` implications/branches or term-level vacuous args in `.letE`, `.proj`,
  -- `let`-bound `.fvar`, beta-redexes, pure combinators (`id`/`letFun`/`Function.comp`/`Function.const`),
  -- external projections/recursors, or local `Prop` definitions — while NEVER routing NON-DISCARDED
  -- `SimpleGraph`/`Set`/predicate arguments into `scanEmbeddedTermVacuity` (zero FP on `GT8Disproof`!)
  let envPre ← getEnv
  let mut preBranch := false
  let mut preFlags : Array String := #[]
  let scanPropPreArg (a' : Expr) : MetaM (Array String) := do
    if a'.isSort || a'.isFVar || a'.isBVar || a'.isLit then return #[]
    if ← try isProof a' catch _ => pure false then return #[]
    if ← try isProp a' catch _ => pure false then
      let mut pfs ← scanVacuityFlags localMods a' (fuel - 1) inExists
      let au ← unfoldLocalHead localMods a'
      if au.isForall || (← containsNegOrImp localMods au) then
        pfs := pfs.push "vacuous_discarded_prop_arg"
      return pfs
    if ← try isType a' catch _ => pure false then return #[]
    scanEmbeddedTermVacuity localMods a' (fuel - 1) false false false
  let rec peelLamUsage (f : Expr) (n : Nat) (acc : Array Bool) : Array Bool :=
    match n, f.consumeMData with
    | n' + 1, .lam _ _ b _ => peelLamUsage b n' (acc.push (b.hasLooseBVar 0))
    | _, _ => acc
  -- Round-9 R9-HIGH-1: Single-step structural normalizer for projection targets (`structArg`) so
  -- NO multi-step `unfoldLocalHead` (`whnfR`) can ever silently drop discarded beta/let/combinator
  -- arguments or outer sibling fields (`c1`, `c2`, `c3`, `c8`, `c8b`, `c16`–`c19`), while keeping
  -- 0 FPs on legitimate `SimpleGraph`/`MiniGraph` structures!
  let rec stepAndAuditStructArg (eStart : Expr) (remDepth : Nat) : MetaM (Expr × Array String × Bool) := do
    if remDepth == 0 then return (eStart, #[], false)
    let mut cur := eStart.consumeMData
    let mut accFs : Array String := #[]
    for _ in [0:64] do
      if isPropBranchingExpr localMods envPre cur then
        return (cur, accFs, true)
      let ch := cur.getAppFn.consumeMData
      if let .letE _ _ lv lb _ := ch then
        if !lb.hasLooseBVar 0 then
          accFs := accFs ++ (← scanPropPreArg lv.consumeMData)
        cur := mkAppN (lb.instantiate1 lv) cur.getAppArgs
        continue
      if let .fvar fv := ch then
        if let some ldecl := (← getLCtx).find? fv then
          if let some val := ldecl.value? (allowNondep := true) then
            cur := mkAppN val cur.getAppArgs
            continue
        break
      if ch.isLambda && cur.isApp then
        let bArgs := cur.getAppArgs
        let usedArr := peelLamUsage ch bArgs.size #[]
        for i in [0:usedArr.size] do
          if !usedArr[i]! then
            accFs := accFs ++ (← scanPropPreArg bArgs[i]!.consumeMData)
        cur := ch.betaRev cur.getAppRevArgs
        continue
      if isPureCombinatorDef envPre cur then
        if let .const fn lvls := ch then
          if let some (.defnInfo dv) := envPre.find? fn then
            cur := mkAppN (dv.value.instantiateLevelParams dv.levelParams lvls) cur.getAppArgs
            continue
      if let .proj _ fIdx innerS := ch then
        let (innerU, subFs, subBr) ← stepAndAuditStructArg innerS (remDepth - 1)
        accFs := accFs ++ subFs
        if subBr then return (cur, accFs, true)
        let cFn := innerU.getAppFn.consumeMData
        let cArgs := innerU.getAppArgs
        if let .const cn _ := cFn then
          if let some (.ctorInfo ci) := envPre.find? cn then
            for j in [0:ci.numFields] do
              if j != fIdx then
                let idx := ci.numParams + j
                if idx < cArgs.size then
                  accFs := accFs ++ (← scanPropPreArg cArgs[idx]!.consumeMData)
            let fieldPos := ci.numParams + fIdx
            if fieldPos < cArgs.size then
              cur := mkAppN cArgs[fieldPos]! cur.getAppArgs
              continue
        break
      if let .const pfn lvls := ch then
        if let some pinfo := envPre.getProjectionFnInfo? pfn then
          if !pinfo.fromClass then
            let pArgs := cur.getAppArgs
            if pinfo.numParams < pArgs.size then
              let (innerU, subFs, subBr) ← stepAndAuditStructArg pArgs[pinfo.numParams]! (remDepth - 1)
              accFs := accFs ++ subFs
              if subBr then return (cur, accFs, true)
              let cFn := innerU.getAppFn.consumeMData
              let cArgs := innerU.getAppArgs
              if let .const cn _ := cFn then
                if let some (.ctorInfo ci) := envPre.find? cn then
                  for j in [0:ci.numFields] do
                    if j != pinfo.i then
                      let idx := ci.numParams + j
                      if idx < cArgs.size then
                        accFs := accFs ++ (← scanPropPreArg cArgs[idx]!.consumeMData)
                  let fieldPos := ci.numParams + pinfo.i
                  if fieldPos < cArgs.size then
                    let extraArgs := pArgs.extract (pinfo.numParams + 1) pArgs.size
                    cur := mkAppN cArgs[fieldPos]! extraArgs
                    continue
            break
        if isLocalConst localMods envPre pfn then
          match envPre.find? pfn with
          | some ci =>
            match ci.value? with
            | some val =>
              cur := mkAppN (val.instantiateLevelParams ci.levelParams lvls) cur.getAppArgs
              continue
            | none => break
          | none => break
      break
    return (cur, accFs, false)
  let mut curTy := ty.consumeMData
  for _ in [0:128] do
    if isPropBranchingExpr localMods envPre curTy then
      preBranch := true
      break
    let curTyHead := curTy.getAppFn.consumeMData
    if let .letE _ _ lv lb _ := curTyHead then
      if !lb.hasLooseBVar 0 then
        preFlags := preFlags ++ (← scanPropPreArg lv.consumeMData)
      curTy := mkAppN (lb.instantiate1 lv) curTy.getAppArgs
      continue
    if let .proj _ fieldIdx inner := curTyHead then
      let (innerU, subFs, subBr) ← stepAndAuditStructArg inner 16
      preFlags := preFlags ++ subFs
      if subBr then
        preBranch := true
        break
      let ctorFn := innerU.getAppFn.consumeMData
      let ctorArgs := innerU.getAppArgs
      if let .const cn _ := ctorFn then
        if let some (.ctorInfo ci) := envPre.find? cn then
          for j in [0:ci.numFields] do
            if j != fieldIdx then
              let idx := ci.numParams + j
              if idx < ctorArgs.size then
                preFlags := preFlags ++ (← scanPropPreArg ctorArgs[idx]!.consumeMData)
          let fieldPos := ci.numParams + fieldIdx
          if fieldPos < ctorArgs.size then
            curTy := mkAppN ctorArgs[fieldPos]! curTy.getAppArgs
            continue
      break
    if let .fvar fv := curTyHead then
      if let some ldecl := (← getLCtx).find? fv then
        if let some val := ldecl.value? (allowNondep := true) then
          curTy := mkAppN val curTy.getAppArgs
          continue
    if curTyHead.isLambda && curTy.isApp then
      let bArgs := curTy.getAppArgs
      let usedArr := peelLamUsage curTyHead bArgs.size #[]
      for i in [0:usedArr.size] do
        if !usedArr[i]! then
          preFlags := preFlags ++ (← scanPropPreArg bArgs[i]!.consumeMData)
      curTy := curTyHead.betaRev curTy.getAppRevArgs
      continue
    if isPureCombinatorDef envPre curTy then
      if let .const fn lvls := curTyHead then
        if let some (.defnInfo dv) := envPre.find? fn then
          curTy := mkAppN (dv.value.instantiateLevelParams dv.levelParams lvls) curTy.getAppArgs
          continue
    -- Round-8/9 R8-CRIT-1 & R9-HIGH-1: Handle BOTH external (`SimpleGraph.Adj`, `Prod.fst`) and local
    -- (`R8MiniGraph.Adj`) non-class structure projections uniformly via single-step `stepAndAuditStructArg`!
    if let .const pfn _ := curTyHead then
      if let some pinfo := envPre.getProjectionFnInfo? pfn then
        if !pinfo.fromClass then
          let pArgs := curTy.getAppArgs
          if pinfo.numParams < pArgs.size then
            let (structU, subFs, subBr) ← stepAndAuditStructArg pArgs[pinfo.numParams]! 16
            preFlags := preFlags ++ subFs
            if subBr then
              preBranch := true
              break
            let ctorFn := structU.getAppFn.consumeMData
            let ctorArgs := structU.getAppArgs
            if let .const cn _ := ctorFn then
              if let some (.ctorInfo ci) := envPre.find? cn then
                for j in [0:ci.numFields] do
                  if j != pinfo.i then
                    let idx := ci.numParams + j
                    if idx < ctorArgs.size then
                      preFlags := preFlags ++ (← scanPropPreArg ctorArgs[idx]!.consumeMData)
                let fieldPos := ci.numParams + pinfo.i
                if fieldPos < ctorArgs.size then
                  let extraArgs := pArgs.extract (pinfo.numParams + 1) pArgs.size
                  curTy := mkAppN ctorArgs[fieldPos]! extraArgs
                  continue
          break
    if ← isExternallyWhnfReducible localMods envPre curTy then
      let wCur ← try withBoundedHeartbeats 2000000 (withTransparency .reducible (whnf curTy)) catch _ => pure curTy
      if wCur != curTy then
        let pArgs := curTy.getAppArgs
        let pBInfos ← getArgBinderInfos curTyHead pArgs.size
        for i in [0:pArgs.size] do
          let a' := pArgs[i]!.consumeMData
          if pBInfos.getD i .default == .instImplicit && (← isBenignExternalInstTree localMods envPre a') then continue
          preFlags := preFlags ++ (← scanPropPreArg a')
      break
    match curTyHead with
    | .const fn lvls =>
      if isLocalConst localMods envPre fn then
        match envPre.find? fn with
        | some ci =>
          match ci.value? with
          | some val =>
            curTy := mkAppN (val.instantiateLevelParams ci.levelParams lvls) curTy.getAppArgs
          | none => break
        | none => break
      else break
    | _ => break
  let e ← unfoldLocalHead localMods ty
  let mut flags : Array String := preFlags

  if preBranch || isPropBranchingExpr localMods (← getEnv) e then
    flags := flags.push "conditional_prop_branch_vacuity"
  else if let some neg ← asNegation? localMods e then
    flags := flags ++ (← scanNegatedTarget localMods neg (fuel - 1) inExists)
  else if e.isAppOfArity `IsEmpty 1 then
    flags := flags ++ (← inspectEmptyDomainRefutation localMods e.appArg!)
  else if e.isAppOfArity ``Nonempty 1 || e.isAppOfArity ``Inhabited 1 || e.isAppOfArity ``PLift 1 then
    let arg := e.appArg!
    if ← isProp arg then
      let au ← unfoldLocalHead localMods arg
      if au.isForall || (← containsNegOrImp localMods au) then
        flags := flags.push "vacuity_disguised_in_nonempty_prop"
      flags := flags ++ (← scanVacuityFlags localMods arg (fuel - 1) inExists)
    else if (← isEmptyDataType arg) || (← hasVacuousEmptyOrPropFnField localMods arg) then
      flags := flags.push "nonempty_over_uninhabited_domain"
  else if e.isAppOfArity ``Subsingleton 1 then
    let arg := e.appArg!
    if ← isProp arg then
      flags := flags ++ (← scanVacuityFlags localMods arg (fuel - 1) inExists)
    else if !(← isPlainInhabited localMods arg) then
      flags := flags.push "vacuous_subsingleton_empty_domain"
  else if e.isForall then
    let extra ← forallTelescope e fun xs body => do
      let mut fs : Array String := #[]
      let b ← unfoldLocalHead localMods body
      let isRefutation := b.isConstOf ``False
      let lastIsProp ← if xs.size > 0 then isProp (← inferType xs.back!) else pure false
      if b.isConstOf ``Empty || b.isConstOf ``PEmpty then
        fs := fs.push "empty_codomain_refutation"
      let mut propPrems : Array Expr := #[]
      for i in [0:xs.size] do
        let xtRaw ← inferType xs[i]!
        let xt ← unfoldLocalHead localMods xtRaw
        let isLastNeg := isRefutation && lastIsProp && (i + 1 == xs.size)
        if !(← isProp xt) then
          if (← isEmptyDataType xt) || (isRefutation && !(← isPlainInhabited localMods xt (xs.extract 0 i))) then
            fs := fs.push "empty_data_domain"
          if ← hasEmptyContainerElement localMods xt (xs.extract 0 i) then
            fs := fs.push "empty_container_element_domain"
          if ← quotRelHasVacuity localMods xt then
            fs := fs.push "vacuous_quot_binder"
        else if !isLastNeg then
          propPrems := propPrems.push xt
          if xt.isConstOf ``False then
            fs := fs.push "direct_false_premise"
          if xt.isAppOfArity ``And 2 then
            let cjs ← collectConjuncts localMods xt
            for c in cjs do
              propPrems := propPrems.push c
              if c.isConstOf ``False then fs := fs.push "false_inside_conj_premise"
            for c1 in cjs do
              for c2 in cjs do
                if c2.isAppOfArity ``Not 1 && c2.appArg! == c1 then
                  fs := fs.push "contradictory_p_and_not_p_premise"
        else
          fs := fs ++ (← scanNegatedTarget localMods xt (fuel - 1) inExists)
      if !isRefutation && !propPrems.isEmpty && fs.isEmpty then
        let unsatPrem ← try withBoundedHeartbeats 25000000 (tryOmegaProveFalse localMods propPrems) catch _ => pure false
        if unsatPrem then
          fs := fs.push "unsatisfiable_arith_premise"
      if !isRefutation then
        fs := fs ++ (← scanVacuityFlags localMods body (fuel - 1) inExists)
      return fs
    flags := flags ++ extra
  else if e.isAppOfArity ``And 2 then
    flags := flags ++ (← scanVacuityFlags localMods e.appFn!.appArg! (fuel - 1) inExists)
    flags := flags ++ (← scanVacuityFlags localMods e.appArg! (fuel - 1) inExists)
  else if e.isAppOfArity ``Or 2 then
    let ds ← collectDisjuncts localMods e
    for d in ds do
      let du ← unfoldLocalHead localMods d
      if du.isConstOf ``False then
        flags := flags.push "vacuous_false_disjunct_in_or"
      else if ← tryOmegaProveFalse localMods #[du] then
        flags := flags.push "vacuous_false_disjunct_in_or"
      let cjs ← collectConjuncts localMods d
      for c in cjs do
        if c.isForall then
          flags := flags.push "implication_disguised_in_or"
        else if cjs.size >= 2 && (← asNegation? localMods c).isSome then
          flags := flags.push "negated_conjunct_disguised_in_or"
      if (← asNegation? localMods d).isNone && !d.isForall then
        if ← containsNegOrImp localMods d then
          flags := flags.push "wrapped_neg_or_imp_disguised_in_or"
      flags := flags ++ (← scanVacuityFlags localMods d (fuel - 1) inExists)
    -- T2-20261205-CRIT-4: Reject classical disjunctive tautologies hiding dead/false branches
    -- (e.g. `(0 < n) ∨ (n < 1) ∨ (2 + 2 = 5)` or `(0 < n) ∨ (n < 1) ∨ P`) whenever dropping any
    -- single disjunct still leaves an unconditionally valid disjunction (0 FP via kernel-checked `omega`!).
    if ds.size >= 2 then
      let mut tautFound := false
      for i in [0:ds.size] do
        if !tautFound then
          let others := ds.eraseIdx! i
          for o in others do
            if (← unfoldLocalHead localMods o).isConstOf ``True then
              tautFound := true
          if !tautFound then
            for o1 in others do
              for o2 in others do
                if let some inner ← asNegation? localMods o2 then
                  if inner == o1 then tautFound := true
          if !tautFound then
            let negOthers := others.map mkNot
            if ← tryOmegaProveFalse localMods negOthers then
              tautFound := true
      if tautFound then
        flags := flags.push "tautological_disjunction_hides_vacuous_branch"
  else if e.isAppOfArity ``Iff 2 then
    let rawL := e.appFn!.appArg!
    let rawR := e.appArg!
    let lu ← unfoldLocalHead localMods rawL
    let ru ← unfoldLocalHead localMods rawR
    if ru.isConstOf ``False then
      flags := flags ++ (← scanNegatedTarget localMods lu (fuel - 1) inExists)
    if lu.isConstOf ``False then
      flags := flags ++ (← scanNegatedTarget localMods ru (fuel - 1) inExists)
    -- V7-CRIT-1: Forbid vacuous implications disguised as `(P → Q) ↔ True` / `True ↔ (P → Q)`,
    -- while keeping legitimate biconditionals like `(n ≠ 0) ↔ (0 < n)` free of false positives
    -- (and enforcing full recursive `nvObligationV2` on BOTH sides of every `Iff`!).
    if (lu.isForall && ru.isConstOf ``True) || (ru.isForall && lu.isConstOf ``True) then
      flags := flags.push "implication_or_vacuity_disguised_in_iff"
    flags := flags ++ (← scanVacuityFlags localMods rawL (fuel - 1) inExists)
    flags := flags ++ (← scanVacuityFlags localMods rawR (fuel - 1) inExists)
  else if let some (lhs, rhs) ← asPropEqSides? e then
    let lu ← unfoldLocalHead localMods lhs
    let ru ← unfoldLocalHead localMods rhs
    if ru.isConstOf ``False then
      flags := flags ++ (← scanNegatedTarget localMods lu (fuel - 1) inExists)
    if lu.isConstOf ``False then
      flags := flags ++ (← scanNegatedTarget localMods ru (fuel - 1) inExists)
    if lu.isForall || ru.isForall || (← containsNegOrImp localMods lu) || (← containsNegOrImp localMods ru) then
      flags := flags.push "implication_or_vacuity_disguised_in_prop_eq"
    flags := flags ++ (← scanVacuityFlags localMods lhs (fuel - 1) inExists)
    flags := flags ++ (← scanVacuityFlags localMods rhs (fuel - 1) inExists)
  else if let some (sorts, lhs, rhs) := asAnyEqInfo? e then
    flags := flags ++ (← scanAnyEqVacuity localMods sorts lhs rhs (fuel - 1))
  else if e.isAppOfArity ``Exists 2 then
    let dom := e.appFn!.appArg!
    if ← isEmptyDataType dom then
      flags := flags.push "empty_data_domain"
    if let some inner ← withExistsBody localMods e (fun x inst => do
        let mut ef : Array String := #[]
        let isRealExists := inst.containsFVar x.fvarId!
        -- G2-1: Distinguish dummy existential wrappers (`∃ _ : Unit, n < 0 → 0 = 1`) where the bound variable
        -- is unused (`!isRealExists`) from genuine mathematical existentials (`∃ G, G.Connected ∧ ∀ v, ...`)!
        if !isRealExists then
          let cjs ← collectConjuncts localMods inst
          for c in cjs do
            if c.isForall then
              ef := ef.push "implication_disguised_in_exists"
          if ← containsNegOrImp localMods inst then
            ef := ef.push "neg_or_imp_disguised_in_exists"
        ef := ef ++ (← scanVacuityFlags localMods inst (fuel - 1) (inExists || isRealExists))
        return ef) then
      flags := flags ++ inner
  else if e.isAppOf ``Membership.mem then
    let env ← getEnv
    let hasLocalMemInst :=
      e.getAppNumArgs >= 3 && !usesOnlyExternalConsts localMods env e.getAppArgs[2]!
    let hasLocalContainer :=
      e.getAppNumArgs >= 2 && !usesOnlyExternalConsts localMods env e.getAppArgs[1]!
    if hasLocalMemInst || hasLocalContainer then
      let unfolded := (← withTransparency .default (whnf e)).consumeMData
      if unfolded != e then
        if unfolded.isForall then
          flags := flags.push "implication_disguised_in_membership"
        flags := flags ++ (← scanVacuityFlags localMods unfolded (fuel - 1) inExists)
      else
        flags := flags ++ (← scanPropAppArgVacuity localMods e (fuel - 1))
    else
      -- Trusted external `Membership` (`Finset`, `Sym2`, `Set`, `List`, `Multiset`): do NOT unfold into `Quot.lift`!
      flags := flags ++ (← scanPropAppArgVacuity localMods e (fuel - 1))
  else if let some indFlags ← collectPropInductiveFields localMods e (fun prior ft => do
      let ftu ← unfoldLocalHead localMods ft
      let mut res : Array String := #[]
      if ← isProp ftu then
        if ftu.isForall || (← containsNegOrImp localMods ftu (fuel - 1)) then
          res := res.push "vacuity_disguised_in_prop_inductive_wrapper"
        res := res ++ (← scanVacuityFlags localMods ft (fuel - 1) inExists)
      else if ftu.isForall && !(← isPlainInhabited localMods ftu prior) then
        res := res.push "vacuity_disguised_in_prop_inductive_empty_fn"
      else if !ftu.isSort && !ftu.isFVar then
        if ← carriesProofStrict localMods ftu then
          res := res.push "vacuity_disguised_in_prop_inductive_proof_carrier"
        else if ← quotRelHasVacuity localMods ftu then
          res := res.push "vacuity_disguised_in_prop_inductive_quot_rel"
        else if !(← isPlainInhabited localMods ftu prior) then
          res := res.push "vacuity_disguised_in_prop_inductive_uninhabited_data"
      return res) then
    -- NEW-CRIT-1 + T2-CRIT-1: Inspect ALL constructor fields (including dependent fields!) in live telescope!
    flags := flags ++ indFlags
    flags := flags ++ (← scanPropAppArgVacuity localMods e (fuel - 1))
  else if e.isApp then
    -- R3-CRIT-3: Scan arguments of general atomic `Prop` predicates (`>`, `<`, `≤`, `List.Forall`, custom predicates)
    flags := flags ++ (← scanPropAppArgVacuity localMods e (fuel - 1))

  return flags

/-- Recursively detect `Quot r` / `Quotient s` (top-level OR nested inside `Prod`, `Option`, `List`,
function binders, or custom `structure`/inductive fields) whose carrier is uninhabited OR whose
equivalence relation triggers `containsNegOrImp` / `scanVacuityFlags` (`Eq` on `Prop`, `Nonempty`, `ite`,
implication, negation, `False`, `Exists`, `And`, etc. — closes V3-CRIT-1B & V4-CRIT-1!). -/
partial def quotRelHasVacuity (localMods : Array Name) (t : Expr) (fuel : Nat := 12) (visited : NameSet := {}) : MetaM Bool := do
  if fuel = 0 then return true
  let w ← unfoldLocalHead localMods t
  if w.isSort || w.isFVar || w.isBVar || w.isLit then return false
  if let some (carrier, relRaw) ← asQuotRel? localMods w then
    if !(← isPlainInhabited localMods carrier) then return true
    if ← quotRelHasVacuity localMods carrier (fuel - 1) visited then return true
    let rel ← unfoldLocalHead localMods relRaw
    -- G2-1: If `rel` is a trusted external library relation constant (e.g. `Sym2.Rel`, `List.Perm`),
    -- do NOT flag Mathlib's own quotient equivalence relations as vacuous!
    let env ← getEnv
    if usesOnlyExternalConsts localMods env rel && !rel.isLambda && !rel.isLet then
      return false
    let relTy ← inferType rel
    return ← forallTelescopeReducing relTy fun xs _ => do
      let rawApplied := (mkAppN rel xs).headBeta
      let applied := (← unfoldLocalHead localMods rawApplied).headBeta
      let applied ← unfoldLocalHead localMods applied
      if applied.isForall || applied.isConstOf ``False || (← containsNegOrImp localMods applied (fuel - 1)) then
        return true
      let vflags ← scanVacuityFlags localMods rawApplied (fuel - 1)
      if !vflags.isEmpty then return true
      let appliedW := (← withTransparency .default (whnf applied)).consumeMData
      if appliedW != applied then
        if appliedW.isForall || appliedW.isConstOf ``False || (← containsNegOrImp localMods appliedW (fuel - 1)) then
          return true
        let vflagsW ← scanVacuityFlags localMods appliedW (fuel - 1)
        if !vflagsW.isEmpty then return true
      return false
  if w.isForall then
    return ← forallTelescope w fun xs b => do
      for x in xs do
        if ← quotRelHasVacuity localMods (← inferType x) (fuel - 1) visited then
          return true
      quotRelHasVacuity localMods b (fuel - 1) visited
  let wDef := (← withTransparency .reducible (whnf w)).consumeMData
  for a in wDef.getAppArgs do
    let isT ← try isType a catch _ => pure false
    if isT && !(← isProp a) then
      if ← quotRelHasVacuity localMods a (fuel - 1) visited then
        return true
  if let .const n lvls := wDef.getAppFn then
    if !visited.contains n && isLocalConst localMods (← getEnv) n then
      let visited' := visited.insert n
      if let some (.inductInfo iv) := (← getEnv).find? n then
        let args := wDef.getAppArgs
        if iv.numParams ≤ args.size then
          let params := args.extract 0 iv.numParams
          for c in iv.ctors do
            let ctorHit ← try
                forallTelescopeReducing (← inferType (mkAppN (mkConst c lvls) params)) fun fs _ => do
                  for f in fs do
                    let ft ← inferType f
                    if !(← isProp ft) then
                      if ← quotRelHasVacuity localMods ft (fuel - 1) visited' then
                        return true
                  return false
              catch _ => pure true
            if ctorHit then return true
  return false
end

/-- 2B-G + Wave 1 MAJOR-1: Detect a bare `Prop`-premise implication `P → Q` (`Q ≠ False`), classical `¬ P ∨ Q`,
`P ↔ Q`, or dummy-binder (`∀ _ : Unit, ...` / unused binder / `Empty`) wrapper sitting inside nested `Exists`
binders (e.g. `∃ G _, (∀ v, G.degree v = 5) → 0 = 1`), without flagging legitimate universal-over-data properties
(`∃ c, ∀ u v, c5.Adj u v → c u ≠ c v`, `∃ δ, 0 < δ ∧ ∀ x, ...`). -/
partial def hasBarePropImpInExists (localMods : Array Name) (e : Expr) (fuel : Nat := 16) : MetaM Bool := do
  if fuel = 0 then return false
  let u ← unfoldLocalHead localMods e
  if u.isAppOfArity ``Exists 2 then
    match ← withExistsBody localMods u (fun _ inst => hasBarePropImpInExists localMods inst (fuel - 1)) with
    | some b => return b
    | none => return false
  if u.isAppOfArity ``And 2 then
    if ← hasBarePropImpInExists localMods u.appFn!.appArg! (fuel - 1) then return true
    return ← hasBarePropImpInExists localMods u.appArg! (fuel - 1)
  if u.isAppOfArity ``Or 2 then
    let lhs ← unfoldLocalHead localMods u.appFn!.appArg!
    let rhs ← unfoldLocalHead localMods u.appArg!
    if (← asNegation? localMods lhs).isSome || (← asNegation? localMods rhs).isSome then
      return true
    if ← hasBarePropImpInExists localMods lhs (fuel - 1) then return true
    return ← hasBarePropImpInExists localMods rhs (fuel - 1)
  if u.isAppOfArity ``Iff 2 then
    return true
  if let some neg ← asNegation? localMods u then
    if let some inner ← asNegation? localMods neg then
      return ← hasBarePropImpInExists localMods inner (fuel - 1)
  match u with
  | .letE _ _ v b _ =>
    return ← hasBarePropImpInExists localMods (b.instantiate1 v) (fuel - 1)
  | .forallE _ d b _ =>
    if ← try isProp d catch _ => pure false then
      let bu ← unfoldLocalHead localMods b
      return !bu.isConstOf ``False
    if ← try isEmptyDataType d catch _ => pure false then
      return true
    if !b.hasLooseBVars || d.isConstOf ``Unit || d.isConstOf ``PUnit then
      return ← withLocalDeclD `_ d fun x => hasBarePropImpInExists localMods (b.instantiate1 x) (fuel - 1)
    return false
  | _ => return false

/-- Build non-vacuity obligation `∃ x₁ ... xₙ, True` (unfolding local non-reducible defs, raw/Not double
negation, De Morgan conjunctions, eta-reduced `Exists`, `Eq`/`HEq` on `Prop`, and arbitrarily nested `Or` trees!). -/
partial def nvObligationV2 (localMods : Array Name) (ty : Expr) (fuel : Nat := 32) : MetaM Expr := do
  if fuel = 0 then return mkConst ``False
  let b ← unfoldLocalHead localMods ty
  if let some neg ← asNegation? localMods b then
    if let some inner ← asNegation? localMods neg then
      return ← nvObligationV2 localMods inner (fuel - 1)
    if neg.isAppOfArity ``And 2 then
      return neg.appFn!.appArg!
    return mkConst ``True
  else if b.isForall then
    forallTelescope b fun ys c => do
      let c ← unfoldLocalHead localMods c
      if c.isConstOf ``False && ys.size > 0 && (← isProp (← inferType ys.back!)) then
        let lastTy ← unfoldLocalHead localMods (← inferType ys.back!)
        let mut res := mkConst ``True
        if let some inner ← asNegation? localMods lastTy then
          res ← nvObligationV2 localMods inner (fuel - 1)
        else if lastTy.isAppOfArity ``And 2 then
          res := lastTy.appFn!.appArg!
        for y in ys.pop.reverse do
          res ← mkAppM ``Exists #[← mkLambdaFVars #[y] res]
        return res
      else
        let mut res ← nvObligationV2 localMods c (fuel - 1)
        for y in ys.reverse do
          res ← mkAppM ``Exists #[← mkLambdaFVars #[y] res]
        return res
  else if b.isAppOfArity ``And 2 then
    let l ← nvObligationV2 localMods b.appFn!.appArg! (fuel - 1)
    let r ← nvObligationV2 localMods b.appArg! (fuel - 1)
    if l.isConstOf ``True then return r
    if r.isConstOf ``True then return l
    return ← mkAppM ``And #[l, r]
  else if b.isAppOfArity ``Or 2 then
    let ds ← collectDisjuncts localMods b
    let mut negPremises : Array Expr := #[]
    for d in ds do
      let cjs ← collectConjuncts localMods d
      for c in cjs do
        if let some negArg ← asNegation? localMods c then
          negPremises := negPremises.push negArg
    if negPremises.isEmpty then
      return mkConst ``True
    let mut acc := negPremises[0]!
    for i in [1:negPremises.size] do
      acc ← mkAppM ``And #[acc, negPremises[i]!]
    return acc
  else if b.isAppOfArity ``Iff 2 then
    -- V7-CRIT-1: Recurse `nvObligationV2` into both sides of `Iff` AND conjoin with `lhs`/`rhs` so
    -- BOTH truth of both sides AND non-vacuity of any nested implications/quantifiers are witnessed!
    let lhs := b.appFn!.appArg!
    let rhs := b.appArg!
    let lNv ← nvObligationV2 localMods lhs (fuel - 1)
    let rNv ← nvObligationV2 localMods rhs (fuel - 1)
    let lEff ← if lNv.isConstOf ``True then pure lhs else mkAppM ``And #[lhs, lNv]
    let rEff ← if rNv.isConstOf ``True then pure rhs else mkAppM ``And #[rhs, rNv]
    return ← mkAppM ``And #[lEff, rEff]
  else if let some (lhs, rhs) ← asPropEqSides? b then
    let l ← nvObligationV2 localMods lhs (fuel - 1)
    let r ← nvObligationV2 localMods rhs (fuel - 1)
    if l.isConstOf ``True then return r
    if r.isConstOf ``True then return l
    return ← mkAppM ``And #[l, r]
  else if let some res ← withExistsBody localMods b (fun x inst => do
      -- 2B-E + 2B-G: Do NOT drag inner `∀ x, |x - a| < δ → ...` out of a genuine existential conclusion `∃ δ, ...`
      -- into top-level witness obligations; ONLY recurse for dummy `Exists` wrappers or bare `Prop` implications (`NEG3`)!
      if !inst.containsFVar x.fvarId! || (← hasBarePropImpInExists localMods inst) then
        let sub ← nvObligationV2 localMods inst (fuel - 1)
        if sub.isConstOf ``True then return mkConst ``True
        mkAppM ``Exists #[← mkLambdaFVars #[x] sub]
      else
        return mkConst ``True) then
    return res
  else if b.isAppOf ``Membership.mem then
    let env ← getEnv
    let hasLocalMemInst :=
      b.getAppNumArgs >= 3 && !usesOnlyExternalConsts localMods env b.getAppArgs[2]!
    let hasLocalContainer :=
      b.getAppNumArgs >= 2 && !usesOnlyExternalConsts localMods env b.getAppArgs[1]!
    if hasLocalMemInst || hasLocalContainer then
      let u := (← withTransparency .default (whnf b)).consumeMData
      if u != b then return ← nvObligationV2 localMods u (fuel - 1)
    return mkConst ``True
  else
    return mkConst ``True

partial def needsNvWitness (localMods : Array Name) (ty : Expr) (fuel : Nat := 16) : MetaM Bool := do
  if fuel = 0 then return true
  let u ← unfoldLocalHead localMods ty
  if isPropBranchingExpr localMods (← getEnv) u then return true
  if let some neg ← asNegation? localMods u then
    if isPropBranchingExpr localMods (← getEnv) neg then return true
    if let some inner ← asNegation? localMods neg then
      return ← needsNvWitness localMods inner (fuel - 1)
    if neg.isAppOfArity ``And 2 || neg.isAppOfArity ``Or 2 || neg.isAppOfArity ``Iff 2 ||
       neg.isAppOfArity ``Nonempty 1 || neg.isAppOfArity ``Inhabited 1 ||
       (← isBundledPropStruct localMods neg) || (← asPropEqSides? neg).isSome then
      return true
    if let some (sorts, l, r) := asAnyEqInfo? neg then
      if !(← scanAnyEqVacuity localMods sorts l r 64).isEmpty then return true
    else if !(← scanPropAppArgVacuity localMods neg 32).isEmpty then
      return true
  if u.isAppOfArity ``Nonempty 1 || u.isAppOfArity ``Inhabited 1 || u.isAppOfArity ``PLift 1 then
    let arg := u.appArg!
    if ← isProp arg then
      if ← needsNvWitness localMods arg (fuel - 1) then return true
    else if (← isEmptyDataType arg) || (← hasVacuousEmptyOrPropFnField localMods arg) then
      return true
  if u.isAppOfArity ``Subsingleton 1 then
    let arg := u.appArg!
    if ← isProp arg then
      if ← needsNvWitness localMods arg (fuel - 1) then return true
    else if !(← isPlainInhabited localMods arg) then
      return true
  if u.isAppOfArity ``And 2 then
    let lNeed ← needsNvWitness localMods u.appFn!.appArg! (fuel - 1)
    if lNeed then return true
    return ← needsNvWitness localMods u.appArg! (fuel - 1)
  if let some (lhs, rhs) ← asPropEqSides? u then
    let lu ← unfoldLocalHead localMods lhs
    let ru ← unfoldLocalHead localMods rhs
    if lu.isConstOf ``False || ru.isConstOf ``False then return true
    if ← needsNvWitness localMods lu (fuel - 1) then return true
    return ← needsNvWitness localMods ru (fuel - 1)
  if u.isAppOfArity ``Exists 2 then
    if let some needEx ← withExistsBody localMods u (fun x inst => do
        -- G2-1 + 2B-G: Dummy `Exists` wrappers (`∃ _ : Unit, ...`) AND bare `Prop` implications inside `Exists`
        -- (`∃ G _, (∀ v, G.degree v = 5) → 0 = 1`) MUST require a witness; genuine mathematical existentials do not!
        if !inst.containsFVar x.fvarId! || (← hasBarePropImpInExists localMods inst) then
          needsNvWitness localMods inst (fuel - 1)
        else
          pure false) then
      return needEx
  if let some indNeed ← anyPropInductiveField localMods u (fun prior ft => do
      let ftu ← unfoldLocalHead localMods ft
      if ← isProp ftu then
        if ftu.isForall || (← containsNegOrImp localMods ftu (fuel - 1)) then return true
        needsNvWitness localMods ftu (fuel - 1)
      else if ftu.isForall && !(← isPlainInhabited localMods ftu prior) then
        pure true
      else if !ftu.isSort && !ftu.isFVar then
        if ← carriesProofStrict localMods ftu then return true
        if ← quotRelHasVacuity localMods ftu then return true
        return !(← isPlainInhabited localMods ftu prior)
      else
        pure false) then
    if indNeed then return true
  forallTelescope u fun xs body => do
    let b ← unfoldLocalHead localMods body
    let isRefutation := b.isConstOf ``False
    let lastIsProp ← if xs.size > 0 then isProp (← inferType xs.back!) else pure false
    let isLastNeg := isRefutation && xs.size > 0 && lastIsProp
    let limit := if isLastNeg then xs.size - 1 else xs.size
    for i in [0:limit] do
      let xt ← inferType xs[i]!
      if ← isProp xt then return true
      if ← quotRelHasVacuity localMods xt then return true
      if ← hasEmptyContainerElement localMods xt (xs.extract 0 i) then return true
      if !(← isPlainInhabited localMods xt (xs.extract 0 i)) then return true
    if isLastNeg then
      let lastTy ← unfoldLocalHead localMods (← inferType xs.back!)
      if isPropBranchingExpr localMods (← getEnv) lastTy then return true
      if let some inner ← asNegation? localMods lastTy then
        return ← needsNvWitness localMods inner (fuel - 1)
      if lastTy.isAppOfArity ``And 2 || lastTy.isAppOfArity ``Or 2 || lastTy.isAppOfArity ``Iff 2 ||
         lastTy.isAppOfArity ``Nonempty 1 || lastTy.isAppOfArity ``Inhabited 1 ||
         (← isBundledPropStruct localMods lastTy) || (← asPropEqSides? lastTy).isSome then
        return true
      if let some (sorts, l, r) := asAnyEqInfo? lastTy then
        if !(← scanAnyEqVacuity localMods sorts l r 64).isEmpty then return true
      else if !(← scanPropAppArgVacuity localMods lastTy 32).isEmpty then
        return true
    if let some neg ← asNegation? localMods b then
      if isPropBranchingExpr localMods (← getEnv) neg then return true
      if let some inner ← asNegation? localMods neg then
        return ← needsNvWitness localMods inner (fuel - 1)
      if neg.isAppOfArity ``And 2 || neg.isAppOfArity ``Or 2 || neg.isAppOfArity ``Iff 2 ||
         neg.isAppOfArity ``Nonempty 1 || neg.isAppOfArity ``Inhabited 1 ||
         (← isBundledPropStruct localMods neg) || (← asPropEqSides? neg).isSome then
        return true
      if let some (sorts, l, r) := asAnyEqInfo? neg then
        if !(← scanAnyEqVacuity localMods sorts l r 64).isEmpty then return true
      else if !(← scanPropAppArgVacuity localMods neg 32).isEmpty then
        return true
    if b.isAppOfArity ``Nonempty 1 || b.isAppOfArity ``Inhabited 1 || b.isAppOfArity ``PLift 1 then
      let arg := b.appArg!
      if ← isProp arg then
        if ← needsNvWitness localMods arg (fuel - 1) then return true
      else if (← isEmptyDataType arg) || (← hasVacuousEmptyOrPropFnField localMods arg) then
        return true
    if b.isAppOfArity ``Subsingleton 1 then
      let arg := b.appArg!
      if ← isProp arg then
        if ← needsNvWitness localMods arg (fuel - 1) then return true
      else if !(← isPlainInhabited localMods arg) then
        return true
    if b.isAppOfArity ``And 2 then
      let lNeed ← needsNvWitness localMods b.appFn!.appArg! (fuel - 1)
      if lNeed then return true
      return ← needsNvWitness localMods b.appArg! (fuel - 1)
    if b.isAppOfArity ``Or 2 then
      let ds ← collectDisjuncts localMods b
      for d in ds do
        if ← containsNegOrImp localMods d then
          return true
        if ← needsNvWitness localMods d (fuel - 1) then
          return true
    if let some (lhs, rhs) ← asPropEqSides? b then
      let lu ← unfoldLocalHead localMods lhs
      let ru ← unfoldLocalHead localMods rhs
      if lu.isConstOf ``False || ru.isConstOf ``False then return true
      if ← needsNvWitness localMods lu (fuel - 1) then return true
      if ← needsNvWitness localMods ru (fuel - 1) then return true
    else if let some (sorts, lhs, rhs) := asAnyEqInfo? b then
      if !(← scanAnyEqVacuity localMods sorts lhs rhs 64).isEmpty then return true
    if isPropBranchingExpr localMods (← getEnv) b then return true
    if b.isAppOfArity ``Exists 2 then
      if let some needEx ← withExistsBody localMods b (fun x inst => do
          if !inst.containsFVar x.fvarId! || (← hasBarePropImpInExists localMods inst) then
            needsNvWitness localMods inst (fuel - 1)
          else
            pure false) then
        if needEx then return true
    if b.isAppOfArity ``Iff 2 then return true
    if b.isAppOf ``Membership.mem then
      let env ← getEnv
      let hasLocalMemInst :=
        b.getAppNumArgs >= 3 && !usesOnlyExternalConsts localMods env b.getAppArgs[2]!
      let hasLocalContainer :=
        b.getAppNumArgs >= 2 && !usesOnlyExternalConsts localMods env b.getAppArgs[1]!
      if hasLocalMemInst || hasLocalContainer then
        let mu := (← withTransparency .default (whnf b)).consumeMData
        if mu.isForall then return true
    if let some indNeed ← anyPropInductiveField localMods b (fun prior ft => do
        let ftu ← unfoldLocalHead localMods ft
        if ← isProp ftu then
          if ftu.isForall || (← containsNegOrImp localMods ftu (fuel - 1)) then return true
          needsNvWitness localMods ftu (fuel - 1)
        else if ftu.isForall && !(← isPlainInhabited localMods ftu prior) then
          pure true
        else if !ftu.isSort && !ftu.isFVar then
          if ← carriesProofStrict localMods ftu then return true
          if ← quotRelHasVacuity localMods ftu then return true
          return !(← isPlainInhabited localMods ftu prior)
        else
          pure false) then
      if indNeed then return true
    if b.isApp && !b.isAppOf ``And && !b.isAppOf ``Or && !b.isAppOf ``Iff &&
       !b.isAppOf ``Exists && !b.isAppOf ``Not && !b.isAppOf ``Eq && !b.isAppOf ``HEq &&
       !b.isAppOf ``Nonempty && !b.isAppOf ``Inhabited && !b.isAppOf ``PLift &&
       !b.isAppOf ``Subsingleton && !b.isAppOf `IsEmpty then
      if !(← scanPropAppArgVacuity localMods b 32).isEmpty then return true
    return false

/-- Collect `(posCond, negCond)` branch-reachability obligations for EVERY data-valued conditional /
Boolean reflection embedded inside a theorem statement (`ite`, `dite`, `Decidable.casesOn/rec/byCases`,
`cond`, `Bool.casesOn/rec`, `Bool.toNat`/`Bool.toInt`, `decide`/`Decidable.decide`, and data-to-Bool
predicates `Nat.blt`/`Nat.ble`/`Nat.beq`/`Int.blt`/`Int.ble`), unfolding local `def`s while NEVER
unfolding stdlib/Mathlib `abs`/`max`/`min` (closes Pass v8 C2 with ZERO false positives on
legitimate witnessed conditionals like `(if x < 0 then -x else x) ≥ 0`!). -/
partial def collectEmbeddedBranchConds (localMods : Array Name) (e : Expr)
    (fuel : Nat := 48) (boolGuardMode : Nat := 0)
    (seen? : Option (IO.Ref (Std.HashSet (Expr × Nat))) := none)
    (budget? : Option (IO.Ref Nat) := none) :
    MetaM (Array (Expr × Expr)) := do
  if fuel = 0 then return #[]
  let e0 := e.consumeMData
  if e0.isSort || e0.isFVar || e0.isBVar || e0.isLit then return #[]
  let seenRef ← match seen? with | some r => pure r | none => IO.mkRef ({} : Std.HashSet (Expr × Nat))
  let budRef ← match budget? with | some r => pure r | none => IO.mkRef 4096
  let rem ← budRef.get
  if rem == 0 then return #[]
  let seenSet ← seenRef.get
  let seenKey := (e0, boolGuardMode)
  if seenSet.contains seenKey then return #[]
  seenRef.set (seenSet.insert seenKey)
  budRef.set (rem - 1)
  if let .letE ln lt lv lb _ := e0 then
    let c1 ← collectEmbeddedBranchConds localMods lv (fuel - 1) boolGuardMode (some seenRef) (some budRef)
    let c2 ← withLetDecl ln lt lv fun x =>
      collectEmbeddedBranchConds localMods (lb.instantiate1 x) (fuel - 1) boolGuardMode (some seenRef) (some budRef)
    return c1 ++ c2
  -- Pass v17 S1-HIGH-3: Do NOT unfold stdlib `@[reducible]` default-getters (`Array.getD`, `List.getD`,
  -- `Option.getD`, `List.headD`, `List.getLastD`) into raw `dite` (avoids rejecting trivial `arr.getD i 0 = arr.getD i 0`
  -- while `checkDeadElim` still catches every provably dead default branch!). Recurse only into non-proof arguments.
  if e0.isAppOf `Array.getD || e0.isAppOf ``List.getD || e0.isAppOf ``Option.getD ||
     e0.isAppOf ``List.headD || e0.isAppOf ``List.getLastD then
    let mut subOut : Array (Expr × Expr) := #[]
    for a in e0.getAppArgs do
      let a' := a.consumeMData
      if a'.isSort || a'.isFVar || a'.isBVar || a'.isLit then continue
      if (← try isProof a' catch _ => pure false) then continue
      subOut := subOut ++ (← collectEmbeddedBranchConds localMods a' (fuel - 1) boolGuardMode (some seenRef) (some budRef))
    return subOut
  -- 2B-B: Stop before unfolding compiler-generated `.match_*` helpers into internal `dite`/`Decidable.casesOn`
  -- equality splits (`Eq r.idx.val 0..6`); scan only their scrutinees and branch bodies!
  let envBr ← getEnv
  let isMatchAuxBr (x : Expr) : MetaM Bool :=
    match x.consumeMData.getAppFn.consumeMData with
    | .const fn _ => isVerifiedCompilerMatcher localMods envBr fn
    | _ => pure false
  let mut preOut : Array (Expr × Expr) := #[]
  let mut curBr := e0
  for _ in [0:128] do
    if ← isMatchAuxBr curBr then break
    -- Round-5/7 R5-HIGH-1 & R7-MED-1: Record `Decidable.casesOn`/`recOn`/`rec` branch conditions
    -- BEFORE kernel structure-eta in `whnfR` erases them, AND record stepped-into `ite`/`dite`/
    -- `decide`/`cond`/`Bool.casesOn` conditions when `curBr != e0` (closes `b2_letFun_dead_ite_wit`
    -- & `b2_id_dead_ite_wit`!)
    if (curBr.isAppOf ``Decidable.casesOn || curBr.isAppOf ``Decidable.recOn || curBr.isAppOf ``Decidable.rec) &&
       curBr.getAppNumArgs >= 1 then
      let p := curBr.getAppArgs[0]!
      if ← try isProp p catch _ => pure false then
        preOut := preOut.push (p, mkNot p)
    if curBr != e0 then
      if (curBr.isAppOf ``ite || curBr.isAppOf ``dite) && curBr.getAppNumArgs >= 5 then
        let c := curBr.getAppArgs[1]!
        if ← try isProp c catch _ => pure false then
          preOut := preOut.push (c, mkNot c)
      else if (curBr.isAppOf ``decide || curBr.isAppOf ``Decidable.decide) && curBr.getAppNumArgs >= 2 then
        let p := curBr.getAppArgs[0]!
        if ← try isProp p catch _ => pure false then
          if boolGuardMode == 2 then
            preOut := preOut.push (p, mkNot p)
          else if boolGuardMode == 1 then
            try
              let eqT ← mkEq curBr (mkConst ``Bool.true)
              preOut := preOut.push (eqT, mkConst ``True)
            catch _ =>
              preOut := preOut.push (p, mkConst ``True)
      else if (curBr.isAppOf ``cond || curBr.isAppOf ``Bool.casesOn || curBr.isAppOf ``Bool.recOn) && curBr.getAppNumArgs >= 4 then
        let b := curBr.getAppArgs[1]!
        let bu := b.consumeMData
        if !bu.isConstOf ``Bool.true && !bu.isConstOf ``Bool.false && !bu.isFVar && !bu.isBVar then
          if let some eqT ← try
              let bTy ← withTransparency .default (whnf (← inferType b))
              if bTy.isConstOf ``Bool then pure (some (← mkEq b (mkConst ``Bool.true))) else pure none
            catch _ => pure none then
            preOut := preOut.push (eqT, mkNot eqT)
    -- Round-4/5/6/7: Single-step pre-scan BEFORE any kernel reduction can erase embedded branch
    -- conditions (NO premature `.headBeta`; single-step `betaRev`; `isPureCombinatorDef`; never skips `Prop` args!).
    let scanBrPreArg (a' : Expr) : MetaM (Array (Expr × Expr)) := do
      if a'.isSort || a'.isFVar || a'.isBVar || a'.isLit then return #[]
      if ← try isProof a' catch _ => pure false then return #[]
      let isP ← try isProp a' catch _ => pure false
      if !isP && (← try isType a' catch _ => pure false) then return #[]
      collectEmbeddedBranchConds localMods a' (fuel - 1) boolGuardMode (some seenRef) (some budRef)
    let curBrHead := curBr.getAppFn.consumeMData
    if let .letE _ _ lv lb _ := curBrHead then
      preOut := preOut ++ (← scanBrPreArg lv.consumeMData)
      for arg in curBr.getAppArgs do
        preOut := preOut ++ (← scanBrPreArg arg.consumeMData)
      curBr := mkAppN (lb.instantiate1 lv) curBr.getAppArgs
      continue
    if let .proj _ _ inner := curBrHead then
      preOut := preOut ++ (← scanBrPreArg inner.consumeMData)
      for arg in curBr.getAppArgs do
        preOut := preOut ++ (← scanBrPreArg arg.consumeMData)
      break
    if let .fvar fv := curBrHead then
      if let some ldecl := (← getLCtx).find? fv then
        if let some val := ldecl.value? (allowNondep := true) then
          for arg in curBr.getAppArgs do
            preOut := preOut ++ (← scanBrPreArg arg.consumeMData)
          curBr := mkAppN val curBr.getAppArgs
          continue
    if curBrHead.isLambda && curBr.isApp then
      for arg in curBr.getAppArgs do
        preOut := preOut ++ (← scanBrPreArg arg.consumeMData)
      curBr := curBrHead.betaRev curBr.getAppRevArgs
      continue
    if isPureCombinatorDef envBr curBr then
      if let .const fn lvls := curBrHead then
        if let some (.defnInfo dv) := envBr.find? fn then
          let pArgs := curBr.getAppArgs
          let pBInfos ← getArgBinderInfos curBrHead pArgs.size
          for i in [0:pArgs.size] do
            let a' := pArgs[i]!.consumeMData
            if pBInfos.getD i .default == .instImplicit && (← isBenignExternalInstTree localMods envBr a') then continue
            preOut := preOut ++ (← scanBrPreArg a')
          curBr := mkAppN (dv.value.instantiateLevelParams dv.levelParams lvls) pArgs
          continue
    if ← isExternallyWhnfReducible localMods envBr curBr then
      let wCur ← try withBoundedHeartbeats 2000000 (withTransparency .reducible (whnf curBr)) catch _ => pure curBr
      if wCur != curBr then
        let pArgs := curBr.getAppArgs
        let pBInfos ← getArgBinderInfos curBrHead pArgs.size
        for i in [0:pArgs.size] do
          let a' := pArgs[i]!.consumeMData
          if pBInfos.getD i .default == .instImplicit && (← isBenignExternalInstTree localMods envBr a') then continue
          preOut := preOut ++ (← scanBrPreArg a')
      break
    match curBrHead with
    | .const fn lvls =>
      if isLocalConst localMods envBr fn then
        match envBr.find? fn with
        | some ci =>
          match ci.value? with
          | some val =>
            -- Round-3 NEW-MED-1 + Round-6 R6-HIGH-2: Single-step delta without premature `.headBeta`!
            let brArgs := curBr.getAppArgs
            let brBInfos ← getArgBinderInfos curBr.getAppFn brArgs.size
            for i in [0:brArgs.size] do
              let a' := brArgs[i]!.consumeMData
              if a'.isSort || a'.isFVar || a'.isBVar || a'.isLit then continue
              if brBInfos.getD i .default == .instImplicit && (← isBenignExternalInstTree localMods envBr a') then continue
              if (← try isProof a' catch _ => pure false) then continue
              if (← try isType a' catch _ => pure false) then continue
              preOut := preOut ++ (← collectEmbeddedBranchConds localMods a' (fuel - 1) boolGuardMode (some seenRef) (some budRef))
            curBr := mkAppN (val.instantiateLevelParams ci.levelParams lvls) brArgs
          | none => break
        | none => break
      else break
    | _ => break
  if ← isMatchAuxBr curBr then
    let mut mOut : Array (Expr × Expr) := preOut
    let mArgs := curBr.getAppArgs
    let mBInfos ← getArgBinderInfos curBr.getAppFn mArgs.size
    for i in [0:mArgs.size] do
      let a' := mArgs[i]!.consumeMData
      if a'.isSort || a'.isFVar || a'.isBVar || a'.isLit then continue
      if mBInfos.getD i .default == .instImplicit && (← isBenignExternalInstTree localMods envBr a') then continue
      if (← try isProof a' catch _ => pure false) then continue
      if (← try isType a' catch _ => pure false) then continue
      if a'.isLambda then
        let sub ← lambdaTelescope a' fun xs body => do
          let cs ← collectEmbeddedBranchConds localMods body (fuel - 1) boolGuardMode (some seenRef) (some budRef)
          let mut wrapped : Array (Expr × Expr) := #[]
          for (pC, nC) in cs do
            let mut pC' := pC
            let mut nC' := nC
            for x in xs.reverse do
              if !(← try isProp (← inferType x) catch _ => pure true) then
                if pC'.containsFVar x.fvarId! then pC' ← mkAppM ``Exists #[← mkLambdaFVars #[x] pC']
                if nC'.containsFVar x.fvarId! then nC' ← mkAppM ``Exists #[← mkLambdaFVars #[x] nC']
            wrapped := wrapped.push (pC', nC')
          return wrapped
        mOut := mOut ++ sub
      else
        mOut := mOut ++ (← collectEmbeddedBranchConds localMods a' (fuel - 1) boolGuardMode (some seenRef) (some budRef))
    return mOut
  let w ← try withBoundedHeartbeats 5000000 (unfoldLocalHead localMods e0) catch _ => pure e0
  if w.isSort || w.isFVar || w.isBVar || w.isLit then return preOut
  if let .letE ln lt lv lb _ := w then
    let c1 ← collectEmbeddedBranchConds localMods lv (fuel - 1) boolGuardMode (some seenRef) (some budRef)
    let c2 ← withLetDecl ln lt lv fun x =>
      collectEmbeddedBranchConds localMods (lb.instantiate1 x) (fuel - 1) boolGuardMode (some seenRef) (some budRef)
    return preOut ++ c1 ++ c2
  let mut out : Array (Expr × Expr) := preOut
  let isNonTrivialBool (b : Expr) : Bool :=
    let bu := b.consumeMData
    !bu.isConstOf ``Bool.true && !bu.isConstOf ``Bool.false && !bu.isFVar && !bu.isBVar
  let mkBoolEqTrue (b : Expr) (oneSided : Bool := false) : MetaM (Option (Expr × Expr)) := do
    try
      let bTy ← withTransparency .default (whnf (← inferType b))
      if bTy.isConstOf ``Bool then
        let eqT ← mkEq b (mkConst ``Bool.true)
        return some (eqT, if oneSided then mkConst ``True else mkNot eqT)
      return none
    catch _ => return none
  let mut nextBoolGuardMode := boolGuardMode
  if (w.isAppOf ``ite || w.isAppOf ``dite) && w.getAppNumArgs >= 5 then
    let c := w.getAppArgs[1]!
    if ← try isProp c catch _ => pure false then
      out := out.push (c, mkNot c)
  else if (w.isAppOf ``decide || w.isAppOf ``Decidable.decide) && w.getAppNumArgs >= 2 then
    let p := w.getAppArgs[0]!
    if ← try isProp p catch _ => pure false then
      if boolGuardMode == 2 then
        out := out.push (p, mkNot p)
      else if boolGuardMode == 1 then
        if let some pr ← mkBoolEqTrue w true then
          out := out.push pr
        else
          out := out.push (p, mkConst ``True)
  else if (w.isAppOf ``Decidable.casesOn || w.isAppOf ``Decidable.rec ||
           w.isAppOf ``Decidable.recOn || w.isAppOf ``Decidable.byCases) && w.getAppNumArgs >= 1 then
    let p := w.getAppArgs[0]!
    if ← try isProp p catch _ => pure false then
      out := out.push (p, mkNot p)
  else if w.isAppOf ``cond && w.getAppNumArgs >= 4 then
    let b := w.getAppArgs[1]!
    if isNonTrivialBool b then
      if let some pr ← mkBoolEqTrue b then out := out.push pr
  else if (w.isAppOf ``Bool.casesOn || w.isAppOf ``Bool.recOn) && w.getAppNumArgs >= 4 then
    let b := w.getAppArgs[1]!
    if isNonTrivialBool b then
      if let some pr ← mkBoolEqTrue b then out := out.push pr
  else if w.isAppOf ``Bool.rec && w.getAppNumArgs >= 4 then
    let b := w.getAppArgs[3]!
    if isNonTrivialBool b then
      if let some pr ← mkBoolEqTrue b then out := out.push pr
  else if (w.isAppOf ``Ordering.casesOn || w.isAppOf ``Ordering.recOn || w.isAppOf ``Ordering.rec) && w.getAppNumArgs >= 5 then
    -- Pass v9 C1: Require reachability for every distinct branch of `Ordering.casesOn`/`rec`/`recOn`
    -- (catches `Ordering.casesOn (compare (n+1) n) (2+2) 5 5 = 5`!)
    let args := w.getAppArgs
    let (s, bLt, bEq, bGt) :=
      if w.isAppOf ``Ordering.rec then (args[4]!, args[1]!, args[2]!, args[3]!)
      else (args[1]!, args[2]!, args[3]!, args[4]!)
    let su := s.consumeMData
    if !su.isConstOf ``Ordering.lt && !su.isConstOf ``Ordering.eq && !su.isConstOf ``Ordering.gt && !su.isFVar && !su.isBVar then
      try
        let eqLt ← mkEq s (mkConst ``Ordering.lt)
        let eqEq ← mkEq s (mkConst ``Ordering.eq)
        let eqGt ← mkEq s (mkConst ``Ordering.gt)
        if bLt != bEq || bLt != bGt then
          out := out.push (eqLt, mkNot eqLt)
        if bEq != bLt || bEq != bGt then
          out := out.push (eqEq, mkNot eqEq)
        if bGt != bLt || bGt != bEq then
          out := out.push (eqGt, mkNot eqGt)
      catch _ => pure ()
  else if w.isAppOf ``Ordering.then && w.getAppNumArgs >= 2 then
    -- Pass v11 HIGH-1 (`ATK_V_ordering_then`): `a.then b` short-circuits whenever `a ≠ Ordering.eq`;
    -- require `a = Ordering.eq` to be reachable (and non-trivial)!
    let s := w.getAppArgs[0]!
    let su := s.consumeMData
    if !su.isFVar && !su.isBVar then
      try
        let eqEq ← mkEq s (mkConst ``Ordering.eq)
        out := out.push (eqEq, mkNot eqEq)
      catch _ => pure ()
  else if (w.isAppOf ``Bool.toNat || w.isAppOf ``Bool.toInt) && w.getAppNumArgs >= 1 then
    let b := w.getAppArgs[0]!
    if isNonTrivialBool b then
      if let some pr ← mkBoolEqTrue b then out := out.push pr
  else if w.isAppOf ``and || w.isAppOf `Bool.and then
    -- Conjunction (`&&`) only short-circuits to `false` when an operand is unsatisfiably `false`:
    -- enforce one-sided satisfiability (`andGuard = 1`) unless already inside a branching `||`/`≤` (`2`).
    if boolGuardMode < 2 then
      nextBoolGuardMode := 1
  else if w.isAppOf ``or || w.isAppOf `Bool.or ||
          w.isAppOf `Bool.implies || w.isAppOf `Bool.le || w.isAppOf `Bool.lt then
    -- Disjunction / Bool-implication combinator: boolean predicates inside its operands act as 2-sided branch guards!
    nextBoolGuardMode := 2
  else if (w.isAppOf ``LE.le || w.isAppOf ``LT.lt || w.isAppOf ``GE.ge || w.isAppOf ``GT.gt) && w.getAppNumArgs >= 4 then
    if w.getAppArgs[0]!.consumeMData.isConstOf ``Bool then
      nextBoolGuardMode := 2
  else if boolGuardMode > 0 &&
          (w.isAppOf ``Nat.blt || w.isAppOf ``Nat.ble || w.isAppOf ``Nat.beq ||
           w.isAppOf `Int.blt || w.isAppOf `Int.ble || w.isAppOf `Int.beq ||
           w.isAppOf ``BEq.beq || w.isAppOf ``bne || w.isAppOf `Bool.beq ||
           w.isAppOf `Ordering.isLT || w.isAppOf `Ordering.isEq || w.isAppOf `Ordering.isGT ||
           w.isAppOf `Ordering.isLE || w.isAppOf `Ordering.isGE || w.isAppOf `Ordering.isNE) && w.getAppNumArgs >= 1 then
    -- In `andGuard` (1), require one-sided `w = true` reachability (allowing concrete true conjunctions
    -- like `(17 % 3 != 0) && (17 % 5 != 0) = true` while still rejecting dead-LHS `(n < 0 && ...) = false`).
    -- In `branchGuard` (2, inside `||`/`≤`), require full 2-sided reachability `(w = true, ¬(w = true))`.
    if let some pr ← mkBoolEqTrue w (boolGuardMode == 1) then out := out.push pr
  match w with
  | .app _ _ =>
    let isContainerPredOp :=
      w.isAppOf ``List.filter || w.isAppOf ``Array.filter ||
      w.isAppOf `Finset.filter || w.isAppOf `Multiset.filter ||
      w.isAppOf `Set.setOf || w.isAppOf `Finset.countP || w.isAppOf `Multiset.countP ||
      w.isAppOf ``List.takeWhile || w.isAppOf ``Array.takeWhile ||
      w.isAppOf ``List.dropWhile || w.isAppOf `Array.dropWhile ||
      w.isAppOf `List.filterMap || w.isAppOf `Array.filterMap ||
      w.isAppOf `List.flatMap || w.isAppOf `Array.flatMap || w.isAppOf `List.bind ||
      w.isAppOf `Option.filter ||
      w.isAppOf ``List.find? || w.isAppOf ``Array.find? ||
      w.isAppOf ``List.countP || w.isAppOf `Array.countP ||
      w.isAppOf ``List.partition || w.isAppOf `Array.partition
    let env ← getEnv
    let fn := w.getAppFn.consumeMData
    let args := w.getAppArgs
    let bInfos ← getArgBinderInfos fn args.size
    if fn.isLambda || fn.isLet || fn.isProj || fn.isApp then
      out := out ++ (← collectEmbeddedBranchConds localMods fn (fuel - 1) nextBoolGuardMode (some seenRef) (some budRef))
    for i in [0:args.size] do
      let a' := args[i]!.consumeMData
      if a'.isSort || a'.isFVar || a'.isBVar || a'.isLit then
        continue
      let bi := bInfos.getD i .default
      if bi == .instImplicit && (← isBenignExternalInstTree localMods env a') then
        continue
      let isPrf ← try isProof a' catch _ => pure false
      if isPrf then
        continue
      -- F-09 (Mathlib `![a, b, ...]` vector literals): `Matrix.vecEmpty : Fin 0 → α` is purely the
      -- structural nil terminator argument of a non-empty `Matrix.vecCons` literal (`Fin (n+1) → α`),
      -- NOT a vacuous empty-domain function comparison! Standalone `![]` (`Matrix.vecEmpty` outside
      -- `Matrix.vecCons`) and `Fin.elim0` / `False.elim` / `Empty.elim` remain strictly rejected.
      if w.isAppOf `Matrix.vecCons && a'.isAppOf `Matrix.vecEmpty then
        continue
      let isT ← try isType a' catch _ => pure false
      if isT then
        continue
      -- Pass v17 S1-HIGH-3: Element-dependent container filter predicates (`xs.filter (fun x => x > 0)`)
      -- are runtime list/array selectors, NOT theorem-level conditional branch guards requiring a non-vacuity witness!
      -- (`isConstFalseBoolFn` & `scanEmbeddedTermVacuity` still catch `fun _ => false` / `fun x => x < 0`!)
      if isContainerPredOp && a'.isLambda && a'.bindingBody!.hasLooseBVars then
        continue
      out := out ++ (← collectEmbeddedBranchConds localMods a' (fuel - 1) nextBoolGuardMode (some seenRef) (some budRef))
  | .lam n d b bi =>
    let sub ← withLocalDecl n bi d fun x => do
      let cs ← collectEmbeddedBranchConds localMods (b.instantiate1 x) (fuel - 1) nextBoolGuardMode (some seenRef) (some budRef)
      let mut wrapped : Array (Expr × Expr) := #[]
      for (pC, nC) in cs do
        let pC' ← if pC.containsFVar x.fvarId! then mkAppM ``Exists #[← mkLambdaFVars #[x] pC] else pure pC
        let nC' ← if nC.containsFVar x.fvarId! then mkAppM ``Exists #[← mkLambdaFVars #[x] nC] else pure nC
        wrapped := wrapped.push (pC', nC')
      return wrapped
    out := out ++ sub
  | .forallE n d b bi =>
    let cDom ← collectEmbeddedBranchConds localMods d (fuel - 1) nextBoolGuardMode (some seenRef) (some budRef)
    out := out ++ cDom
    let sub ← withLocalDecl n bi d fun x => do
      let cs ← collectEmbeddedBranchConds localMods (b.instantiate1 x) (fuel - 1) nextBoolGuardMode (some seenRef) (some budRef)
      let mut wrapped : Array (Expr × Expr) := #[]
      for (pC, nC) in cs do
        let pC' ← if pC.containsFVar x.fvarId! then mkAppM ``Exists #[← mkLambdaFVars #[x] pC] else pure pC
        let nC' ← if nC.containsFVar x.fvarId! then mkAppM ``Exists #[← mkLambdaFVars #[x] nC] else pure nC
        wrapped := wrapped.push (pC', nC')
      return wrapped
    out := out ++ sub
  | .proj _ _ s =>
    out := out ++ (← collectEmbeddedBranchConds localMods s (fuel - 1) nextBoolGuardMode (some seenRef) (some budRef))
  | _ => pure ()
  -- Deduplicate structurally identical condition pairs (cap at 16 pairs for bounded size)
  let mut uniq : Array (Expr × Expr) := #[]
  for pr in out do
    if uniq.size < 16 && !uniq.any (fun q => q.1 == pr.1 && q.2 == pr.2) then
      uniq := uniq.push pr
  return uniq

/-- 2B-D: Kernel-checked ground witness prover for `∃ x₁ ... xₖ, P x₁ ... xₖ` over small concrete domains
(`Fin m`, `Bool`, `Nat`, `Int`) or closed `Decidable` props — 100% sound (only returns `true` when Lean's
own `Decidable.decide` reduces a concrete ground instance to `Bool.true`), eliminating false-positive
4-branch witness demands on finite graph adjacency predicates like `c5Adj` without relaxing dead-branch checks! -/
private partial def tryProveGroundExists (e : Expr) (fuel : Nat := 4) : MetaM Bool := do
  let e0 := e.consumeMData
  if fuel > 0 && e0.isAppOfArity ``Exists 2 then
    let dom := e0.getAppArgs[0]!
    let pred := e0.getAppArgs[1]!.consumeMData
    let domW ← try withTransparency .default (whnf dom) catch _ => pure dom
    let mut cands : Array Expr := #[]
    if domW.isConstOf ``Bool then
      cands := #[mkConst ``Bool.false, mkConst ``Bool.true]
    else if domW.isConstOf ``Nat then
      cands := #[mkNatLit 0, mkNatLit 1, mkNatLit 2]
    else if domW.isConstOf ``Int then
      cands := #[mkApp (mkConst ``Int.negSucc) (mkNatLit 0), mkApp (mkConst ``Int.ofNat) (mkNatLit 0), mkApp (mkConst ``Int.ofNat) (mkNatLit 1)]
    else if domW.isAppOf ``Fin && domW.getAppNumArgs >= 1 then
      let nW ← try withTransparency .default (whnf domW.getAppArgs[0]!) catch _ => pure domW.getAppArgs[0]!
      if let .lit (.natVal m) := nW.consumeMData then
        if m > 0 && m <= 256 then
          let ks : Array Nat := if m == 1 then #[0] else if m == 2 then #[0, 1] else #[0, 1, m - 1]
          for k in ks do
            let ltProp := mkApp4 (mkConst ``LT.lt [Level.zero]) (mkConst ``Nat) (mkConst ``instLTNat) (mkNatLit k) (mkNatLit m)
            let ltDec := mkApp2 (mkConst ``Nat.decLt) (mkNatLit k) (mkNatLit m)
            let pf := mkApp3 (mkConst ``of_decide_eq_true) ltProp ltDec
              (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
            cands := cands.push (mkApp3 (mkConst ``Fin.mk) (mkNatLit m) (mkNatLit k) pf)
    for cand in cands do
      let inst := (mkApp pred cand).headBeta
      if ← tryProveGroundExists inst (fuel - 1) then
        return true
  if e0.hasFVar then return false
  let env ← getEnv
  let lctx ← getLCtx
  -- Direct kernel evaluation (works even under `loadExts := false` where `synthInstance` is unavailable!):
  if e0.isAppOfArity ``Eq 3 && e0.getAppArgs[2]!.consumeMData.isConstOf ``Bool.true then
    if let .ok rw := Lean.Kernel.whnf env lctx e0.getAppArgs[1]! then
      return rw.consumeMData.isConstOf ``Bool.true
  if e0.isAppOfArity ``Not 1 then
    let inner := e0.appArg!.consumeMData
    if inner.isAppOfArity ``Eq 3 && inner.getAppArgs[2]!.consumeMData.isConstOf ``Bool.true then
      if let .ok rw := Lean.Kernel.whnf env lctx inner.getAppArgs[1]! then
        return rw.consumeMData.isConstOf ``Bool.false
  try
    withBoundedHeartbeats 1500000 do
      let some dec ← synthInstance? (mkApp (mkConst ``Decidable) e0) | return false
      match Lean.Kernel.whnf env lctx (mkApp2 (mkConst ``decide) e0 dec) with
      | .ok rw => return rw.consumeMData.isConstOf ``Bool.true
      | .error _ => return false
  catch _ =>
    return false

/-- Collect only embedded branch-reachability obligations `(∃ ys, c) ∧ (∃ ys, ¬ c)` that are NOT already
provably both-branches-reachable via kernel-checked ground witnesses (deduplicates `needsNvWitnessWithBranches`
and `nvObligationWithBranches` cleanly!). -/
private def collectUnresolvedBranchObs (localMods : Array Name) (ty : Expr) : MetaM (Array Expr) := do
  let ty0 := ty.consumeMData
  let u ← unfoldLocalHead localMods ty
  -- Round-7 R7-HIGH-2: Collect branch conditions from closed top-level Prop beta/let/local-def
  -- redexes BEFORE `unfoldLocalHead` erases them (closes `fuzz_prop_beta_ite_closed` & `fuzz_prop_let_ite_closed`)!
  let preTyConds ←
    if !ty0.isForall && u != ty0 then collectEmbeddedBranchConds localMods ty0
    else pure #[]
  forallTelescope u fun ys body => do
    let mut allPairs : Array (Array Expr × Expr × Expr) := #[]
    for (pC, nC) in preTyConds do
      allPairs := allPairs.push (#[], pC, nC)
    for i in [0:ys.size] do
      let xcs ← collectEmbeddedBranchConds localMods (← inferType ys[i]!)
      for (pC, nC) in xcs do
        allPairs := allPairs.push (ys.extract 0 i, pC, nC)
    let bcs ← collectEmbeddedBranchConds localMods body
    for (pC, nC) in bcs do
      allPairs := allPairs.push (ys, pC, nC)
    let mut unresolved : Array Expr := #[]
    for (scopeVars, posC, negC) in allPairs do
      let oneSided := negC.consumeMData.isConstOf ``True
      let mut pOb := posC
      let mut nOb := negC
      for y in scopeVars.reverse do
        pOb ← mkAppM ``Exists #[← mkLambdaFVars #[y] pOb]
        if !oneSided then
          nOb ← mkAppM ``Exists #[← mkLambdaFVars #[y] nOb]
      let autoOk ←
        if oneSided then
          tryProveGroundExists pOb
        else do
          if ← tryProveGroundExists pOb then
            tryProveGroundExists nOb
          else
            pure false
      if !autoOk then
        let ob ← if oneSided then pure pOb else mkAppM ``And #[pOb, nOb]
        if !unresolved.contains ob then
          unresolved := unresolved.push ob
    return unresolved

def needsNvWitnessWithBranches (localMods : Array Name) (ty : Expr) : MetaM Bool := do
  if ← needsNvWitness localMods ty then return true
  return !(← collectUnresolvedBranchObs localMods ty).isEmpty

def nvObligationWithBranches (localMods : Array Name) (ty : Expr) : MetaM Expr := do
  let baseOb ← nvObligationV2 localMods ty
  let unresolved ← collectUnresolvedBranchObs localMods ty
  if unresolved.isEmpty then return baseOb
  let mut branchOb := unresolved[0]!
  for i in [1:unresolved.size] do
    branchOb ← mkAppM ``And #[branchOb, unresolved[i]!]
  if !(← needsNvWitness localMods ty) then return branchOb
  if baseOb.isConstOf ``True then return branchOb
  mkAppM ``And #[baseOb, branchOb]

/-- Pass v18 S1-LOW-1: Simplify nested non-dependent `∃ (_ : P), True` -> `P` and `∃ (_ : P), Q` -> `P ∧ Q`
(intuitionistically equivalent) so standard Lean witnesses like `∃ n : Nat, n > 0` match alongside legacy
nested `∃ n : Nat, ∃ (_ : n > 0), True` witnesses! -/
partial def simplifyNvObligation (e : Expr) (fuel : Nat := 32) : MetaM Expr := do
  if fuel == 0 then return e
  let e0 := e.consumeMData
  if e0.isAppOfArity ``Exists 2 then
    let dom := e0.getAppArgs[0]!
    let pred := e0.getAppArgs[1]!.consumeMData
    match pred with
    | .lam n d b bi =>
      let domIsProp ← try isProp dom catch _ => pure false
      if domIsProp && !b.hasLooseBVar 0 then
        let bSimp ← simplifyNvObligation b (fuel - 1)
        if bSimp.isConstOf ``True then
          return d
        else
          return ← mkAppM ``And #[d, bSimp]
      else
        withLocalDecl n bi d fun x => do
          let bSimp ← simplifyNvObligation (b.instantiate1 x) (fuel - 1)
          mkAppM ``Exists #[← mkLambdaFVars #[x] bSimp]
    | _ => return e0
  else if e0.isAppOfArity ``And 2 then
    let l ← simplifyNvObligation e0.appFn!.appArg! (fuel - 1)
    let r ← simplifyNvObligation e0.appArg! (fuel - 1)
    if l.isConstOf ``True then return r
    if r.isConstOf ``True then return l
    mkAppM ``And #[l, r]
  else
    return e0

/-- Detect external dropping/projection/logic combinators (both `.defnInfo` and `.thmInfo`, e.g.
`Function.const`, `id`, `Prod.fst`, `And.left`, `Iff.mp`, `iff_of_true`, `Or.elim`, `And.intro` wrappers):
closes F-04 & H-03! -/
def isExternalCombinator (n : Name) (val : Expr) : Bool :=
  let ns := n.toString
  if n == ``Or.elim || n == ``Or.casesOn || n == ``Iff.mp || n == ``Iff.mpr ||
     n == ``And.left || n == ``And.right || n == ``Prod.fst || n == ``Prod.snd ||
     n == ``id || n == ``Function.const then
    true
  else if ns.startsWith "inst" || ns.startsWith "OfNat" || ns.startsWith "HAdd" ||
     ns.startsWith "HMul" || ns.startsWith "HSub" || ns.startsWith "HDiv" ||
     ns.startsWith "Decidable" || ns.startsWith "Classical" then
    false
  else
    let rec peel (e : Expr) (nLam : Nat) : Expr × Nat :=
      match e with
      | .lam _ _ b _ => peel b (nLam + 1)
      | _ => (e, nLam)
    let (body, nLam) := peel val.consumeMData 0
    if nLam == 0 then false
    else
      match body.consumeMData with
      | .bvar _ => true
      | .proj _ _ _ => nLam ≤ 8 && body.sizeWithoutSharing ≤ 32
      | _ =>
        let rec anyUnused (k : Nat) : Bool :=
          match k with
          | 0 => false
          | j + 1 => !(body.hasLooseBVar j) || anyUnused j
        let headName := match body.getAppFn with | .const hn _ => hn | _ => .anonymous
        let isLogicWrapper :=
          headName == ``Iff.intro || headName == ``And.intro || headName == ``Prod.mk ||
          headName == ``Iff.mp || headName == ``Iff.mpr ||
          headName == ``And.left || headName == ``And.right ||
          headName == ``Prod.fst || headName == ``Prod.snd ||
          headName == ``Or.elim || headName == ``Or.casesOn || headName == ``Or.rec ||
          headName == ``Quot.lift || headName == ``Quot.ind || headName == ``Quot.liftOn ||
          headName == ``Quotient.lift || headName == ``Quotient.ind || headName == ``Quotient.liftOn ||
          headName == ``Quotient.inductionOn || headName == ``Quotient.hrecOn ||
          headName == ``id || headName == ``Function.const
        nLam ≤ 12 && body.sizeWithoutSharing ≤ 64 && (anyUnused nLam || isLogicWrapper)

def lookupCount (counts : List (Name × Nat)) (n : Name) : Nat :=
  match counts with
  | [] => 0
  | (k, v) :: rest => if k == n then v else lookupCount rest n

def incCount (counts : List (Name × Nat)) (n : Name) : List (Name × Nat) :=
  match counts with
  | [] => [(n, 1)]
  | (k, v) :: rest => if k == n then (k, v + 1) :: rest else (k, v) :: incCount rest n

/-- Extract the transported/existential proof argument from `Eq.mp`, `Eq.mpr`, `cast`, `Eq.rec`,
`Eq.ndrec`, `Eq.recOn`, `Eq.subst`, `HEq.rec`, `HEq.ndrec`, `Classical.choose_spec`, `Exists.choose_spec`,
`Classical.epsilon_spec` (arity 3 AND 4!), `Classical.indefiniteDescription`, and `Subtype.property`
so `findDefEqTransportCore` can collapse single-step, multi-step, AND existential-choice decoys
(closes T2-CRIT-4, V3-CRIT-2 & V4-CRIT-2!). -/
def extractTransportInner? (e : Expr) : Option Expr :=
  let e0 := e.consumeMData
  if e0.isAppOfArity ``Eq.mp 4 || e0.isAppOfArity ``Eq.mpr 4 || e0.isAppOfArity ``cast 4 then
    some e0.getAppArgs[3]!
  else if e0.isAppOfArity ``Eq.rec 6 || e0.isAppOfArity ``Eq.ndrec 6 || e0.isAppOfArity ``Eq.recOn 6 then
    some e0.getAppArgs[3]!
  else if e0.isAppOfArity ``Eq.subst 6 then
    some e0.getAppArgs[5]!
  else if e0.isAppOfArity ``HEq.rec 7 || e0.isAppOfArity ``HEq.ndrec 7 then
    some e0.getAppArgs[4]!
  else if e0.isAppOfArity ``Classical.choose_spec 3 || e0.isAppOfArity ``Exists.choose_spec 3 ||
          e0.isAppOfArity `Classical.epsilon_spec 3 ||
          e0.isAppOfArity ``Classical.indefiniteDescription 3 || e0.isAppOfArity ``Subtype.property 3 then
    some e0.getAppArgs[2]!
  else if e0.isAppOfArity `Classical.epsilon_spec 4 then
    some e0.getAppArgs[3]!
  else none

partial def findDefEqTransportCore (targetTy : Expr) (x : Expr) (fuel : Nat := 16) : MetaM (Option Expr) := do
  if fuel = 0 then return none
  let x0 := x.consumeMData
  let sameTy ← try isDefEq (← inferType x0) targetTy catch _ => pure false
  if sameTy then
    return some x0
  if let some inner := extractTransportInner? x0 then
    if let some r ← findDefEqTransportCore targetTy inner (fuel - 1) then
      return some r
  if x0.isAppOfArity ``And.intro 4 || x0.isAppOfArity ``Prod.mk 4 || x0.isAppOfArity ``PProd.mk 4 then
    let args := x0.getAppArgs
    if let some r ← findDefEqTransportCore targetTy args[2]! (fuel - 1) then
      return some r
    if let some r ← findDefEqTransportCore targetTy args[3]! (fuel - 1) then
      return some r
  if x0.isAppOfArity ``Exists.intro 4 || x0.isAppOfArity ``Subtype.mk 4 ||
     x0.isAppOfArity ``Sigma.mk 4 || x0.isAppOfArity ``PSigma.mk 4 then
    let args := x0.getAppArgs
    if let some r ← findDefEqTransportCore targetTy args[3]! (fuel - 1) then
      return some r
    if let some r ← findDefEqTransportCore targetTy args[2]! (fuel - 1) then
      return some r
  if x0.isAppOfArity ``PLift.up 2 || x0.isAppOfArity ``PLift.down 2 ||
     x0.isAppOfArity ``ULift.up 2 || x0.isAppOfArity ``ULift.down 2 then
    if let some r ← findDefEqTransportCore targetTy x0.getAppArgs[1]! (fuel - 1) then
      return some r
  if x0.isAppOfArity ``And.left 3 || x0.isAppOfArity ``And.right 3 ||
     x0.isAppOfArity ``Prod.fst 3 || x0.isAppOfArity ``Prod.snd 3 ||
     x0.isAppOfArity ``PProd.fst 3 || x0.isAppOfArity ``PProd.snd 3 ||
     x0.isAppOfArity ``Sigma.fst 3 || x0.isAppOfArity ``Sigma.snd 3 ||
     x0.isAppOfArity ``PSigma.fst 3 || x0.isAppOfArity ``PSigma.snd 3 then
    if let some r ← findDefEqTransportCore targetTy x0.getAppArgs[2]! (fuel - 1) then
      return some r
  if let .proj _ _ struct := x0 then
    if let some r ← findDefEqTransportCore targetTy struct (fuel - 1) then
      return some r
  return none

/-- Proof-term reduction defeating `let _ := h`, `(fun _ => p) h`, nested/repeated/recursive local helper
`keep h1 (keep h2 p)` & `keepRec 1 h2 p`, external `.defnInfo`/`.thmInfo` combinators (`Function.const`,
`id`, `Prod.fst`, `And.left`, `iff_of_true`, `Iff.mp`, `Or.elim`), `Eq.mp (congrArg ...)` and multi-step
`isDefEq` transport decoys, `Eq.mp (propext iffTerm) x` / `Eq.symm (propext iffTerm)`, dead
`Classical.byCases`/`dite` branches, AND projection decoys `(And.intro p h).1` (closes F-04, H-03 & T2-CRIT-4)!
Uses a hard step `budget`, `trackedFVars` O(1) subtree skip, single-pass subterm reduction (no 3^d
exponential fallthrough on `by omega` proof certificates!), and top-level-only full beta/zeta pass. -/
partial def reduceProofTermCore (localMods : Array Name) (trackedFVars : Array FVarId)
    (budget : IO.Ref Nat) (e : Expr) (fuel : Nat := 64) (unfoldCounts : List (Name × Nat) := []) : MetaM Expr := do
  if fuel = 0 then return e
  let e := e.consumeMData.headBeta
  if !trackedFVars.isEmpty && !e.hasLooseBVars && !trackedFVars.any e.containsFVar then
    return e
  let rem ← budget.get
  if rem == 0 then return e
  budget.set (rem - 1)
  -- Reduce head iota/projections (`(And.intro p h).1` -> `p`, `Or.rec f g (Or.inl x)` -> `f x`, `Prod.fst (a, b)` -> `a`)
  let e ← try
      let w ← whnfCore e
      pure w.consumeMData
    catch _ => pure e
  if !trackedFVars.isEmpty && !e.hasLooseBVars && !trackedFVars.any e.containsFVar then
    return e
  -- T2-CRIT-4: Collapse ANY single-step or multi-step decoy transport (`Eq.mp (congrArg ...)`, `Eq.mpr`,
  -- `cast`, `Eq.rec`, `Eq.ndrec`, `Eq.recOn`, `Eq.subst`, `HEq.rec`) whose raw OR reduced inner term
  -- already carries a proof of type `isDefEq` to `e`! (Reuses `xReduced` cleanly with zero duplicate walks!)
  let mut cachedXRed? : Option Expr := none
  if let some xRaw := extractTransportInner? e then
    if let some coreRaw ← try
        let eTy ← inferType e
        findDefEqTransportCore eTy xRaw 16
      catch _ => pure none then
      return ← reduceProofTermCore localMods trackedFVars budget coreRaw (fuel - 1) unfoldCounts
    let xReduced ← reduceProofTermCore localMods trackedFVars budget xRaw (fuel - 1) unfoldCounts
    cachedXRed? := some xReduced
    if let some core ← try
        let eTy ← inferType e
        findDefEqTransportCore eTy xReduced 16
      catch _ => pure none then
      return ← reduceProofTermCore localMods trackedFVars budget core (fuel - 1) unfoldCounts
  -- H-03a + NEW-M2 + V4-CRIT-2: Equational laws for `Eq.mp`/`Eq.mpr`/`cast` over `Eq.refl`, `Eq.symm`,
  -- `Eq.trans`, and `propext` (defeating arbitrarily chained `Eq.trans (propext ...) ...` decoys!)
  if e.isAppOfArity ``Eq.mp 4 || e.isAppOfArity ``Eq.mpr 4 || e.isAppOfArity ``cast 4 then
    let args := e.getAppArgs
    let eqProof ← reduceProofTermCore localMods trackedFVars budget args[2]! (fuel - 1) unfoldCounts
    let xArg ← match cachedXRed? with
      | some xr => pure xr
      | none => reduceProofTermCore localMods trackedFVars budget args[3]! (fuel - 1) unfoldCounts
    let isMpr := e.isAppOfArity ``Eq.mpr 4
    if eqProof.isAppOf ``Eq.refl || eqProof.isAppOf ``rfl then
      return xArg
    if eqProof.isAppOfArity ``Eq.symm 4 then
      let innerEq := eqProof.appArg!.consumeMData
      let flipped ← try
          mkAppM (if isMpr then ``Eq.mp else ``Eq.mpr) #[innerEq, xArg]
        catch _ => pure e
      if flipped != e then
        return ← reduceProofTermCore localMods trackedFVars budget flipped (fuel - 1) unfoldCounts
    if eqProof.isAppOfArity ``Eq.trans 6 then
      let tArgs := eqProof.getAppArgs
      let p1 := tArgs[4]!
      let p2 := tArgs[5]!
      let stepped ← try
          if isMpr then
            let step1 ← mkAppM ``Eq.mpr #[p2, xArg]
            mkAppM ``Eq.mpr #[p1, step1]
          else
            let step1 ← mkAppM ``Eq.mp #[p1, xArg]
            mkAppM ``Eq.mp #[p2, step1]
        catch _ => pure e
      if stepped != e then
        return ← reduceProofTermCore localMods trackedFVars budget stepped (fuel - 1) unfoldCounts
    if eqProof.isAppOfArity ``propext 3 then
      let iffTerm := eqProof.appArg!
      let projIdx := if isMpr then 1 else 0
      let mapped := mkApp (Expr.proj ``Iff projIdx iffTerm) xArg
      return ← reduceProofTermCore localMods trackedFVars budget mapped (fuel - 1) unfoldCounts
    return mkAppN e.getAppFn #[args[0]!, args[1]!, eqProof, xArg]
  -- V4-CRIT-2: Reduce `Classical.byContradiction (fun hnot => hnot p)` -> `p`!
  if e.isAppOfArity ``Classical.byContradiction 2 then
    let args := e.getAppArgs
    let fArg ← reduceProofTermCore localMods trackedFVars budget args[1]! (fuel - 1) unfoldCounts
    if let .lam n d b bi := fArg.consumeMData then
      let collapsed? ← withLocalDecl n bi d fun hnot => do
        let bRed ← reduceProofTermCore localMods trackedFVars budget (b.instantiate1 hnot) (fuel - 1) unfoldCounts
        if bRed.isApp && bRed.appFn!.consumeMData == hnot && !bRed.appArg!.containsFVar hnot.fvarId! then
          return some bRed.appArg!
        return none
      if let some pInner := collapsed? then
        return ← reduceProofTermCore localMods trackedFVars budget pInner (fuel - 1) unfoldCounts
    return mkAppN e.getAppFn #[args[0]!, fArg]
  -- V5-CRIT-2: Eliminate trivial `Eq.symm rfl`, `Eq.trans rfl`, and `Eq.rec`/`Eq.ndrec`/`Eq.recOn`/`Eq.subst`/`HEq.rec` on `Eq.refl`/`HEq.refl`!
  if e.isAppOfArity ``Eq.symm 4 then
    let args := e.getAppArgs
    let eqP ← reduceProofTermCore localMods trackedFVars budget args[3]! (fuel - 1) unfoldCounts
    if eqP.isAppOf ``Eq.refl || eqP.isAppOf ``rfl then
      return eqP
    return mkAppN e.getAppFn #[args[0]!, args[1]!, args[2]!, eqP]
  if e.isAppOfArity ``Eq.trans 6 then
    let args := e.getAppArgs
    let p1 ← reduceProofTermCore localMods trackedFVars budget args[4]! (fuel - 1) unfoldCounts
    let p2 ← reduceProofTermCore localMods trackedFVars budget args[5]! (fuel - 1) unfoldCounts
    if p1.isAppOf ``Eq.refl || p1.isAppOf ``rfl then return p2
    if p2.isAppOf ``Eq.refl || p2.isAppOf ``rfl then return p1
    return mkAppN e.getAppFn #[args[0]!, args[1]!, args[2]!, args[3]!, p1, p2]
  -- Pass v10 L3: Eliminate unused arrow binders transported through `Eq.ndrec`/`Eq.rec`/`Eq.recOn`
  -- (e.g., when Lean's `cases a` tactic generalizes a decoy hypothesis `h2 : a < 1000` into
  -- `Eq.ndrec (motive := fun a => a < 1000 → Q a) (fun _ => body) (Eq.symm h) h2`!).
  if (e.isAppOf ``Eq.ndrec || e.isAppOf ``Eq.rec || e.isAppOf ``Eq.recOn) && e.getAppNumArgs >= 7 then
    let fn := e.getAppFn
    let args := e.getAppArgs
    if let .const eqName lvls := fn then
      if lvls.length == 2 then
        let isRecOn := eqName == ``Eq.recOn
        let isDepRec := eqName == ``Eq.rec || isRecOn
        let motiveArg := args[2]!
        let minorIdx := if isRecOn then 5 else 3
        let eqIdx := if isRecOn then 4 else 5
        let minorRed ← reduceProofTermCore localMods trackedFVars budget args[minorIdx]! (fuel - 1) unfoldCounts
        let extraArgs := args.extract 6 args.size
        let stripped? : Option Expr ← try
            let stripWith (mInst : Expr) (prefixFVars : Array Expr) : MetaM (Option Expr) :=
              forallBoundedTelescope mInst.consumeMData.headBeta (some extraArgs.size) fun mFVars mRet =>
                lambdaBoundedTelescope minorRed.consumeMData.headBeta mFVars.size fun lFVars lBody => do
                  if mFVars.size != lFVars.size || mFVars.isEmpty then return none
                  let mut dropIdx? : Option Nat := none
                  for i in [0:mFVars.size] do
                    let mf := mFVars[i]!.fvarId!
                    let lf := lFVars[i]!.fvarId!
                    if !lBody.containsFVar lf && !mRet.containsFVar mf then
                      let mut depLater := false
                      for j in [i+1:mFVars.size] do
                        if (← inferType mFVars[j]!).containsFVar mf then depLater := true
                        if (← inferType lFVars[j]!).containsFVar lf then depLater := true
                      if !depLater then
                        dropIdx? := some i
                        break
                  let some di := dropIdx? | return none
                  let keepM := mFVars.eraseIdx! di
                  let keepL := lFVars.eraseIdx! di
                  let newMInner ← mkForallFVars keepM mRet
                  let newMotive ← mkLambdaFVars prefixFVars newMInner
                  let newMinor ← mkLambdaFVars keepL lBody
                  let u1' ← getLevel newMInner
                  let newExtra := extraArgs.eraseIdx! di
                  let baseArgs := if isRecOn then
                    #[args[0]!, args[1]!, newMotive, args[3]!, args[eqIdx]!, newMinor]
                  else
                    #[args[0]!, args[1]!, newMotive, newMinor, args[4]!, args[eqIdx]!]
                  return some (mkAppN (mkConst eqName [u1', lvls[1]!]) (baseArgs ++ newExtra))
            match motiveArg.consumeMData with
            | .lam xName xTy mRest xBi =>
              withLocalDecl xName xBi xTy fun xv => do
                if isDepRec then
                  match (mRest.instantiate1 xv).consumeMData with
                  | .lam hName hTy mInner hBi =>
                    withLocalDecl hName hBi hTy fun hv =>
                      stripWith (mInner.instantiate1 hv) #[xv, hv]
                  | _ => pure none
                else
                  stripWith (mRest.instantiate1 xv) #[xv]
            | _ => pure none
          catch _ => pure none
        if let some cand := stripped? then
          let okTy ← try
              let ct ← inferType cand
              let et ← inferType e
              isDefEq ct et
            catch _ => pure false
          if okTy then
            return ← reduceProofTermCore localMods trackedFVars budget cand (fuel - 1) unfoldCounts
  if e.isAppOfArity ``Eq.rec 6 || e.isAppOfArity ``Eq.ndrec 6 || e.isAppOfArity ``Eq.recOn 6 then
    let args := e.getAppArgs
    let eqProof ← reduceProofTermCore localMods trackedFVars budget args[5]! (fuel - 1) unfoldCounts
    let xArg ← match cachedXRed? with
      | some xr => pure xr
      | none => reduceProofTermCore localMods trackedFVars budget args[3]! (fuel - 1) unfoldCounts
    if eqProof.isAppOf ``Eq.refl || eqProof.isAppOf ``rfl then
      return xArg
    if eqProof.isAppOfArity ``propext 3 then
      let iffTerm := eqProof.appArg!
      let mapped := mkApp (Expr.proj ``Iff 0 iffTerm) xArg
      let sameTy ← try isDefEq (← inferType mapped) (← inferType e) catch _ => pure false
      if sameTy then
        return ← reduceProofTermCore localMods trackedFVars budget mapped (fuel - 1) unfoldCounts
    return mkAppN e.getAppFn #[args[0]!, args[1]!, args[2]!, xArg, args[4]!, eqProof]
  if e.isAppOfArity ``Eq.subst 6 then
    let args := e.getAppArgs
    let eqProof ← reduceProofTermCore localMods trackedFVars budget args[4]! (fuel - 1) unfoldCounts
    let xArg ← match cachedXRed? with
      | some xr => pure xr
      | none => reduceProofTermCore localMods trackedFVars budget args[5]! (fuel - 1) unfoldCounts
    if eqProof.isAppOf ``Eq.refl || eqProof.isAppOf ``rfl then
      return xArg
    return mkAppN e.getAppFn #[args[0]!, args[1]!, args[2]!, args[3]!, eqProof, xArg]
  if e.isAppOfArity ``HEq.rec 7 || e.isAppOfArity ``HEq.ndrec 7 then
    let args := e.getAppArgs
    let eqProof ← reduceProofTermCore localMods trackedFVars budget args[6]! (fuel - 1) unfoldCounts
    let xArg ← match cachedXRed? with
      | some xr => pure xr
      | none => reduceProofTermCore localMods trackedFVars budget args[4]! (fuel - 1) unfoldCounts
    if eqProof.isAppOf ``HEq.refl then
      return xArg
    return mkAppN e.getAppFn #[args[0]!, args[1]!, args[2]!, args[3]!, xArg, args[5]!, eqProof]
  -- H-03b + NEW-M2: Sound closed-branch elimination across `Classical.byCases`, `Decidable.byCases`,
  -- `dite`, and `Or.rec` (e.g. `Or.elim (Classical.em Q) (fun _ => p) (fun hn => False.elim (hn h2))` -> `p`)!
  let branchPair? : Option (Nat × Nat) :=
    if e.isAppOfArity ``Classical.byCases 4 then some (2, 3)
    else if e.isAppOfArity ``Decidable.byCases 5 then some (3, 4)
    else if e.isAppOfArity ``dite 5 then some (3, 4)
    else if e.isAppOfArity ``Or.rec 6 then some (3, 4)
    else none
  if let some (i1, i2) := branchPair? then
    let args := e.getAppArgs
    let br1 ← reduceProofTermCore localMods trackedFVars budget args[i1]! (fuel - 1) unfoldCounts
    let br2 ← reduceProofTermCore localMods trackedFVars budget args[i2]! (fuel - 1) unfoldCounts
    if let .lam _ _ b _ := br1.consumeMData then
      if !b.hasLooseBVars then
        let sameTy ← try isDefEq (← inferType b) (← inferType e) catch _ => pure false
        if sameTy then
          return ← reduceProofTermCore localMods trackedFVars budget b (fuel - 1) unfoldCounts
    if let .lam _ _ b _ := br2.consumeMData then
      if !b.hasLooseBVars then
        let sameTy ← try isDefEq (← inferType b) (← inferType e) catch _ => pure false
        if sameTy then
          return ← reduceProofTermCore localMods trackedFVars budget b (fuel - 1) unfoldCounts
    let mut args' := args.set! i1 br1 |>.set! i2 br2
    if e.isAppOfArity ``Or.rec 6 then
      args' := args'.set! 5 (← reduceProofTermCore localMods trackedFVars budget args[5]! (fuel - 1) unfoldCounts)
      let rebuilt := mkAppN e.getAppFn args'
      let w ← whnfCore rebuilt
      if w != rebuilt then
        return ← reduceProofTermCore localMods trackedFVars budget w (fuel - 1) unfoldCounts
      return rebuilt
    return mkAppN e.getAppFn args'
  -- Unfold local helper definitions & theorems (allowing up to 8 recursive steps per def so `keepRec 1 h2 p` reduces!)
  -- AND external `.defnInfo`/`.thmInfo` combinators (`Or.elim`, `iff_of_true`, `Function.const`, ...)
  if let .const n lvls := e.getAppFn then
    if lookupCount unfoldCounts n < 8 then
      let env ← getEnv
      let maybeVal : Option Expr :=
        if isLocalConst localMods env n then
          match env.find? n with
          | some (.defnInfo di) => some (di.value.instantiateLevelParams di.levelParams lvls)
          | some (.thmInfo ti) => some (ti.value.instantiateLevelParams ti.levelParams lvls)
          | _ => none
        else
          match env.find? n with
          | some (.defnInfo di) =>
            if isExternalCombinator n di.value then
              some (di.value.instantiateLevelParams di.levelParams lvls)
            else none
          | some (.thmInfo ti) =>
            if isExternalCombinator n ti.value then
              some (ti.value.instantiateLevelParams ti.levelParams lvls)
            else none
          | _ => none
      if let some val := maybeVal then
        let args' ← e.getAppArgs.mapM (fun a => reduceProofTermCore localMods trackedFVars budget a (fuel - 1) unfoldCounts)
        if !trackedFVars.isEmpty && !args'.any (fun a => a.hasLooseBVars || trackedFVars.any a.containsFVar) then
          return mkAppN e.getAppFn args'
        let nextCounts := if val.getUsedConstants.contains n then incCount unfoldCounts n else unfoldCounts
        let e' := mkAppN val args'
        return ← reduceProofTermCore localMods trackedFVars budget e' (fuel - 1) nextCounts
  -- V3-CRIT-2: Also reduce `Nonempty.elim`/`Exists.elim`/`Quot.lift`/`Quot.ind` decoys!
  if e.isAppOfArity ``Nonempty.elim 4 || e.isAppOfArity ``Nonempty.rec 4 then
    let args := e.getAppArgs
    let hArg ← reduceProofTermCore localMods trackedFVars budget args[2]! (fuel - 1) unfoldCounts
    if hArg.isAppOfArity ``Nonempty.intro 2 then
      return ← reduceProofTermCore localMods trackedFVars budget (mkApp args[3]! hArg.appArg!) (fuel - 1) unfoldCounts
    let fArg ← reduceProofTermCore localMods trackedFVars budget args[3]! (fuel - 1) unfoldCounts
    return mkAppN e.getAppFn #[args[0]!, args[1]!, hArg, fArg]
  -- T2-20261205R3-CRIT-4: Reduce `.casesOn`/`.rec`/`.recOn` eliminators on constructor applications
  -- (`Exists.casesOn (Exists.intro ...)`, `And.casesOn (And.intro ...)`, `Subtype.casesOn (Subtype.mk ...)`,
  -- `Prod.casesOn (Prod.mk ...)`, `Sigma.casesOn (Sigma.mk ...)`, `Or.casesOn (Or.inl/inr ...)`) so Lean 4's
  -- `intro ⟨x, h1, h2⟩` / `.match_1` proof terms always expose unused conjuncts/hypotheses cleanly!
  if e.isAppOfArity ``Exists.casesOn 5 || e.isAppOfArity ``Exists.rec 5 || e.isAppOfArity ``Exists.recOn 5 then
    let args := e.getAppArgs
    let isRec := e.isAppOfArity ``Exists.rec 5
    let majIdx := if isRec then 4 else 3
    let minIdx := if isRec then 3 else 4
    let hArg ← reduceProofTermCore localMods trackedFVars budget args[majIdx]! (fuel - 1) unfoldCounts
    if hArg.isAppOfArity ``Exists.intro 4 then
      let hArgs := hArg.getAppArgs
      return ← reduceProofTermCore localMods trackedFVars budget (mkApp2 args[minIdx]! hArgs[2]! hArgs[3]!) (fuel - 1) unfoldCounts
    let fArg ← reduceProofTermCore localMods trackedFVars budget args[minIdx]! (fuel - 1) unfoldCounts
    return mkAppN e.getAppFn (args.set! majIdx hArg |>.set! minIdx fArg)
  if e.isAppOfArity ``And.casesOn 5 || e.isAppOfArity ``And.rec 5 || e.isAppOfArity ``And.recOn 5 then
    let args := e.getAppArgs
    let isRec := e.isAppOfArity ``And.rec 5
    let majIdx := if isRec then 4 else 3
    let minIdx := if isRec then 3 else 4
    let hArg ← reduceProofTermCore localMods trackedFVars budget args[majIdx]! (fuel - 1) unfoldCounts
    if hArg.isAppOfArity ``And.intro 4 then
      let hArgs := hArg.getAppArgs
      return ← reduceProofTermCore localMods trackedFVars budget (mkApp2 args[minIdx]! hArgs[2]! hArgs[3]!) (fuel - 1) unfoldCounts
    let fArg ← reduceProofTermCore localMods trackedFVars budget args[minIdx]! (fuel - 1) unfoldCounts
    return mkAppN e.getAppFn (args.set! majIdx hArg |>.set! minIdx fArg)
  if e.isAppOfArity ``Subtype.casesOn 5 || e.isAppOfArity ``Subtype.rec 5 || e.isAppOfArity ``Subtype.recOn 5 then
    let args := e.getAppArgs
    let isRec := e.isAppOfArity ``Subtype.rec 5
    let majIdx := if isRec then 4 else 3
    let minIdx := if isRec then 3 else 4
    let hArg ← reduceProofTermCore localMods trackedFVars budget args[majIdx]! (fuel - 1) unfoldCounts
    if hArg.isAppOfArity ``Subtype.mk 4 then
      let hArgs := hArg.getAppArgs
      return ← reduceProofTermCore localMods trackedFVars budget (mkApp2 args[minIdx]! hArgs[2]! hArgs[3]!) (fuel - 1) unfoldCounts
    let fArg ← reduceProofTermCore localMods trackedFVars budget args[minIdx]! (fuel - 1) unfoldCounts
    return mkAppN e.getAppFn (args.set! majIdx hArg |>.set! minIdx fArg)
  if e.isAppOfArity ``Prod.casesOn 5 || e.isAppOfArity ``Prod.rec 5 || e.isAppOfArity ``Prod.recOn 5 then
    let args := e.getAppArgs
    let isRec := e.isAppOfArity ``Prod.rec 5
    let majIdx := if isRec then 4 else 3
    let minIdx := if isRec then 3 else 4
    let hArg ← reduceProofTermCore localMods trackedFVars budget args[majIdx]! (fuel - 1) unfoldCounts
    if hArg.isAppOfArity ``Prod.mk 4 then
      let hArgs := hArg.getAppArgs
      return ← reduceProofTermCore localMods trackedFVars budget (mkApp2 args[minIdx]! hArgs[2]! hArgs[3]!) (fuel - 1) unfoldCounts
    let fArg ← reduceProofTermCore localMods trackedFVars budget args[minIdx]! (fuel - 1) unfoldCounts
    return mkAppN e.getAppFn (args.set! majIdx hArg |>.set! minIdx fArg)
  if e.isAppOfArity ``Sigma.casesOn 5 || e.isAppOfArity ``Sigma.rec 5 || e.isAppOfArity ``Sigma.recOn 5 then
    let args := e.getAppArgs
    let isRec := e.isAppOfArity ``Sigma.rec 5
    let majIdx := if isRec then 4 else 3
    let minIdx := if isRec then 3 else 4
    let hArg ← reduceProofTermCore localMods trackedFVars budget args[majIdx]! (fuel - 1) unfoldCounts
    if hArg.isAppOfArity ``Sigma.mk 4 then
      let hArgs := hArg.getAppArgs
      return ← reduceProofTermCore localMods trackedFVars budget (mkApp2 args[minIdx]! hArgs[2]! hArgs[3]!) (fuel - 1) unfoldCounts
    let fArg ← reduceProofTermCore localMods trackedFVars budget args[minIdx]! (fuel - 1) unfoldCounts
    return mkAppN e.getAppFn (args.set! majIdx hArg |>.set! minIdx fArg)
  if e.isAppOfArity ``Exists.elim 5 then
    let args := e.getAppArgs
    let hArg ← reduceProofTermCore localMods trackedFVars budget args[3]! (fuel - 1) unfoldCounts
    if hArg.isAppOfArity ``Exists.intro 4 then
      let hArgs := hArg.getAppArgs
      return ← reduceProofTermCore localMods trackedFVars budget (mkApp (mkApp args[4]! hArgs[2]!) hArgs[3]!) (fuel - 1) unfoldCounts
    let fArg ← reduceProofTermCore localMods trackedFVars budget args[4]! (fuel - 1) unfoldCounts
    return mkAppN e.getAppFn #[args[0]!, args[1]!, args[2]!, hArg, fArg]
  if e.isAppOfArity ``Quot.lift 6 then
    let args := e.getAppArgs
    let fArg ← reduceProofTermCore localMods trackedFVars budget args[3]! (fuel - 1) unfoldCounts
    if let .lam _ _ b _ := fArg.consumeMData then
      if !b.hasLooseBVars then
        let sameTy ← try isDefEq (← inferType b) (← inferType e) catch _ => pure false
        if sameTy then
          return ← reduceProofTermCore localMods trackedFVars budget b (fuel - 1) unfoldCounts
    let qArg ← reduceProofTermCore localMods trackedFVars budget args[5]! (fuel - 1) unfoldCounts
    if qArg.isAppOfArity ``Quot.mk 3 then
      return ← reduceProofTermCore localMods trackedFVars budget (mkApp fArg qArg.appArg!) (fuel - 1) unfoldCounts
    return mkAppN e.getAppFn #[args[0]!, args[1]!, args[2]!, fArg, args[4]!, qArg]
  if e.isAppOfArity ``Quot.ind 5 then
    let args := e.getAppArgs
    let fArg ← reduceProofTermCore localMods trackedFVars budget args[3]! (fuel - 1) unfoldCounts
    if let .lam _ _ b _ := fArg.consumeMData then
      if !b.hasLooseBVars then
        let sameTy ← try isDefEq (← inferType b) (← inferType e) catch _ => pure false
        if sameTy then
          return ← reduceProofTermCore localMods trackedFVars budget b (fuel - 1) unfoldCounts
    let qArg ← reduceProofTermCore localMods trackedFVars budget args[4]! (fuel - 1) unfoldCounts
    if qArg.isAppOfArity ``Quot.mk 3 then
      return ← reduceProofTermCore localMods trackedFVars budget (mkApp fArg qArg.appArg!) (fuel - 1) unfoldCounts
    return mkAppN e.getAppFn #[args[0]!, args[1]!, args[2]!, fArg, qArg]
  match e with
  | .proj s i struct =>
    let struct' ← reduceProofTermCore localMods trackedFVars budget struct (fuel - 1) unfoldCounts
    let e' := Expr.proj s i struct'
    if let some r ← reduceProj? e' then
      return ← reduceProofTermCore localMods trackedFVars budget r (fuel - 1) unfoldCounts
    if let some core ← try
        findDefEqTransportCore (← inferType e') struct' 16
      catch _ => pure none then
      if core != struct' then
        return ← reduceProofTermCore localMods trackedFVars budget core (fuel - 1) unfoldCounts
    return e'
  | .app f a =>
    let f' ← reduceProofTermCore localMods trackedFVars budget f (fuel - 1) unfoldCounts
    let a' ← reduceProofTermCore localMods trackedFVars budget a (fuel - 1) unfoldCounts
    let app' := mkApp f' a'
    if f'.isLambda then reduceProofTermCore localMods trackedFVars budget app'.headBeta (fuel - 1) unfoldCounts
    else if app'.isAppOfArity ``And.left 3 || app'.isAppOfArity ``And.right 3 || app'.isAppOf ``Or.rec then
      let w ← whnfCore app'
      if w != app' then reduceProofTermCore localMods trackedFVars budget w (fuel - 1) unfoldCounts
      else if app'.isAppOfArity ``And.left 3 || app'.isAppOfArity ``And.right 3 then
        if let some core ← try
            findDefEqTransportCore (← inferType app') a' 16
          catch _ => pure none then
          if core != a' then
            return ← reduceProofTermCore localMods trackedFVars budget core (fuel - 1) unfoldCounts
        return app'
      else return app'
    else return app'
  | .lam n d b bi =>
    withLocalDecl n bi d fun x => do
      let b' ← reduceProofTermCore localMods trackedFVars budget (b.instantiate1 x) (fuel - 1) unfoldCounts
      mkLambdaFVars #[x] b'
  | .letE _ _ v b _ =>
    reduceProofTermCore localMods trackedFVars budget (b.instantiate1 v) (fuel - 1) unfoldCounts
  | _ => return e

def reduceProofTerm (localMods : Array Name) (e : Expr) (trackedFVars : Array FVarId := #[]) (fuel : Nat := 64) : MetaM Expr := do
  let e0 ← Core.betaReduce e.consumeMData
  let e1 ← zetaReduce e0
  let budget ← IO.mkRef 4096
  reduceProofTermCore localMods trackedFVars budget e1 fuel []

def allFVarsAllowed (allowed : Array FVarId) (e : Expr) : Bool :=
  match e with
  | .fvar fid => allowed.contains fid
  | .app f a => allFVarsAllowed allowed f && allFVarsAllowed allowed a
  | .lam _ d b _ => allFVarsAllowed allowed d && allFVarsAllowed allowed b
  | .forallE _ d b _ => allFVarsAllowed allowed d && allFVarsAllowed allowed b
  | .letE _ t v b _ => allFVarsAllowed allowed t && allFVarsAllowed allowed v && allFVarsAllowed allowed b
  | .mdata _ inner => allFVarsAllowed allowed inner
  | .proj _ _ s => allFVarsAllowed allowed s
  | _ => true

/-- Kernel-sound universal unused-hypothesis detector (closes V4-CRIT-2 across ALL wrapper combinators!):
Returns `true` ONLY if `e` contains a well-typed closed-wrt-inner-binders subterm whose type is `isDefEq`
to `targetTy` using ONLY outer theorem binders in `allowed` (excluding the tested hypothesis `fid`!),
OR decomposes `And`/`Or`/`Iff` / `Classical.byContradiction` (`fun hnot => False`) into independent subproofs
that still assemble a kernel-valid proof of `targetTy` without `fid`.
Mathematically zero false positives: any witness returned here IS a kernel-valid proof of `targetTy`
without `fid`! -/
partial def hasIndependentSubproof (allowed : Array FVarId) (targetTy : Expr) (e : Expr)
    (budget : IO.Ref Nat) : MetaM Bool := do
  let e0 := e.consumeMData
  if e0.isSort || e0.isLit || e0.isBVar then return false
  let rem ← budget.get
  if rem == 0 then return false
  budget.set (rem - 1)
  if !e0.hasLooseBVars && allFVarsAllowed allowed e0 then
    let ok ← try
        let et ← inferType e0
        if ← isProp et then
          withTransparency .default (withNewMCtxDepth (isDefEq et targetTy))
        else
          pure false
      catch _ => pure false
    if ok then return true
  -- Kernel-sound classical contradiction: if `byContradiction (fun hnot => body)` proves `targetTy`
  -- and has a subproof of `False` using only `allowed ∪ {hnot}`, then `byContradiction (fun hnot => sub)`
  -- proves `targetTy` without `fid`!
  if e0.isAppOfArity ``Classical.byContradiction 2 || e0.isAppOfArity ``Decidable.byContradiction 3 then
    let sameGoal ← try
        let et ← inferType e0
        withTransparency .default (withNewMCtxDepth (isDefEq et targetTy))
      catch _ => pure false
    if sameGoal then
      let fnArg := e0.appArg!.consumeMData
      if let .lam n d b bi := fnArg then
        let subContra ← withLocalDecl n bi d fun hnot => do
          let bSub ← IO.mkRef 1024
          hasIndependentSubproof (allowed.push hnot.fvarId!) (mkConst ``False) (b.instantiate1 hnot) bSub
        if subContra then return true
  match e0 with
  | .app f a =>
    if ← hasIndependentSubproof allowed targetTy a budget then return true
    hasIndependentSubproof allowed targetTy f budget
  | .lam n d b bi =>
    withLocalDecl n bi d fun x =>
      hasIndependentSubproof allowed targetTy (b.instantiate1 x) budget
  | .letE _ _ v b _ =>
    if ← hasIndependentSubproof allowed targetTy v budget then return true
    hasIndependentSubproof allowed targetTy (b.instantiate1 v) budget
  | .proj _ _ s =>
    hasIndependentSubproof allowed targetTy s budget
  | _ => return false

/-- Top-level kernel-sound decompositional wrapper for `hasIndependentSubproof` (`And`, `Or`, `Iff`):
still mathematically zero false positives (independent subproofs of `A` and `B` assemble `⟨pA, pB⟩ : A ∧ B`, etc.). -/
partial def hasIndependentProofForGoal (allowed : Array FVarId) (targetTy : Expr) (e : Expr)
    (depth : Nat := 4) : MetaM Bool := do
  let b0 ← IO.mkRef 1024
  if ← hasIndependentSubproof allowed targetTy e b0 then return true
  if depth == 0 then return false
  let t0 := targetTy.consumeMData
  if t0.isAppOfArity ``And 2 then
    let l ← hasIndependentProofForGoal allowed t0.appFn!.appArg! e (depth - 1)
    if l then
      return ← hasIndependentProofForGoal allowed t0.appArg! e (depth - 1)
  else if t0.isAppOfArity ``Or 2 then
    if ← hasIndependentProofForGoal allowed t0.appFn!.appArg! e (depth - 1) then return true
    return ← hasIndependentProofForGoal allowed t0.appArg! e (depth - 1)
  else if t0.isAppOfArity ``Iff 2 then
    let a := t0.appFn!.appArg!
    let b := t0.appArg!
    let mpOk ← hasIndependentProofForGoal allowed (mkForall `_ .default a b) e (depth - 1)
    if mpOk then
      return ← hasIndependentProofForGoal allowed (mkForall `_ .default b a) e (depth - 1)
  return false

/-- Structural expression substitution (replaces every subterm structurally equal to `src` with `dst`). -/
partial def substSubexpr (src dst e : Expr) : Expr :=
  if e == src then dst
  else match e with
  | .app f a => mkApp (substSubexpr src dst f) (substSubexpr src dst a)
  | .lam n d b bi => Expr.lam n (substSubexpr src dst d) (substSubexpr src dst b) bi
  | .forallE n d b bi => Expr.forallE n (substSubexpr src dst d) (substSubexpr src dst b) bi
  | .letE n t v b nd => Expr.letE n (substSubexpr src dst t) (substSubexpr src dst v) (substSubexpr src dst b) nd
  | .mdata m inner => Expr.mdata m (substSubexpr src dst inner)
  | .proj s i inner => Expr.proj s i (substSubexpr src dst inner)
  | _ => e

/-- Collect `(Classical.epsilon p, w)` pairs from any `Classical.epsilon_spec (Exists.intro w pw)` in `e`. -/
partial def collectEpsilonWitnesses (e : Expr) (fuel : Nat := 128) : Array (Expr × Expr) := Id.run do
  if fuel = 0 then return #[]
  let e0 := e.consumeMData
  let mut out : Array (Expr × Expr) := #[]
  if (e0.isAppOfArity `Classical.epsilon_spec 3 || e0.isAppOfArity `Classical.epsilon_spec 4) then
    let args := e0.getAppArgs
    let hex := args.back!.consumeMData
    if hex.isAppOfArity ``Exists.intro 4 then
      let w := hex.getAppArgs[2]!
      let p := if args.size == 4 then args[2]! else args[1]!
      out := out.push (p, w)
  match e0 with
  | .app f a => return out ++ collectEpsilonWitnesses f (fuel - 1) ++ collectEpsilonWitnesses a (fuel - 1)
  | .lam _ _ b _ => return out ++ collectEpsilonWitnesses b (fuel - 1)
  | .letE _ _ v b _ => return out ++ collectEpsilonWitnesses v (fuel - 1) ++ collectEpsilonWitnesses (b.instantiate1 v) (fuel - 1)
  | .proj _ _ s => return out ++ collectEpsilonWitnesses s (fuel - 1)
  | _ => return out

/-- Speculative choice/existential beta-reduction (linear O(N) AST walk — NEVER calls `reduceProofTerm`
per node! Always verified afterward by Lean's own kernel `Meta.check`!): reduces `Classical.choose ⟨w, _⟩ -> w`,
`Classical.choose_spec ⟨_, pw⟩ -> pw`, `Classical.choice ⟨w⟩ -> w`, `Classical.indefiniteDescription _ ⟨w, pw⟩ -> Subtype.mk w pw`,
`Classical.epsilon` -> `w`, and `Classical.epsilon_spec ⟨_, pw⟩ -> pw` (closes V5-CRIT-2!). -/
partial def reduceChoiceSpeculative (epsWits : Array (Expr × Expr))
    (e : Expr) (fuel : Nat := 64) : MetaM Expr := do
  if fuel = 0 then return e
  let e0 := e.consumeMData
  if e0.isAppOfArity ``Classical.choose 3 || e0.isAppOfArity ``Exists.choose 3 then
    let h ← reduceChoiceSpeculative epsWits e0.getAppArgs[2]! (fuel - 1)
    if h.isAppOfArity ``Exists.intro 4 then
      return ← reduceChoiceSpeculative epsWits h.getAppArgs[2]! (fuel - 1)
  if e0.isAppOfArity ``Classical.choose_spec 3 || e0.isAppOfArity ``Exists.choose_spec 3 then
    let h ← reduceChoiceSpeculative epsWits e0.getAppArgs[2]! (fuel - 1)
    if h.isAppOfArity ``Exists.intro 4 then
      return ← reduceChoiceSpeculative epsWits h.getAppArgs[3]! (fuel - 1)
  if e0.isAppOfArity ``Classical.choice 2 then
    let h ← reduceChoiceSpeculative epsWits e0.getAppArgs[1]! (fuel - 1)
    if h.isAppOfArity ``Nonempty.intro 2 then
      return ← reduceChoiceSpeculative epsWits h.getAppArgs[1]! (fuel - 1)
  if e0.isAppOfArity ``Classical.indefiniteDescription 3 then
    let h ← reduceChoiceSpeculative epsWits e0.getAppArgs[2]! (fuel - 1)
    if h.isAppOfArity ``Exists.intro 4 then
      let hArgs := h.getAppArgs
      let mkSub ← try mkAppM ``Subtype.mk #[hArgs[2]!, hArgs[3]!] catch _ => pure e0
      if mkSub != e0 then
        return ← reduceChoiceSpeculative epsWits mkSub (fuel - 1)
  if e0.isAppOfArity `Classical.epsilon_spec 3 || e0.isAppOfArity `Classical.epsilon_spec 4 then
    let h ← reduceChoiceSpeculative epsWits e0.getAppArgs.back! (fuel - 1)
    if h.isAppOfArity ``Exists.intro 4 then
      return ← reduceChoiceSpeculative epsWits h.getAppArgs[3]! (fuel - 1)
  if e0.isAppOfArity `Classical.epsilon 3 then
    let args := e0.getAppArgs
    let pArg := args[2]!
    for (ep, ew) in epsWits do
      if ep == pArg then
        return ← reduceChoiceSpeculative epsWits ew (fuel - 1)
    let hne ← reduceChoiceSpeculative epsWits args[1]! (fuel - 1)
    if hne.isAppOfArity ``Nonempty.intro 2 then
      return ← reduceChoiceSpeculative epsWits hne.getAppArgs[1]! (fuel - 1)
  match e0 with
  | .app f a =>
    let f' ← reduceChoiceSpeculative epsWits f (fuel - 1)
    let a' ← reduceChoiceSpeculative epsWits a (fuel - 1)
    let app' := mkApp f' a'
    if f'.isLambda then reduceChoiceSpeculative epsWits app'.headBeta (fuel - 1)
    else return app'
  | .proj s i inner =>
    let inner' ← reduceChoiceSpeculative epsWits inner (fuel - 1)
    let p' := Expr.proj s i inner'
    if let some r ← reduceProj? p' then
      return ← reduceChoiceSpeculative epsWits r (fuel - 1)
    return p'
  | .lam n d b bi =>
    withLocalDecl n bi d fun x => do
      let b' ← reduceChoiceSpeculative epsWits (b.instantiate1 x) (fuel - 1)
      mkLambdaFVars #[x] b'
  | .letE _ _ v b _ =>
    reduceChoiceSpeculative epsWits (b.instantiate1 v) (fuel - 1)
  | _ => return e0

/-- Collect up to 32 distinct non-refl equality-proof subterms `(hEq, lhs, rhs)` in `e` mentioning `fid`
(memoized over `Std.HashSet Expr` for O(|DAG|) speed!). -/
partial def collectEqProofsWithFVar (fid : FVarId) (e : Expr) (budget : IO.Ref Nat)
    (seen : IO.Ref (Std.HashSet Expr)) (acc : IO.Ref (Array (Expr × Expr × Expr))) : MetaM Unit := do
  let rem ← budget.get
  if rem == 0 then return
  if (← acc.get).size >= 32 then return
  let e0 := e.consumeMData
  if !e0.hasLooseBVars then
    if (← seen.get).contains e0 then return
    seen.modify (·.insert e0)
  budget.set (rem - 1)
  if !e0.hasLooseBVars && e0.containsFVar fid && (e0.isApp || e0.isProj || e0.isFVar) &&
     !(e0.isAppOf ``Eq.refl || e0.isAppOf ``rfl) then
    let eqInfo? ← try
        let ty ← withTransparency .default (whnf (← inferType e0))
        if ty.isAppOfArity ``Eq 3 then
          let a := ty.getAppArgs
          if a[1]! != a[2]! then pure (some (a[1]!, a[2]!)) else pure none
        else pure none
      catch _ => pure none
    if let some (lhs, rhs) := eqInfo? then
      let cur ← acc.get
      if !cur.any (fun (h, _, _) => h == e0) then
        acc.set (cur.push (e0, lhs, rhs))
  match e0 with
  | .app f a =>
    collectEqProofsWithFVar fid f budget seen acc
    collectEqProofsWithFVar fid a budget seen acc
  | .lam n d b bi =>
    withLocalDecl n bi d fun x =>
      collectEqProofsWithFVar fid (b.instantiate1 x) budget seen acc
  | .letE _ _ v b _ =>
    collectEqProofsWithFVar fid v budget seen acc
    collectEqProofsWithFVar fid (b.instantiate1 v) budget seen acc
  | .proj _ _ s =>
    collectEqProofsWithFVar fid s budget seen acc
  | _ => pure ()

/-- S1-FP-2: Detect open expressions containing large `Nat` literals (`> 1024`) or `HPow`/`Nat.pow`
alongside unary-recursive `Nat` arithmetic (`Nat.sub`/`HSub`/`Nat.add`/`HAdd`/`Nat.mul`/`HMul`/`Nat.div`/`HDiv`).
Passing two non-equal expressions of this shape to unrestricted `Lean.Kernel.isDefEq` triggers O(N) unary
`Nat.pred`/`Nat.succ` unrolling (`n - 10^6` -> 1,000,000 `Nat.pred`s -> 34s timeout!). -/
private def hasLargeOpenNatPeano (e : Expr) : Bool := Id.run do
  if !e.hasFVar then return false
  let mut hasLarge := false
  let mut hasArith := false
  let mut stack : List Expr := [e]
  let mut steps : Nat := 0
  while !stack.isEmpty && steps < 512 do
    steps := steps + 1
    match stack with
    | [] => break
    | cur :: rest =>
      stack := rest
      match cur with
      | .lit (.natVal v) => if v > 1024 then hasLarge := true
      | .const cn _ =>
        if cn == ``HPow.hPow || cn == ``Pow.pow || cn == ``Nat.pow then
          hasLarge := true; hasArith := true
        else if cn == ``HSub.hSub || cn == ``Sub.sub || cn == ``Nat.sub ||
                cn == ``HAdd.hAdd || cn == ``Add.add || cn == ``Nat.add ||
                cn == ``HMul.hMul || cn == ``Mul.mul || cn == ``Nat.mul ||
                cn == ``HDiv.hDiv || cn == ``Div.div || cn == ``Nat.div ||
                cn == ``HMod.hMod || cn == ``Mod.mod || cn == ``Nat.mod then
          hasArith := true
      | .app f a => stack := f :: a :: stack
      | .lam _ d b _ => stack := d :: b :: stack
      | .forallE _ d b _ => stack := d :: b :: stack
      | .letE _ t v b _ => stack := t :: v :: b :: stack
      | .mdata _ x => stack := x :: stack
      | .proj _ _ s => stack := s :: stack
      | _ => pure ()
      if hasLarge && hasArith then return true
  return hasLarge && hasArith

/-- Verify whether `cand` is a 100% kernel-valid proof of `concl` using ONLY fvars in `allowed` (excluding `fid`!).
Uses Lean 4's actual C++ kernel typechecker (`Lean.Kernel.check` + `Lean.Kernel.isDefEq`), which is
immune to unloaded `matcherExtension`/`reducible` extensions under `loadExts := false` and has
MATHEMATICALLY ZERO FALSE POSITIVES! -/
def isKernelValidDropWitness (allowed : Array FVarId) (fid : FVarId) (concl cand : Expr) : MetaM Bool := do
  if cand.hasLooseBVars || cand.containsFVar fid || !allFVarsAllowed allowed cand then
    return false
  let env ← getEnv
  let lctx ← getLCtx
  match Lean.Kernel.check env lctx cand with
  | .ok ct =>
    if ct == concl then return true
    if hasLargeOpenNatPeano ct || hasLargeOpenNatPeano concl then
      let redOk ← try withTransparency .reducible (withNewMCtxDepth (isDefEq ct concl)) catch _ => pure false
      if !redOk then return false
    match Lean.Kernel.isDefEq env lctx ct concl with
    | .ok true => return true
    | _ => return false
  | .error _ =>
    return false

/-- Kernel-validated `omega` synthesis on the hypothesis-dropped goal `allowed ⊢ target` inside the
isolated trusted `Init` environment (with `fid` physically removed from `LocalContext`!). Because the
synthesized proof term is double-checked by Lean's own kernel `isKernelValidDropWitness` (`Meta.check`)
inside the real user environment, this has MATHEMATICALLY ZERO FALSE POSITIVES and crushes arbitrary
constructive order-cancellation & linear arithmetic launders (closes V6-CRIT-3!). -/
def tryOmegaForTarget (allowed : Array FVarId) (fid : FVarId) (target : Expr) : MetaM (Option Expr) := do
  if target.hasLooseBVars || target.containsFVar fid || !allFVarsAllowed allowed target then
    return none
  let tConsts := target.getUsedConstants
  if tConsts.contains `Real && !tConsts.contains ``Nat && !tConsts.contains ``Int then
    return none
  let isOmegaRelevant := tConsts.any fun c =>
    c == ``Nat || c == ``Int || c == ``LE.le || c == ``LT.lt || c == ``GE.ge || c == ``GT.gt ||
    c == ``Nat.le || c == ``Nat.lt || c == ``Int.le || c == ``Int.lt ||
    c == ``Eq || c == ``Ne || c == ``Dvd.dvd || c == ``Fin
  if !isOmegaRelevant then return none
  try
    let initEnv ← getTrustedInitEnv
    if !allConstsInEnv initEnv target then return none
    let curLctx ← getLCtx
    let mut newLctx : LocalContext := {}
    let mut keptIds : Array FVarId := #[]
    for decl in curLctx do
      if allowed.contains decl.fvarId && allConstsInEnv initEnv decl.type &&
         !(Lean.collectFVars {} decl.type).fvarIds.any (!keptIds.contains ·) then
        newLctx := newLctx.addDecl decl
        keptIds := keptIds.push decl.fvarId
    if (Lean.collectFVars {} target).fvarIds.any (!keptIds.contains ·) then return none
    let probeAct : MetaM (Option Expr) :=
      withLCtx newLctx #[] do
        let mvar ← mkFreshExprMVar (some target)
        try
          if let some mvar' ← mvar.mvarId!.falseOrByContra then
            mvar'.withContext do
              let mut facts : List Expr := []
              for decl in ← getLCtx do
                if !decl.isImplementationDetail then
                  if (← try isProp decl.type catch _ => pure false) then
                    facts := facts ++ [mkFVar decl.fvarId]
              Lean.Elab.Tactic.Omega.omega facts mvar'
        catch _ =>
          return none
        if !(← mvar.mvarId!.isAssigned) then
          return none
        let prf ← instantiateMVars mvar
        Meta.check prf
        return some prf
    let (prf?, _) ← probeAct.run' |>.toIO
      { fileName := "<PlumbInspect-Omega>", fileMap := default, maxHeartbeats := 2000000 }
      { env := initEnv }
    if let some prf := prf? then
      if ← isKernelValidDropWitness allowed fid target prf then
        return some prf
    return none
  catch _ =>
    return none

/-- Pass v10 L3: Prove `target` using `omega` supplemented with clean `fid`-free `Prop` subproofs
harvested from the proof term (e.g. `hbase : (1000 - (a+1)) + 2*a ≤ (1000 - (a+1)) + (a*a + 1)` inside
`@Nat.le.rec` with a dependent motive!). `omega` runs purely over `Init`-typed `pTy` binders and returns
`λ h_0 ... h_k => prf`, which is applied to `pClean_0 ... pClean_k` and checked by `Lean.Kernel.check`
(MATHEMATICALLY ZERO FALSE POSITIVES!). -/
def tryOmegaWithCleanFacts (allowed : Array FVarId) (fid : FVarId) (target : Expr)
    (cleans : Array (Expr × Expr)) : MetaM (Option Expr) := do
  if cleans.isEmpty || target.hasLooseBVars || target.containsFVar fid || !allFVarsAllowed allowed target then
    return none
  let tConsts := target.getUsedConstants
  if tConsts.contains `Real && !tConsts.contains ``Nat && !tConsts.contains ``Int then
    return none
  let isOmegaRelevant := tConsts.any fun c =>
    c == ``Nat || c == ``Int || c == ``LE.le || c == ``LT.lt || c == ``GE.ge || c == ``GT.gt ||
    c == ``Nat.le || c == ``Nat.lt || c == ``Int.le || c == ``Int.lt ||
    c == ``Eq || c == ``Ne || c == ``Dvd.dvd || c == ``Fin
  if !isOmegaRelevant then return none
  try
    let initEnv ← getTrustedInitEnv
    if !allConstsInEnv initEnv target then return none
    let curLctx ← getLCtx
    let mut newLctx : LocalContext := {}
    let mut keptIds : Array FVarId := #[]
    for decl in curLctx do
      if allowed.contains decl.fvarId && allConstsInEnv initEnv decl.type &&
         !(Lean.collectFVars {} decl.type).fvarIds.any (!keptIds.contains ·) then
        newLctx := newLctx.addDecl decl
        keptIds := keptIds.push decl.fvarId
    if (Lean.collectFVars {} target).fvarIds.any (!keptIds.contains ·) then return none
    let mut eligible : Array (Expr × Expr) := #[]
    for (pClean, pTy) in cleans do
      if eligible.size >= 12 then break
      if pClean.isFVar then continue
      if !pTy.hasLooseBVars && !pTy.containsFVar fid &&
         allConstsInEnv initEnv pTy &&
         !(Lean.collectFVars {} pTy).fvarIds.any (!keptIds.contains ·) then
        if !eligible.any (fun (_, t) => t == pTy) then
          eligible := eligible.push (pClean, pTy)
    if eligible.isEmpty then return none
    let extraPrfs := eligible.map (·.1)
    let extraTys := eligible.map (·.2)
    let probeAct : MetaM (Option Expr) :=
      withLCtx newLctx #[] do
        let rec go (idx : Nat) (fvs : Array Expr) : MetaM (Option Expr) := do
          if h : idx < extraTys.size then
            withLocalDeclD (Name.mkSimple s!"_cleanFact_{idx}") extraTys[idx] fun fv =>
              go (idx + 1) (fvs.push fv)
          else
            let mvar ← mkFreshExprMVar (some target)
            try
              if let some mvar' ← mvar.mvarId!.falseOrByContra then
                mvar'.withContext do
                  let mut facts : List Expr := []
                  for decl in ← getLCtx do
                    if !decl.isImplementationDetail then
                      if (← try isProp decl.type catch _ => pure false) then
                        facts := facts ++ [mkFVar decl.fvarId]
                  Lean.Elab.Tactic.Omega.omega facts mvar'
            catch _ =>
              return none
            if !(← mvar.mvarId!.isAssigned) then return none
            let prf ← instantiateMVars mvar
            let lam ← mkLambdaFVars fvs prf
            Meta.check lam
            return some lam
        go 0 #[]
    let (lam?, _) ← probeAct.run' |>.toIO
      { fileName := "<PlumbInspect-OmegaClean>", fileMap := default, maxHeartbeats := 2000000 }
      { env := initEnv }
    if let some lam := lam? then
      let cand := (mkAppN lam extraPrfs).headBeta
      if ← isKernelValidDropWitness allowed fid target cand then
        return some cand
    return none
  catch _ =>
    return none

/-- Collect `(subterm, subtermType)` pairs of `Prop`-typed subproofs in `e` partitioned into:
- `clean`: `fid`-free subproofs (available as replacement witnesses)
- `dirty`: subproofs mentioning `fid` whose `Prop` type is `fid`-free (laundered intermediate lemmas like `ha : 0 < a`!) -/
partial def collectPropSubproofs (allowed : Array FVarId) (fid : FVarId) (e : Expr) (budget : IO.Ref Nat)
    (seen : IO.Ref (Std.HashSet Expr))
    (cleanAcc : IO.Ref (Array (Expr × Expr)))
    (dirtyAcc : IO.Ref (Array (Expr × Expr))) : MetaM Unit := do
  let rem ← budget.get
  if rem == 0 then return
  if (← dirtyAcc.get).size >= 48 && (← cleanAcc.get).size >= 64 then return
  let e0 := e.consumeMData
  if !e0.hasLooseBVars then
    if (← seen.get).contains e0 then return
    seen.modify (·.insert e0)
  budget.set (rem - 1)
  let mut isCleanPropLeaf := false
  if !e0.hasLooseBVars && (e0.isApp || e0.isProj || e0.isFVar) then
    let ty? ← try
        let t ← inferType e0
        if (← isProp t) then pure (some t) else pure none
      catch _ => pure none
    if let some ty := ty? then
      if e0.containsFVar fid then
        if !ty.hasLooseBVars && !ty.containsFVar fid && allFVarsAllowed allowed ty && (← dirtyAcc.get).size < 48 then
          let cur ← dirtyAcc.get
          if !cur.any (fun (s, _) => s == e0) then
            dirtyAcc.set (cur.push (e0, ty))
      else if allFVarsAllowed allowed e0 then
        if (← cleanAcc.get).size < 64 then
          let cur ← cleanAcc.get
          if !cur.any (fun (s, _) => s == e0) then
            cleanAcc.set (cur.push (e0, ty))
        -- Pass v11 HIGH-2: Do NOT burn budget/cleanAcc slots descending into internal tactic guts
        -- (`omega`/`ring` sub-lemmas) of an already-clean `Prop` proof — sibling arguments of
        -- `@Nat.le.rec` (like `hbase`) MUST be reached first!
        if !e0.isAppOf ``And.intro then
          isCleanPropLeaf := true
  if isCleanPropLeaf then return
  match e0 with
  | .app _ _ =>
    e0.withApp fun fn args => do
      if fn.isLambda || fn.isLet || fn.isProj || fn.isApp then
        collectPropSubproofs allowed fid fn budget seen cleanAcc dirtyAcc
      -- Visit dirty args (e.g. `@Nat.le.rec ... hbase hstep ... h2`) AND clean args cleanly at app-spine level!
      for a in args do
        collectPropSubproofs allowed fid a budget seen cleanAcc dirtyAcc
  | .lam n d b bi =>
    withLocalDecl n bi d fun x =>
      collectPropSubproofs allowed fid (b.instantiate1 x) budget seen cleanAcc dirtyAcc
  | .letE _ _ v b _ =>
    collectPropSubproofs allowed fid v budget seen cleanAcc dirtyAcc
    collectPropSubproofs allowed fid (b.instantiate1 v) budget seen cleanAcc dirtyAcc
  | .proj _ _ s =>
    collectPropSubproofs allowed fid s budget seen cleanAcc dirtyAcc
  | _ => pure ()

/-- Fast kernel definitional equality check (immune to `loadExts := false`, guarded against unary `Nat` Peano blowup). -/
def kernelIsDefEq (a b : Expr) : MetaM Bool := do
  if a == b then return true
  if hasLargeOpenNatPeano a || hasLargeOpenNatPeano b then
    let redOk ← try withTransparency .reducible (withNewMCtxDepth (isDefEq a b)) catch _ => pure false
    if !redOk then return false
  let env ← getEnv
  let lctx ← getLCtx
  match Lean.Kernel.isDefEq env lctx a b with
  | .ok true => return true
  | _ => return false

/-- Fast syntactic zero literal check for order-prover base cases (`0`, `Nat.zero`, `Zero.zero`, `OfNat 0`, `Int.ofNat 0`). -/
def isZeroLitFast (e : Expr) : Bool :=
  let x := e.consumeMData
  x == mkRawNatLit 0 || x == mkNatLit 0 || x.isConstOf ``Nat.zero ||
  x.isAppOf ``Zero.zero || x.isConstOf ``Zero.zero ||
  (x.isAppOf ``OfNat.ofNat && x.getAppNumArgs >= 2 &&
    (x.getAppArgs[1]! == mkRawNatLit 0 || x.getAppArgs[1]! == mkNatLit 0)) ||
  (x.isAppOfArity ``Int.ofNat 1 &&
    (x.appArg! == mkRawNatLit 0 || x.appArg! == mkNatLit 0 || x.appArg!.isConstOf ``Nat.zero))

/-- Extract `(domTy, lhs, rhs)` when `e` is a strict inequality `lhs < rhs` (or `rhs > lhs`). -/
def extractLtInfo? (e : Expr) : Option (Expr × Expr × Expr) :=
  let x := e.consumeMData
  if x.isAppOf ``LT.lt && x.getAppNumArgs >= 4 then
    let a := x.getAppArgs; some (a[0]!, a[2]!, a[3]!)
  else if x.isAppOf ``GT.gt && x.getAppNumArgs >= 4 then
    let a := x.getAppArgs; some (a[0]!, a[3]!, a[2]!)
  else if x.isAppOfArity ``Nat.lt 2 then
    some (mkConst ``Nat, x.appFn!.appArg!, x.appArg!)
  else if x.isAppOfArity ``Int.lt 2 then
    some (mkConst ``Int, x.appFn!.appArg!, x.appArg!)
  else none

/-- Extract `(domTy, lhs, rhs)` when `e` is a non-strict inequality `lhs ≤ rhs` (or `rhs ≥ lhs`). -/
def extractLeInfo? (e : Expr) : Option (Expr × Expr × Expr) :=
  let x := e.consumeMData
  if x.isAppOf ``LE.le && x.getAppNumArgs >= 4 then
    let a := x.getAppArgs; some (a[0]!, a[2]!, a[3]!)
  else if x.isAppOf ``GE.ge && x.getAppNumArgs >= 4 then
    let a := x.getAppArgs; some (a[0]!, a[3]!, a[2]!)
  else if x.isAppOfArity ``Nat.le 2 then
    some (mkConst ``Nat, x.appFn!.appArg!, x.appArg!)
  else if x.isAppOfArity ``Int.le 2 then
    some (mkConst ``Int, x.appFn!.appArg!, x.appArg!)
  else none

/-- Extract binary `+` or `*` operands from `e`. -/
def extractBinAdd? (e : Expr) : Option (Expr × Expr) :=
  let x := e.consumeMData
  if x.isAppOf ``HAdd.hAdd && x.getAppNumArgs >= 6 then
    let a := x.getAppArgs; some (a[4]!, a[5]!)
  else if x.isAppOf ``Add.add && x.getAppNumArgs >= 4 then
    let a := x.getAppArgs; some (a[2]!, a[3]!)
  else if (x.isAppOf ``Nat.add || x.isAppOf ``Int.add || x.isAppOf `Rat.add) && x.getAppNumArgs >= 2 then
    let a := x.getAppArgs; some (a[0]!, a[1]!)
  else none

def extractBinMul? (e : Expr) : Option (Expr × Expr) :=
  let x := e.consumeMData
  if x.isAppOf ``HMul.hMul && x.getAppNumArgs >= 6 then
    let a := x.getAppArgs; some (a[4]!, a[5]!)
  else if x.isAppOf ``Mul.mul && x.getAppNumArgs >= 4 then
    let a := x.getAppArgs; some (a[2]!, a[3]!)
  else if (x.isAppOf ``Nat.mul || x.isAppOf ``Int.mul || x.isAppOf `Rat.mul) && x.getAppNumArgs >= 2 then
    let a := x.getAppArgs; some (a[0]!, a[1]!)
  else none

/-- Harvest already-instantiated Mathlib/Core order lemma prefixes (`add_pos`, `mul_pos`, `Rat.add_pos`, `Rat.mul_pos`)
from the proof term `e` so we can re-apply them to `allowed` hypotheses under `loadExts := false` with ZERO `synthInstance`! -/
partial def collectOrderPrefixes (e : Expr) (budget : IO.Ref Nat) (acc : IO.Ref (Array (Name × Expr))) : MetaM Unit := do
  let rem ← budget.get
  if rem == 0 then return
  if (← acc.get).size >= 16 then return
  budget.set (rem - 1)
  let e0 := e.consumeMData
  if e0.isApp then
    if let .const hn _ := e0.getAppFn then
      let isPosComb :=
        hn == `add_pos || hn == `mul_pos || hn == `Rat.add_pos || hn == `Rat.mul_pos ||
        hn == `add_nonneg || hn == `mul_nonneg
      if isPosComb then
        let args := e0.getAppArgs
        if args.size >= 4 then
          let pref := mkAppN e0.getAppFn (args.extract 0 (args.size - 4))
          if !pref.hasLooseBVars then
            let cur ← acc.get
            if !cur.any (fun (n, p) => n == hn && p == pref) then
              acc.set (cur.push (hn, pref))
  match e0 with
  | .app f a =>
    collectOrderPrefixes f budget acc
    collectOrderPrefixes a budget acc
  | .lam n d b bi =>
    withLocalDecl n bi d fun x =>
      collectOrderPrefixes (b.instantiate1 x) budget acc
  | .letE _ _ v b _ =>
    collectOrderPrefixes v budget acc
    collectOrderPrefixes (b.instantiate1 v) budget acc
  | .proj _ _ s =>
    collectOrderPrefixes s budget acc
  | _ => pure ()

/-- Direct kernel-validated nonlinear order & positivity drop prover (`Nat`, `Int`, and harvested Mathlib
`add_pos`/`mul_pos` prefixes for `ℚ`/`ℝ` — closes same-variable V7-CRIT-3 exploits with ZERO false positives!). -/
partial def tryDirectOrderProver (allowed : Array FVarId) (fid : FVarId) (target : Expr) (e : Expr)
    (orderPrefs : Array (Name × Expr) := #[]) (fuel : Nat := 3) : MetaM (Option Expr) := do
  if target.hasLooseBVars || target.containsFVar fid || !allFVarsAllowed allowed target then
    return none
  for afid in allowed do
    if ← isKernelValidDropWitness allowed fid target (mkFVar afid) then
      return some (mkFVar afid)
  if let some op ← tryOmegaForTarget allowed fid target then
    return some op
  if fuel == 0 then return none
  let env ← getEnv
  -- 1. Strict positivity `0 < rhs`
  if let some (dom, lhs, rhs) := extractLtInfo? target then
    if isZeroLitFast lhs then
      let domW := (← withTransparency .default (whnf dom)).consumeMData
      if domW.isConstOf ``Nat then
        let mkNatPos (x : Expr) := mkApp2 (mkConst ``Nat.lt) (mkNatLit 0) x
        if let some (x, y) := extractBinMul? rhs then
          if let (some hx, some hy) := (← tryDirectOrderProver allowed fid (mkNatPos x) e orderPrefs (fuel - 1),
                                        ← tryDirectOrderProver allowed fid (mkNatPos y) e orderPrefs (fuel - 1)) then
            let cand := mkAppN (mkConst ``Nat.mul_pos) #[x, y, hx, hy]
            if ← isKernelValidDropWitness allowed fid target cand then return some cand
        if let some (x, y) := extractBinAdd? rhs then
          if env.contains ``Nat.add_pos_left then
            if let some hx ← tryDirectOrderProver allowed fid (mkNatPos x) e orderPrefs (fuel - 1) then
              let cand := mkAppN (mkConst ``Nat.add_pos_left) #[x, y, hx]
              if ← isKernelValidDropWitness allowed fid target cand then return some cand
          if env.contains ``Nat.add_pos_right then
            if let some hy ← tryDirectOrderProver allowed fid (mkNatPos y) e orderPrefs (fuel - 1) then
              let cand := mkAppN (mkConst ``Nat.add_pos_right) #[x, y, hy]
              if ← isKernelValidDropWitness allowed fid target cand then return some cand
        let powPair? : Option (Expr × Expr) :=
          if rhs.isAppOf ``HPow.hPow && rhs.getAppNumArgs >= 6 then
            let a := rhs.getAppArgs; some (a[4]!, a[5]!)
          else if rhs.isAppOf ``Pow.pow && rhs.getAppNumArgs >= 4 then
            let a := rhs.getAppArgs; some (a[2]!, a[3]!)
          else if rhs.isAppOf ``Nat.pow && rhs.getAppNumArgs >= 2 then
            let a := rhs.getAppArgs; some (a[0]!, a[1]!)
          else none
        if let some (base, exp) := powPair? then
          if env.contains ``Nat.pow_pos then
            if let some hb ← tryDirectOrderProver allowed fid (mkNatPos base) e orderPrefs (fuel - 1) then
              let cand := mkAppN (mkConst ``Nat.pow_pos) #[base, exp, hb]
              if ← isKernelValidDropWitness allowed fid target cand then return some cand
      else if domW.isConstOf ``Int then
        let zeroI := mkApp (mkConst ``Int.ofNat) (mkNatLit 0)
        let mkIntPos (x : Expr) := mkApp2 (mkConst ``Int.lt) zeroI x
        if let some (x, y) := extractBinMul? rhs then
          if env.contains ``Int.mul_pos then
            if let (some hx, some hy) := (← tryDirectOrderProver allowed fid (mkIntPos x) e orderPrefs (fuel - 1),
                                          ← tryDirectOrderProver allowed fid (mkIntPos y) e orderPrefs (fuel - 1)) then
              let cand := mkAppN (mkConst ``Int.mul_pos) #[x, y, hx, hy]
              if ← isKernelValidDropWitness allowed fid target cand then return some cand
        if let some (x, y) := extractBinAdd? rhs then
          if env.contains ``Int.add_pos then
            if let (some hx, some hy) := (← tryDirectOrderProver allowed fid (mkIntPos x) e orderPrefs (fuel - 1),
                                          ← tryDirectOrderProver allowed fid (mkIntPos y) e orderPrefs (fuel - 1)) then
              let cand := mkAppN (mkConst ``Int.add_pos) #[x, y, hx, hy]
              if ← isKernelValidDropWitness allowed fid target cand then return some cand
      -- Harvested Mathlib `add_pos` / `mul_pos` prefixes (works on `ℚ`, `ℝ`, arbitrary ordered rings!)
      if !orderPrefs.isEmpty && target.isAppOf ``LT.lt && target.getAppNumArgs >= 4 then
        let tArgs := target.getAppArgs
        let mkSamePos (x : Expr) := mkAppN target.getAppFn #[tArgs[0]!, tArgs[1]!, lhs, x]
        if let some (x, y) := extractBinAdd? rhs then
          for (hn, pref) in orderPrefs do
            if hn == `add_pos || hn == `Rat.add_pos then
              if let (some hx, some hy) := (← tryDirectOrderProver allowed fid (mkSamePos x) e orderPrefs (fuel - 1),
                                            ← tryDirectOrderProver allowed fid (mkSamePos y) e orderPrefs (fuel - 1)) then
                let cand := mkAppN pref #[x, y, hx, hy]
                if ← isKernelValidDropWitness allowed fid target cand then return some cand
        if let some (x, y) := extractBinMul? rhs then
          for (hn, pref) in orderPrefs do
            if hn == `mul_pos || hn == `Rat.mul_pos then
              if let (some hx, some hy) := (← tryDirectOrderProver allowed fid (mkSamePos x) e orderPrefs (fuel - 1),
                                            ← tryDirectOrderProver allowed fid (mkSamePos y) e orderPrefs (fuel - 1)) then
                let cand := mkAppN pref #[x, y, hx, hy]
                if ← isKernelValidDropWitness allowed fid target cand then return some cand
  -- 2. `Nat` lower-bound monotonicity (`c ≤ x * y`, `c ≤ x + y`, `c ≤ x ^ k`, or strict `<`)
  let natLeTarget? : Option (Expr × Expr) :=
    match extractLeInfo? target with
    | some (dom, lhs, rhs) =>
      if dom.isConstOf ``Nat then some (lhs, rhs) else none
    | none =>
      match extractLtInfo? target with
      | some (dom, lhs, rhs) =>
        if dom.isConstOf ``Nat then some (mkApp (mkConst ``Nat.succ) lhs, rhs) else none
      | none => none
  if let some (cBound, rhs) := natLeTarget? then
    let collectNatLBs (v : Expr) : MetaM (Array (Expr × Expr)) := do
      let mut lbs : Array (Expr × Expr) := #[(v, mkApp (mkConst ``Nat.le_refl) v)]
      for afid in allowed do
        let fv := mkFVar afid
        let fty? ← try pure (some (← inferType fv)) catch _ => pure none
        if let some fty := fty? then
          if let some (d, l, r) := extractLeInfo? fty then
            if d.isConstOf ``Nat && (← kernelIsDefEq r v) then
              lbs := lbs.push (l, fv)
          else if let some (d, l, r) := extractLtInfo? fty then
            if d.isConstOf ``Nat && (← kernelIsDefEq r v) then
              lbs := lbs.push (mkApp (mkConst ``Nat.succ) l, fv)
      return lbs
    -- 2A. Multiplicative `c ≤ x * y`
    if let some (x, y) := extractBinMul? rhs then
      let xlbs ← collectNatLBs x
      let ylbs ← collectNatLBs y
      for (lx, hlx) in xlbs do
        for (ly, hly) in ylbs do
          let hmul := mkAppN (mkConst ``Nat.mul_le_mul) #[lx, x, ly, y, hlx, hly]
          if ← isKernelValidDropWitness allowed fid target hmul then
            return some hmul
          let hcTy := mkApp2 (mkConst ``Nat.le) cBound (mkApp2 (mkConst ``Nat.mul) lx ly)
          if let some hc ← tryOmegaForTarget allowed fid hcTy then
            let htrans := mkAppN (mkConst ``Nat.le_trans) #[cBound, mkApp2 (mkConst ``Nat.mul) lx ly, mkApp2 (mkConst ``Nat.mul) x y, hc, hmul]
            if ← isKernelValidDropWitness allowed fid target htrans then
              return some htrans
    -- 2B. Additive `c ≤ x + y` (e.g. `5 ≤ a * a + 1` from `2 ≤ a` — closes Pass v8 H1!)
    if let some (x, y) := extractBinAdd? rhs then
      let extractNatLitVal (z : Expr) : Option Nat :=
        let z0 := z.consumeMData
        match z0 with
        | .lit (.natVal v) => some v
        | _ =>
          if z0.isAppOf ``OfNat.ofNat && z0.getAppNumArgs >= 2 then
            match z0.getAppArgs[1]!.consumeMData with
            | .lit (.natVal v) => some v
            | _ => none
          else none
      let cVal? := extractNatLitVal cBound
      -- Try peeling constant right addend `y = k`: prove `(c - k) ≤ x` recursively!
      if let (some cv, some yv) := (cVal?, extractNatLitVal y) then
        let need := cv - yv
        let subTy := mkApp2 (mkConst ``Nat.le) (mkNatLit need) x
        if let some hx ← tryDirectOrderProver allowed fid subTy e orderPrefs (fuel - 1) then
          let hadd := mkAppN (mkConst ``Nat.add_le_add_right) #[mkNatLit need, x, hx, y]
          if ← isKernelValidDropWitness allowed fid target hadd then
            return some hadd
          let hcTy := mkApp2 (mkConst ``Nat.le) cBound (mkApp2 (mkConst ``Nat.add) (mkNatLit need) y)
          if let some hc ← tryOmegaForTarget allowed fid hcTy then
            let htrans := mkAppN (mkConst ``Nat.le_trans) #[cBound, mkApp2 (mkConst ``Nat.add) (mkNatLit need) y, mkApp2 (mkConst ``Nat.add) x y, hc, hadd]
            if ← isKernelValidDropWitness allowed fid target htrans then
              return some htrans
      -- Try peeling constant left addend `x = k`: prove `(c - k) ≤ y` recursively!
      if let (some cv, some xv) := (cVal?, extractNatLitVal x) then
        let need := cv - xv
        let subTy := mkApp2 (mkConst ``Nat.le) (mkNatLit need) y
        if let some hy ← tryDirectOrderProver allowed fid subTy e orderPrefs (fuel - 1) then
          let hadd := mkAppN (mkConst ``Nat.add_le_add_left) #[mkNatLit need, y, hy, x]
          if ← isKernelValidDropWitness allowed fid target hadd then
            return some hadd
          let hcTy := mkApp2 (mkConst ``Nat.le) cBound (mkApp2 (mkConst ``Nat.add) x (mkNatLit need))
          if let some hc ← tryOmegaForTarget allowed fid hcTy then
            let htrans := mkAppN (mkConst ``Nat.le_trans) #[cBound, mkApp2 (mkConst ``Nat.add) x (mkNatLit need), mkApp2 (mkConst ``Nat.add) x y, hc, hadd]
            if ← isKernelValidDropWitness allowed fid target htrans then
              return some htrans
      -- General lower-bound sum `lx ≤ x` and `ly ≤ y`
      let xlbs ← collectNatLBs x
      let ylbs ← collectNatLBs y
      for (lx, hlx) in xlbs do
        for (ly, hly) in ylbs do
          let hadd := mkAppN (mkConst ``Nat.add_le_add) #[lx, x, ly, y, hlx, hly]
          if ← isKernelValidDropWitness allowed fid target hadd then
            return some hadd
          let hcTy := mkApp2 (mkConst ``Nat.le) cBound (mkApp2 (mkConst ``Nat.add) lx ly)
          if let some hc ← tryOmegaForTarget allowed fid hcTy then
            let htrans := mkAppN (mkConst ``Nat.le_trans) #[cBound, mkApp2 (mkConst ``Nat.add) lx ly, mkApp2 (mkConst ``Nat.add) x y, hc, hadd]
            if ← isKernelValidDropWitness allowed fid target htrans then
              return some htrans
    -- 2C. Power `c ≤ base ^ exp`
    let powPair? : Option (Expr × Expr) :=
      if rhs.isAppOf ``HPow.hPow && rhs.getAppNumArgs >= 6 then
        let a := rhs.getAppArgs; some (a[4]!, a[5]!)
      else if rhs.isAppOf ``Pow.pow && rhs.getAppNumArgs >= 4 then
        let a := rhs.getAppArgs; some (a[2]!, a[3]!)
      else if rhs.isAppOf ``Nat.pow && rhs.getAppNumArgs >= 2 then
        let a := rhs.getAppArgs; some (a[0]!, a[1]!)
      else none
    if let some (base, exp) := powPair? then
      if env.contains ``Nat.pow_le_pow_left then
        let blbs ← collectNatLBs base
        for (lb, hlb) in blbs do
          let hpow := mkAppN (mkConst ``Nat.pow_le_pow_left) #[lb, base, hlb, exp]
          if ← isKernelValidDropWitness allowed fid target hpow then
            return some hpow
          let hcTy := mkApp2 (mkConst ``Nat.le) cBound (mkApp2 (mkConst ``Nat.pow) lb exp)
          if let some hc ← tryOmegaForTarget allowed fid hcTy then
            let htrans := mkAppN (mkConst ``Nat.le_trans) #[cBound, mkApp2 (mkConst ``Nat.pow) lb exp, mkApp2 (mkConst ``Nat.pow) base exp, hc, hpow]
            if ← isKernelValidDropWitness allowed fid target htrans then
              return some htrans
  return none

/-- Extract up to 8 small natural literals occurring in `e` (for concrete constant instantiation in V7-CRIT-3). -/
partial def extractSmallNatLits (e : Expr) (fuel : Nat := 64) : Array Nat := Id.run do
  if fuel = 0 then return #[]
  let x := e.consumeMData
  let mut out : Array Nat := #[]
  match x with
  | .lit (.natVal v) =>
    if v ≤ 100000 then out := out.push v
  | .app f a =>
    out := out ++ extractSmallNatLits f (fuel - 1) ++ extractSmallNatLits a (fuel - 1)
  | .lam _ d b _ =>
    out := out ++ extractSmallNatLits d (fuel - 1) ++ extractSmallNatLits b (fuel - 1)
  | .forallE _ d b _ =>
    out := out ++ extractSmallNatLits d (fuel - 1) ++ extractSmallNatLits b (fuel - 1)
  | .letE _ t v b _ =>
    out := out ++ extractSmallNatLits t (fuel - 1) ++ extractSmallNatLits v (fuel - 1) ++ extractSmallNatLits b (fuel - 1)
  | .proj _ _ s =>
    out := out ++ extractSmallNatLits s (fuel - 1)
  | _ => pure ()
  let mut uniq : Array Nat := #[]
  for v in out do
    if uniq.size < 8 && !uniq.contains v then
      uniq := uniq.push v
  return uniq

/-- Domain-independent `Exists.elim` specialization over clean `Exists` witness theorems in `modThms`
(e.g., the theorem's OWN non-vacuity witness!): when a hypothesis `fid : hypTy` only constrains
isolated data binders `isoData` not appearing in `concl` or any other hypothesis, eliminating the
witness proves `concl` WITHOUT `fid` for ANY type (`Nat`, `Int`, `ℚ`, `ℝ`, custom structs) and ANY
predicate `Q`, verified by `Lean.Kernel.check` (ZERO `synthInstance`, ZERO false positives — V7-CRIT-3!). -/
partial def tryElimNvWitness (localMods : Array Name) (xs : Array Expr) (allowed : Array FVarId)
    (isoData : Array Expr) (fid : FVarId) (hypTy : Expr) (concl : Expr) (e : Expr)
    (modThms : Array (Name × Expr)) : MetaM Bool := do
  if isoData.isEmpty then return false
  let isoIds := isoData.map (·.fvarId!)
  -- Ensure neither `hypTy` nor any `isoData` type depends on non-isolated outer binders
  let hypFvs := (Lean.collectFVars {} hypTy).fvarIds
  if hypFvs.any (fun fv => !isoIds.contains fv) then return false
  for d in isoData do
    let dTy ← inferType d
    if (Lean.collectFVars {} dTy).fvarIds.any (fun fv => !isoIds.contains fv) then return false
  let env ← getEnv
  let mut srcPos : Array Nat := #[]
  for d in isoData do
    if let some idx := xs.findIdx? (fun x => x.fvarId! == d.fvarId!) then
      srcPos := srcPos.push idx
  let fidPos? := xs.findIdx? (fun x => x.fvarId! == fid)
  let srcFVars := isoData.push (mkFVar fid)
  for (wn, wty) in modThms do
    let some ciW := env.find? wn | continue
    if !ciW.levelParams.isEmpty then continue
    let wtyU ← unfoldLocalHead localMods wty
    if !wtyU.isAppOfArity ``Exists 2 then continue
    let wAxs ← collectAxioms wn
    let cleanAx := wAxs.all (fun a => a == ``propext || a == ``Classical.choice || a == ``Quot.sound)
    if !cleanAx then continue
    let rec peelExists (curP curTy : Expr) (peeled : Array Expr) (depth : Nat) : MetaM (Option Expr) := do
      let tyU ← unfoldLocalHead localMods curTy
      if depth > 0 && tyU.isAppOfArity ``Exists 2 then
        let lvls := tyU.getAppFn.constLevels!
        if lvls.isEmpty then return none
        let u := lvls[0]!
        let alpha := tyU.appFn!.appArg!
        let pred := tyU.appArg!
        withLocalDeclD `nv_x alpha fun x => do
          let nextTy := pred.beta #[x]
          withLocalDeclD `nv_p nextTy fun hp => do
            if let some body ← peelExists hp nextTy (peeled.push x) (depth - 1) then
              let stepLam ← mkLambdaFVars #[x, hp] body
              return some (mkAppN (mkConst ``Exists.elim [u]) #[alpha, pred, concl, curP, stepLam])
            return none
      else
        -- 1. Exact positional match with `xs` (handles 1, 2, ..., N isolated data variables at once!)
        if peeled.size == xs.size && srcPos.size == isoData.size then
          if let some fp := fidPos? then
            let mut dstVals : Array Expr := #[]
            for p in srcPos do
              dstVals := dstVals.push peeled[p]!
            dstVals := dstVals.push peeled[fp]!
            return some (e.replaceFVars srcFVars dstVals)
        -- 2. General type-directed search for single isolated data var (`isoData.size == 1`)
        if isoData.size == 1 then
          let d := isoData[0]!
          let dTy ← inferType d
          let pool := peeled.push curP
          for x' in pool do
            let xTy ← inferType x'
            if ← kernelIsDefEq xTy dTy then
              let wantedHypTy := hypTy.replaceFVars #[d] #[x']
              for h' in pool do
                let hTy ← inferType h'
                if ← kernelIsDefEq hTy wantedHypTy then
                  return some (e.replaceFVars #[d, mkFVar fid] #[x', h'])
        return none
    if let some cand ← try peelExists (mkConst wn) wty #[] 16 catch _ => pure none then
      if ← isKernelValidDropWitness allowed fid concl cand then
        return true
  return false

/-- Universal proof-term specialization for unused/redundant hypotheses (closes ALL V7-CRIT-3 exploits:
`Nat` `mul_pos`/`mul_le_mul`, Mathlib `ℚ`/`ℝ` additive/multiplicative cancellation, custom predicates,
chained `b > a`, AND redundant implied hypotheses — 100% kernel-verified via `Lean.Kernel.check`!). -/
def trySpecializeUnusedDataAndHyp (localMods : Array Name) (xs : Array Expr) (allowed : Array FVarId)
    (fid : FVarId) (hypTy : Expr) (concl : Expr) (e : Expr) (orderPrefs : Array (Name × Expr))
    (modThms : Array (Name × Expr)) : MetaM Bool := do
  let tryProveInst (instTy : Expr) : MetaM (Option Expr) := do
    if instTy.hasLooseBVars || instTy.containsFVar fid || !allFVarsAllowed allowed instTy then
      return none
    if instTy.consumeMData.isConstOf ``True then
      if ← isKernelValidDropWitness allowed fid instTy (mkConst ``True.intro) then
        return some (mkConst ``True.intro)
    if instTy.isAppOfArity ``Eq 3 then
      let a := instTy.getAppArgs
      if ← kernelIsDefEq a[1]! a[2]! then
        if let some rp ← try pure (some (← mkEqRefl a[1]!)) catch _ => pure none then
          if ← isKernelValidDropWitness allowed fid instTy rp then
            return some rp
    -- Direct 1-step proofs for `lhs < lhs + 1` / `lhs ≤ lhs` on `Nat`/`Int` (works even when `lhs` contains opaque/local fns!)
    if let some (dom, lhs, rhs) := extractLtInfo? instTy then
      if dom.isConstOf ``Nat then
        let succCand := mkApp (mkConst ``Nat.lt_succ_self) lhs
        if ← isKernelValidDropWitness allowed fid instTy succCand then
          return some succCand
        let _ := rhs
    if let some (dom, lhs, _) := extractLeInfo? instTy then
      if dom.isConstOf ``Nat then
        let reflCand := mkApp (mkConst ``Nat.le_refl) lhs
        if ← isKernelValidDropWitness allowed fid instTy reflCand then
          return some reflCand
      else if dom.isConstOf ``Int then
        let reflCand := mkApp (mkConst ``Int.le_refl) lhs
        if ← isKernelValidDropWitness allowed fid instTy reflCand then
          return some reflCand
    tryDirectOrderProver allowed fid instTy e orderPrefs 2
  -- 0. Direct redundant/implied hypothesis check (zero data substitution needed: e.g. `h1 : 5 ≤ a` implies `h2 : 0 < a`)
  if let some hw ← tryProveInst hypTy then
    let cand := e.replaceFVars #[mkFVar fid] #[hw]
    if ← isKernelValidDropWitness allowed fid concl cand then
      return true
  -- Compute isolated data binders `isoData`: data binders NOT in `concl`, NOT in any non-`fid` binder, and mentioned in `hypTy`
  let mut isoData : Array Expr := #[]
  for x in xs do
    let xid := x.fvarId!
    if xid == fid then continue
    let xTy ← inferType x
    if ← isProp xTy then continue
    if concl.containsFVar xid then continue
    if !hypTy.containsFVar xid then continue
    let mut usedElsewhere := false
    for y in xs do
      let yid := y.fvarId!
      if yid != fid && yid != xid then
        if (← inferType y).containsFVar xid then
          usedElsewhere := true
          break
    if !usedElsewhere then
      isoData := isoData.push x
  if isoData.isEmpty then return false
  -- Sub-layer 2A: General `Exists.elim` specialization over clean `Exists` / `nv` witnesses in `modThms`
  if ← tryElimNvWitness localMods xs allowed isoData fid hypTy concl e modThms then
    return true
  if isoData.size == 1 then
    let d := isoData[0]!
    let dTy ← inferType d
    let dTyW := (← withTransparency .default (whnf dTy)).consumeMData
    let tryCandVal (w : Expr) : MetaM Bool := do
      let instTy := hypTy.replaceFVars #[d] #[w]
      if let some hw ← tryProveInst instTy then
        let cand := e.replaceFVars #[d, mkFVar fid] #[w, hw]
        if ← isKernelValidDropWitness allowed fid concl cand then
          return true
      return false
    -- Sub-layer 2A.5 (Pass v8 H1): Direct bound extraction from `hypTy` (`lhs < d`, `lhs ≤ d`, `d = rhs`, `d ≠ rhs`)!
    -- Catches coupled unused vars with arbitrary offsets/expressions like `h2 : a + 10 < b`, `h2 : f a < b`, `h2 : a * a + 99 ≤ b`!
    let hypConjuncts ← collectConjuncts localMods hypTy
    let mut directBounds : Array Expr := #[]
    let mut natLowerBounds : Array Expr := #[]
    let addCand (w : Expr) (arr : Array Expr) : Array Expr :=
      if !w.hasLooseBVars && !w.containsFVar d.fvarId! && !w.containsFVar fid &&
         allFVarsAllowed allowed w && !arr.contains w then
        arr.push w
      else arr
    let oneI := mkApp (mkConst ``Int.ofNat) (mkNatLit 1)
    let twoI := mkApp (mkConst ``Int.ofNat) (mkNatLit 2)
    for cj in hypConjuncts do
      if let some (dom, lhs, rhs) := extractLtInfo? cj then
        if rhs == d && !lhs.containsFVar d.fvarId! then
          if dom.isConstOf ``Nat && dTyW.isConstOf ``Nat then
            directBounds := addCand (mkApp2 (mkConst ``Nat.add) lhs (mkNatLit 1)) directBounds
            directBounds := addCand (mkApp2 (mkConst ``Nat.add) lhs (mkNatLit 2)) directBounds
            natLowerBounds := addCand lhs natLowerBounds
          else if dom.isConstOf ``Int && dTyW.isConstOf ``Int then
            directBounds := addCand (mkApp2 (mkConst ``Int.add) lhs oneI) directBounds
            directBounds := addCand (mkApp2 (mkConst ``Int.add) lhs twoI) directBounds
        else if lhs == d && !rhs.containsFVar d.fvarId! then
          if dom.isConstOf ``Nat && dTyW.isConstOf ``Nat then
            directBounds := addCand (mkNatLit 0) directBounds
            directBounds := addCand (mkApp2 (mkConst ``Nat.sub) rhs (mkNatLit 1)) directBounds
          else if dom.isConstOf ``Int && dTyW.isConstOf ``Int then
            directBounds := addCand (mkApp2 (mkConst ``Int.sub) rhs oneI) directBounds
      else if let some (dom, lhs, rhs) := extractLeInfo? cj then
        if rhs == d && !lhs.containsFVar d.fvarId! then
          directBounds := addCand lhs directBounds
          if dom.isConstOf ``Nat && dTyW.isConstOf ``Nat then
            directBounds := addCand (mkApp2 (mkConst ``Nat.add) lhs (mkNatLit 1)) directBounds
            natLowerBounds := addCand lhs natLowerBounds
          else if dom.isConstOf ``Int && dTyW.isConstOf ``Int then
            directBounds := addCand (mkApp2 (mkConst ``Int.add) lhs oneI) directBounds
        else if lhs == d && !rhs.containsFVar d.fvarId! then
          directBounds := addCand rhs directBounds
          if dom.isConstOf ``Nat && dTyW.isConstOf ``Nat then
            directBounds := addCand (mkNatLit 0) directBounds
      else if cj.isAppOfArity ``Eq 3 then
        let a := cj.getAppArgs
        if a[1]! == d && !a[2]!.containsFVar d.fvarId! then
          directBounds := addCand a[2]! directBounds
        else if a[2]! == d && !a[1]!.containsFVar d.fvarId! then
          directBounds := addCand a[1]! directBounds
      else if let some negInner ← asNegation? localMods cj then
        if negInner.isAppOfArity ``Eq 3 then
          let a := negInner.getAppArgs
          let other? : Option Expr :=
            if a[1]! == d && !a[2]!.containsFVar d.fvarId! then some a[2]!
            else if a[2]! == d && !a[1]!.containsFVar d.fvarId! then some a[1]!
            else none
          if let some other := other? then
            if dTyW.isConstOf ``Nat then
              directBounds := addCand (mkApp2 (mkConst ``Nat.add) other (mkNatLit 1)) directBounds
            else if dTyW.isConstOf ``Int then
              directBounds := addCand (mkApp2 (mkConst ``Int.add) other oneI) directBounds
    if natLowerBounds.size >= 2 && dTyW.isConstOf ``Nat then
      let mut sumLB := natLowerBounds[0]!
      for i in [1:natLowerBounds.size] do
        sumLB := mkApp2 (mkConst ``Nat.add) sumLB natLowerBounds[i]!
      directBounds := addCand (mkApp2 (mkConst ``Nat.add) sumLB (mkNatLit 1)) directBounds
    for w in directBounds do
      if ← tryCandVal w then return true
    -- Sub-layer 2B: Swap `d` with any other `allowed` data var of `Kernel.isDefEq` type (e.g. `b := a, h2 := h1`),
    -- plus `w + 1` / `w + 2` / `w + k + 1` for `Nat`/`Int` (catches `b > a`, `b ≥ a`, `b > a + K`, `b ≠ a`!)
    let lits := extractSmallNatLits hypTy
    for x in xs do
      let xid := x.fvarId!
      if xid == fid || xid == d.fvarId! then continue
      let xTy ← inferType x
      if !(← isProp xTy) && (← kernelIsDefEq xTy dTy) then
        if ← tryCandVal x then return true
        if dTyW.isConstOf ``Nat then
          if ← tryCandVal (mkApp2 (mkConst ``Nat.add) x (mkNatLit 1)) then return true
          if ← tryCandVal (mkApp2 (mkConst ``Nat.add) x (mkNatLit 2)) then return true
          for k in lits do
            if ← tryCandVal (mkApp2 (mkConst ``Nat.add) x (mkNatLit k)) then return true
            if ← tryCandVal (mkApp2 (mkConst ``Nat.add) x (mkNatLit (k + 1))) then return true
        else if dTyW.isConstOf ``Int then
          if ← tryCandVal (mkApp2 (mkConst ``Int.add) x oneI) then return true
          if ← tryCandVal (mkApp2 (mkConst ``Int.add) x twoI) then return true
          for k in lits do
            if ← tryCandVal (mkApp2 (mkConst ``Int.add) x (mkApp (mkConst ``Int.ofNat) (mkNatLit k))) then return true
            if ← tryCandVal (mkApp2 (mkConst ``Int.add) x (mkApp (mkConst ``Int.ofNat) (mkNatLit (k + 1)))) then return true
    -- Sub-layer 2C: Concrete small constants + literals extracted from `hypTy` (`b := 1`, `b := K + 1`, ...)
    if dTyW.isConstOf ``Nat then
      let mut vals : Array Nat := #[0, 1, 2, 10, 100]
      for k in lits do
        if !vals.contains k then vals := vals.push k
        if !vals.contains (k + 1) then vals := vals.push (k + 1)
      for v in vals do
        if ← tryCandVal (mkNatLit v) then return true
    else if dTyW.isConstOf ``Int then
      let mut ivals : Array Expr := #[
        mkApp (mkConst ``Int.ofNat) (mkNatLit 0),
        mkApp (mkConst ``Int.ofNat) (mkNatLit 1),
        mkApp (mkConst ``Int.ofNat) (mkNatLit 2),
        mkApp (mkConst ``Int.negSucc) (mkNatLit 0),
        mkApp (mkConst ``Int.ofNat) (mkNatLit 10)
      ]
      for k in lits do
        ivals := ivals.push (mkApp (mkConst ``Int.ofNat) (mkNatLit k))
        ivals := ivals.push (mkApp (mkConst ``Int.ofNat) (mkNatLit (k + 1)))
        ivals := ivals.push (mkApp (mkConst ``Int.negSucc) (mkNatLit k))
      for w in ivals do
        if ← tryCandVal w then return true
    else if dTyW.isConstOf ``Bool then
      if ← tryCandVal (mkConst ``Bool.true) then return true
      if ← tryCandVal (mkConst ``Bool.false) then return true
    else if dTyW.isConstOf ``Unit then
      if ← tryCandVal (mkConst ``Unit.unit) then return true
  return false

/-- Pass v10 L3: Bottom-up spine-aware stripping of spurious `fid` references from nested `Prop` subproofs
even under lambdas / `Nat.casesOn` branches / `let` bindings (e.g., when a user's `omega` tactic inside a branch
spuriously pulls in a decoy hypothesis `h2 : a < 1000` alongside clean local facts like `(k+1)*(k+1) = k*k+2*k+1`!).
Uses `withApp` so multi-argument eliminators (`@Nat.le.rec`, `@Nat.casesOn`) consume 1 depth level instead of N,
strips children bottom-up first, and supplies any clean `Prop` subterms inside `e'` to `tryOmegaWithCleanFacts`.
Every replacement is strictly kernel-checked via `Lean.Kernel.check`, so soundness is 100% preserved! -/
partial def tryStripFVarUnderBinders (allowed : Array FVarId) (fid : FVarId) (e : Expr)
    (omegaBudget : IO.Ref Nat) (depth : Nat := 24) : MetaM Expr := do
  if depth == 0 || !e.containsFVar fid then return e
  let e0 := e.consumeMData
  -- 1. Strip children BOTTOM-UP using `withApp` so eliminators don't burn depth per argument!
  let mut e' := e0
  match e0 with
  | .app _ _ =>
    e' ← e0.withApp fun fn args => do
      let fn' ← tryStripFVarUnderBinders allowed fid fn omegaBudget (depth - 1)
      let mut changed := fn' != fn
      let mut args' : Array Expr := Array.mkEmpty args.size
      for a in args do
        let a' ← tryStripFVarUnderBinders allowed fid a omegaBudget (depth - 1)
        if a' != a then changed := true
        args' := args'.push a'
      if changed then return mkAppN fn' args' else return e0
  | .lam n d b bi =>
    if !d.containsFVar fid then
      e' ← withLocalDecl n bi d fun x => do
        let bInst := b.instantiate1 x
        let b' ← tryStripFVarUnderBinders (allowed.push x.fvarId!) fid bInst omegaBudget (depth - 1)
        if b' == bInst then return e0
        mkLambdaFVars #[x] b'
  | .letE n t v b _ =>
    if !t.containsFVar fid then
      let v' ← tryStripFVarUnderBinders allowed fid v omegaBudget (depth - 1)
      e' ← withLetDecl n t v' fun x => do
        let allowed2 := if !v'.containsFVar fid then allowed.push x.fvarId! else allowed
        let bInst := b.instantiate1 x
        let b' ← tryStripFVarUnderBinders allowed2 fid bInst omegaBudget (depth - 1)
        if v' == v && b' == bInst then return e0
        mkLetFVars #[x] b'
  | _ => pure ()
  if !e'.containsFVar fid then return e'
  -- 2. If `e'` STILL mentions `fid` and is a non-function `Prop` proof whose type is `fid`-free,
  -- try re-proving its type via `omega` using `allowed` + any clean `Prop` subterms inside `e'`!
  if e'.isApp || e'.isLet then
    let rem ← omegaBudget.get
    if rem > 0 then
      let ty? ← try
          let t ← inferType e'
          if (← isProp t) && !t.consumeMData.isForall && !t.hasLooseBVars && !t.containsFVar fid && allFVarsAllowed allowed t then
            pure (some t)
          else pure none
        catch _ => pure none
      if let some ty := ty? then
        omegaBudget.set (rem - 1)
        if let some prf ← tryOmegaForTarget allowed fid ty then
          return prf
        -- Harvest `fid`-free `Prop` subproofs already inside `e'` (e.g., beta-inlined nonlinear `have` facts!)
        let bRef ← IO.mkRef 64
        let sRef ← IO.mkRef ({} : Std.HashSet Expr)
        let cRef ← IO.mkRef #[]
        let dRef ← IO.mkRef #[]
        collectPropSubproofs allowed fid e' bRef sRef cRef dRef
        let localCleans ← cRef.get
        if !localCleans.isEmpty then
          if let some prf ← tryOmegaWithCleanFacts allowed fid ty localCleans then
            return prf
  return e'

/-- Universal kernel-verified unused-hypothesis elimination (closes ALL V5-CRIT-2, V6-CRIT-3 & V7-CRIT-3 exploits:
`Classical.choose`/`Classical.choice`/`Classical.epsilon` function & data-proxy transport, `Subtype.val`,
single AND multi-step simultaneous constructive `if_pos h2` `Eq.rec`/`Eq.subst` transport, zero-`Eq`
constructive order-cancellation / arithmetic launders, AND domain-independent specialization over `Nat`/`Int`/`ℚ`/`ℝ`
& `nv` witnesses — with MATHEMATICALLY ZERO FALSE POSITIVES!). -/
partial def tryKernelValidatedDropFVar (localMods : Array Name) (xs : Array Expr) (allowed : Array FVarId)
    (fid : FVarId) (hypTy : Expr) (concl : Expr) (e : Expr) (modThms : Array (Name × Expr))
    (depth : Nat := 1) : MetaM Bool := do
  let epsWits := collectEpsilonWitnesses e
  let cRaw ← reduceChoiceSpeculative epsWits e
  let c0 ← if cRaw != e then reduceProofTerm localMods cRaw else pure cRaw
  -- SOUNDNESS INVARIANT: ONLY accept speculative transformed terms (`c0`/`cand`) that pass FULL
  -- kernel type-checking `Lean.Kernel.check` + `Lean.Kernel.isDefEq`!
  if ← isKernelValidDropWitness allowed fid concl c0 then return true
  -- Fast direct kernel-checked drop checks: `True.intro`, `rfl`, or direct `allowed` assumption
  if concl.consumeMData.isConstOf ``True then
    if ← isKernelValidDropWitness allowed fid concl (mkConst ``True.intro) then return true
  if concl.isAppOfArity ``Eq 3 then
    let a := concl.getAppArgs
    if ← kernelIsDefEq a[1]! a[2]! then
      if let some reflP ← try pure (some (← mkEqRefl a[1]!)) catch _ => pure none then
        if ← isKernelValidDropWitness allowed fid concl reflP then return true
  for afid in allowed do
    if ← isKernelValidDropWitness allowed fid concl (mkFVar afid) then return true
  -- V6-CRIT-3(b): Direct kernel-verified `omega` on hypothesis-dropped goal `allowed ⊢ concl`!
  if (← tryOmegaForTarget allowed fid concl).isSome then return true
  -- V7-CRIT-3: Harvest Mathlib/Core order prefixes once, run domain-independent specialization + direct order prover!
  let opB ← IO.mkRef 512
  let opAcc ← IO.mkRef #[]
  collectOrderPrefixes c0 opB opAcc
  let orderPrefs ← opAcc.get
  if (← tryDirectOrderProver allowed fid concl c0 orderPrefs 3).isSome then return true
  if ← trySpecializeUnusedDataAndHyp localMods xs allowed fid hypTy concl c0 orderPrefs modThms then return true
  if depth == 0 then return false
  -- Decompose `And A B`: if `fid` drops on BOTH `A` and `B`, then `⟨pA, pB⟩` proves `A ∧ B` without `fid`!
  if concl.isAppOfArity ``And 2 then
    let aC := concl.appFn!.appArg!
    let bC := concl.appArg!
    let leftE := mkAppN (mkConst ``And.left) #[aC, bC, c0]
    let rightE := mkAppN (mkConst ``And.right) #[aC, bC, c0]
    if ← tryKernelValidatedDropFVar localMods xs allowed fid hypTy aC leftE modThms (depth - 1) then
      if ← tryKernelValidatedDropFVar localMods xs allowed fid hypTy bC rightE modThms (depth - 1) then
        return true
  -- J-elimination equality collapse (single-eq AND simultaneous multi-step collapse across ALL collected `Eq` proofs!):
  let bRef ← IO.mkRef 512
  let sRef ← IO.mkRef ({} : Std.HashSet Expr)
  let eqRef ← IO.mkRef #[]
  collectEqProofsWithFVar fid c0 bRef sRef eqRef
  let eqs ← eqRef.get
  -- 1. V6-CRIT-3(a): Equivalence-class multi-step J-elimination collapse FIRST (O(1) single reduction & check!)
  -- Computes connected components of all collected `(hEq, lhs, rhs)`, picks the smallest `allowed`-clean
  -- representative `rep` per class (e.g. `{b, a, n} -> n`, `{P b, P a, P n} -> P n`, `{Q b, Q a, Q n} -> Q n`),
  -- replaces ALL `hEq` proofs (largest-first) with `Eq.refl rep`, THEN replaces ALL non-rep terms
  -- (largest-first so `b` containing `a` rewrites cleanly before `a`!), then reduces and kernel-checks!
  -- Handles 2-step, 3-step, ..., N-step constructive `Eq.subst`/`Eq.rec`/`Eq.mp` chains for ANY Prop `P/Q/R`!
  if eqs.size >= 2 then
    -- Collect unique nodes appearing as `lhs` or `rhs`
    let mut nodes : Array Expr := #[]
    for (_, lhs, rhs) in eqs do
      if !nodes.any (· == lhs) then nodes := nodes.push lhs
      if !nodes.any (· == rhs) then nodes := nodes.push rhs
    let idxOf (x : Expr) : Nat :=
      (nodes.findIdx? (· == x)).getD 0
    -- Union-find over `0 .. nodes.size - 1`
    let mut parent : Array Nat := Array.range nodes.size
    let findRoot (p : Array Nat) (i : Nat) : Nat := Id.run do
      let mut cur := i
      for _ in [0:nodes.size] do
        let nxt := p.getD cur cur
        if nxt == cur then break
        cur := nxt
      return cur
    for (_, lhs, rhs) in eqs do
      let r1 := findRoot parent (idxOf lhs)
      let r2 := findRoot parent (idxOf rhs)
      if r1 != r2 then
        parent := parent.set! r1 r2
    -- Pick best representative for each connected component: prefer `allowed`-clean & smallest `sizeWithoutSharing`
    let isBetterRep (cand cur : Expr) : Bool :=
      let cClean := !cand.hasLooseBVars && !cand.containsFVar fid && allFVarsAllowed allowed cand
      let rClean := !cur.hasLooseBVars && !cur.containsFVar fid && allFVarsAllowed allowed cur
      if cClean && !rClean then true
      else if !cClean && rClean then false
      else cand.sizeWithoutSharing < cur.sizeWithoutSharing
    let mut bestRep : Array Expr := nodes
    for i in [0:nodes.size] do
      let r := findRoot parent i
      let nd := nodes[i]!
      if isBetterRep nd bestRep[r]! then
        bestRep := bestRep.set! r nd
    let repOf (x : Expr) : Expr :=
      bestRep.getD (findRoot parent (idxOf x)) x
    -- Step A: Replace ALL equality proofs (largest-first so `congrArg P ha` / `Eq.symm ha` replace before `ha`!)
    let sortedEqs := eqs.qsort (fun a b => a.1.sizeWithoutSharing > b.1.sizeWithoutSharing)
    let mut cand := c0
    for (hEq, lhs, _) in sortedEqs do
      let rep := repOf lhs
      if !rep.hasLooseBVars then
        if let some reflRep ← try pure (some (← mkEqRefl rep)) catch _ => pure none then
          if let some sEq ← try pure (some (← mkAppM ``Eq.symm #[hEq])) catch _ => pure none then
            cand := substSubexpr sEq reflRep cand
          cand := substSubexpr hEq reflRep cand
    -- Step B: Replace ALL non-representative terms (largest-first so nested `b` rewrites before inner `a`!)
    let mut termRewrites : Array (Expr × Expr) := #[]
    for nd in nodes do
      let rep := repOf nd
      if nd != rep && !rep.hasLooseBVars then
        termRewrites := termRewrites.push (nd, rep)
    let sortedTerms := termRewrites.qsort (fun a b => a.1.sizeWithoutSharing > b.1.sizeWithoutSharing)
    for (src, dst) in sortedTerms do
      cand := substSubexpr src dst cand
    cand ← try withBoundedHeartbeats 300000 (reduceProofTerm localMods cand) catch _ => pure cand
    if ← isKernelValidDropWitness allowed fid concl cand then return true
  -- 2. Single-eq collapse (bounded to 8 eqs so `field_simp`/`ring` proofs with 50+ Eq nodes stay fast)
  let mut singleEqCount : Nat := 0
  for (hEq, lhs, rhs) in eqs do
    if singleEqCount >= 8 then break
    singleEqCount := singleEqCount + 1
    for (src, dst) in #[(lhs, rhs), (rhs, lhs)] do
      if !dst.hasLooseBVars && allFVarsAllowed allowed dst && src != dst then
        let reflDst? ← try pure (some (← mkEqRefl dst)) catch _ => pure none
        if let some reflDst := reflDst? then
          let symmEq? ← try pure (some (← mkAppM ``Eq.symm #[hEq])) catch _ => pure none
          let mut cand := substSubexpr hEq reflDst c0
          if let some sEq := symmEq? then
            cand := substSubexpr sEq reflDst cand
          cand := substSubexpr src dst cand
          if cand != c0 then
            cand ← try withBoundedHeartbeats 150000 (reduceProofTerm localMods cand) catch _ => pure cand
            if ← isKernelValidDropWitness allowed fid concl cand then return true
  -- 3. V6-CRIT-3(b) general nonlinear / non-`Nat` subproof replacement:
  -- Replace laundered intermediate `Prop` subproofs mentioning `fid` (e.g. `ha : 0 < a` in `Nat.mul_pos ha ha`
  -- or `Real`/`Rat` order cancellation!) with a matching `isDefEq` clean proof or `omega`-synthesized proof!
  let sbRef ← IO.mkRef 256
  let ssRef ← IO.mkRef ({} : Std.HashSet Expr)
  let cleanRef ← IO.mkRef #[]
  let dirtyRef ← IO.mkRef #[]
  for afid in allowed do
    let fv := mkFVar afid
    if let some fty ← try
        let t ← inferType fv
        if ← isProp t then pure (some t) else pure none
      catch _ => pure none then
      cleanRef.modify (·.push (fv, fty))
  collectPropSubproofs allowed fid c0 sbRef ssRef cleanRef dirtyRef
  let cleans ← cleanRef.get
  let dirties ← dirtyRef.get
  -- Pass v10 L3 + Pass v11 HIGH-2: Check if any clean (`fid`-free) subproof directly or via
  -- additive / multiplicative / successor algebraic cancellation OR `omega` already entails `concl`
  -- without `fid` (defeats `@Nat.le.rec` with both additive AND multiplicative motives!).
  let natCancelLemmas : Array Name := #[
    ``Nat.le_of_add_le_add_left, ``Nat.le_of_add_le_add_right,
    ``Nat.lt_of_add_lt_add_left, ``Nat.lt_of_add_lt_add_right,
    ``Nat.add_left_cancel, ``Nat.add_right_cancel,
    ``Nat.lt_of_mul_lt_mul_left, ``Nat.lt_of_mul_lt_mul_right,
    ``Nat.succ.inj
  ]
  let intCancelLemmas : Array Name := #[
    ``Int.le_of_add_le_add_left, ``Int.le_of_add_le_add_right,
    ``Int.lt_of_add_lt_add_left, ``Int.lt_of_add_lt_add_right,
    ``Int.add_left_cancel
  ]
  let andCancelLemmas : Array Name := #[``And.left, ``And.right]
  let extractMulSides (x : Expr) : Option (Expr × Expr) :=
    let xu := x.consumeMData
    if xu.isAppOf ``HMul.hMul && xu.getAppNumArgs >= 6 then let a := xu.getAppArgs; some (a[4]!, a[5]!)
    else if xu.isAppOf ``Mul.mul && xu.getAppNumArgs >= 4 then let a := xu.getAppArgs; some (a[2]!, a[3]!)
    else if (xu.isAppOf ``Nat.mul || xu.isAppOf ``Int.mul) && xu.getAppNumArgs >= 2 then let a := xu.getAppArgs; some (a[0]!, a[1]!)
    else none
  let proveNatPosClean (k : Expr) : MetaM (Option Expr) := do
    -- Fast structural proof for `0 < x + c` (`c >= 1`) or `0 < Nat.succ x` (even for nonlinear `x` like `a*a + 1`!)
    let ku := k.consumeMData
    if ku.isAppOfArity ``Nat.succ 1 then
      if let some p ← try pure (some (← mkAppM ``Nat.zero_lt_succ #[ku.appArg!])) catch _ => pure none then
        return some p
    if ku.isAppOf ``HAdd.hAdd && ku.getAppNumArgs >= 6 then
      let a := ku.getAppArgs
      let r := a[5]!.consumeMData
      let rNat? : Option Nat := match r with
        | .lit (.natVal v) => some v
        | _ =>
          if r.isAppOf ``OfNat.ofNat && r.getAppNumArgs >= 2 then
            match r.getAppArgs[1]!.consumeMData with | .lit (.natVal v) => some v | _ => none
          else none
      if let some v := rNat? then
        if v ≥ 1 then
          if let some pPos ← try pure (some (← mkAppM ``Nat.zero_lt_succ #[mkNatLit (v - 1)])) catch _ => pure none then
            if let some pAdd ← try pure (some (← mkAppM ``Nat.add_pos_right #[a[4]!, pPos])) catch _ => pure none then
              return some pAdd
    if let some goal ← try pure (some (← mkAppM ``LT.lt #[mkNatLit 0, k])) catch _ => pure none then
      return ← tryOmegaForTarget allowed fid goal
    return none
  let tryMulCancel (pClean : Expr) (pTy : Expr) : MetaM Bool := do
    let tyU := pTy.consumeMData
    -- Handle `Eq` (`Nat` or `Int`) and `LE.le` (`Nat`)
    if tyU.isAppOfArity ``Eq 3 then
      let eqTy ← try withTransparency .default (whnf tyU.getAppArgs[0]!) catch _ => pure tyU.getAppArgs[0]!
      let lhs := tyU.getAppArgs[1]!
      let rhs := tyU.getAppArgs[2]!
      if let (some (l1, l2), some (r1, r2)) := (extractMulSides lhs, extractMulSides rhs) then
        if eqTy.isConstOf ``Nat then
          if ← try withTransparency .default (withNewMCtxDepth (isDefEq l2 r2)) catch _ => pure false then
            if let some hk ← proveNatPosClean l2 then
              if let some cand ← try pure (some (← mkAppM ``Nat.eq_of_mul_eq_mul_right #[hk, pClean])) catch _ => pure none then
                if ← isKernelValidDropWitness allowed fid concl cand then return true
          if ← try withTransparency .default (withNewMCtxDepth (isDefEq l1 r1)) catch _ => pure false then
            if let some hk ← proveNatPosClean l1 then
              if let some cand ← try pure (some (← mkAppM ``Nat.eq_of_mul_eq_mul_left #[hk, pClean])) catch _ => pure none then
                if ← isKernelValidDropWitness allowed fid concl cand then return true
        else if eqTy.isConstOf ``Int then
          if ← try withTransparency .default (withNewMCtxDepth (isDefEq l2 r2)) catch _ => pure false then
            if let some goal ← try pure (some (← mkAppM ``Ne #[l2, mkApp (mkConst ``Int.ofNat) (mkNatLit 0)])) catch _ => pure none then
              if let some hk ← tryOmegaForTarget allowed fid goal then
                if let some cand ← try pure (some (← mkAppM ``Int.eq_of_mul_eq_mul_right #[hk, pClean])) catch _ => pure none then
                  if ← isKernelValidDropWitness allowed fid concl cand then return true
          if ← try withTransparency .default (withNewMCtxDepth (isDefEq l1 r1)) catch _ => pure false then
            if let some goal ← try pure (some (← mkAppM ``Ne #[l1, mkApp (mkConst ``Int.ofNat) (mkNatLit 0)])) catch _ => pure none then
              if let some hk ← tryOmegaForTarget allowed fid goal then
                if let some cand ← try pure (some (← mkAppM ``Int.eq_of_mul_eq_mul_left #[hk, pClean])) catch _ => pure none then
                  if ← isKernelValidDropWitness allowed fid concl cand then return true
    else if (tyU.isAppOf ``LE.le && tyU.getAppNumArgs >= 4) || (tyU.isAppOf ``Nat.le && tyU.getAppNumArgs >= 2) then
      let (isNatLe, lhs, rhs) :=
        if tyU.isAppOf ``Nat.le then (true, tyU.getAppArgs[0]!, tyU.getAppArgs[1]!)
        else (tyU.getAppArgs[0]!.consumeMData.isConstOf ``Nat, tyU.getAppArgs[2]!, tyU.getAppArgs[3]!)
      if isNatLe then
        if let (some (l1, l2), some (r1, r2)) := (extractMulSides lhs, extractMulSides rhs) then
          if ← try withTransparency .default (withNewMCtxDepth (isDefEq l2 r2)) catch _ => pure false then
            if let some hk ← proveNatPosClean l2 then
              if let some cand ← try pure (some (← mkAppM ``Nat.le_of_mul_le_mul_right #[pClean, hk])) catch _ => pure none then
                if ← isKernelValidDropWitness allowed fid concl cand then return true
          if ← try withTransparency .default (withNewMCtxDepth (isDefEq l1 r1)) catch _ => pure false then
            if let some hk ← proveNatPosClean l1 then
              if let some cand ← try pure (some (← mkAppM ``Nat.le_of_mul_le_mul_left #[pClean, hk])) catch _ => pure none then
                if ← isKernelValidDropWitness allowed fid concl cand then return true
    return false
  let conclHead := concl.consumeMData.getAppFn
  let curEnvDrop ← getEnv
  let headCompat (a b : Expr) : Bool :=
    let af := a.consumeMData.getAppFn
    let bf := b.consumeMData.getAppFn
    if af == bf then true
    else match af, bf with
      | .const ca _, .const cb _ => isLocalConst localMods curEnvDrop ca || isLocalConst localMods curEnvDrop cb
      | _, _ => true
  let checkCleansEntail (cls : Array (Expr × Expr)) : MetaM Bool := do
    for (pClean, pTy) in cls do
      let pTy0 := pTy.consumeMData
      if pTy0.isConstOf ``False || headCompat pTy0 conclHead then
        if ← isKernelValidDropWitness allowed fid concl pClean then return true
      let pConsts := pTy0.getUsedConstants
      let hasNat := pConsts.contains ``Nat || pConsts.contains ``Nat.le || pConsts.contains ``Nat.lt
      let hasInt := pConsts.contains ``Int || pConsts.contains ``Int.le || pConsts.contains ``Int.lt
      if hasNat || hasInt then
        if ← tryMulCancel pClean pTy then return true
      let activeCancels : Array Name :=
        (if pTy0.isAppOfArity ``And 2 then andCancelLemmas else #[]) ++
        (if hasNat && !pConsts.contains `Real then natCancelLemmas else #[]) ++
        (if hasInt && !pConsts.contains `Real then intCancelLemmas else #[])
      for cname in activeCancels do
        if let some c1 ← try pure (some (← mkAppM cname #[pClean])) catch _ => pure none then
          if ← isKernelValidDropWitness allowed fid concl c1 then return true
          if hasNat || hasInt then
            if let some c1Ty ← try pure (some (← inferType c1)) catch _ => pure none then
              if ← tryMulCancel c1 c1Ty then return true
    if (← tryOmegaWithCleanFacts allowed fid concl cls).isSome then return true
    return false
  if ← checkCleansEntail cleans then return true
  -- Also strip spurious `fid` captures inside nested `Nat.casesOn`/`lam`/`let` branches (e.g. `omega` inside `hbase`)!
  let stripBudget ← IO.mkRef 24
  let c0Stripped ← try withBoundedHeartbeats 300000 (tryStripFVarUnderBinders allowed fid c0 stripBudget) catch _ => pure c0
  if c0Stripped != c0 then
    if ← isKernelValidDropWitness allowed fid concl c0Stripped then return true
    let sbRef2 ← IO.mkRef 256
    let ssRef2 ← IO.mkRef ({} : Std.HashSet Expr)
    let cleanRef2 ← IO.mkRef #[]
    let dirtyRef2 ← IO.mkRef #[]
    collectPropSubproofs allowed fid c0Stripped sbRef2 ssRef2 cleanRef2 dirtyRef2
    let cleans2 ← cleanRef2.get
    if ← checkCleansEntail cleans2 then return true
  if !dirties.isEmpty then
    let mut accumCand := c0
    let mut omegaSubTries : Nat := 0
    let mut dirtyIdx : Nat := 0
    for (sub, subTy) in dirties do
      if dirtyIdx >= 48 then break
      dirtyIdx := dirtyIdx + 1
      let mut repl? : Option Expr := none
      let mut cleanIdx : Nat := 0
      for (alt, altTy) in cleans do
        if cleanIdx >= 64 then break
        cleanIdx := cleanIdx + 1
        if headCompat altTy subTy then
          let eqTy ← try withBoundedHeartbeats 100000 (withTransparency .default (withNewMCtxDepth (isDefEq altTy subTy))) catch _ => pure false
          if eqTy then
            repl? := some alt
            break
      if repl?.isNone && omegaSubTries < 6 then
        omegaSubTries := omegaSubTries + 1
        repl? ← tryOmegaForTarget allowed fid subTy
      if let some alt := repl? then
        let singleCand ← try withBoundedHeartbeats 250000 (reduceProofTerm localMods (substSubexpr sub alt c0)) catch _ => pure c0
        if ← isKernelValidDropWitness allowed fid concl singleCand then return true
        accumCand := substSubexpr sub alt accumCand
    if accumCand != c0 then
      let accumRed ← try withBoundedHeartbeats 300000 (reduceProofTerm localMods accumCand) catch _ => pure accumCand
      if ← isKernelValidDropWitness allowed fid concl accumRed then return true
  return false

def mkExistsFVarsLocal (ys : Array Expr) (e : Expr) : MetaM Expr := do
  let mut res := e
  for y in ys.reverse do
    res ← mkAppM ``Exists #[← mkLambdaFVars #[y] res]
  return res

/-- Normalize decoy wrappers inside conclusion types, binder types, and proof terms (Pass v30 V29-S1-HIGH-3):
eliminates dead local definitions (`def keep p _h a := a`), beta/zeta redexes (`(fun _ => a) h`, `let _ := h; a`),
and polymorphic projection/const combinators (`Function.const`, `id`, `PProd.snd (PProd.mk h a)`, `Subtype.val ⟨a, h⟩`,
`Prod.fst/snd`, `Sigma.fst/snd`, `PSigma.fst/snd`, `PLift.down`, `ULift.down`) WITHOUT unfolding `Nat`/`Int` arithmetic! -/
private partial def normalizeDecoyExpr (localMods : Array Name) (e : Expr)
    (unfoldStack : NameSet := {}) (fuel : Nat := 32) : MetaM Expr := do
  if fuel == 0 then return e
  let isHarmlessStdWrapper (n : Name) : Bool :=
    n == ``Function.const || n == ``id ||
    n == ``PProd.fst || n == ``PProd.snd ||
    n == ``Prod.fst || n == ``Prod.snd ||
    n == ``Subtype.val || n == ``Sigma.fst || n == ``Sigma.snd ||
    n == ``PSigma.fst || n == ``PSigma.snd ||
    n == ``PLift.down || n == ``ULift.down
  let e0 := e.headBeta.consumeMData
  match e0 with
  | .letE _ _ v b _ =>
    let v' ← normalizeDecoyExpr localMods v unfoldStack (fuel - 1)
    normalizeDecoyExpr localMods (b.instantiate1 v') unfoldStack (fuel - 1)
  | .proj structName idx s =>
    let s' ← normalizeDecoyExpr localMods s unfoldStack (fuel - 1)
    let pExpr := Expr.proj structName idx s'
    match ← try reduceProj? pExpr catch _ => pure none with
    | some r => normalizeDecoyExpr localMods r unfoldStack (fuel - 1)
    | none => return pExpr
  | .app .. =>
    let fn := e0.getAppFn
    let args := e0.getAppArgs
    if let .const cn _ := fn then
      let shouldUnfold :=
        !unfoldStack.contains cn &&
        (isHarmlessStdWrapper cn ||
          (isLocalConst localMods (← getEnv) cn &&
            match (← getEnv).find? cn with
            | some (.defnInfo _) => true
            | _ => false))
      if shouldUnfold then
        if let some u ← try unfoldDefinition? e0 catch _ => pure none then
          if u != e0 then
            return ← normalizeDecoyExpr localMods u (unfoldStack.insert cn) (fuel - 1)
    let fn' ← normalizeDecoyExpr localMods fn unfoldStack (fuel - 1)
    let mut args' : Array Expr := #[]
    let mut changed := fn' != fn
    for a in args do
      let a' ← normalizeDecoyExpr localMods a unfoldStack (fuel - 1)
      if a' != a then changed := true
      args' := args'.push a'
    let rebuilt := if changed then (mkAppN fn' args').headBeta else e0
    if rebuilt != e0 then
      return ← normalizeDecoyExpr localMods rebuilt unfoldStack (fuel - 1)
    return rebuilt
  | .lam n d b bi =>
    let d' ← normalizeDecoyExpr localMods d unfoldStack (fuel - 1)
    let b' ← withLocalDecl n bi d' fun f => do
      let bi' ← normalizeDecoyExpr localMods (b.instantiate1 f) unfoldStack (fuel - 1)
      return bi'.abstract #[f]
    return .lam n d' b' bi
  | .forallE n d b bi =>
    let d' ← normalizeDecoyExpr localMods d unfoldStack (fuel - 1)
    let b' ← withLocalDecl n bi d' fun f => do
      let bi' ← normalizeDecoyExpr localMods (b.instantiate1 f) unfoldStack (fuel - 1)
      return bi'.abstract #[f]
    return .forallE n d' b' bi
  | _ => return e0

/-- Audit theorem hypotheses: count proposition hypotheses (after unfolding local defs!),
find unused hypotheses AFTER beta+zeta+iota+local-delta reduction, collect shape hazards,
and compute per-hypothesis `necessity%` & `dropped%` matched witness theorems! -/
def auditNecessityAndShape (localMods : Array Name) (ci : ConstantInfo) (modThms : Array (Name × Expr)) :
    MetaM (Nat × Array Nat × Array String × Array Json) := do
  let uTy ← unfoldLocalHead localMods ci.type
  forallTelescope uTy fun xs concl => do
    let mut hypFVars : Array (Nat × Nat × FVarId × Expr) := #[]
    let mut hazards : Array String := #[]
    let mut hIdx : Nat := 0

    let cs ← collectConjuncts localMods concl
    if cs.any (fun e => e.consumeMData.isForall) then
      hazards := hazards.push "raw_and_conclusion_implication"

    for pos in [0:xs.size] do
      let x := xs[pos]!
      let t := (← inferType x).consumeMData
      let decl ← x.fvarId!.getDecl
      let isP ← isProp t
      if t.isAppOf `Fact then
        hazards := hazards.push "fact_instance_binder"
        hIdx := hIdx + 1
        hypFVars := hypFVars.push (hIdx, pos, x.fvarId!, t)
      else if isP then
        hIdx := hIdx + 1
        hypFVars := hypFVars.push (hIdx, pos, x.fvarId!, t)
        if ← isBundledPropStruct localMods t then
          hazards := hazards.push s!"bundled_prop_hypothesis:{hIdx}"
        let mut restated := false
        for c in cs do
          if !restated then
            restated ← try
                withTransparency .default (withNewMCtxDepth (isDefEq c t))
              catch _ => pure false
        if restated then
          hazards := hazards.push s!"restated_hypothesis:{hIdx}"
      else if decl.binderInfo.isInstImplicit then
        -- CRITICAL-4 Exploit 2F + NEW-HIGH-1: Audit ALL proof-carrying instance-implicit typeclasses
        -- (including non-local Init typeclasses like `[Inhabited {k // ...}]`, `[Box (n > 100)]`, `[NeZero n]`)!
        -- Standard `Decidable*` typeclasses (`DecidableEq`, `DecidableRel`, `DecidablePred`, `Decidable`) are
        -- classically inhabited (carry zero mathematical assumptions under `STANDARD_CLASSICAL`) and are often
        -- required for elaboration/section signatures (`SimpleGraph`, `Finset`, `Matrix`), so skip tracking them as hypotheses.
        if ← carriesProofStrict localMods t then
          let headName := match t.getAppFn with | .const cn _ => cn | _ => .anonymous
          let isHarmlessDecidable := isTrustedDecidableConst localMods (← getEnv) headName
          if !isHarmlessDecidable then
            hIdx := hIdx + 1
            hypFVars := hypFVars.push (hIdx, pos, x.fvarId!, t)
            hazards := hazards.push "proof_carrying_instance_binder"
      else
        if ← carriesProofStrict localMods t then
          hazards := hazards.push "proof_carrying_binder"

    -- Beta+zeta+iota+local-delta reduce proof value + universal kernel-sound independent-subproof check
    -- + Pass v30 V29-S1-HIGH-3: normalize conclusion/binder-type/proof decoy wrappers!
    let mut unused : Array Nat := #[]
    if !hypFVars.isEmpty then
      let rawVal? : Option Expr := match ci with
        | .thmInfo tv => some tv.value
        | .defnInfo dv => some dv.value
        | _ => none
      if let some rawVal := rawVal? then
        let tracked := hypFVars.map (fun (_, _, fid, _) => fid)
        let v ← instantiateMVars rawVal
        let applied := mkAppN v xs
        let reduced ← reduceProofTerm localMods applied tracked
        let conclNorm ← try normalizeDecoyExpr localMods concl catch _ => pure concl
        let reducedNorm ← try normalizeDecoyExpr localMods reduced catch _ => pure reduced
        let mut binderTyNorms : Array Expr := #[]
        for x in xs do
          let xt ← inferType x
          let xtN ← try normalizeDecoyExpr localMods xt catch _ => pure xt
          binderTyNorms := binderTyNorms.push xtN
        for (idx, _, fid, hypTy) in hypFVars do
          let mut depInSig := conclNorm.containsFVar fid
          for xtN in binderTyNorms do
            if xtN.containsFVar fid then depInSig := true
          let mut used := depInSig || (reduced.containsFVar fid && reducedNorm.containsFVar fid)
          let allowed := xs.foldl (fun acc x => if x.fvarId! == fid then acc else acc.push x.fvarId!) #[]
          -- If normalizing decoy wrappers removed `fid` from `reducedNorm` AND `reducedNorm` is a kernel-valid proof of `concl`,
          -- the hypothesis is provably unused (0 FP via `Lean.Kernel.check` + `Lean.Kernel.isDefEq`!)
          if !depInSig && !reducedNorm.containsFVar fid then
            if ← isKernelValidDropWitness allowed fid concl reducedNorm then
              used := false
          if used && !depInSig then
            let goalForDrop ←
              if !conclNorm.containsFVar fid && conclNorm != concl && (← kernelIsDefEq conclNorm concl) then
                pure conclNorm
              else
                pure concl
            let dropBudget : Nat := if hypFVars.size > 12 then 600000 else 1200000
            let secBudget : Nat := if hypFVars.size > 12 then 300000 else 500000
            if ← try withBoundedHeartbeats dropBudget (hasIndependentProofForGoal allowed goalForDrop reducedNorm) catch _ => pure false then
              used := false
            else if ← try withBoundedHeartbeats dropBudget (tryKernelValidatedDropFVar localMods xs allowed fid hypTy goalForDrop reducedNorm modThms) catch _ => pure false then
              used := false
            else if reduced != reducedNorm && (← try withBoundedHeartbeats secBudget (hasIndependentProofForGoal allowed goalForDrop reduced) catch _ => pure false) then
              used := false
            else if reduced != reducedNorm && (← try withBoundedHeartbeats secBudget (tryKernelValidatedDropFVar localMods xs allowed fid hypTy goalForDrop reduced modThms) catch _ => pure false) then
              used := false
            else if applied != reduced && hypFVars.size <= 16 then
              if ← try withBoundedHeartbeats secBudget (hasIndependentProofForGoal allowed goalForDrop applied) catch _ => pure false then
                used := false
              else if ← try withBoundedHeartbeats secBudget (tryKernelValidatedDropFVar localMods xs allowed fid hypTy goalForDrop applied modThms 0) catch _ => pure false then
                used := false
          if !used then
            unused := unused.push idx

    -- Compute matched `necessity%` countermodel & `dropped%` witness theorems per hypothesis
    let mut hypWitnessMatches : Array Json := #[]
    for (idx, pos, fid, _) in hypFVars do
      let mut depData := concl.containsFVar fid
      for j in [pos+1:xs.size] do
        if (← inferType xs[j]!).containsFVar fid then depData := true
      if !depData then
        let ys := xs.eraseIdx! pos
        let negC := if concl.isAppOfArity ``Not 1 then concl.appArg! else mkNot concl
        let necOb ← mkExistsFVarsLocal ys negC
        let dropOb ← mkForallFVars ys concl
        let mut necMatched : Array String := #[]
        let mut dropMatched : Array String := #[]
        let countForallBinders (ex : Expr) : Nat :=
          let rec go (cur : Expr) (acc : Nat) : Nat :=
            match cur with
            | .mdata _ e => go e acc
            | .forallE _ _ b _ => go b (acc + 1)
            | _ => acc
          go ex 0
        let necIsEx := necOb.consumeMData.isAppOf ``Exists
        let dropIsForall := dropOb.consumeMData.isForall
        let dropArity := countForallBinders dropOb
        let curEnv ← getEnv
        for (wn, wty) in modThms do
          if wn != ci.name then
            let w0 := wty.consumeMData
            let wIsLocalApp := match w0.getAppFn with | .const c _ => isLocalConst localMods curEnv c | _ => false
            if (!necIsEx && !w0.isForall) || w0.isAppOf ``Exists || wIsLocalApp then
              let isNec ← try withBoundedHeartbeats 800000 (withTransparency .default (withNewMCtxDepth (isDefEq wty necOb))) catch _ => pure false
              if isNec then necMatched := necMatched.push wn.toString
            if (!dropIsForall && !w0.isAppOf ``Exists) || (w0.isForall && countForallBinders w0 == dropArity) || wIsLocalApp then
              let isDrop ← try withBoundedHeartbeats 800000 (withTransparency .default (withNewMCtxDepth (isDefEq wty dropOb))) catch _ => pure false
              if isDrop then dropMatched := dropMatched.push wn.toString
        hypWitnessMatches := hypWitnessMatches.push <| Json.mkObj [
          ("hypothesis_index", toJson idx),
          ("matched_needed_countermodels", Json.arr (necMatched.map Json.str)),
          ("matched_redundant_dropped", Json.arr (dropMatched.map Json.str))
        ]

    return (hIdx, unused, hazards, hypWitnessMatches)

/-- Pure FIPS 180-4 SHA-256 (matching `scripts/trust/GenerateFrozenV2.lean` byte-for-byte). -/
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
  let mut h0 : UInt32 := 0x6a09e667
  let mut h1 : UInt32 := 0xbb67ae85
  let mut h2 : UInt32 := 0x3c6ef372
  let mut h3 : UInt32 := 0xa54ff53a
  let mut h4 : UInt32 := 0x510e527f
  let mut h5 : UInt32 := 0x9b05688c
  let mut h6 : UInt32 := 0x1f83d9ab
  let mut h7 : UInt32 := 0x5be0cd19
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

/-- G2-2: O(|DAG|) memoized Merkle-tree FIPS 180-4 SHA-256 over `Lean.Expr` (eliminates exponential
`reprStr` tree blowup on pattern-match splitters like `matP_Z.match_1`!). -/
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
      let hf ← exprMerkleHashM f
      let ha ← exprMerkleHashM a
      pure (sha256Hex s!"a:{hf}:{ha}")
    | .lam n d b bi =>
      let hd ← exprMerkleHashM d
      let hb ← exprMerkleHashM b
      pure (sha256Hex s!"l:{n}:{reprStr bi}:{hd}:{hb}")
    | .forallE n d b bi =>
      let hd ← exprMerkleHashM d
      let hb ← exprMerkleHashM b
      pure (sha256Hex s!"p:{n}:{reprStr bi}:{hd}:{hb}")
    | .letE n t v b nd =>
      let ht ← exprMerkleHashM t
      let hv ← exprMerkleHashM v
      let hb ← exprMerkleHashM b
      pure (sha256Hex s!"e:{n}:{nd}:{ht}:{hv}:{hb}")
    | .mdata _ b => exprMerkleHashM b
    | .proj tn i s =>
      let hs ← exprMerkleHashM s
      pure (sha256Hex s!"j:{tn}:{i}:{hs}")
  modify (·.insert e h)
  return h

def exprMerkleHash (e : Expr) : String :=
  (exprMerkleHashM e).run' {}

/-- O(|DAG|) per-constant memoized canonical SHA-256 fingerprint (covers kind, name, levels, type,
definition value, and full inductive metadata + constructor types). -/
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

/-- Collect EVERY local constant transitively referenced by `startExpr` (including `type`, `value?`,
`.inductInfo` constructors + ctor types, AND structure `._default` field-default constants — closes CRITICAL-3 & NEW-MED-1 T8!). -/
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
            if !visited.contains c && isLocalConst localMods env c then
              queue := c :: queue
          if let some v := ci.value? then
            for c in v.getUsedConstants do
              if !visited.contains c && isLocalConst localMods env c then
                queue := c :: queue
          if let .inductInfo iv := ci then
            for cn in iv.ctors do
              if let some cci := env.find? cn then
                for c in cci.type.getUsedConstants do
                  if !visited.contains c && isLocalConst localMods env c then
                    queue := c :: queue
            -- Also include any `StructName.<field>._default` local constants (precomputed from localDecls — O(1) vs 66k env scan!)
            let pref := n.toString ++ "."
            for kn in localDefaults do
              if kn.toString.startsWith pref && !visited.contains kn then
                queue := kn :: queue
  let exhausted := fuel == 0 && !queue.isEmpty
  return (acc.qsort (fun a b => a.toString < b.toString), exhausted)

/-- G2-2: Compute compact 64-hex transitive closure SHA-256 directly inside Lean using memoized O(|DAG|)
per-constant Merkle hashes (eliminating multi-megabyte JSON serialization & quadratic recomputation!). -/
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

/-- T2-20261205R2-CRIT-3: Kernel-verified proof-term disjunct-drop audit for `Or` conclusions
(`(0 ≤ x * x) ∨ (∃ k : Int, k * k = -1)`, `(b = true) ∨ (b = false) ∨ (∃ k : Int, k * k = -1)`, etc.)
AND proof-term conjunct-usage audit for `¬ ∃ x, P₁ ∧ ... ∧ Pₖ` (`IMPOSSIBILITY_REFUTATION`).
Every positive flag is backed by `Meta.check` or reduced FVar absence (0 false positives!). -/
def mkOrChain (elems : Array Expr) : Expr :=
  if elems.isEmpty then mkConst ``False
  else if elems.size == 1 then elems[0]!
  else
    let rec go (i : Nat) : Expr :=
      if i + 1 >= elems.size then elems[i]!
      else mkApp2 (mkConst ``Or) elems[i]! (go (i + 1))
    go 0

partial def rewriteOrProofDrop (localMods : Array Name) (curDs : Array Expr) (dropIdx : Nat) (e : Expr) (fuel : Nat := 24) : MetaM (Option Expr) := do
  if fuel == 0 || curDs.size < 2 || dropIdx >= curDs.size then return none
  let ew := e.consumeMData.headBeta
  let targetTy := mkOrChain (curDs.eraseIdx! dropIdx)
  if let .letE n t v b _ := ew then
    return ← withLetDecl n t v fun x => do
      let some b' ← rewriteOrProofDrop localMods curDs dropIdx (b.instantiate1 x) (fuel - 1) | return none
      return some (← mkLetFVars #[x] b')
  if ew.isAppOfArity ``Or.inl 3 then
    if dropIdx == 0 then return none
    let p := ew.getAppArgs[2]!
    if curDs.size == 2 then return some p
    let remRight := (curDs.extract 1 curDs.size).eraseIdx! (dropIdx - 1)
    return some (mkApp3 (mkConst ``Or.inl) curDs[0]! (mkOrChain remRight) p)
  if ew.isAppOfArity ``Or.inr 3 then
    let q := ew.getAppArgs[2]!
    if dropIdx == 0 then return some q
    if curDs.size == 2 then return none
    let tailDs := curDs.extract 1 curDs.size
    let some q' ← rewriteOrProofDrop localMods tailDs (dropIdx - 1) q (fuel - 1) | return none
    let remRight := tailDs.eraseIdx! (dropIdx - 1)
    return some (mkApp3 (mkConst ``Or.inr) curDs[0]! (mkOrChain remRight) q')
  if ew.isAppOf ``False.elim && ew.getAppNumArgs >= 2 then
    let a := ew.getAppArgs
    return some (mkApp2 (mkConst ``False.elim [Level.zero]) targetTy a[1]!)
  if ew.isAppOf ``absurd && ew.getAppNumArgs >= 4 then
    let a := ew.getAppArgs
    return some (mkApp4 (mkConst ``absurd [Level.zero]) a[0]! targetTy a[2]! a[3]!)
  if ew.isAppOfArity ``dite 5 then
    let a := ew.getAppArgs
    let ft' ← try
        lambdaTelescope a[3]! fun xs body => do
          let some b' ← rewriteOrProofDrop localMods curDs dropIdx body (fuel - 1) | return none
          return some (← mkLambdaFVars xs b')
      catch _ => pure none
    let ff' ← try
        lambdaTelescope a[4]! fun xs body => do
          let some b' ← rewriteOrProofDrop localMods curDs dropIdx body (fuel - 1) | return none
          return some (← mkLambdaFVars xs b')
      catch _ => pure none
    if let (some ft'', some ff'') := (ft', ff') then
      return some (mkAppN (mkConst ``dite [Level.zero]) #[targetTy, a[1]!, a[2]!, ft'', ff''])
    return none
  if ew.isAppOfArity ``ite 5 then
    let a := ew.getAppArgs
    let some vt' ← rewriteOrProofDrop localMods curDs dropIdx a[3]! (fuel - 1) | return none
    let some vf' ← rewriteOrProofDrop localMods curDs dropIdx a[4]! (fuel - 1) | return none
    return some (mkAppN (mkConst ``ite [Level.zero]) #[targetTy, a[1]!, a[2]!, vt', vf'])
  -- T2-20261205R3-CRIT-4: Generic eliminator / recursor / case-splitter handler!
  -- Inspects `fnName`'s own type to locate the `motive` parameter (head of return type) and ALL minor
  -- premises (parameters whose return head is `motive`), supporting ANY inductive `.casesOn`/`.casesAuxOn`/
  -- `.rec`/`.recOn`, `match` auxiliary, `Classical.byCases`, `Decidable.byCases`, `Or.rec`/`Or.elim`,
  -- `Exists.rec`/`Exists.elim`, `And.rec`, `Prod`/`Sigma`/`Subtype`/`Eq` eliminators, AND curried `cases`
  -- equalities (`extraArgs`), backed by kernel `Meta.check` in the caller (zero false positives)!
  if let .const fnName lvls := ew.getAppFn then
    let args := ew.getAppArgs
    let env ← getEnv
    -- Unfold local `.thmInfo`/`.defnInfo` helper heads if not an eliminator (bounded by `fuel`)
    if isLocalConst localMods env fnName then
      let maybeLocal? : Option Expr := match env.find? fnName with
        | some (.defnInfo di) => some (di.value.instantiateLevelParams di.levelParams lvls)
        | some (.thmInfo ti) => some (ti.value.instantiateLevelParams ti.levelParams lvls)
        | _ => none
      if let some lv := maybeLocal? then
        let unfolded := (mkAppN lv args).headBeta
        if let some res ← rewriteOrProofDrop localMods curDs dropIdx unfolded (fuel - 1) then
          return some res
    let elimRes? : Option Expr ← try
        let fnTy ← inferType (mkConst fnName lvls)
        forallTelescope fnTy fun params retTy => do
          if args.size < params.size then return none
          let retHead := retTy.consumeMData.getAppFn
          let some mIdx := params.findIdx? (fun p => p == retHead) | return none
          let motiveArity := retTy.consumeMData.getAppNumArgs
          let extraCount := args.size - params.size
          let mut minorInfos : Array (Nat × Nat) := #[]
          for j in [0:params.size] do
            if j != mIdx then
              let pTy ← inferType params[j]!
              let isMinor? ← forallTelescope pTy fun pBinders pRet => do
                if pRet.consumeMData.getAppFn == retHead then
                  return some pBinders.size
                else
                  return none
              if let some mArity := isMinor? then
                minorInfos := minorInfos.push (j, mArity)
          if minorInfos.isEmpty then return none
          -- 1. Rewrite motive return disjunction (preserving motive index binders `ys` + curried `extraCount` binders `zs`)
          let motiveArg := args[mIdx]!
          let motiveTy ← inferType motiveArg
          let motive'? : Option Expr ←
            forallBoundedTelescope motiveTy (some motiveArity) fun ys _ => do
              let mBody := (mkAppN motiveArg ys).headBeta
              forallBoundedTelescope mBody (some extraCount) fun zs mRet => do
                let mRetU ← unfoldLocalHead localMods mRet
                if !mRetU.isAppOfArity ``Or 2 then return none
                let mDs ← collectDisjuncts localMods mRetU
                if mDs.size != curDs.size then return none
                let mRet' := mkOrChain (mDs.eraseIdx! dropIdx)
                let withZs ← mkForallFVars zs mRet'
                return some (← mkLambdaFVars ys withZs)
          let some motive' := motive'? | return none
          -- 2. Recursively rewrite EVERY minor premise using its exact inferred branch disjunction,
          --    binding `newBvs` from the updated `motive'`-instantiated minor type so recursive `.rec`
          --    eliminators (`List.rec`, `Nat.rec`, etc.) with unused induction hypotheses pass `Meta.check`!
          let mut newArgs := args.set! mIdx motive'
          for (j, mArity) in minorInfos do
            let minorArg := args[j]!
            let minorTy ← inferType minorArg
            let totalBinders := mArity + extraCount
            let newMinorTy := (← inferType params[j]!).replaceFVars (params.extract 0 j) (newArgs.extract 0 j)
            let minor'? : Option Expr ←
              forallBoundedTelescope minorTy (some totalBinders) fun bvs _ => do
                let bBody := (mkAppN minorArg bvs).headBeta
                let bTy ← inferType bBody
                let bTyU ← unfoldLocalHead localMods bTy
                if !bTyU.isAppOfArity ``Or 2 then return none
                let bDs ← collectDisjuncts localMods bTyU
                if bDs.size != curDs.size then return none
                let some bBody' ← rewriteOrProofDrop localMods bDs dropIdx bBody (fuel - 1) | return none
                -- If `newMinorTy` matches arity and any IH binder with changed type is unused, bind `newBvs` cleanly
                let rebuilt? ← try
                    forallBoundedTelescope newMinorTy (some totalBinders) fun newBvs _ => do
                      if newBvs.size != bvs.size then return none
                      let mut okMap := true
                      for k in [0:bvs.size] do
                        let oldTy ← inferType bvs[k]!
                        let nTy ← inferType newBvs[k]!
                        if !(← isDefEq oldTy nTy) && bBody'.containsFVar bvs[k]!.fvarId! then
                          okMap := false
                          break
                      if !okMap then return none
                      let bodyMapped := bBody'.replaceFVars bvs newBvs
                      return some (← mkLambdaFVars newBvs bodyMapped)
                  catch _ => pure none
                match rebuilt? with
                | some r => return some r
                | none => return some (← mkLambdaFVars bvs bBody')
            match minor'? with
            | some m' => newArgs := newArgs.set! j m'
            | none => return none
          return some (mkAppN (mkConst fnName lvls) newArgs)
      catch _ => pure none
    if let some cand := elimRes? then
      return some cand
  return none

def hasUnusedDisjunctInOrProof (localMods : Array Name) (ci : ConstantInfo) : MetaM Bool := do
  let some val := (match ci with | .thmInfo tv => some tv.value | .defnInfo dv => some dv.value | _ => none) | return false
  try
    forallTelescopeReducing ci.type fun xs concl => do
      let cu ← unfoldLocalHead localMods concl
      if !cu.isAppOfArity ``Or 2 then return false
      let ds ← collectDisjuncts localMods cu
      if ds.size < 2 then return false
      let applied := (mkAppN val xs).headBeta
      let checkTerm (term : Expr) : MetaM Bool := do
        for i in [0:ds.size] do
          if let some cand ← rewriteOrProofDrop localMods ds i term then
            let dropTy := mkOrChain (ds.eraseIdx! i)
            let ok ← try
                Meta.check cand
                let cty ← inferType cand
                isDefEq cty dropTy
              catch _ => pure false
            if ok then return true
        return false
      if ← checkTerm applied then return true
      let reduced ← reduceProofTerm localMods applied
      checkTerm reduced
  catch _ =>
    return false

partial def unpackAndTree (localMods : Array Name) (pE : Expr) (afuel : Nat)
    (k : Array FVarId → Expr → MetaM Bool) : MetaM Bool := do
  if afuel == 0 then
    withLocalDeclD `_cj pE fun h => k #[h.fvarId!] h
  else
    let pu ← unfoldLocalHead localMods pE
    if pu.isAppOfArity ``And 2 then
      let pL := pu.getAppArgs[0]!
      let pR := pu.getAppArgs[1]!
      unpackAndTree localMods pL (afuel - 1) fun fvsL prfL =>
        unpackAndTree localMods pR (afuel - 1) fun fvsR prfR =>
          k (fvsL ++ fvsR) (mkApp4 (mkConst ``And.intro) pL pR prfL prfR)
    else
      withLocalDeclD `_cj pE fun h => k #[h.fvarId!] h

partial def hasUnusedConjunctInNegExistsProof (localMods : Array Name) (ci : ConstantInfo) : MetaM Bool := do
  let some val := (match ci with | .thmInfo tv => some tv.value | .defnInfo dv => some dv.value | _ => none) | return false
  try
    -- Use `forallTelescope` (NOT `forallTelescopeReducing`, which unfolds `¬ ∃ ...` into `(∃ ...) → False`!)
    -- and ALSO support explicit `(∃ ...) → False`!
    forallTelescope ci.type fun xs concl => do
      let cu ← unfoldLocalHead localMods concl
      let (prefixXs, negInner) ←
        match (← asNegation? localMods cu) with
        | some ni => pure (xs, ni)
        | none =>
          if cu.isConstOf ``False && xs.size >= 1 then
            let lastTy ← inferType xs.back!
            pure (xs.pop, lastTy)
          else
            return false
      let neu ← unfoldLocalHead localMods negInner
      if !neu.isAppOf ``Exists then return false
      let applied := (mkAppN val prefixXs).headBeta
      -- Unpack nested `∃ x₁ ... xᵣ` (including `Subtype` domains `{x // P x}`) and FULL arbitrary `And` trees
      -- (left-associated, right-associated, or balanced!), tracking every leaf conjunct's FVarId!
      let rec unpackExists (exE : Expr) (extraFvs : Array FVarId) (buildWit : Expr → MetaM Expr) (fuel : Nat) : MetaM Bool := do
        if fuel == 0 then return false
        let eu ← unfoldLocalHead localMods exE
        if eu.isAppOf ``Exists && eu.getAppNumArgs >= 2 then
          let dom := eu.getAppArgs[0]!
          let pred := eu.getAppArgs[1]!
          let domU ← unfoldLocalHead localMods dom
          if domU.isAppOfArity ``Subtype 2 then
            let subTy := domU.getAppArgs[0]!
            let subPred := domU.getAppArgs[1]!
            withLocalDeclD `_ex_x subTy fun x => do
              let subCond := (mkApp subPred x).headBeta
              unpackAndTree localMods subCond 16 fun subFvs subPrf => do
                let subVal := mkApp4 (mkConst ``Subtype.mk (domU.getAppFn.constLevels!)) subTy subPred x subPrf
                let inst := (mkApp pred subVal).headBeta
                unpackExists inst (extraFvs ++ subFvs) (fun innerPrf => do
                  let exPrf ← mkAppOptM ``Exists.intro #[some dom, some pred, some subVal, some innerPrf]
                  buildWit exPrf) (fuel - 1)
          else
            withLocalDeclD `_ex_x dom fun x => do
              let inst := (mkApp pred x).headBeta
              unpackExists inst extraFvs (fun innerPrf => do
                let exPrf ← mkAppOptM ``Exists.intro #[some dom, some pred, some x, some innerPrf]
                buildWit exPrf) (fuel - 1)
        else
          unpackAndTree localMods eu 16 fun bodyFvs conjPrf => do
            let allFvs := extraFvs ++ bodyFvs
            if allFvs.size < 2 then return false
            let exPrf ← buildWit conjPrf
            let falsePrf := (mkApp applied exPrf).headBeta
            let reduced ← reduceProofTerm localMods falsePrf allFvs
            for fv in allFvs do
              if !reduced.containsFVar fv then
                return true
            return false
      unpackExists neu #[] (fun e => pure e) 8
  catch _ =>
    return false

/-- T2-20261205R3-CRIT-2 + R3-MIN-1: Strict pure-math import ALLOWLIST matching PlumbCstGate/ExternalKernelCheck/compare_decls. -/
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

/-- Return `true` iff `ns` ends with `.eq_<digits>` (Lean 4 compiler-generated equational lemma). -/
def isEqNumAux (ns : String) : Bool :=
  match ns.splitOn ".eq_" with
  | [_, tail] => !tail.isEmpty && tail.all Char.isDigit
  | _ => false

/-- Return `true` iff `n` matches a CLI `--target` or `--witness` request (exact FQN, `PrimaryMod.<req>`, or suffix `.<req>`). -/
def matchesDeclQuery (primaryMod : Name) (queries : Array String) (n : Name) : Bool :=
  let ns := n.toString
  let uName := (privateToUserName n).toString
  let pm := primaryMod.toString
  queries.any fun q =>
    ns == q || uName == q || ns == s!"{pm}.{q}" || uName == s!"{pm}.{q}" ||
    ns.endsWith s!".{q}" || uName.endsWith s!".{q}"

/-- Collect concrete Nat literals (<= 100000) and their ±1 boundary neighbors from an Expr
    to seed bounded kernel-checked witness search (e.g., `n > 100` immediately tries `101`). -/
partial def collectSmallNatLits (e : Expr) (acc : Array Nat := #[]) (fuel : Nat := 128) : Array Nat :=
  if fuel == 0 || acc.size >= 16 then acc else
  match e with
  | .lit (.natVal n) =>
    if n <= 100000 then
      let o1 := if !acc.contains n && acc.size < 16 then acc.push n else acc
      let o2 := if !o1.contains (n + 1) && o1.size < 16 then o1.push (n + 1) else o1
      if n > 0 && !o2.contains (n - 1) && o2.size < 16 then o2.push (n - 1) else o2
    else acc
  | .app f a =>
    let a1 := collectSmallNatLits f acc (fuel - 1)
    collectSmallNatLits a a1 (fuel - 1)
  | .lam _ d b _ =>
    let a1 := collectSmallNatLits d acc (fuel - 1)
    collectSmallNatLits b a1 (fuel - 1)
  | .forallE _ d b _ =>
    let a1 := collectSmallNatLits d acc (fuel - 1)
    collectSmallNatLits b a1 (fuel - 1)
  | .mdata _ inner => collectSmallNatLits inner acc (fuel - 1)
  | _ => acc

/-- Verify that `pr` typechecks in Lean's own kernel (`Lean.Kernel.check`) and its type is
    kernel-definitionally equal to `expectedProp`. Zero `synthInstance`, zero soundness shortcuts. -/
def kernelCheckMatches (pr : Expr) (expectedProp : Expr) : MetaM (Option Expr) := do
  let env ← getEnv
  let lctx ← getLCtx
  match Lean.Kernel.check env lctx pr with
  | .ok ty =>
    match Lean.Kernel.isDefEq env lctx ty expectedProp with
    | .ok true => return some pr
    | _ => return none
  | .error _ => return none

/-- Construct a concrete `Decidable p` instance directly (no `synthInstance` needed under `loadExts := false`)
    for standard ground decidable propositions on `Nat`, `Int`, `Bool`, `String`, `Char`, `Not`, and `Ne`. -/
partial def buildDirectDecidable (prop : Expr) (fuel : Nat := 8) : MetaM (Option Expr) := do
  if fuel == 0 then return none
  let p := prop.consumeMData
  if p.isAppOfArity ``Nat.le 2 then
    return some (mkApp2 (mkConst ``Nat.decLe) p.appFn!.appArg! p.appArg!)
  if p.isAppOfArity ``Nat.lt 2 then
    return some (mkApp2 (mkConst ``Nat.decLt) p.appFn!.appArg! p.appArg!)
  if p.isAppOfArity ``Int.le 2 then
    return some (mkApp2 (mkConst ``Int.decLe) p.appFn!.appArg! p.appArg!)
  if p.isAppOfArity ``Int.lt 2 then
    return some (mkApp2 (mkConst ``Int.decLt) p.appFn!.appArg! p.appArg!)
  if p.isAppOfArity ``LE.le 4 then
    let args := p.getAppArgs
    let α := args[0]!.consumeMData
    if α.isConstOf ``Nat then return some (mkApp2 (mkConst ``Nat.decLe) args[2]! args[3]!)
    if α.isConstOf ``Int then return some (mkApp2 (mkConst ``Int.decLe) args[2]! args[3]!)
  if p.isAppOfArity ``GE.ge 4 then
    let args := p.getAppArgs
    let α := args[0]!.consumeMData
    if α.isConstOf ``Nat then return some (mkApp2 (mkConst ``Nat.decLe) args[3]! args[2]!)
    if α.isConstOf ``Int then return some (mkApp2 (mkConst ``Int.decLe) args[3]! args[2]!)
  if p.isAppOfArity ``LT.lt 4 then
    let args := p.getAppArgs
    let α := args[0]!.consumeMData
    if α.isConstOf ``Nat then return some (mkApp2 (mkConst ``Nat.decLt) args[2]! args[3]!)
    if α.isConstOf ``Int then return some (mkApp2 (mkConst ``Int.decLt) args[2]! args[3]!)
  if p.isAppOfArity ``GT.gt 4 then
    let args := p.getAppArgs
    let α := args[0]!.consumeMData
    if α.isConstOf ``Nat then return some (mkApp2 (mkConst ``Nat.decLt) args[3]! args[2]!)
    if α.isConstOf ``Int then return some (mkApp2 (mkConst ``Int.decLt) args[3]! args[2]!)
  if p.isAppOfArity ``Eq 3 then
    let args := p.getAppArgs
    let α := args[0]!.consumeMData
    if α.isConstOf ``Nat then return some (mkApp2 (mkConst ``Nat.decEq) args[1]! args[2]!)
    if α.isConstOf ``Int then return some (mkApp2 (mkConst ``Int.decEq) args[1]! args[2]!)
    if α.isConstOf ``Bool then return some (mkApp2 (mkConst ``Bool.decEq) args[1]! args[2]!)
    if α.isConstOf ``String then return some (mkApp2 (mkConst ``String.decEq) args[1]! args[2]!)
  if p.isAppOfArity ``Ne 3 then
    let args := p.getAppArgs
    let α := args[0]!.consumeMData
    let eqP := mkApp3 (mkConst ``Eq p.getAppFn.constLevels!) α args[1]! args[2]!
    if let some decEq ← buildDirectDecidable eqP (fuel - 1) then
      return some (mkApp2 (mkConst ``instDecidableNot) eqP decEq)
  if p.isAppOfArity ``Not 1 then
    let inner := p.appArg!.consumeMData
    if let some decInner ← buildDirectDecidable inner (fuel - 1) then
      return some (mkApp2 (mkConst ``instDecidableNot) inner decInner)
  return none

/-- Kernel-checked ground proposition prover for automatic non-vacuity witness synthesis.
    Works under `loadExts := false` (no `synthInstance`), NEVER uses `sorry` or unsafe axioms —
    every returned `Expr` is type-checked by `Lean.Kernel.check` + `Lean.Kernel.isDefEq`. -/
partial def tryProveGroundProp (prop : Expr) (fuel : Nat := 16) : MetaM (Option Expr) := do
  if fuel == 0 then return none
  let p := prop.consumeMData
  if p.hasFVar then return none
  if p.isConstOf ``True then
    return some (mkConst ``True.intro)
  if p.isConstOf ``False then
    return none
  if p.isAppOfArity `Fact 1 then
    let factP := p.appArg!
    if let some pPr ← tryProveGroundProp factP (fuel - 1) then
      if let some okPr ← kernelCheckMatches (mkApp2 (mkConst `Fact.mk) factP pPr) p then
        return some okPr
    return none
  if p.isAppOfArity ``And 2 then
    let lhs := p.appFn!.appArg!
    let rhs := p.appArg!
    if let some pl ← tryProveGroundProp lhs (fuel - 1) then
      if let some pr ← tryProveGroundProp rhs (fuel - 1) then
        return ← kernelCheckMatches (mkApp4 (mkConst ``And.intro) lhs rhs pl pr) p
    return none
  if p.isAppOfArity ``Or 2 then
    let lhs := p.appFn!.appArg!
    let rhs := p.appArg!
    if let some pl ← tryProveGroundProp lhs (fuel - 1) then
      return ← kernelCheckMatches (mkApp3 (mkConst ``Or.inl) lhs rhs pl) p
    if let some pr ← tryProveGroundProp rhs (fuel - 1) then
      return ← kernelCheckMatches (mkApp3 (mkConst ``Or.inr) lhs rhs pr) p
    return none
  if let .forallE bn dom body bi := p then
    if !body.hasLooseBVar 0 then
      if let some bPr ← tryProveGroundProp body (fuel - 1) then
        return ← kernelCheckMatches (.lam bn dom bPr bi) p
  let env ← getEnv
  let lctx ← getLCtx
  -- Equality by kernel reflexivity (`Eq.refl`)
  if p.isAppOfArity ``Eq 3 then
    let args := p.getAppArgs
    let lvls := p.getAppFn.constLevels!
    if let .ok true := Lean.Kernel.isDefEq env lctx args[1]! args[2]! then
      if let some okPr ← kernelCheckMatches (mkApp2 (mkConst ``Eq.refl lvls) args[0]! args[1]!) p then
        return some okPr
  -- Direct constructor disequality proofs (`List.cons ≠ List.nil`, `Option.some ≠ Option.none`, `Ne` / `Not Eq`)
  let tryCtorDisEq (tyExpr lhsExpr rhsExpr : Expr) : MetaM (Option Expr) := do
    let l := lhsExpr.consumeMData
    let r := rhsExpr.consumeMData
    if l.isAppOfArity ``List.cons 3 && r.isAppOfArity ``List.nil 1 then
      let la := l.getAppArgs
      let pr := mkApp3 (mkConst ``List.cons_ne_nil l.getAppFn.constLevels!) la[0]! la[1]! la[2]!
      if let some okPr ← kernelCheckMatches pr p then return some okPr
    if r.isAppOfArity ``List.cons 3 && l.isAppOfArity ``List.nil 1 then
      let ra := r.getAppArgs
      let lvls := r.getAppFn.constLevels!
      let pr0 := mkApp3 (mkConst ``List.cons_ne_nil lvls) ra[0]! ra[1]! ra[2]!
      let pr := mkApp4 (mkConst ``Ne.symm lvls) tyExpr r l pr0
      if let some okPr ← kernelCheckMatches pr p then return some okPr
    if l.isAppOfArity ``Option.some 2 && r.isAppOfArity ``Option.none 1 then
      let la := l.getAppArgs
      let pr := mkApp2 (mkConst ``Option.some_ne_none l.getAppFn.constLevels!) la[0]! la[1]!
      if let some okPr ← kernelCheckMatches pr p then return some okPr
    if r.isAppOfArity ``Option.some 2 && l.isAppOfArity ``Option.none 1 then
      let ra := r.getAppArgs
      let lvls := r.getAppFn.constLevels!
      let pr0 := mkApp2 (mkConst ``Option.some_ne_none lvls) ra[0]! ra[1]!
      let pr := mkApp4 (mkConst ``Ne.symm lvls) tyExpr r l pr0
      if let some okPr ← kernelCheckMatches pr p then return some okPr
    return none
  if p.isAppOfArity ``Ne 3 then
    let args := p.getAppArgs
    if let some okPr ← tryCtorDisEq args[0]! args[1]! args[2]! then
      return some okPr
  if p.isAppOfArity ``Not 1 then
    let inner := p.appArg!.consumeMData
    if inner.isAppOfArity ``Eq 3 then
      let args := inner.getAppArgs
      if let some okPr ← tryCtorDisEq args[0]! args[1]! args[2]! then
        return some okPr
  -- Direct `Decidable` proof (`of_decide_eq_true rfl`) checked by `Lean.Kernel.check`
  if let some decInst ← buildDirectDecidable p then
    let pr := mkApp3 (mkConst ``of_decide_eq_true) p decInst
      (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
    if let some okPr ← kernelCheckMatches pr p then
      return some okPr
  -- Fallback `synthInstance?` when extensions are present (skip on `Real` propositions which have no Decidable instance)
  if !p.getUsedConstants.contains `Real then
    try
      if let some decInst ← withBoundedHeartbeats 250000 (synthInstance? (mkApp (mkConst ``Decidable) p)) then
        let pr := mkApp3 (mkConst ``of_decide_eq_true) p decInst
          (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
        if let some okPr ← kernelCheckMatches pr p then
          return some okPr
    catch _ => pure ()
  -- Standard 0-arg / concrete Mathlib ground lemmas (pre-filtered by head constant for O(1) fast path!)
  if p.isAppOf `Nat.Prime then
    for lemmaName in #[`Nat.prime_two, `Nat.prime_three] do
      if env.contains lemmaName then
        if let some okPr ← kernelCheckMatches (mkConst lemmaName) p then
          return some okPr
  if (p.isAppOfArity ``LT.lt 4 || p.isAppOfArity ``GT.gt 4) && env.contains `Real.zero_lt_one then
    if let some okPr ← kernelCheckMatches (mkConst `Real.zero_lt_one) p then
      return some okPr
  -- Concrete `Real` ground facts (`1 ≠ 0`, `0 ≠ 1`, `0 ≤ 1`, `x ≤ x`) without `synthInstance`, pre-filtered by head!
  if p.getUsedConstants.contains `Real &&
     env.contains `Real && env.contains `Real.zero_lt_one && env.contains `Real.instPreorder &&
     env.contains `Real.instZero && env.contains `Real.instOne then
    let rTy := mkConst `Real
    let rZero := mkApp3 (mkConst ``OfNat.ofNat [Level.zero]) rTy (mkNatLit 0)
      (mkApp2 (mkConst `Zero.toOfNat0 [Level.zero]) rTy (mkConst `Real.instZero))
    let rOne := mkApp3 (mkConst ``OfNat.ofNat [Level.zero]) rTy (mkNatLit 1)
      (mkApp2 (mkConst `One.toOfNat1 [Level.zero]) rTy (mkConst `Real.instOne))
    let rPre := mkConst `Real.instPreorder
    let rZlt1 := mkConst `Real.zero_lt_one
    if p.isAppOfArity ``Ne 3 || p.isAppOfArity ``Not 1 then
      if env.contains `ne_of_gt then
        let pr := mkApp5 (mkConst `ne_of_gt [Level.zero]) rTy rPre rOne rZero rZlt1
        if let some okPr ← kernelCheckMatches pr p then return some okPr
      if env.contains `ne_of_lt then
        let pr := mkApp5 (mkConst `ne_of_lt [Level.zero]) rTy rPre rZero rOne rZlt1
        if let some okPr ← kernelCheckMatches pr p then return some okPr
    if p.isAppOfArity ``LE.le 4 || p.isAppOfArity ``GE.ge 4 then
      if env.contains `le_of_lt then
        let pr := mkApp5 (mkConst `le_of_lt [Level.zero]) rTy rPre rZero rOne rZlt1
        if let some okPr ← kernelCheckMatches pr p then return some okPr
      if env.contains `le_refl then
        let args := p.getAppArgs
        if args[0]!.consumeMData.isConstOf `Real then
          let pr := mkApp3 (mkConst `le_refl [Level.zero]) rTy rPre args[2]!
          if let some okPr ← kernelCheckMatches pr p then return some okPr
  return none

/-- Recursively construct a 100% kernel-checked trivial `PUnit` model for any algebraic/equational
    structure typeclass (`Group PUnit`, `CommGroup PUnit`, `Monoid PUnit`, `Ring PUnit`, `CommRing PUnit`,
    `AddGroup PUnit`, `Semiring PUnit`, etc.) without `synthInstance`. Fails closed on any structure
    requiring non-triviality (e.g., `Field`, `Nontrivial`, `0 ≠ 1`) because `Lean.Kernel.check` rejects it. -/
partial def buildTrivialPUnitStruct (ty : Expr) (fuel : Nat := 12) : MetaM (Option Expr) := do
  if fuel == 0 then return none
  let w := (← try withBoundedHeartbeats 1500000 (withTransparency .default (whnf ty)) catch _ => pure ty).consumeMData
  -- Base case: `PUnit.{u}` (or function returning `PUnit.{u}`)
  if w.isConstOf ``PUnit then
    return some (mkConst ``PUnit.unit w.constLevels!)
  if w.isConstOf ``Unit then
    return some (mkConst ``Unit.unit)
  if w.isForall then
    return ← forallTelescope w fun xs body => do
      let bw := (← try withBoundedHeartbeats 1000000 (withTransparency .default (whnf body)) catch _ => pure body).consumeMData
      let innerOpt? : Option Expr ←
        if bw.isConstOf ``PUnit then
          pure (some (mkConst ``PUnit.unit bw.constLevels!))
        else if bw.isConstOf ``Unit then
          pure (some (mkConst ``Unit.unit))
        else if bw.isAppOfArity ``Eq 3 then
          let eqArgs := bw.getAppArgs
          let eqTy := (← try withBoundedHeartbeats 500000 (withTransparency .default (whnf eqArgs[0]!)) catch _ => pure eqArgs[0]!).consumeMData
          if eqTy.isConstOf ``PUnit || eqTy.isConstOf ``Unit then
            let lvls := bw.getAppFn.constLevels!
            pure (some (mkApp2 (mkConst ``Eq.refl lvls) eqArgs[0]! eqArgs[1]!))
          else
            pure none
        else
          buildTrivialPUnitStruct bw (fuel - 1)
      match innerOpt? with
      | some inner =>
        let lam ← mkLambdaFVars xs inner
        kernelCheckMatches lam ty
      | none => return none
  -- Structure case: single-constructor inductive whose parameters include `PUnit` / `Unit`
  let fn := w.getAppFn
  if !fn.isConst then return none
  let indName := fn.constName!
  let lvls := fn.constLevels!
  let args := w.getAppArgs
  if !args.any (fun a => let ac := a.consumeMData; ac.isConstOf ``PUnit || ac.isConstOf ``Unit) then
    return none
  let env ← getEnv
  let some (.inductInfo indVal) := env.find? indName | return none
  if indVal.ctors.length != 1 then return none
  let ctorName := indVal.ctors[0]!
  let some (.ctorInfo ctorVal) := env.find? ctorName | return none
  if args.size < indVal.numParams then return none
  let params := args.extract 0 indVal.numParams
  let ctorApplied := mkAppN (mkConst ctorName lvls) params
  let ctorTy ← try withBoundedHeartbeats 1500000 (inferType ctorApplied) catch _ => return none
  let rec fillFields (curFn : Expr) (curTy : Expr) (remFields : Nat) : MetaM (Option Expr) := do
    if remFields == 0 then
      return ← kernelCheckMatches curFn ty
    let ct := (← try withBoundedHeartbeats 1000000 (withTransparency .default (whnf curTy)) catch _ => pure curTy).consumeMData
    match ct with
    | .forallE _ dom body _ =>
      let some fVal ← buildTrivialPUnitStruct dom (fuel - 1) | return none
      fillFields (mkApp curFn fVal) (body.instantiate1 fVal) (remFields - 1)
    | _ => return none
  fillFields ctorApplied ctorTy ctorVal.numFields

/-- Build small candidate witness terms for a binder type `ty` (works under `loadExts := false`).
    Supports `Prop`, `Type u`, `Nat`, `Int`, `Bool`, `Unit`, `String`, `Fin`, `Real`,
    recursive containers `List`, `Option`, `Array`, `Prod`, `Sum`, and trivial `PUnit` algebraic structures. -/
partial def candidateWitnessTerms (ty : Expr) (extraNats : Array Nat) (fuel : Nat := 3) : MetaM (Array Expr) := do
  if fuel == 0 then return #[]
  let w := (← try withBoundedHeartbeats 2000000 (withTransparency .default (whnf ty)) catch _ => pure ty).consumeMData
  if let .sort lvl := w then
    if lvl.isZero then
      return #[mkConst ``True, mkConst ``False]
    else
      return #[mkConst ``PUnit [lvl]]
  if w.isConstOf ``PUnit then
    return #[mkConst ``PUnit.unit w.constLevels!]
  if w.isConstOf ``Unit then
    return #[mkConst ``Unit.unit]
  if w.isConstOf ``Nat then
    let mut vals : Array Nat := #[0, 1, 2, 3, 5]
    for en in extraNats do
      if !vals.contains en then vals := vals.push en
    return vals.map mkNatLit
  if w.isConstOf ``Int then
    let mut out : Array Expr := #[
      mkApp (mkConst ``Int.ofNat) (mkNatLit 0),
      mkApp (mkConst ``Int.ofNat) (mkNatLit 1),
      mkApp (mkConst ``Int.ofNat) (mkNatLit 2),
      mkApp (mkConst ``Int.negSucc) (mkNatLit 0),
      mkApp (mkConst ``Int.negSucc) (mkNatLit 1)
    ]
    for en in extraNats do
      if en > 2 then
        out := out.push (mkApp (mkConst ``Int.ofNat) (mkNatLit en))
        out := out.push (mkApp (mkConst ``Int.negSucc) (mkNatLit en))
    return out
  if w.isConstOf ``Bool then
    return #[mkConst ``Bool.true, mkConst ``Bool.false]
  if w.isConstOf ``Unit || w.isConstOf ``PUnit then
    return #[mkConst ``Unit.unit]
  if w.isConstOf ``String then
    return #[mkStrLit "", mkStrLit "a"]
  if w.isAppOfArity ``List 1 then
    let lvls := w.getAppFn.constLevels!
    let α := w.appArg!
    let nilE := mkApp (mkConst ``List.nil lvls) α
    let mut out : Array Expr := #[nilE]
    let elemCands ← candidateWitnessTerms α extraNats (fuel - 1)
    if let some a0 := elemCands[0]? then
      let oneE := mkApp3 (mkConst ``List.cons lvls) α a0 nilE
      out := out.push oneE
      if let some a1 := elemCands[1]? then
        out := out.push (mkApp3 (mkConst ``List.cons lvls) α a1 oneE)
    return out
  if w.isAppOfArity ``Option 1 then
    let lvls := w.getAppFn.constLevels!
    let α := w.appArg!
    let noneE := mkApp (mkConst ``Option.none lvls) α
    let mut out : Array Expr := #[noneE]
    let elemCands ← candidateWitnessTerms α extraNats (fuel - 1)
    if let some a0 := elemCands[0]? then
      out := out.push (mkApp2 (mkConst ``Option.some lvls) α a0)
    return out
  if w.isAppOfArity ``Array 1 then
    let lvls := w.getAppFn.constLevels!
    let α := w.appArg!
    let nilL := mkApp (mkConst ``List.nil lvls) α
    let mut out : Array Expr := #[mkApp2 (mkConst ``Array.mk lvls) α nilL]
    let elemCands ← candidateWitnessTerms α extraNats (fuel - 1)
    if let some a0 := elemCands[0]? then
      let oneL := mkApp3 (mkConst ``List.cons lvls) α a0 nilL
      out := out.push (mkApp2 (mkConst ``Array.mk lvls) α oneL)
    return out
  if w.isAppOfArity ``Prod 2 then
    let lvls := w.getAppFn.constLevels!
    let args := w.getAppArgs
    let aCands ← candidateWitnessTerms args[0]! extraNats (fuel - 1)
    let bCands ← candidateWitnessTerms args[1]! extraNats (fuel - 1)
    let mut out : Array Expr := #[]
    if let (some a0, some b0) := (aCands[0]?, bCands[0]?) then
      out := out.push (mkApp4 (mkConst ``Prod.mk lvls) args[0]! args[1]! a0 b0)
    return out
  if w.isAppOfArity ``Sum 2 then
    let lvls := w.getAppFn.constLevels!
    let args := w.getAppArgs
    let aCands ← candidateWitnessTerms args[0]! extraNats (fuel - 1)
    let bCands ← candidateWitnessTerms args[1]! extraNats (fuel - 1)
    let mut out : Array Expr := #[]
    if let some a0 := aCands[0]? then
      out := out.push (mkApp3 (mkConst ``Sum.inl lvls) args[0]! args[1]! a0)
    if let some b0 := bCands[0]? then
      out := out.push (mkApp3 (mkConst ``Sum.inr lvls) args[0]! args[1]! b0)
    return out
  if w.isAppOf ``Fin && w.getAppNumArgs >= 1 then
    let nW ← try withBoundedHeartbeats 1000000 (withTransparency .default (whnf w.getAppArgs[0]!)) catch _ => pure w.getAppArgs[0]!
    if let .lit (.natVal m) := nW.consumeMData then
      if m > 0 && m <= 256 then
        let ks : Array Nat := if m == 1 then #[0] else if m == 2 then #[0, 1] else #[0, 1, m - 1]
        let mut out : Array Expr := #[]
        for k in ks do
          let ltProp := mkApp4 (mkConst ``LT.lt [Level.zero]) (mkConst ``Nat) (mkConst ``instLTNat) (mkNatLit k) (mkNatLit m)
          let ltDec := mkApp2 (mkConst ``Nat.decLt) (mkNatLit k) (mkNatLit m)
          let pf := mkApp3 (mkConst ``of_decide_eq_true) ltProp ltDec
            (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
          out := out.push (mkApp3 (mkConst ``Fin.mk) (mkNatLit m) (mkNatLit k) pf)
        return out
  let env ← getEnv
  if w.isConstOf `Real && env.contains `Real.instZero && env.contains `Real.instOne then
    let rTy := mkConst `Real
    let rOne := mkApp3 (mkConst ``OfNat.ofNat [Level.zero]) rTy (mkNatLit 1)
      (mkApp2 (mkConst `One.toOfNat1 [Level.zero]) rTy (mkConst `Real.instOne))
    let rZero := mkApp3 (mkConst ``OfNat.ofNat [Level.zero]) rTy (mkNatLit 0)
      (mkApp2 (mkConst `Zero.toOfNat0 [Level.zero]) rTy (mkConst `Real.instZero))
    return #[rOne, rZero]
  if let some punitStruct ← buildTrivialPUnitStruct w 10 then
    return #[punitStruct]
  return #[]

/-- Bounded, 100% Lean-kernel-checked automatic non-vacuity witness discharger.
    Recursively splits `And` / `Or` / `Exists` obligations (up to depth 8), instantiates canonical
    values, constructs an explicit proof term of `ob`, and validates every step with `Lean.Kernel.check`. -/
partial def tryAutoDischargeNvObligation (ob : Expr) (extraNats : Array Nat) (depth : Nat := 8) (budgetRef : IO.Ref Nat) : MetaM (Option Expr) := do
  let rem ← budgetRef.get
  if rem == 0 then return none
  let e := ob.consumeMData
  if e.isAppOfArity ``And 2 && depth > 0 then
    let lhs := e.appFn!.appArg!
    let rhs := e.appArg!
    if let some pl ← tryAutoDischargeNvObligation lhs extraNats (depth - 1) budgetRef then
      if let some pr ← tryAutoDischargeNvObligation rhs extraNats (depth - 1) budgetRef then
        return ← kernelCheckMatches (mkApp4 (mkConst ``And.intro) lhs rhs pl pr) e
    return none
  if e.isAppOfArity ``Or 2 && depth > 0 then
    let lhs := e.appFn!.appArg!
    let rhs := e.appArg!
    if let some pl ← tryAutoDischargeNvObligation lhs extraNats (depth - 1) budgetRef then
      if let some ok ← kernelCheckMatches (mkApp3 (mkConst ``Or.inl) lhs rhs pl) e then
        return some ok
    if let some pr ← tryAutoDischargeNvObligation rhs extraNats (depth - 1) budgetRef then
      if let some ok ← kernelCheckMatches (mkApp3 (mkConst ``Or.inr) lhs rhs pr) e then
        return some ok
    return none
  if e.isAppOfArity ``Exists 2 && depth > 0 then
    let lvls := e.getAppFn.constLevels!
    let dom := e.getAppArgs[0]!
    let pred := e.getAppArgs[1]!
    let domC := dom.consumeMData
    if domC.isAppOfArity `Fact 1 then
      let factP := domC.appArg!
      if let some pPr ← tryAutoDischargeNvObligation factP extraNats (depth - 1) budgetRef then
        let factWit := mkApp2 (mkConst `Fact.mk) factP pPr
        let bodyInst := (mkApp pred factWit).headBeta
        if let some innerPr ← tryAutoDischargeNvObligation bodyInst extraNats (depth - 1) budgetRef then
          let pr := mkApp4 (mkConst ``Exists.intro lvls) dom pred factWit innerPr
          if let some okPr ← kernelCheckMatches pr e then
            return some okPr
      return none
    let cands ← candidateWitnessTerms dom extraNats
    for c in cands do
      let remCur ← budgetRef.get
      if remCur == 0 then return none
      let bodyInst := (mkApp pred c).headBeta
      if let some innerPr ← tryAutoDischargeNvObligation bodyInst extraNats (depth - 1) budgetRef then
        let pr := mkApp4 (mkConst ``Exists.intro lvls) dom pred c innerPr
        if let some okPr ← kernelCheckMatches pr e then
          return some okPr
    return none
  else
    let remCur ← budgetRef.get
    if remCur == 0 then return none
    budgetRef.set (remCur - 1)
    tryProveGroundProp e

def runAutoNvDischarge (ob : Expr) : MetaM Bool := do
  try
    let extraNats := collectSmallNatLits ob
    let budgetRef ← IO.mkRef 64
    if let some pr ← withBoundedHeartbeats 4000000 (tryAutoDischargeNvObligation ob extraNats 8 budgetRef) then
      return (← kernelCheckMatches pr ob).isSome
    return false
  catch _ => return false

def runInspect (modNames : List Name) (targetQueries : Array String := #[]) (witnessQueries : Array String := #[])
    (allowFullMathlib : Bool := false) (allowLocalNotation : Bool := false) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let imports := modNames.toArray.map (fun m => { module := m : Import })
  let env ← importModules imports {} (trustLevel := 0)
  let localMods := modNames.toArray
  let primaryMod := modNames.headD .anonymous
  let scopedMode := !targetQueries.isEmpty

  -- CRITICAL-2 + Wave 1 CRITICAL-1 (Round-2): Inspect raw `.olean` `ModuleData.entries` per local module directly
  -- with ZERO initializer execution! Catches forbidden compiler/elab extensions AND extracts the exact ground-truth
  -- `Lean.Meta.Match.Extension.extension` compiler-matcher `NameSet`!
  let forbiddenExtSubstrs : List String := [
    "implementedByAttr",
    "CSimp.ext",
    "externAttr",
    "exportAttr",
    "regularInitAttr",
    "builtinInitAttr",
    "appUnexpanderAttribute",
    "delabAttribute",
    "formatterAttribute",
    "parenthesizerAttribute",
    "commandElabAttribute",
    "termElabAttribute",
    "tacticElabAttribute",
    "doElemElabAttribute",
    "macroAttribute",
    "parserExtension",
    "scopedMacros",
    "simproc",
    "Simproc",
    "simprocExtension",
    "dsimproc",
    "DSimproc",
    "seval"
  ]
  let matchExtName := Lean.Meta.Match.Extension.extension.name
  let mut verifiedLocalMatchers : NameMap Lean.Meta.Match.MatcherInfo := {}
  let mut oleanExtViolations : Array Json := #[]
  for m in localMods do
    let oleanPath ← findOLean m
    let (md, _) ← readModuleData oleanPath
    for imp in md.imports do
      let impOk := localMods.contains imp.module ||
        (if allowFullMathlib then isAllowedAirgappedMathImport imp.module else isAllowedPureMathImport imp.module)
      if !impOk then
        oleanExtViolations := oleanExtViolations.push <| Json.mkObj [
          ("name", Json.str m.toString),
          ("forbidden_import", Json.str imp.module.toString),
          ("module", Json.str m.toString)
        ]
    for (extName, ents) in md.entries do
      if extName == matchExtName then
        for (mn, mi) in extractMatchExtEntries ents do
          verifiedLocalMatchers := verifiedLocalMatchers.insert mn mi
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
          oleanExtViolations := oleanExtViolations.push <| Json.mkObj [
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
          oleanExtViolations := oleanExtViolations.push <| Json.mkObj [
            ("name", Json.str m.toString),
            ("forbidden_attribute", Json.str extStr),
            ("entry_count", toJson ents.size),
            ("module", Json.str m.toString)
          ]
  gVerifiedLocalMatchersRef.set verifiedLocalMatchers

  let isCompilerGeneratedAux (n : Name) : Bool :=
    let ns := n.toString
    let isCtorOrIndAux :=
      (ns.endsWith ".inj" || ns.endsWith ".injEq" || ns.endsWith ".sizeOf_spec") &&
      (match env.find? n.getPrefix with
       | some (.ctorInfo _) | some (.inductInfo _) => true
       | _ => false)
    (privateToUserName n).isInternal ||
    isCtorOrIndAux ||
    (verifiedLocalMatchers.find? n).isSome ||
    (ns.splitOn "._proof_").length > 1 ||
    (ns.splitOn "._simp_").length > 1 ||
    (ns.splitOn "._cstage").length > 1 ||
    (ns.splitOn "._closed").length > 1 ||
    ns.endsWith ".eq_def" ||
    isEqNumAux ns ||
    ns.endsWith ".noConfusion" ||
    ns.endsWith ".noConfusionType" ||
    ns.endsWith ".casesOn" ||
    ns.endsWith ".recOn" ||
    ns.endsWith ".brecOn" ||
    ns.endsWith ".binductionOn" ||
    ns.endsWith ".below" ||
    ns.endsWith ".ibelow" ||
    ns.endsWith ".ctorIdx" ||
    ns.endsWith "._unsafe_rec"

  let isUserDecl (n : Name) : Bool :=
    !isCompilerGeneratedAux n

  let metaAction : MetaM Json := do
    let mut metaViolations : Array Json := oleanExtViolations
    let mut declEntries : List (String × Json) := []
    let mut modThms : Array (Name × Expr) := #[]

    let mut localDecls : Array (Name × ConstantInfo) := #[]
    for idx in [:env.header.moduleNames.size] do
      let m := env.header.moduleNames[idx]!
      if localMods.contains m then
        for c in env.header.moduleData[idx]!.constNames do
          if let some ci := env.find? c then
            localDecls := localDecls.push (c, ci)
    for (c, ci) in env.constants.map₂.toList do
      if isLocalConst localMods env c then
        localDecls := localDecls.push (c, ci)

    -- Pass v27 S1-FP-1: Precompute constants referenced by any non-`_unsafe_rec` local decl so compiler-synthesized
    -- Lean 4.35 structural-recursion runtime stubs (`<fn>._unsafe_rec`) can ONLY be exempted when completely unreachable
    -- from all theorems and safe definitions and paired with a total `.defnInfo` parent!
    let isNotationAuxName (nm : Name) : Bool :=
      let ns := nm.toString
      let last := match nm with | .str _ s => s | _ => ""
      (ns.splitOn "___macroRules_").length > 1 ||
      (ns.splitOn "___unexpand_").length > 1 ||
      last.startsWith "term"
    let mut nonUnsafeRecUsed : NameSet := {}
    let mut nonNotationUsed : NameSet := {}
    for (c, ci) in localDecls do
      if !c.toString.endsWith "._unsafe_rec" then
        for u in ci.type.getUsedConstants do
          nonUnsafeRecUsed := nonUnsafeRecUsed.insert u
        if let some v := ci.value? then
          for u in v.getUsedConstants do
            nonUnsafeRecUsed := nonUnsafeRecUsed.insert u
        if !isNotationAuxName c then
          for u in ci.type.getUsedConstants do
            nonNotationUsed := nonNotationUsed.insert u
          if let some v := ci.value? then
            for u in v.getUsedConstants do
              nonNotationUsed := nonNotationUsed.insert u

    for (n, ci) in localDecls do
      if isLocalConst localMods env n then
        -- Recursive unfolded IO / meta + kernel-level `opaque` + compiler-override attribute check across ALL compiled local modules!
        let isOpaque := match ci with | .opaqueInfo _ => true | _ => false
        let implBy := Lean.Compiler.getImplementedBy? env n
        let hasCsimp := Lean.Compiler.hasCSimpAttribute env n
        let isExt := Lean.isExtern env n
        let expName? := Lean.getExportNameFor? env n
        let hasInit := Lean.hasInitAttr env n || Lean.isIOUnitInitFn env n
        let mut forbiddenAttrs : Array String := #[]
        if let some targetImpl := implBy then
          forbiddenAttrs := forbiddenAttrs.push s!"implemented_by:{targetImpl}"
        if hasCsimp then
          forbiddenAttrs := forbiddenAttrs.push "csimp"
        if isExt then
          forbiddenAttrs := forbiddenAttrs.push "extern"
        if let some exn := expName? then
          forbiddenAttrs := forbiddenAttrs.push s!"export:{exn}"
        if hasInit then
          forbiddenAttrs := forbiddenAttrs.push "init"
        -- Pass v27 S1-FP-1: Lean 4.35 structural recursion synthesizes runtime-codegen `<fn>._unsafe_rec` with
        -- `DefinitionSafety.partial` for total `.defnInfo`s; exempt `ci.isPartial` ONLY when parent is a safe `.defnInfo`
        -- with no compiler-override attrs and `<fn>._unsafe_rec` is unreachable from all non-`_unsafe_rec` local decls!
        let isCompilerUnsafeRec :=
          match n with
          | .str parent "_unsafe_rec" =>
            if !ci.isPartial || ci.isUnsafe || isOpaque || !forbiddenAttrs.isEmpty then false
            else if nonUnsafeRecUsed.contains n then false
            else match env.find? parent with
              | some (.defnInfo pdi) =>
                pdi.safety == .safe &&
                (Lean.Compiler.getImplementedBy? env parent).isNone &&
                !Lean.Compiler.hasCSimpAttribute env parent &&
                !Lean.isExtern env parent
              | _ => false
          | _ => false
        -- T2-20261205-CRIT-3: NEVER bypass `collectMetaOrIORoots` via suffix heuristics (`isCompilerIndAux`)!
        -- `collectMetaOrIORoots` uses O(|DAG|) `getUsedConstants`, so checking ALL local declarations
        -- unconditionally has zero FP on real compiler auxiliaries while defeating `.inj`/`.injEq`/`.noConfusion` spoofs!
        let typeHits ← collectMetaOrIORoots localMods ci.type
        let valHits ← match ci.value? with
          | some v => collectMetaOrIORoots localMods v
          | none => pure #[]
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
        if isUserDecl n then
          if let .thmInfo tv := ci then
            modThms := modThms.push (n, tv.type)

    let mut localDefaults : Array Name := #[]
    for (c, _) in localDecls do
      if c.toString.endsWith "._default" then
        localDefaults := localDefaults.push c

    let hashCacheRef ← IO.mkRef ({} : Std.HashMap Name String)
    let mut emittedNames : NameSet := {}
    let mut extraWitnessNames : Array Name := #[]
    let mut allDeclHashes : List (String × Json) := []

    let buildLightweightEntry (n : Name) (ci : ConstantInfo) : MetaM Json := do
      let axs ← collectAxioms n
      let ppTy ← withOptions (fun o => o.setBool `pp.all true) do
        let fmt ← ppExpr ci.type
        pure fmt.pretty
      let canSha ← canonicalHashCached env hashCacheRef ci
      let (localDeps, closureSha, closureExhausted) ← transitiveClosureHashCached localMods env localDefaults hashCacheRef ci
      let isPropDecl ← try isProp ci.type catch _ => pure false
      return Json.mkObj [
        ("kind", Json.str (kindOf ci)),
        ("is_prop", Json.bool isPropDecl),
        ("is_private", Json.bool (isPrivateName n)),
        ("level_params", Json.arr (ci.levelParams.toArray.map (fun l => Json.str l.toString))),
        ("pp_type", Json.str ppTy),
        ("canonical_sha256", Json.str canSha),
        ("local_type_deps", Json.arr (localDeps.map (fun d => Json.str d.toString))),
        ("transitive_closure_sha256", Json.str closureSha),
        ("closure_fuel_exceeded", Json.bool closureExhausted),
        ("axioms", Json.arr (axs.map (fun a => Json.str a.toString))),
        ("junk_div_by_zero", Json.bool false),
        ("non_vacuity", Json.mkObj []),
        ("necessity_audit", Json.mkObj [])
      ]

    for (n, ci) in localDecls do
      -- T2-20261205-CRIT-2: NEVER exclude `.axiomInfo` via `isUserDecl` or `--target`!
      let isAxiomDecl := match ci with | .axiomInfo _ => true | _ => false
      let isTargetMatch := scopedMode && matchesDeclQuery primaryMod targetQueries n
      let isWitnessMatch := scopedMode && matchesDeclQuery primaryMod witnessQueries n
      let runHeavyAudit := if scopedMode then isTargetMatch else isUserDecl n
      let shouldEmit := isAxiomDecl || runHeavyAudit || isWitnessMatch
      if isLocalConst localMods env n && (isAxiomDecl || isUserDecl n || shouldEmit) then
        let canShaQuick ← canonicalHashCached env hashCacheRef ci
        allDeclHashes := (n.toString, Json.str canShaQuick) :: allDeclHashes
      if isLocalConst localMods env n && shouldEmit then
        emittedNames := emittedNames.insert n
        if !runHeavyAudit then
          let entry ← buildLightweightEntry n ci
          declEntries := (n.toString, entry) :: declEntries
        else
          let axs ← collectAxioms n
          let ppTy ← withOptions (fun o => o.setBool `pp.all true) do
            let fmt ← ppExpr ci.type
            pure fmt.pretty
          let canSha ← canonicalHashCached env hashCacheRef ci
          let (localDeps, closureSha, closureExhausted) ← transitiveClosureHashCached localMods env localDefaults hashCacheRef ci

          let mut nvObj := Json.mkObj []
          let mut necObj := Json.mkObj []
          let isPropDecl ← try isProp ci.type catch _ => pure true
          let isThmOrPropProof := (match ci with | .thmInfo _ => true | _ => false) || isPropDecl
          if isThmOrPropProof then
            let mut vacFlags ← scanVacuityFlags localMods ci.type
            if !vacFlags.contains "tautological_disjunction_hides_vacuous_branch" then
              if ← hasUnusedDisjunctInOrProof localMods ci then
                vacFlags := vacFlags.push "tautological_disjunction_hides_vacuous_branch"
            if !vacFlags.contains "contradictory_impossibility_refutation" then
              if ← hasUnusedConjunctInNegExistsProof localMods ci then
                vacFlags := vacFlags.push "contradictory_impossibility_refutation"
            let needWit ← needsNvWitnessWithBranches localMods ci.type
            let mut matchedWits : Array String := #[]
            let mut obStr := "True"
            let mut autoDischarged := false
            if needWit then
              let ob ← nvObligationWithBranches localMods ci.type
              let obSimp ← simplifyNvObligation ob
              obStr ← try
                  let fmt ← ppExpr obSimp
                  pure fmt.pretty
                catch _ => pure (exprMerkleHash obSimp)
              let ob0 := ob.consumeMData
              let obS0 := obSimp.consumeMData
              let obNeedsEx := ob0.isAppOf ``Exists
              let obSNeedsEx := obS0.isAppOf ``Exists
              let obSNeedsAnd := obS0.isAppOf ``And
              for (wn, wty) in modThms do
                if wn != n then
                  let w0 := wty.consumeMData
                  let wIsLocalApp := match w0.getAppFn with | .const c _ => isLocalConst localMods env c | _ => false
                  -- Fast structural head filter avoids O(T^2) 25M-heartbeat `isDefEq` across unrelated ∀-theorems!
                  let tryOb := !obNeedsEx || w0.isAppOf ``Exists || wIsLocalApp
                  let tryObS := (!obSNeedsEx && !obSNeedsAnd) || (obSNeedsEx && w0.isAppOf ``Exists) || (obSNeedsAnd && w0.isAppOf ``And) || wIsLocalApp
                  let eqv1 ← if !tryOb then pure false else
                    try withBoundedHeartbeats 3000000 (withTransparency .default (withNewMCtxDepth (isDefEq wty ob))) catch _ => pure false
                  let eqv2 ← if eqv1 then pure true else if !tryObS then pure false else
                    try withBoundedHeartbeats 3000000 (withTransparency .default (withNewMCtxDepth (isDefEq wty obSimp))) catch _ => pure false
                  if eqv2 then
                    matchedWits := matchedWits.push wn.toString
                    extraWitnessNames := extraWitnessNames.push wn
              if matchedWits.isEmpty && vacFlags.isEmpty then
                if ← runAutoNvDischarge obSimp then
                  autoDischarged := true
                  matchedWits := matchedWits.push "<auto_kernel_witness>"
            nvObj := Json.mkObj [
              ("needs_witness", Json.bool needWit),
              ("auto_witness_discharged", Json.bool autoDischarged),
              ("obligation_repr", Json.str obStr),
              ("vacuous_pattern_flags", Json.arr (vacFlags.map Json.str)),
              ("matched_witnesses", Json.arr (matchedWits.map Json.str))
            ]
            let (nHyps, unusedHyps, hazards, hypWitMatches) ← auditNecessityAndShape localMods ci modThms
            necObj := Json.mkObj [
              ("num_hypotheses", toJson nHyps),
              ("unused_hypotheses", Json.arr (unusedHyps.map (fun u => toJson u))),
              ("shape_hazards", Json.arr (hazards.map Json.str)),
              ("hypothesis_witness_matches", Json.arr hypWitMatches)
            ]

          let hasDiv0Ty ← hasJunkDivByZero localMods ci.type 1000 100000
          let hasDiv0Val ← if hasDiv0Ty then pure false else match ci.value? with
            | some v => hasJunkDivByZero localMods v 32 4096
            | none => pure false
          let hasDiv0 := hasDiv0Ty || hasDiv0Val

          let entry := Json.mkObj [
            ("kind", Json.str (kindOf ci)),
            ("is_prop", Json.bool isPropDecl),
            ("is_private", Json.bool (isPrivateName n)),
            ("level_params", Json.arr (ci.levelParams.toArray.map (fun l => Json.str l.toString))),
            ("pp_type", Json.str ppTy),
            ("canonical_sha256", Json.str canSha),
            ("local_type_deps", Json.arr (localDeps.map (fun d => Json.str d.toString))),
            ("transitive_closure_sha256", Json.str closureSha),
            ("closure_fuel_exceeded", Json.bool closureExhausted),
            ("axioms", Json.arr (axs.map (fun a => Json.str a.toString))),
            ("junk_div_by_zero", Json.bool hasDiv0),
            ("non_vacuity", nvObj),
            ("necessity_audit", necObj)
          ]
          declEntries := (n.toString, entry) :: declEntries

    -- Ensure any auto-matched witness theorem (when `needWit == true`) has lightweight axiom metadata emitted!
    for wn in extraWitnessNames do
      if !emittedNames.contains wn then
        if let some wci := env.find? wn then
          emittedNames := emittedNames.insert wn
          let entry ← buildLightweightEntry wn wci
          declEntries := (wn.toString, entry) :: declEntries

    return Json.mkObj [
      ("modules", Json.arr (localMods.map (fun m => Json.str m.toString))),
      ("meta_code_violations", Json.arr metaViolations),
      ("declaration_canonical_sha256", Json.mkObj allDeclHashes),
      ("declarations", Json.mkObj declEntries)
    ]

  let (jsonOut, _) ← metaAction.run' |>.toIO
    { fileName := "<PlumbInspect>", fileMap := default, maxHeartbeats := 1000000000 }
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
    IO.eprintln "usage: PlumbInspect.lean [--target <DeclFQN>]... [--witness <DeclFQN>]... [--allow-full-mathlib] [--allow-local-notation] <PrimaryModule> [<HelperModule> ...]"
    return 2
  runInspect modNames targets witnesses allowFullMathlib allowLocalNotation
