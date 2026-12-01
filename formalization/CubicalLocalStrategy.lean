import CubicalLocalNormalization

namespace NatCubical.DependentVectors

open SimpleFunctions (ReductionPath)

abbrev LocalContextReduct (term : LocalTerm Γ d ctx family) :=
  { next : LocalTerm Γ d ctx family // LocalContextStep term next }

private def candidatePredecessor : NatIndex Γ d → Option (NatIndex Γ d)
  | @SimpleFunctions.Term.natOp arity _ _ _ _ args =>
    if positive : 0 < arity then some (args ⟨0, positive⟩) else none
  | _ => none

private def replicateReduct (length : NatIndex Γ d) (value : LocalTerm Γ d ctx (.base .nat)) :
    Option (LocalContextReduct (.replicate length value)) :=
  letI : DecidableEq (NatIndex Γ d) := SimpleFunctions.termDecidableEq
  if atZero : natZero = length then
    some ⟨.inherited (.nilOf length atZero), .replicateZero length atZero value⟩
  else
    match candidatePredecessor length with
    | none => none
    | some before =>
      if atSucc : natSucc before = length then
        some (atSucc ▸ (⟨.cons value (.replicate before value), .replicateSucc before value⟩ :
          LocalContextReduct (.replicate (natSucc before) value)))
      else none

private def appReduct (function : LocalTerm Γ d ctx (.piNat family)) (index : NatIndex Γ d)
    (cut : family.instantiate index = result) : Option (LocalContextReduct (.appOf function index cut)) :=
  match function with
  | .lamOf body extension =>
    some ⟨((body.castContext extension.symm).headCut index).castFamily cut, .beta body extension index cut⟩
  | _ => none

private theorem natSucc_inj {left right : NatIndex Γ d} (same : natSucc left = natSucc right) :
    left = right := by
  have ⟨_, _, args⟩ := SimpleFunctions.Term.natOp.inj same
  exact congrFun (eq_of_heq args) (0 : Fin 1)

private def headReduct (length : NatIndex Γ d) :
    (value : LocalTerm Γ d ctx family) → (fits : family = .vec (natSucc length)) →
    Option (LocalContextReduct (.head (value.castFamily fits)))
  | .cons first rest, fits => some (by
    have indices := natSucc_inj (Family.vec.inj fits)
    subst length
    exact ⟨first, .headCons first rest⟩)
  | _, _ => none

private def tailReduct (length : NatIndex Γ d) :
    (value : LocalTerm Γ d ctx family) → (fits : family = .vec (natSucc length)) →
    Option (LocalContextReduct (.tail (value.castFamily fits)))
  | .cons first rest, fits => some (by
    have indices := natSucc_inj (Family.vec.inj fits)
    subst length
    exact ⟨rest, .tailCons first rest⟩)
  | _, _ => none

/-- Find a typed contextual contraction of a local term. Principal
    rules take precedence, and a cons searches its first item first. -/
def nextLocalContextStep : (term : LocalTerm Γ d ctx family) → Option (LocalContextReduct term)
  | .inherited term =>
    (nextContextStep term).map fun found => ⟨.inherited found.val, .inherited found.property⟩
  | .var _ => none
  | .replicate length value => (replicateReduct length value).orElse fun _ =>
    (nextLocalContextStep value).map fun found => ⟨.replicate length found.val, .replicate length found.property⟩
  | .cons first rest =>
    ((nextLocalContextStep first).map fun found => ⟨.cons found.val rest, .consHead rest found.property⟩).orElse fun _ =>
      (nextLocalContextStep rest).map fun found => ⟨.cons first found.val, .consTail first found.property⟩
  | .head value => (headReduct _ value rfl).orElse fun _ =>
    (nextLocalContextStep value).map fun found => ⟨.head found.val, .head found.property⟩
  | .tail value => (tailReduct _ value rfl).orElse fun _ =>
    (nextLocalContextStep value).map fun found => ⟨.tail found.val, .tail found.property⟩
  | .lamOf body extension =>
    (nextLocalContextStep body).map fun found => ⟨.lamOf found.val extension, .lamOf extension found.property⟩
  | .appOf function index cut => (appReduct function index cut).orElse fun _ =>
    (nextLocalContextStep function).map fun found => ⟨.appOf found.val index cut, .appOf index cut found.property⟩

private theorem hasFirst {α : Type u} {first : Option α} (next : Unit → Option α)
    (found : first.isSome = true) : (first.orElse next).isSome = true := by
  cases first <;> simp_all [Option.orElse]

private theorem hasFallback {α : Type u} (first : Option α) {next : Unit → Option α}
    (found : (next ()).isSome = true) : (first.orElse next).isSome = true := by
  cases first <;> simp_all [Option.orElse]

private theorem replicateReduct_zero (length : NatIndex Γ d) (atZero : natZero = length)
    (value : LocalTerm Γ d ctx (.base .nat)) : (replicateReduct length value).isSome = true := by
  simp [replicateReduct, atZero]

private theorem replicateReduct_succ (length : NatIndex Γ d) (value : LocalTerm Γ d ctx (.base .nat)) :
    (replicateReduct (natSucc length) value).isSome = true := by
  have notZero : natZero ≠ natSucc length := by
    intro impossible
    exact Nat.noConfusion (SimpleFunctions.Term.natOp.inj impossible).1
  have candidate : candidatePredecessor (natSucc length) = some length := rfl
  simp [replicateReduct, notZero, candidate]

theorem nextLocalContextStep_isSome {left right : LocalTerm Γ d ctx family} (step : LocalContextStep left right) :
    (nextLocalContextStep left).isSome = true := by
  induction step with
  | beta body extension index cut => rfl
  | replicateZero length atZero value =>
    rw [nextLocalContextStep]
    exact hasFirst _ (replicateReduct_zero length atZero value)
  | replicateSucc length value =>
    rw [nextLocalContextStep]
    exact hasFirst _ (replicateReduct_succ length value)
  | headCons first rest => rfl
  | tailCons first rest => rfl
  | inherited step => simpa only [nextLocalContextStep, Option.isSome_map] using nextContextStep_isSome step
  | lamOf extension step ih => simpa only [nextLocalContextStep, Option.isSome_map] using ih
  | appOf index cut step ih =>
    rw [nextLocalContextStep]
    exact hasFallback _ (by simpa only [Option.isSome_map] using ih)
  | replicate length step ih =>
    rw [nextLocalContextStep]
    exact hasFallback _ (by simpa only [Option.isSome_map] using ih)
  | consHead rest step ih =>
    rw [nextLocalContextStep]
    exact hasFirst _ (by simpa only [Option.isSome_map] using ih)
  | consTail first step ih =>
    rw [nextLocalContextStep]
    exact hasFallback _ (by simpa only [Option.isSome_map] using ih)
  | head step ih =>
    rw [nextLocalContextStep]
    apply hasFallback
    erw [Option.isSome_map]
    exact ih
  | tail step ih =>
    rw [nextLocalContextStep]
    apply hasFallback
    erw [Option.isSome_map]
    exact ih

theorem nextLocalContextStep_none_iff (term : LocalTerm Γ d ctx family) :
    nextLocalContextStep term = none ↔ ∀ next, ¬ LocalContextStep term next := by
  constructor
  · intro noneFound next move
    simpa [noneFound] using nextLocalContextStep_isSome move
  · intro normal
    cases found : nextLocalContextStep term with
    | none => rfl
    | some move => exact (normal _ move.property).elim

structure LocalContextNormalization (term : LocalTerm Γ d ctx family) where
  result : LocalTerm Γ d ctx family
  reached : LocalContextSteps term result
  normal : ∀ next, ¬ LocalContextStep result next

/-- Returns a reachable normal form together with the reduction path
    and the certificate that no contextual rule applies. -/
def normalizeLocalContext (term : LocalTerm Γ d ctx family) : LocalContextNormalization term :=
  match found : nextLocalContextStep term with
  | none => ⟨term, .refl term, (nextLocalContextStep_none_iff term).mp found⟩
  | some move =>
    let rest := normalizeLocalContext move.val
    ⟨rest.result, .more move.property rest.reached, rest.normal⟩
termination_by term.contextMeasure
decreasing_by exact move.property.measure_decreases

theorem normalizeLocalContext_eq_of_normal (term : LocalTerm Γ d ctx family)
    (normal : ∀ next, ¬ LocalContextStep term next) : (normalizeLocalContext term).result = term := by
  rw [normalizeLocalContext]
  split
  · rfl
  · rename_i move _
    exact (normal _ move.property).elim

theorem normalizeLocalContext_idempotent (term : LocalTerm Γ d ctx family) :
    (normalizeLocalContext (normalizeLocalContext term).result).result = (normalizeLocalContext term).result :=
  normalizeLocalContext_eq_of_normal _ (normalizeLocalContext term).normal

namespace Examples

private def vectorContext (d : Nat) : LocalContext [.nat] d :=
  [.vec (natSucc (.var .here))]

private def replicateProjected : LocalTerm [.nat] 0 (vectorContext 0) (.piNat (.vec (natSucc (.var .here)))) :=
  .lam (.replicate (natSucc (.var .here)) (.head (.var .here)))

private def tailOfApplication : LocalTerm [.nat] 0 (vectorContext 0) (.vec (natSucc natZero)) :=
  .tail (replicateProjected.app (natSucc natZero))

private def singletonFromHypothesis : LocalTerm Γ d ctx family → Bool
  | .cons (.head (.var .here)) (.inherited (.nilOf _ _)) => true
  | _ => false

#guard singletonFromHypothesis (normalizeLocalContext tailOfApplication).result

private def inheritedApplication : LocalTerm [.nat] 0 (vectorContext 0) (.base .nat) :=
  .inherited ((Term.lam (.base (.var .here))).app natZero)

private def inheritedBase : LocalTerm Γ d ctx family → Bool
  | .inherited (.base _) => true
  | _ => false

#guard inheritedBase (normalizeLocalContext inheritedApplication).result

end Examples

end NatCubical.DependentVectors
