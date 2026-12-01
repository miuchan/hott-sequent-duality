import CubicalObservationTowers

namespace NatCubical.DependentVectors

open SimpleFunctions (Environment OpenNativeCode SymbolicValuation Ty)

/-- A tower returns a value together with its actual evaluated dependent
    type. The type can depend on any of the preceding observations. -/
structure TowerValue where
  type : Type
  value : type

theorem TowerValue.eq_of_heq {left right : TowerValue} (types : left.type = right.type)
    (values : HEq left.value right.value) : left = right := by
  cases left
  cases right
  cases types
  cases values
  rfl

def ObservationTower.eval (numbers : Fin v → Nat) :
    (ordinary : SymbolicValuation v d Γ) → LocalValuation numbers ordinary ctx →
      ObservationTower Γ d ctx → TowerValue
  | ordinary, locals, .return (family := family) term =>
    ⟨family.eval numbers ordinary, term.eval numbers ordinary locals⟩
  | ordinary, locals, .bindOf index tail extension =>
    let n : OpenNativeCode v d := index.eval numbers ordinary locals
    tail.eval numbers (ordinary.extend (A := .nat) n)
      (LocalValuation.castContext (LocalValuation.weaken locals n) extension)

theorem ObservationTower.eval_castContext {ctx next : LocalContext Γ d} (tower : ObservationTower Γ d ctx)
    (same : ctx = next) (numbers : Fin v → Nat) (ordinary : SymbolicValuation v d Γ)
    (values : LocalValuation numbers ordinary next) :
    (tower.castContext same).eval numbers ordinary values =
      tower.eval numbers ordinary (LocalValuation.castContext values same.symm) := by
  cases same
  rfl

private theorem eval_environment_eq (tower : ObservationTower Γ d ctx) {numbers : Fin v → Nat}
    {a b : SymbolicValuation v d Γ} {first : LocalValuation numbers a ctx} {next : LocalValuation numbers b ctx}
    (sameBase : @a = @b) (sameLocals : HEq @first @next) :
    tower.eval numbers a first = tower.eval numbers b next := by
  cases sameBase
  cases sameLocals
  rfl

/-- Ordinary substitution in a tower preserves the evaluated type and
    value together. In the binder case the two local valuations agree at
    the same original hypothesis positions. -/
theorem ObservationTower.eval_substOrdinary (tower : ObservationTower Γ d ctx) (env : Environment Γ Δ d)
    (numbers : Fin v → Nat) (ordinary : SymbolicValuation v d Δ)
    (locals : LocalValuation numbers ordinary (ctx.subst env)) :
    (tower.substOrdinary env).eval numbers ordinary locals =
      tower.eval numbers (valueEnv env ordinary) (LocalValuation.pullOrdinary ctx env numbers ordinary locals) := by
  induction tower generalizing Δ with
  | «return» term =>
    apply TowerValue.eq_of_heq
    · exact Family.eval_subst _ env numbers ordinary
    · exact term.eval_substOrdinary env numbers ordinary locals
  | bindOf index tail extension ih =>
    rename_i _ dimensions hypotheses _
    cases extension
    let pulled : LocalValuation numbers (valueEnv env ordinary) hypotheses :=
      LocalValuation.pullOrdinary hypotheses env numbers ordinary locals
    let a : OpenNativeCode v dimensions := (index.substOrdinary env).eval numbers ordinary locals
    let b : OpenNativeCode v dimensions := index.eval numbers (valueEnv env ordinary) pulled
    have arguments : a = b := eq_of_heq (index.eval_substOrdinary env numbers ordinary locals)
    let under (n : OpenNativeCode v dimensions) : LocalValuation numbers
        (ordinary.extend (A := .nat) n) (hypotheses.weakenNat.subst env.lift) :=
      LocalValuation.castContext (LocalValuation.weaken locals n) (hypotheses.weakenNat_subst env).symm
    change (tail.substOrdinary env.lift).eval numbers (ordinary.extend (A := .nat) a) (under a) =
      tail.eval numbers (SymbolicValuation.extend (A := .nat) (valueEnv env ordinary) b)
        (LocalValuation.weaken pulled b)
    rw [arguments]
    exact (ih env.lift (ordinary.extend (A := .nat) b) (under b)).trans
      (eval_environment_eq tail (SimpleFunctions.SymbolicValuation.subst_extend (A := .nat) ordinary env b)
        (pullOrdinary_weaken hypotheses env numbers ordinary locals b))

theorem ObservationTower.eval_headCut {ctx : LocalContext Γ d} (tail : ObservationTower (.nat :: Γ) d ctx.weakenNat)
    (index : NatIndex Γ d) (numbers : Fin v → Nat) (ordinary : SymbolicValuation v d Γ)
    (locals : LocalValuation numbers ordinary ctx) :
    (tail.headCut index).eval numbers ordinary locals =
      tail.eval numbers (ordinary.extend (A := .nat) (index.evalSymbolic ordinary))
        (LocalValuation.weaken locals (index.evalSymbolic ordinary)) := by
  unfold ObservationTower.headCut
  rw [ObservationTower.eval_castContext, ObservationTower.eval_substOrdinary]
  exact eval_environment_eq tail (valueEnv_single index ordinary) (pullOrdinary_single ctx index numbers ordinary locals)

theorem ObservationTowerStep.eval_eq {first next : ObservationTower Γ d ctx} (step : ObservationTowerStep first next)
    (numbers : Fin v → Nat) (ordinary : SymbolicValuation v d Γ) (locals : LocalValuation numbers ordinary ctx) :
    first.eval numbers ordinary locals = next.eval numbers ordinary locals := by
  induction step with
  | returned move => exact TowerValue.eq_of_heq rfl (heq_of_eq (move.eval_eq numbers ordinary locals))
  | @index _ _ _ _ left right move tail extension =>
    have same := move.eval_eq numbers ordinary locals
    change tail.eval numbers (ordinary.extend (A := .nat) (left.eval numbers ordinary locals))
        (LocalValuation.castContext (LocalValuation.weaken locals (left.eval numbers ordinary locals)) extension) =
      tail.eval numbers (ordinary.extend (A := .nat) (right.eval numbers ordinary locals))
        (LocalValuation.castContext (LocalValuation.weaken locals (right.eval numbers ordinary locals)) extension)
    erw [same]
  | tail index move extension ih =>
    let arg := index.eval numbers ordinary locals
    exact ih (ordinary.extend (A := .nat) arg) (LocalValuation.castContext (LocalValuation.weaken locals arg) extension)
  | resolve index tail extension =>
    cases extension
    exact (tail.eval_headCut index numbers ordinary locals).symm

theorem observationTowerSteps_eval_eq {first next : ObservationTower Γ d ctx}
    (path : ObservationTowerSteps first next) (numbers : Fin v → Nat) (ordinary : SymbolicValuation v d Γ)
    (locals : LocalValuation numbers ordinary ctx) :
    first.eval numbers ordinary locals = next.eval numbers ordinary locals := by
  induction path with
  | refl => rfl
  | more move _ ih => exact (move.eval_eq numbers ordinary locals).trans ih

theorem ObservationTower.eval_substLocals {source target : LocalContext Γ d} (tower : ObservationTower Γ d source)
    (replace : LocalAssignment source target) (numbers : Fin v → Nat) (ordinary : SymbolicValuation v d Γ)
    (locals : LocalValuation numbers ordinary target) :
    (tower.substLocals replace).eval numbers ordinary locals =
      tower.eval numbers ordinary (LocalValuation.forAssignment replace locals) := by
  induction tower with
  | «return» term => exact TowerValue.eq_of_heq rfl (heq_of_eq (term.eval_substLocals replace numbers ordinary locals))
  | bindOf index tail extension ih =>
    rename_i _ dimensions source _
    cases extension
    let pulled : LocalValuation numbers ordinary source := LocalValuation.forAssignment replace locals
    let a : OpenNativeCode v dimensions := (index.substLocals replace).eval numbers ordinary locals
    let b : OpenNativeCode v dimensions := index.eval numbers ordinary pulled
    have arguments : a = b := index.eval_substLocals replace numbers ordinary locals
    change (tail.substLocals (replace.lift rfl)).eval numbers
        (ordinary.extend (A := .nat) a) (LocalValuation.weaken locals a) =
      tail.eval numbers (ordinary.extend (A := .nat) b) (LocalValuation.weaken pulled b)
    rw [arguments]
    exact (ih (replace.lift rfl) (ordinary.extend (A := .nat) b) (LocalValuation.weaken locals b)).trans
      (eval_environment_eq tail rfl (heq_of_eq (forAssignment_weaken replace locals b)))

theorem normalizeObservationTower_eval (tower : ObservationTower Γ d ctx) (numbers : Fin v → Nat)
    (ordinary : SymbolicValuation v d Γ) (locals : LocalValuation numbers ordinary ctx) :
    (normalizeObservationTower tower).result.eval numbers ordinary locals = tower.eval numbers ordinary locals :=
  (observationTowerSteps_eval_eq (normalizeObservationTower tower).reached numbers ordinary locals).symm

section NestedDependencies

private def one : NatIndex [] 0 := natSucc natZero
private def firstObservation : LocalTerm [] 0 [] (.base .nat) :=
  .head (.cons (.inherited (.base one)) (.inherited Term.nil))

private def firstIndex : NatIndex [.nat] 0 := .var .here
private def secondObservation : LocalTerm [.nat] 0 [] (.base .nat) :=
  .head (.replicate (natSucc firstIndex) (.inherited (.base firstIndex)))

private def finalVector : LocalTerm [.nat, .nat] 0 [] (.vec (.var .here)) :=
  .replicate (.var .here) (.inherited (.base (.var (.there .here))))

private def twoObservations : ObservationTower [] 0 [] :=
  .bind firstObservation (.bind secondObservation (.return finalVector))

private def noOrdinary : SymbolicValuation 0 0 [] := fun {_} position => nomatch position
private def noLocals : LocalValuation Fin.elim0 noOrdinary ([] : LocalContext [] 0) := fun {_} position => nomatch position

example : (twoObservations.eval Fin.elim0 noOrdinary noLocals).type = (Fin 1 → OpenNativeCode 0 0) := rfl

private def reachesOneElement : Bool :=
  match (normalizeObservationTower twoObservations).result with
  | .return (.cons _ (.inherited (.nilOf _ _))) => true
  | _ => false

private def vectorHypotheses : LocalContext [] 0 := [.vec one]

private def neutralBeforeDependentIndex : ObservationTower [] 0 vectorHypotheses :=
  .bind (.head (.var .here))
    (.bind (.inherited (.base (natSucc (.var .here))))
      (.return (.replicate (.var .here) (.inherited (.base (.var (.there .here)))))))

-- The second binder can execute under the first, even when the first
-- observation is the neutral head of an actual vector hypothesis.
private def retainsOnlyNeutral : Bool :=
  match (normalizeObservationTower neutralBeforeDependentIndex).result with
  | .bindOf (.head (.var _)) (.return _) _ => true
  | _ => false

#guard reachesOneElement
#guard retainsOnlyNeutral

end NestedDependencies

end NatCubical.DependentVectors
