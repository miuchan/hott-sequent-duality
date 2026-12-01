import CubicalHigherRecursionConfluence

namespace NatCubical.HigherRecursion

open SimpleFunctions (ReductionPath)

abbrev Reduct (term : Term Γ d A) := { result : Term Γ d A // Step term result }

def Irreducible (term : Term Γ d A) : Prop := ∀ result, ¬ Step term result

def appHead (function : Term Γ d (.arrow A B)) (argument : Term Γ d A) :
    Option (Reduct (.app function argument)) :=
  match function with
  | .lam body => some ⟨beta body argument, .beta body argument⟩
  | .var _ | .app _ _ | .first _ | .second _ | .eliminate _ _ _ => none

def firstHead (value : Term Γ d (.product A B)) : Option (Reduct (.first value)) :=
  match value with
  | .pair left right => some ⟨left, .firstCut left right⟩
  | _ => none

def secondHead (value : Term Γ d (.product A B)) : Option (Reduct (.second value)) :=
  match value with
  | .pair left right => some ⟨right, .secondCut left right⟩
  | _ => none

def eliminateHead (input : Term Γ d .nat) (atZero : Term Γ d A)
    (method : Term Γ d (.arrow .nat (.arrow A A))) : Option (Reduct (.eliminate input atZero method)) :=
  match input with
  | .zero => some ⟨atZero, .zeroCut atZero method⟩
  | .succ predecessor => some ⟨successorContract predecessor atZero method, .successorCut predecessor atZero method⟩
  | .var _ | .app _ _ | .first _ | .second _ | .eliminate _ _ _ | .annotated _ _ _ => none

/-- Search first for a head cut, then under binders, applications and
eliminator methods. Every successful result certifies one source step. -/
def Term.nextStep : ∀ {Γ d A}, (term : Term Γ d A) → Option (Reduct term)
  | _, _, _, .var _ | _, _, _, .zero => none
  | _, _, _, .lam body => body.nextStep.map fun found => ⟨.lam found.val, .lam found.property⟩
  | _, _, _, .app function argument =>
    (appHead function argument).orElse fun _ =>
      (function.nextStep.map (fun found =>
        ⟨.app found.val argument, .appFun argument found.property⟩)).orElse fun _ =>
        argument.nextStep.map fun found => ⟨.app function found.val, .appArg function found.property⟩
  | _, _, _, .pair left right =>
    (left.nextStep.map (fun found =>
      ⟨.pair found.val right, .pairLeft right found.property⟩)).orElse fun _ =>
      right.nextStep.map fun found => ⟨.pair left found.val, .pairRight left found.property⟩
  | _, _, _, .first value =>
    (firstHead value).orElse fun _ =>
      value.nextStep.map fun found => ⟨.first found.val, .firstArg found.property⟩
  | _, _, _, .second value =>
    (secondHead value).orElse fun _ =>
      value.nextStep.map fun found => ⟨.second found.val, .secondArg found.property⟩
  | _, _, _, .succ predecessor => predecessor.nextStep.map fun found => ⟨.succ found.val, .succ found.property⟩
  | _, _, _, .eliminate input atZero method =>
    (eliminateHead input atZero method).orElse fun _ =>
      (input.nextStep.map (fun found =>
        ⟨.eliminate found.val atZero method, .eliminateInput atZero method found.property⟩)).orElse fun _ =>
        (atZero.nextStep.map (fun found =>
          ⟨.eliminate input found.val method, .eliminateZero input method found.property⟩)).orElse fun _ =>
          method.nextStep.map fun found => ⟨.eliminate input atZero found.val, .eliminateMethod input atZero found.property⟩
  | _, _, _, .annotated code checked args =>
    some ⟨Term.ofAffine args code.affineRead, .annotation code checked args⟩
termination_by structural _ _ _ term => term

theorem Step.nextStep_isSome {first next : Term Γ d A} (move : Step first next) : first.nextStep.isSome = true := by
  induction move with
  | beta | firstCut | secondCut | zeroCut | successorCut | annotation | annotatedArg => rfl
  | lam _ found => simpa only [Term.nextStep, Option.isSome_map] using found
  | appFun _ _ found => simp [Term.nextStep, found]
  | appArg _ _ found => simp [Term.nextStep, found]
  | pairLeft _ _ found => simp [Term.nextStep, found]
  | pairRight _ _ found => simp [Term.nextStep, found]
  | firstArg _ found => simp [Term.nextStep, found]
  | secondArg _ found => simp [Term.nextStep, found]
  | succ _ found => simpa only [Term.nextStep, Option.isSome_map] using found
  | eliminateInput _ _ _ found => simp [Term.nextStep, found]
  | eliminateZero _ _ _ found => simp [Term.nextStep, found]
  | eliminateMethod _ _ _ found => simp [Term.nextStep, found]

theorem Term.nextStep_none_iff (term : Term Γ d A) : term.nextStep = none ↔ Irreducible term := by
  constructor
  · intro exhausted candidate move
    have found := move.nextStep_isSome
    rw [exhausted] at found
    cases found
  · intro irreducible
    cases found : term.nextStep with
    | none => rfl
    | some reduct => exact (irreducible reduct.val reduct.property).elim

structure Normalization (term : Term Γ d A) where
  result : Term Γ d A
  reached : Steps term result
  normal : Irreducible result

/-- The certifying search computes the ordinary irreducible term from
accessibility of the compatible reduction. -/
def Term.normalizeWith (term : Term Γ d A)
    (terminates : WellFounded (fun next first : Term Γ d A => Step first next)) : Normalization term :=
  terminates.fix (C := Normalization) (fun current earlier =>
    match found : current.nextStep with
    | none => ⟨current, .refl _, (current.nextStep_none_iff).mp found⟩
    | some reduct =>
      let rest := earlier reduct.val reduct.property
      ⟨rest.result, .more reduct.property rest.reached, rest.normal⟩) term

theorem Irreducible.eq_of_steps {first next : Term Γ d A}
    (normal : Irreducible first) (path : Steps first next) : first = next := by
  cases path with
  | refl => rfl
  | more move _ => exact (normal _ move).elim

theorem Normalization.unique {term : Term Γ d A} (first next : Normalization term) : first.result = next.result := by
  obtain ⟨join, left, right⟩ := first.reached.confluent next.reached
  exact (first.normal.eq_of_steps left).trans (next.normal.eq_of_steps right).symm

/-- Normal forms computed by the same search decide joinability, as
equality in the intrinsically typed term language. -/
theorem joinable_iff_normalization (first next : Term Γ d A)
    (terminates : WellFounded (fun reduct term : Term Γ d A => Step term reduct)) :
    (∃ join, Steps first join ∧ Steps next join) ↔
      (first.normalizeWith terminates).result = (next.normalizeWith terminates).result := by
  constructor
  · rintro ⟨join, firstPath, nextPath⟩
    let normal := join.normalizeWith terminates
    exact ((first.normalizeWith terminates).unique ⟨normal.result, firstPath.trans normal.reached, normal.normal⟩).trans
      ((next.normalizeWith terminates).unique ⟨normal.result, nextPath.trans normal.reached, normal.normal⟩).symm
  · intro same
    exact ⟨(first.normalizeWith terminates).result, (first.normalizeWith terminates).reached,
      same ▸ (next.normalizeWith terminates).reached⟩

end NatCubical.HigherRecursion
