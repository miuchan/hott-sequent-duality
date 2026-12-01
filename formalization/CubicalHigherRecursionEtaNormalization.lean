import CubicalHigherRecursionSupport
import CubicalHigherRecursionCode
import CubicalHigherRecursionEtaSubstitution

namespace NatCubical.HigherRecursion

open SimpleFunctions (ReductionPath)

abbrev EtaReduct (term : Term Γ d A) := {next : Term Γ d A // EtaStep term next}

private def functionEtaHead (body : Term (A :: Γ) d B) : Option (EtaReduct (.lam body)) :=
  match body with
  | .app function (.var .here) =>
    if found : function.strengthen.isSome = true then
      let outside := function.strengthen.get found
      some ⟨outside, by
        rw [← Term.weaken_strengthen (Option.eq_some_of_isSome found)]
        exact .function outside⟩
    else none
  | _ => none

private theorem functionEtaHead_self (function : Term Γ d (.arrow A B)) :
    (functionEtaHead (.app function.weaken (.var .here))).isSome = true := by
  simp [functionEtaHead, Term.strengthen_weaken]

private def compareProduct (first next : Term Γ d (.product A B))
    (normal : Irreducible (.pair (.first first) (.second next))) :
    Option (EtaReduct (.pair (.first first) (.second next))) :=
  if same : first.print = next.print then
    have firstNormal : Irreducible first := fun _ move =>
      normal _ (.pairLeft (.second next) (.firstArg move))
    have nextNormal : Irreducible next := fun _ move =>
      normal _ (.pairRight (.first first) (.secondArg move))
    some ⟨first, by
      rw [← (Term.print_eq_iff firstNormal nextNormal).mp same]
      exact .product first⟩
  else none

private def productEtaHead (left : Term Γ d A) (right : Term Γ d B)
    (normal : Irreducible (.pair left right)) : Option (EtaReduct (.pair left right)) :=
  match left, right with
  | @Term.first _ _ _ rightType first, @Term.second _ _ leftType _ next =>
    if rightEq : rightType = B then
      if leftEq : leftType = A then by
        subst rightType
        subst leftType
        exact compareProduct first next normal
      else none
    else none
  | _, _ => none

private theorem productEtaHead_self (term : Term Γ d (.product A B))
    (normal : Irreducible (.pair (.first term) (.second term))) :
    (productEtaHead (.first term) (.second term) normal).isSome = true := by
  simp [productEtaHead, compareProduct]

/-- Look for eta when the term has no computational step. This
ensures that finite code equality is exact at every candidate pair. -/
def Term.nextEta : ∀ {Γ d A} (term : Term Γ d A), Irreducible term → Option (EtaReduct term)
  | _, _, _, .var _, _ | _, _, _, .zero, _ | _, _, _, .annotated _ _ _, _ => none
  | _, _, _, .lam body, normal =>
    (functionEtaHead body).orElse fun _ =>
      (body.nextEta (fun _ move => normal _ (.lam move))).map fun found => ⟨.lam found.val, .lam found.property⟩
  | _, _, _, .app function argument, normal =>
    ((function.nextEta (fun _ move => normal _ (.appFun argument move))).map (fun found =>
      ⟨.app found.val argument, .appFun argument found.property⟩)).orElse fun _ =>
      (argument.nextEta (fun _ move => normal _ (.appArg function move))).map fun found =>
        ⟨.app function found.val, .appArg function found.property⟩
  | _, _, _, .pair left right, normal =>
    (productEtaHead left right normal).orElse fun _ =>
      ((left.nextEta (fun _ move => normal _ (.pairLeft right move))).map (fun found =>
        ⟨.pair found.val right, .pairLeft right found.property⟩)).orElse fun _ =>
        (right.nextEta (fun _ move => normal _ (.pairRight left move))).map fun found =>
          ⟨.pair left found.val, .pairRight left found.property⟩
  | _, _, _, .first value, normal =>
    (value.nextEta (fun _ move => normal _ (.firstArg move))).map fun found => ⟨.first found.val, .firstArg found.property⟩
  | _, _, _, .second value, normal =>
    (value.nextEta (fun _ move => normal _ (.secondArg move))).map fun found => ⟨.second found.val, .secondArg found.property⟩
  | _, _, _, .succ predecessor, normal =>
    (predecessor.nextEta (fun _ move => normal _ (.succ move))).map fun found => ⟨.succ found.val, .succ found.property⟩
  | _, _, _, .eliminate input atZero method, normal =>
    ((input.nextEta (fun _ move => normal _ (.eliminateInput atZero method move))).map (fun found =>
      ⟨.eliminate found.val atZero method, .eliminateInput atZero method found.property⟩)).orElse fun _ =>
      ((atZero.nextEta (fun _ move => normal _ (.eliminateZero input method move))).map (fun found =>
        ⟨.eliminate input found.val method, .eliminateZero input method found.property⟩)).orElse fun _ =>
        (method.nextEta (fun _ move => normal _ (.eliminateMethod input atZero move))).map fun found =>
          ⟨.eliminate input atZero found.val, .eliminateMethod input atZero found.property⟩
termination_by structural _ _ _ term _ => term

theorem EtaStep.nextEta_isSome {first next : Term Γ d A} (move : EtaStep first next)
    (normal : Irreducible first) : (first.nextEta normal).isSome = true := by
  induction move with
  | function term => simp [Term.nextEta, functionEtaHead_self]
  | product term => simp [Term.nextEta, productEtaHead_self]
  | lam _ ih => simp [Term.nextEta, ih (fun _ edge => normal _ (.lam edge))]
  | appFun argument _ ih => simp [Term.nextEta, ih (fun _ edge => normal _ (.appFun argument edge))]
  | appArg function _ ih => simp [Term.nextEta, ih (fun _ edge => normal _ (.appArg function edge))]
  | pairLeft right _ ih => simp [Term.nextEta, ih (fun _ edge => normal _ (.pairLeft right edge))]
  | pairRight left _ ih => simp [Term.nextEta, ih (fun _ edge => normal _ (.pairRight left edge))]
  | firstArg _ ih => simpa only [Term.nextEta, Option.isSome_map] using ih (fun _ edge => normal _ (.firstArg edge))
  | secondArg _ ih => simpa only [Term.nextEta, Option.isSome_map] using ih (fun _ edge => normal _ (.secondArg edge))
  | succ _ ih => simpa only [Term.nextEta, Option.isSome_map] using ih (fun _ edge => normal _ (.succ edge))
  | eliminateInput z method _ ih =>
    simp [Term.nextEta, ih (fun _ edge => normal _ (.eliminateInput z method edge))]
  | eliminateZero input method _ ih =>
    simp [Term.nextEta, ih (fun _ edge => normal _ (.eliminateZero input method edge))]
  | eliminateMethod input z _ ih =>
    simp [Term.nextEta, ih (fun _ edge => normal _ (.eliminateMethod input z edge))]
  | annotatedArg code checked args _ _ _ => exact (normal _ (.annotation code checked args)).elim

abbrev MixedReduct (term : Term Γ d A) := {next : Term Γ d A // StepWithEta term next}

def MixedIrreducible (term : Term Γ d A) : Prop := ∀ next, ¬ StepWithEta term next

/-- Ordinary computation is searched first. Eta then needs no comparison
of proof-relevant cubical payloads: every remaining term is ordinary-normal. -/
def Term.nextWithEta (term : Term Γ d A) : Option (MixedReduct term) :=
  if found : term.nextStep = none then
    (term.nextEta ((term.nextStep_none_iff).mp found)).map fun eta => ⟨eta.val, .inr eta.property⟩
  else
    term.nextStep.map fun cut => ⟨cut.val, .inl cut.property⟩

theorem Term.nextWithEta_none_iff (term : Term Γ d A) :
    term.nextWithEta = none ↔ MixedIrreducible term := by
  constructor
  · intro exhausted next move
    cases found : term.nextStep with
    | some reduct => simp [Term.nextWithEta, found] at exhausted
    | none =>
      let normal := (term.nextStep_none_iff).mp found
      rcases move with computational | eta
      · exact normal next computational
      · have witness := eta.nextEta_isSome normal
        have noneFound : term.nextEta normal = none := by
          simpa [Term.nextWithEta, found, normal] using exhausted
        rw [noneFound] at witness
        cases witness
  · intro irreducible
    cases found : term.nextWithEta with
    | none => rfl
    | some reduct => exact (irreducible reduct.val reduct.property).elim

structure EtaNormalization (term : Term Γ d A) where
  result : Term Γ d A
  reached : StepsWithEta term result
  normal : MixedIrreducible result

/-- Compute a reachable mixed irreducible term from the verified
well-foundedness of the full compatible relation. -/
def Term.normalizeWithEta (term : Term Γ d A) : EtaNormalization term :=
  (stepWithEta_wellFounded Γ d A).fix (C := EtaNormalization) (fun current earlier =>
    match found : current.nextWithEta with
    | none => ⟨current, .refl _, (current.nextWithEta_none_iff).mp found⟩
    | some reduct =>
      let rest := earlier reduct.val reduct.property
      ⟨rest.result, .more reduct.property rest.reached, rest.normal⟩) term

end NatCubical.HigherRecursion
