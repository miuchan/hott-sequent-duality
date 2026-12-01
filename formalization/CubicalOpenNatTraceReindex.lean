import CubicalOpenNatMixedReduction
import CubicalOpenNatReductionTrace

namespace NatCubical.Glue.Sections.OpenNatElimination

open BoundSides (CubeSub)
open RecursiveAnnotatedNat (Affine)

def Reduct.reindex {term : Source d scope} (move : Reduct term) (sub : CubeSub d e) :
    Reduct (term.reindex sub) :=
  ⟨move.val.reindex sub, move.property.reindex sub⟩

private theorem Source.affineQuote_reindex (form : Affine scope) (sub : CubeSub d e) :
    (Source.ofAffine Source.var form).reindex sub = Source.ofAffine (d := e) Source.var form := by
  have offset (base : Source d scope) (amount : Nat) :
      (base.addOffset amount).reindex sub = (base.reindex sub).addOffset amount := by
    induction amount with
    | zero => rfl
    | succ _ old => exact congrArg Source.succ old
  cases form <;> exact offset _ _

private theorem Source.headReduct_reindex (input atZero : Source d scope)
    (method : Source d (scope + 2)) (sub : CubeSub d e) :
    (input.reindex sub).headReduct (atZero.reindex sub) (method.reindex sub) =
      (input.headReduct atZero method).map (fun move => move.reindex sub) := by
  cases input with
  | var => rfl
  | zero => rfl
  | succ predecessor =>
    simp only [Source.headReduct, Source.reindex, Option.map_some, Reduct.reindex]
    apply congrArg some
    apply Subtype.ext
    exact (Source.contractSuccessor_reindex predecessor atZero method sub).symm
  | annotated => rfl
  | eliminate => rfl

private theorem map_orElse (first : Option α) (rest : Unit → Option α) (map : α → β) :
    (first.orElse rest).map map = (first.map map).orElse (fun _ => (rest ()).map map) := by
  cases first <;> rfl

theorem Source.nextStep_reindex :
    ∀ {d e scope : Nat} (term : Source d scope) (sub : CubeSub d e),
      (term.reindex sub).nextStep = term.nextStep.map (fun move => move.reindex sub)
  | _, _, _, .var _, _ => rfl
  | _, _, _, .zero, _ => rfl
  | _, _, _, .succ child, sub => by
    simp only [Source.reindex, Source.nextStep, Source.nextStep_reindex child sub,
      Option.map_map, Function.comp_def, Reduct.reindex]
  | _, _, _, .annotated term checked, sub => by
    simp only [Source.reindex, Source.nextStep, Option.map_some, Reduct.reindex]
    apply congrArg some
    apply Subtype.ext
    change Source.ofAffine Source.var (term.reindex sub).affineRead =
      (Source.ofAffine Source.var term.affineRead).reindex sub
    rw [Source.affineQuote_reindex, affineRead_reindex]
  | _, _, _, .eliminate input atZero method, sub => by
    simp only [Source.reindex, Source.nextStep, Source.headReduct_reindex,
      Source.nextStep_reindex input sub, Source.nextStep_reindex atZero sub,
      Source.nextStep_reindex method sub, map_orElse, Option.map_map, Function.comp_def, Reduct.reindex]
termination_by _ _ _ term _ => sizeOf term

private theorem Source.executeReduction_none (term : Source d scope) (search : term.nextStep = none) :
    term.executeReduction = ⟨term, 0, .refl term, (term.nextStep_none_iff).mp search⟩ := by
  rw [Source.executeReduction]
  split <;> simp_all

private theorem Source.executeReduction_some (term : Source d scope) (move : Reduct term)
    (search : term.nextStep = some move) :
    term.executeReduction =
      ⟨move.val.executeReduction.result, move.val.executeReduction.length + 1,
        .more move move.val.executeReduction.trace, move.val.executeReduction.irreducible⟩ := by
  rw [Source.executeReduction]
  split
  · rename_i missing
    rw [search] at missing
    cases missing
  · rename_i actual selected
    have same := Option.some.inj (selected.symm.trans search)
    subst actual
    rfl

/-- The deterministic trace, not just its final code, commutes with every
signed dimension substitution. The displayed list omits the starting term. -/
theorem Source.executeReduction_reindex (term : Source d scope) (sub : CubeSub d e) :
    let original := term.executeReduction
    let pulled := (term.reindex sub).executeReduction
    pulled.result = original.result.reindex sub ∧
      pulled.length = original.length ∧
      pulled.trace.targets = original.trace.targets.map (fun value => value.reindex sub) := by
  induction term using (step_wellFounded d scope).induction with
  | h current earlier =>
    cases search : current.nextStep with
    | none =>
      have pulledSearch : (current.reindex sub).nextStep = none := by
        rw [current.nextStep_reindex sub, search]
        rfl
      rw [Source.executeReduction_none _ search, Source.executeReduction_none _ pulledSearch]
      exact ⟨rfl, rfl, rfl⟩
    | some move =>
      have pulledSearch : (current.reindex sub).nextStep = some (move.reindex sub) := by
        rw [current.nextStep_reindex sub, search]
        rfl
      have ⟨resultEq, lengthEq, traceEq⟩ := earlier move.val move.property
      rw [Source.executeReduction_some _ _ search, Source.executeReduction_some _ _ pulledSearch]
      change (move.val.reindex sub).executeReduction.result = move.val.executeReduction.result.reindex sub ∧
        (move.val.reindex sub).executeReduction.length + 1 = move.val.executeReduction.length + 1 ∧
        move.val.reindex sub :: (move.val.reindex sub).executeReduction.trace.targets =
          move.val.reindex sub :: move.val.executeReduction.trace.targets.map (fun value => value.reindex sub)
      exact ⟨resultEq, congrArg (fun n => n + 1) lengthEq, congrArg (List.cons _) traceEq⟩

end NatCubical.Glue.Sections.OpenNatElimination
