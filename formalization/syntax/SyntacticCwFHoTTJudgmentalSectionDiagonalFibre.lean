import SyntacticCwFHoTTJudgmentalWrittenEndpointProduct
import SyntacticCwFHoTTJudgmentalResolvedHammockFibre

namespace SyntacticCwF.HoTTComprehension.Judgmental.Identities

open HammockRoofWords (sliceMarking)
open SyntacticCwF.Hammock (forward backward forward_comp forward_id right_unit postPoint postForwardBackward postBackwardForward)
open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Inverse)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedCarrierReflection (composeInverse)
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)
open NatCubical.Glue.Sections.SignatureSimplicialFibrantReduction (nativeRealization)
open NatCubical.Glue.Sections.SignatureSimplicialProductRealization (pair diagonal)
open NatCubical.Glue.Sections.SignatureSimplicialNamedHomotopyFibre (fibre)
open NatCubical.Glue.Sections.SignatureSimplicialFibreComparison (map realizedMapInverse)

variable {Γ : TelescopeContext}

private abbrev base (Γ : TelescopeContext) := FibrantSlice.terminal Γ

noncomputable def reflexivityHammock (A : TypeAt Γ) :=
  postPoint (sliceMarking Γ) (base Γ) (forward (sliceMarking Γ) (writtenReflexivity A))

/-- Relative J makes postcomposition with the actual relative
    reflexivity substitution inverted on the full section hammock. -/
noncomputable def realizedReflexivityHammock (A : TypeAt Γ) :
    Inverse (nativeRealization.functor.map (reflexivityHammock A)) := by
  let M := sliceMarking Γ
  let point := writtenReflexivity A
  let old := reflexivityHammock A
  let back := postPoint M (base Γ) (backward M point (writtenReflexivity_weak A))
  let eval := nativeRealization
  exact ⟨eval.functor.map back,
    (eval.functor.map_comp old back).symm.trans
      ((eval.homotopy (postForwardBackward M (base Γ) point (writtenReflexivity_weak A))).symm.trans (eval.functor.map_id _)),
    (eval.functor.map_comp back old).symm.trans
      ((eval.homotopy (postBackwardForward M (base Γ) point (writtenReflexivity_weak A))).trans (eval.functor.map_id _))⟩

private theorem postForward_comp {C : SortCategory} (M : SyntacticCwF.Hammock.Marking C) (Z : C.Obj)
    {X Y T : C.Obj} (first : C.Hom X Y) (next : C.Hom Y T) :
    (postPoint M Z (forward M first)).thenMap (postPoint M Z (forward M next)) =
      postPoint M Z (forward M (C.thenDo first next)) :=
  Simplicial.Map.ext (fun x => (SyntacticCwF.Hammock.associative M x _ _).trans
    (congrArg (fun y => (SyntacticCwF.Hammock.composition M Z X T).apply (x, y))
      (forward_comp M first next)))

private theorem postForward_id {C : SortCategory} (M : SyntacticCwF.Hammock.Marking C) (Z X : C.Obj) :
    postPoint M Z (forward M (C.id X)) = Simplicial.Map.identity _ := by
  rw [forward_id]
  exact Simplicial.Map.ext (fun x => right_unit M x)

/-- Both endpoint evaluations of the written reflexivity path are
    the literal identity postcomposition on the one section hammock.
    Together they give its actual simplicial diagonal. -/
theorem reflexivityEndpoint_diagonal (A : TypeAt Γ) :
    ((reflexivityHammock A).thenMap (endpointHammock A)).thenMap (endpointPairHammock A) =
      diagonal (sectionHammock A) := by
  let M := sliceMarking Γ
  let V := base Γ
  let postArrow := fun {X Y : FibrantSlice.Object Γ} (f : FibrantSlice.Arrow X Y) =>
    postPoint M V (forward M f)
  have left : (reflexivityHammock A).thenMap ((endpointHammock A).thenMap (postArrow (endpointLeft A))) =
      Simplicial.Map.identity (sectionHammock A) :=
    (congrArg (reflexivityHammock A).thenMap (postForward_comp M V (writtenEnds A) (endpointLeft A))).trans
      ((postForward_comp M V (writtenReflexivity A) _).trans
        ((congrArg postArrow (writtenReflexivity_left A)).trans (postForward_id M V _)))
  have right : (reflexivityHammock A).thenMap ((endpointHammock A).thenMap (postArrow (endpointRight A))) =
      Simplicial.Map.identity (sectionHammock A) :=
    (congrArg (reflexivityHammock A).thenMap (postForward_comp M V (writtenEnds A) (endpointRight A))).trans
      ((postForward_comp M V (writtenReflexivity A) _).trans
        ((congrArg postArrow (writtenReflexivity_right A)).trans (postForward_id M V _)))
  exact Simplicial.Map.ext fun x => Prod.ext (congrArg (fun m => m.apply x) left) (congrArg (fun m => m.apply x) right)

private def stationary {X Y : Simplicial} (f : Simplicial.Map X Y) : Simplicial.Homotopy f f :=
  ⟨fun x _ => f.apply x, fun _ => rfl, fun _ => rfl, fun a x _ => f.natural a x⟩

variable (A : Family Γ) (a b : Member A)

private noncomputable abbrev type := familyRepresentative A
private noncomputable abbrev intermediate := (reflexivityHammock (type A)).thenMap (endpointHammock (type A))
private noncomputable abbrev point := boundaryHammock A a b

/-- The actual two selected points in the product of the SINGLE
    section hammock with itself. -/
noncomputable def sectionPairPoint :=
  NatCubical.Glue.Sections.SignatureSimplicialProductRealization.pair (writtenMemberHammock A a) (writtenMemberHammock A b)

/-- Chosen Kan homotopy fibre of the actual diagonal of the single
    section hammock over its two original named member points. -/
noncomputable abbrev SectionDiagonalFibre :=
  fibre (diagonal (sectionHammock (type A))) (sectionPairPoint A a b)

private noncomputable def movePoint {X Y : Simplicial} (f : Simplicial.Map X Y)
    {first next : Simplicial.Map Simplicial.Point Y} (same : first = next) :
    Simplicial.Map (fibre f first) (fibre f next) := by
  cases same
  exact Simplicial.Map.identity _

private noncomputable def movePointInverse {X Y : Simplicial} (f : Simplicial.Map X Y)
    {first next : Simplicial.Map Simplicial.Point Y} (same : first = next) :
    Inverse (E := Simplicial.category) (movePoint f same) := by
  cases same
  exact ⟨Simplicial.Map.identity _, rfl, rfl⟩

/-- Joining the intermediate reflexivity leg identifies this
    common Kan fibre with the original full endpoint hammock fibre. -/
noncomputable def compareEndpointFibre : Simplicial.Map (fibre (intermediate A) (point A a b)) (EndpointFibre A a b) :=
  map (intermediate A) (endpointHammock (type A)) (reflexivityHammock (type A)) (Simplicial.Map.identity _)
    (stationary (intermediate A)) (point A a b)

noncomputable def compareEndpointFibreInverse :
    Inverse (nativeRealization.functor.map (compareEndpointFibre A a b)) :=
  realizedMapInverse (intermediate A) (endpointHammock (type A)) (reflexivityHammock (type A))
    (Simplicial.Map.identity _) (stationary (intermediate A)) (point A a b) (realizedReflexivityHammock (type A))
    (nativeRealization.strictInverse _ (Simplicial.Map.identity _) rfl rfl)

private noncomputable def diagonalMotion :
    Simplicial.Homotopy ((Simplicial.Map.identity _).thenMap (diagonal (sectionHammock (type A))))
      ((intermediate A).thenMap (endpointPairHammock (type A))) :=
  (reflexivityEndpoint_diagonal (type A)).symm ▸ stationary (diagonal (sectionHammock (type A)))

/-- The same common Kan fibre maps to the actual fibre of the
    section hammock's diagonal, retaining the two original points. -/
noncomputable def compareDiagonalFibre :
    Simplicial.Map (fibre (intermediate A) (point A a b)) (SectionDiagonalFibre A a b) :=
  (map (intermediate A) (diagonal (sectionHammock (type A))) (Simplicial.Map.identity _)
    (endpointPairHammock (type A)) (diagonalMotion A) (point A a b)).thenMap
    (movePoint _ (endpointPairHammock_boundary A a b))

set_option maxHeartbeats 1000000 in
noncomputable def compareDiagonalFibreInverse :
    Inverse (nativeRealization.functor.map (compareDiagonalFibre A a b)) := by
  let pointComparison := movePointInverse (diagonal (sectionHammock (type A))) (endpointPairHammock_boundary A a b)
  exact nativeRealization.composed
    (realizedMapInverse (intermediate A) (diagonal (sectionHammock (type A))) (Simplicial.Map.identity _)
      (endpointPairHammock (type A)) (diagonalMotion A) (point A a b)
      (nativeRealization.strictInverse _ (Simplicial.Map.identity _) rfl rfl) (endpointPairHammockInverse (type A)))
    (nativeRealization.strictInverse _ pointComparison.inv pointComparison.forward_inv pointComparison.inv_forward)

/-- The actual endpoint Kan fibre is identified with the actual
    diagonal Kan fibre of the single section mapping space. The
    comparison in the native homotopy category uses the two
    canonical inverted maps with common source. -/
noncomputable def endpointDiagonalEquivalence :
    Inverse (E := NatCubical.Glue.Sections.SignatureSimplicialKanHomotopyCategory.category)
      (NatCubical.Glue.Sections.SignatureSimplicialKanHomotopyCategory.category.thenDo
        (compareEndpointFibreInverse A a b).inv (nativeRealization.functor.map (compareDiagonalFibre A a b))) :=
  composeInverse ⟨_, (compareEndpointFibreInverse A a b).inv_forward,
    (compareEndpointFibreInverse A a b).forward_inv⟩ (compareDiagonalFibreInverse A a b)

end SyntacticCwF.HoTTComprehension.Judgmental.Identities
