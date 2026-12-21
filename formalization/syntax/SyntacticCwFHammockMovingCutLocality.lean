import SyntacticCwFHammockMovingCutDiagram

namespace SyntacticCwF.Hammock.MovingCutLocality

open NatCubical.Glue.Sections
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Transformation Inverse)
open RoofNerves
open GuardedCarrierReflection (composeInverse)
open GuardedCarrierReflection.LocalizedEquivalence (compose)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialDiagramMapping (Diagram mapping pre pre_comp transformation_ext)
open SignatureSimplicialRepresentableBar (diagram)
open SignatureSimplicialBarChange (reindex names namesInverse)
open SignatureSimplicialBarIndexMotion (diagramMotion)
open SignatureSimplicialDiagramPathNames (endpoint preMotion)
open SignatureSimplicialFibrantReduction (nativeRealization)
open MovingCutDiagram

universe u
noncomputable section

variable {C : SortCategory.{u,u}} (M : Marking C) (X : C.Obj)

private abbrev R := nativeRealization.functor
private abbrev P := (forget M X).comp (cutDomains M X)
private abbrev B := diagram (P M X)

private def collapse : Transformation (B M X) (cutBar M X) :=
  reindex (forget M X) (cutDomains M X)

private def sectionMap : Transformation (cutBar M X) (B M X) :=
  reindex (identityTail M X) (P M X)

private theorem motion_fixed :
    SignatureSimplicialBarIndexMotion.Unchanged (P M X) (toIdentity M X) := by
  intro n chain time
  exact Nerve.homotopy_projected (P M X) (toIdentity M X) rfl (fun _ => HEq.rfl) chain time

private def motion := diagramMotion (P M X) (toIdentity M X) (motion_fixed M X)

private theorem motion_zero (H : Diagram.{u,u} C) :
    pre (G := H) (endpoint (motion M X) false) = Simplicial.Map.identity _ := by
  apply Simplicial.Map.ext
  intro n row
  apply transformation_ext
  intro Y
  apply Simplicial.Map.ext
  intro m point
  exact congrArg (fun x => (row.component Y).apply (x, point.2))
    (SignatureSimplicialBarIndexMotion.zero (P M X) (toIdentity M X) (motion_fixed M X) point.1)

private theorem motion_one : endpoint (motion M X) true = compose (collapse M X) (sectionMap M X) :=
  transformation_ext fun _ => Simplicial.Map.ext fun x =>
    SignatureSimplicialBarIndexMotion.one_read (P M X) (toIdentity M X) (motion_fixed M X) x _ rfl HEq.rfl

private theorem section_collapse (H : Diagram.{u,u} C) :
    (pre (G := H) (collapse M X)).thenMap (pre (G := H) (sectionMap M X)) = Simplicial.Map.identity _ :=
  Simplicial.Map.ext fun _ => transformation_ext fun _ => Simplicial.Map.ext fun _ => rfl

private def sectionInverse (H : Diagram.{u,u} C) : Inverse (R.map (pre (G := H) (sectionMap M X))) := by
  let up := pre (G := H) (collapse M X)
  let down := pre (G := H) (sectionMap M X)
  have homotopy := preMotion (J := H) (motion M X)
  have reads : Simplicial.Homotopy (Simplicial.Map.identity _) (down.thenMap up) := by
    rw [pre_comp (G := H) (collapse M X) (sectionMap M X)]
    simpa only [motion_zero, motion_one] using homotopy
  exact ⟨R.map up,
    (R.map_comp down up).symm.trans ((nativeRealization.homotopy reads).symm.trans (R.map_id _)),
    (R.map_comp up down).symm.trans ((congrArg R.map (section_collapse M X H)).trans (R.map_id _))⟩

private theorem names_section :
    compose (sectionMap M X) (names (matchCut M X)) = includeIdentity M X :=
  transformation_ext fun _ => Simplicial.Map.ext fun x => Sigma.ext rfl (heq_of_eq (C.id_then x.2))

/-- A local Kan diagram sees the original moving cospan chart through
    its identity-tail chart. The cut moves by original marks and no
    contraction of the endpoint displays is required. -/
def includeIdentityInverse (H : Diagram.{u,u} C)
    (kan : ∀ Y, SignatureSimplicialHorn.Kan (Simplicial.point (H.obj Y)))
    (locality : ∀ {Y Z} (f : C.Hom Y Z), M.weak f → Inverse (R.map (H.map f))) :
    Inverse (R.map (pre (G := H) (includeIdentity M X))) :=
  let left := namesInverse (matchCut M X) H kan (fun x => locality x.back x.marked)
  let right := sectionInverse M X H
  have reads : (pre (G := H) (names (matchCut M X))).thenMap (pre (G := H) (sectionMap M X)) =
      pre (G := H) (includeIdentity M X) :=
    (pre_comp (sectionMap M X) (names (matchCut M X))).trans (congrArg (pre (G := H)) (names_section M X))
  reads ▸ nativeRealization.composed left right

end
end SyntacticCwF.Hammock.MovingCutLocality
