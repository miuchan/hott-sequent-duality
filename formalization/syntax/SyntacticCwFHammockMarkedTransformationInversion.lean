import SyntacticCwFHammockMarkedTransformation
import CubicalSignatureLocalizationTransformations

namespace SyntacticCwF.Hammock.MarkedTransformation

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Functor Transformation Inverse)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedCarrierReflection
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Realization)

universe u v w
noncomputable section

variable {D : SortCategory.{u,u}} {E : SortCategory.{v,w}} (N : Marking D) (eval : Realization.{u,v,w} E)

/-- The realized postcomposition by an original marked edge is inverted
    by postcomposition with its actual backward hammock. -/
def postInverse (X : D.Obj) {Y Z : D.Obj} (f : D.Hom Y Z) (weak : N.weak f) :
    Inverse (eval.functor.map (postPoint N X (forward N f))) := by
  let r := eval.functor
  let first := postPoint N X (forward N f)
  let back := postPoint N X (backward N f weak)
  exact ⟨r.map back,
    (r.map_comp first back).symm.trans ((eval.homotopy (postForwardBackward N X f weak)).symm.trans (r.map_id _)),
    (r.map_comp back first).symm.trans ((eval.homotopy (postBackwardForward N X f weak)).trans (r.map_id _))⟩

/-- The corresponding realized precomposition is inverted by
    precomposition with the same original backward hammock. -/
def preInverse (Z : D.Obj) {X Y : D.Obj} (f : D.Hom X Y) (weak : N.weak f) :
    Inverse (eval.functor.map (prePoint N Z (forward N f))) := by
  let r := eval.functor
  let first := prePoint N Z (forward N f)
  let back := prePoint N Z (backward N f weak)
  exact ⟨r.map back,
    (r.map_comp first back).symm.trans ((eval.homotopy (preBackwardForward N Z f weak)).trans (r.map_id _)),
    (r.map_comp back first).symm.trans ((eval.homotopy (preForwardBackward N Z f weak)).symm.trans (r.map_id _))⟩

variable {C : SortCategory.{u,u}} (M : Marking C) (F G : Functor C D)
  (change : Transformation F G)
  (first : ∀ {X Y} (f : C.Hom X Y), M.weak f → N.weak (F.map f))
  (next : ∀ {X Y} (f : C.Hom X Y), M.weak f → N.weak (G.map f))
  (cross : ∀ X, N.weak (change.component X)) (X Y : C.Obj)

include cross in
/-- A pointwise marked natural transformation gives the commuting
    comparison of the two induced maps under actual realization. -/
theorem realizedSquare :
    E.thenDo (eval.functor.map (mapMappingSpace N F first X Y))
      (eval.functor.map (postPoint N (F.obj X) (forward N (change.component Y)))) =
    E.thenDo (eval.functor.map (mapMappingSpace N G next X Y))
      (eval.functor.map (prePoint N (G.obj Y) (forward N (change.component X)))) :=
  (eval.functor.map_comp _ _).symm.trans
    ((eval.homotopy (homotopy M N F G change first next cross X Y)).trans (eval.functor.map_comp _ _))

/-- Transfer mapping-space inversion from the later functor to the
    earlier one through an actual pointwise marked transformation. -/
def inverseOfNext (inverted : Inverse (eval.functor.map (mapMappingSpace N G next X Y))) :
    Inverse (eval.functor.map (mapMappingSpace N F first X Y)) :=
  InvertibleSquare.top (realizedSquare N eval M F G change first next cross X Y) inverted
    (postInverse N eval (F.obj X) (change.component Y) (cross Y))
    (preInverse N eval (G.obj Y) (change.component X) (cross X))

/-- The same comparison transfers mapping-space inversion from the
    earlier functor to the later one. -/
def inverseOfFirst (inverted : Inverse (eval.functor.map (mapMappingSpace N F first X Y))) :
    Inverse (eval.functor.map (mapMappingSpace N G next X Y)) :=
  InvertibleSquare.top (realizedSquare N eval M F G change first next cross X Y).symm inverted
    (preInverse N eval (G.obj Y) (change.component X) (cross X))
    (postInverse N eval (F.obj X) (change.component Y) (cross Y))

end
end SyntacticCwF.Hammock.MarkedTransformation
