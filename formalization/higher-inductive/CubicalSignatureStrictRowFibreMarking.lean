import CubicalSignatureMarkedRowFibreReduction
import CubicalSignatureSimplicialFibrantReduction

namespace NatCubical.Glue.Sections.SignatureStrictRowFibreMarking

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Inverse)
open RoofNerves
open SignatureMarkedRowCartesianLifts (baseArrow objectRead marked_of_reads rowProjection pullbackMarking)
open SignatureMarkedRowFibreReduction (fibre)
open SignatureMarkedDiagramRows (Move category)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialFibrantReduction (nativeRealization)
open SyntacticCwF.Hammock (Marking)

universe u j

variable {C B : SortCategory.{u,u}} (p : Functor C B)
  {J : SortCategory.{j,j}} (before after : Marking B) (b : Functor J B)

abbrev Rows (M : Marking B) := fibre (rowProjection p M J) b

private theorem previous_read {X Y : Functor J C} {U V : Functor J B}
    (source : X.comp p = U) (target : Y.comp p = V)
    (f : Move J (pullbackMarking p before) X Y) (g : Move J before U V)
    (agrees : baseArrow (rowProjection p before J) source target f = g) (i : J.Obj) :
    baseArrow p (objectRead p source i) (objectRead p target i) (f.component i) = g.component i := by
  cases source
  cases target
  exact congrArg (fun m => m.component i) agrees

private def replaceMarks {X Y : (Rows p b before).Obj} (f : (Rows p b before).Hom X Y) :
    Move J (pullbackMarking p after) X.val Y.val where
  toTransformation := f.val.toTransformation
  marked i := marked_of_reads p after (objectRead p X.property i) (objectRead p Y.property i)
    ((previous_read p before X.property Y.property f.val ((category J before).id b) f.property i).symm ▸ after.identity (b.obj i))

private theorem unchanged_base {X Y : Functor J C} {b c : Functor J B}
    (source : X.comp p = b) (target : Y.comp p = c)
    (beforeMap : Move J (pullbackMarking p before) X Y) (afterMap : Move J (pullbackMarking p after) X Y)
    (same : beforeMap.toTransformation = afterMap.toTransformation) :
    (baseArrow (rowProjection p before J) source target beforeMap).toTransformation =
      (baseArrow (rowProjection p after J) source target afterMap).toTransformation := by
  cases source
  cases target
  cases beforeMap
  cases afterMap
  cases same
  rfl

private theorem equality_of_transformation {M : Marking B} {X Y : Functor J B}
    {a b : Move J M X Y} (same : a.toTransformation = b.toTransformation) : a = b := by
  cases a
  cases b
  cases same
  rfl

/-- Exact identity fibres of marked rows depend only on the original
horizontal diagram and its strict vertical arrows over the identity.
Changing the earlier marking does not change those arrows. -/
def remark : Functor (Rows p b before) (Rows p b after) where
  obj X := ⟨X.val, X.property⟩
  map {X Y} f := ⟨replaceMarks p before after b f, equality_of_transformation
    ((unchanged_base p before after X.property Y.property f.val (replaceMarks p before after b f) rfl).symm.trans
      (congrArg Move.toTransformation f.property))⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem remark_back : (remark p before after b).comp (remark p after before b) = Nerve.identity _ := rfl

noncomputable def realizedInverse : Inverse (nativeRealization.nerveFunctor.map (remark p before after b)) :=
  nativeRealization.strictInverse (Simplicial.nerveMap (remark p before after b))
    (Simplicial.nerveMap (remark p after before b))
    (congrArg Simplicial.nerveMap (remark_back p before after b))
    (congrArg Simplicial.nerveMap (remark_back p after before b))

/-- The literal fibre re-marking commutes with any relative diagram
comparison that preserves the earlier projection. -/
theorem transport_remark {D : SortCategory.{u,u}} (q : Functor D B) (F : Functor C D) :
    (remark (F.comp q) before after b).comp
      (SignatureMarkedRowFibreReduction.onStrictFibre (rowProjection q after J)
        (SignatureMarkedDiagramRows.map J
          (pullbackMarking (F.comp q) after) (pullbackMarking q after) F (fun _ good => good)) b) =
    (SignatureMarkedRowFibreReduction.onStrictFibre (rowProjection q before J)
      (SignatureMarkedDiagramRows.map J (pullbackMarking (F.comp q) before) (pullbackMarking q before) F
        (fun _ good => good)) b).comp (remark q before after b) :=
  rfl

end NatCubical.Glue.Sections.SignatureStrictRowFibreMarking
