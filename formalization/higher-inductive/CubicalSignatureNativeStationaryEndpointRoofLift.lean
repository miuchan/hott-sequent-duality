import CubicalSignatureNativeCodeLineMatchingReindex
import CubicalSignatureNativeCodeLineClockSpan
import CubicalSignatureNativeCheckedEndpointMatchingUniform
import CubicalSignatureNativeMarkedEndpointRoofObstruction
import CubicalSignatureGraphRoofPostcomparison

namespace NatCubical.Glue.Sections.SignatureNativeStationaryEndpointRoofLift

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCylinders (cylinder signed)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow category)
open SignatureNativePrefixCodeLineEndpointPaths (interpretedArrow)
open SignatureNativePrefixUniverseModels (matchingMap)
open SignatureNativeCodeLineClockSpan (intervalDrop)
open SignatureNativeCodeLineMatchingReindex (reindexArrow reads uniform)
open SignatureNativeMixedCodeLineExtension (Marked)
open SignatureNativeCheckedEndpointMatchingUniform (Preserves)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open OperationalHypercovers (Cocycle)
open SignatureGraphRoofPostcomparison (render)
open BrownDenominators (UniformFillers)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} (E : Endpoint S)

private abbrev drop (X : P.models.Obj) := intervalDrop (S.space X)

abbrev ends (_ : Bool) : Endpoint S := E

/-- The actual family with unchanged payload over the full line clock. -/
def line (X : P.models.Obj) : Model (ends E) where
  native := ⟨X, (E.family X).reindex (drop X)⟩
  atEnd side :=
    (((E.family X).reindex_compose (drop X) ((signed S side).map X)).trans
      (congrArg (E.family X).reindex (Map.equal_of_apply_eq fun _ => rfl))).trans
        ((E.family X).reindex_identity)

private abbrev read (X : P.models.Obj) := (E.family X).family.reindexFamilyMap (drop X)
private abbrev cart (X : P.models.Obj) := (E.family X).family.reindexLift (drop X)

private theorem include_reads (X : P.models.Obj) (side : Bool) {d : Nat} (point : (E.family X).family.total.At d) :
    (read E X).value.apply (((line E X).includeEnd side).value.apply point) = point := by
  let endMap := (signed S side).map X
  have helper {F : Fibrant.{u+1,u} (S.space X)} (same : (F.reindex (drop X)).reindex endMap = F)
      {d : Nat} (point : F.family.total.At d) :
      (F.family.reindexFamilyMap (drop X)).value.apply
        ((cast (congrArg (fun endpoint : Fibrant.{u+1,u} (S.space X) =>
          FamilyMap endpoint.family.projection (F.reindex (drop X)).family.projection endMap) same)
           ((F.reindex (drop X)).family.reindexFamilyMap endMap)).value.apply point) = point := by
    rfl
  exact helper ((line E X).atEnd side) point

private theorem commutes {X Y : P.models.Obj} (f : P.models.Hom X Y) :
    (drop X).thenMap (S.change f) = ((cylinder S).change f).thenMap (drop Y) := rfl

private def change {X Y : P.models.Obj} (f : P.models.Hom X Y) :=
  reindexArrow (E.change f) (drop X) (drop Y) ((cylinder S).change f) (commutes f)

private theorem change_reads {X Y : P.models.Obj} (f : P.models.Hom X Y) {d : Nat}
    (point : (line E X).native.total.At d) :
    (read E Y).value.apply ((change E f).value.apply point) =
      (E.change f).value.apply ((read E X).value.apply point) :=
  reads (E.change f) _ _ _ (commutes f) point

/-- Every earlier arrow acts on these real signed lines, keeping the
    actual semantic endpoint map simultaneously at both signs. -/
def move {X Y : P.models.Obj} (f : P.models.Hom X Y) : Arrow (line E X) (line E Y) where
  native := ⟨f, change E f⟩
  atEnd side := Map.equal_of_apply_eq fun point => by
    let first := (change E f).value.apply (((line E X).includeEnd side).value.apply point)
    let next := ((line E Y).includeEnd side).value.apply ((E.change f).value.apply point)
    apply (cart E Y).ext
    · exact ((change E f).over (((line E X).includeEnd side).value.apply point)).trans
        ((congrArg ((cylinder S).change f).apply (((line E X).includeEnd side).over point)).trans
          ((congrArg (fun map => map.apply point.1) ((signed S side).natural f)).trans
            ((congrArg ((signed S side).map Y).apply ((E.change f).over point)).symm.trans
              (((line E Y).includeEnd side).over _).symm)))
    · exact (change_reads E f (((line E X).includeEnd side).value.apply point)).trans
        ((congrArg (E.change f).value.apply (include_reads E X side point)).trans
          (include_reads E Y side ((E.change f).value.apply point)).symm)

/-- Relative uniformity of the endpoint map, without a Cartesian
    hypothesis, marks the exact stationary signed line arrow. -/
theorem move_marked {X Y : P.models.Obj} (f : P.models.Hom X Y) (oldMark : P.Marked f)
    (relative : Nonempty (UniformFillers (over := matchingMap (interpretedArrow E f)) Cofibrations.original)) :
    Marked P (ends E) (move E f) :=
  ⟨oldMark, ⟨uniform (E.change f) _ _ _ (commutes f) (Classical.choice relative)⟩⟩

/-- The earlier-model diagram of stationary lines respects original
    composition and all signed endpoint equations. -/
def stationaryFunctor : Functor P.models (category (ends E)) where
  obj := line E
  map := move E
  map_id X := Arrow.ext (SignatureNativePrefixUniverseModels.Arrow.ext rfl (Map.equal_of_apply_eq fun point =>
    (cart E X).ext
      (((change E (P.models.id X)).over point).trans
        (congrArg (fun map => map.apply point.1) ((cylinder S).change_id X)))
      ((change_reads E (P.models.id X) point).trans
        (congrArg (fun map => map.apply ((read E X).value.apply point)) (E.map_id X)))))
  map_comp {X _Y Z} f g := Arrow.ext (SignatureNativePrefixUniverseModels.Arrow.ext rfl (Map.equal_of_apply_eq fun point =>
    (cart E Z).ext
      (((change E (P.models.thenDo f g)).over point).trans
        ((congrArg (fun map => map.apply point.1) ((cylinder S).change_comp f g)).trans
          (((change E g).over ((change E f).value.apply point)).trans
            (congrArg ((cylinder S).change g).apply ((change E f).over point))).symm))
      ((change_reads E (P.models.thenDo f g) point).trans
        ((congrArg (fun map => map.apply ((read E X).value.apply point)) (E.map_comp f g)).trans
          (((change_reads E g ((change E f).value.apply point)).trans
            (congrArg (E.change g).value.apply (change_reads E f point))).symm)))))

/-- The stationary comparison renders actual marked roofs, over any
    earlier endpoints and with every original strict refinement. -/
def roofFunctor (relative : Preserves (P := P) E) (X Y : P.models.Obj) :
    Functor (Cocycle.category (D := P.models) P.Marked X Y)
      (Cocycle.category (D := category (ends E)) (Marked P (ends E)) (line E X) (line E Y)) :=
  render (stationaryFunctor E) P.Marked (Marked P (ends E))
    (fun f mark => move_marked E f mark (relative f mark)) X Y

end

section OriginalObstruction

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Scope)
open SignatureNativeGuardedCellCorners (onePoint)
open SignatureNativePrefixExpressions (external Morphism)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeNonSingletonEndpointUniformExample (declaration)
open SignatureNativeCheckedTorus (equalityHost)
open SignatureNativeMarkedEndpointRoofObstruction (labelledRoof identityRoof markedRefinement endpoint_not_cartesian)

noncomputable section

private abbrev base : Context.{0} := onePoint.{1}
private abbrev prior := Prefix.native base

private def site : Site prior.paths (Scope.empty base) where
  input := external prior.paths base
  generated := .fixed _
  parameter := Morphism.id _
  chart _ := Map.identityMap _
  over _ := rfl

private abbrev entry := (declaration site equalityHost.{0}).lower.evaluate.endpoint

/-- The actual marked earlier refinement in the checked non-Cartesian
    example lifts to an original marked stationary code-line arrow. -/
def checkedLineMap := move entry markedRefinement.val.value

theorem checkedLineMap_marked :
    Marked (prior.adjoinUniverse site.input) (ends entry) checkedLineMap :=
  move_marked entry markedRefinement.val.value markedRefinement.property
    SignatureNativeMarkedEndpointRoofObstruction.endpoint_matching_uniform

theorem checkedLineMap_earlier : checkedLineMap.native.old = markedRefinement.val.value := rfl

/-- Both named endpoints still use the same non-Cartesian original
    endpoint map, without replacing either earlier roof. -/
theorem checkedSigned_not_cartesian :
    ¬ Nonempty ((entry.change checkedLineMap.native.old).Lift) :=
  endpoint_not_cartesian

end
end OriginalObstruction

end NatCubical.Glue.Sections.SignatureNativeStationaryEndpointRoofLift
