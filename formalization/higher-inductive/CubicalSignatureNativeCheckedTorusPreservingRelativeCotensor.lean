import CubicalSignatureNativeCheckedTorusPreservingCotensor
import CubicalSignatureNativeCheckedTorusPreservingHypercovers

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusPreservingRelativeCotensor

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusPreservingCategory (preserving marked)
open SignatureNativeCheckedTorusPreservingCotensor (constant cotensorFunctor map_marked constant_natural)
open SignatureNativeCheckedTorusPreservingHypercovers (hypercovers)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers
  (Pullback)

open PrincipalMatching (SortCategory)

universe u v w

noncomputable section

section Bridges

variable {C : SortCategory.{v,w}} {X U V T : C.Obj}
  {cap : C.Hom X T} {firstMap : C.Hom U T} {nextMap : C.Hom V T}
  (first : Pullback cap firstMap) (next : Pullback cap nextMap) (q : C.Hom U V)
  (triangle : C.thenDo first.left cap = C.thenDo (C.thenDo first.right q) nextMap)

private def relativeLift : C.Hom first.apex next.apex :=
  next.lift (P := first.apex) first.left (C.thenDo first.right q) triangle

private theorem relative_left : C.thenDo (relativeLift first next q triangle) next.left = first.left :=
  next.lift_left first.left (C.thenDo first.right q) triangle

private theorem relative_right : C.thenDo (relativeLift first next q triangle) next.right = C.thenDo first.right q :=
  next.lift_right first.left (C.thenDo first.right q) triangle

private theorem relative_id (diagonal : C.Hom U U) (same : diagonal = C.id U)
    (square : C.thenDo first.left cap = C.thenDo (C.thenDo first.right diagonal) firstMap) :
    relativeLift first first diagonal square = C.id first.apex := by
  subst diagonal
  exact (first.unique first.left (C.thenDo first.right (C.id U)) square (C.id first.apex)
    (C.id_then first.left) ((C.id_then first.right).trans (C.then_id first.right).symm)).symm

private theorem relative_comp {W : C.Obj} {lastMap : C.Hom W T}
    (last : Pullback cap lastMap) (later : C.Hom V W) (combined : C.Hom U W)
    (laterTriangle : C.thenDo next.left cap = C.thenDo (C.thenDo next.right later) lastMap)
    (combinedTriangle : C.thenDo first.left cap = C.thenDo (C.thenDo first.right combined) lastMap)
    (same : C.thenDo q later = combined) :
    C.thenDo (relativeLift first next q triangle) (relativeLift next last later laterTriangle) =
      relativeLift first last combined combinedTriangle := by
  let before := relativeLift first next q triangle
  let after := relativeLift next last later laterTriangle
  apply last.unique first.left (C.thenDo first.right combined) combinedTriangle (C.thenDo before after)
  · exact (C.assoc before after last.left).trans
      ((congrArg (C.thenDo before) (relative_left next last later laterTriangle)).trans
        (relative_left first next q triangle))
  · calc
      C.thenDo (C.thenDo before after) last.right = C.thenDo before (C.thenDo after last.right) :=
        C.assoc before after last.right
      _ = C.thenDo before (C.thenDo next.right later) :=
        congrArg (C.thenDo before) (relative_right next last later laterTriangle)
      _ = C.thenDo (C.thenDo before next.right) later := (C.assoc before next.right later).symm
      _ = C.thenDo (C.thenDo first.right q) later :=
        congrArg (fun move => C.thenDo move later) (relative_right first next q triangle)
      _ = C.thenDo first.right (C.thenDo q later) := C.assoc first.right q later
      _ = C.thenDo first.right combined := congrArg (C.thenDo first.right) same

end Bridges

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host) (rank : Nat)

attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusRecordedGlobal.global
set_option allowUnsafeReducibility true in
attribute [local irreducible] SignatureNativeCheckedTorusPrefix.installed
set_option allowUnsafeReducibility true in
attribute [local reducible] SignatureNativeCheckedTorusRecordedArrows.models SignatureNativeSmallAttachmentModels.category
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private abbrev S := preserving site host converts
private abbrev Q := cotensorFunctor site host converts rank

variable {U V X : (S site host converts).Obj}
  (left : (S site host converts).Hom U X) (covered : marked site host converts left)

private abbrev namedMap := (Q site host converts rank).map left
private abbrev namedMark := @map_marked K P scope site host (@converts) rank U X left covered

/-- The real componentwise cotensor pullback, reselected by the original
    two checker horns, with its inherited mark on the left. -/
abbrev chosen :=
  (hypercovers site host converts).baseChange (constant site host converts rank X)
    (namedMap site host converts rank left) (namedMark site host converts rank left covered)

abbrev pullback := (chosen site host converts rank left covered).val

abbrev left_marked := (chosen site host converts rank left covered).property

abbrev apex_reads :=
  SignatureNativeCheckedTorusPreservingHypercovers.apex_reads site host converts
    (constant site host converts rank X) (namedMap site host converts rank left)
    (namedMark site host converts rank left covered)

abbrev left_reads :=
  SignatureNativeCheckedTorusPreservingHypercovers.left_reads site host converts
    (constant site host converts rank X) (namedMap site host converts rank left)
    (namedMark site host converts rank left covered)

abbrev right_reads :=
  SignatureNativeCheckedTorusPreservingHypercovers.right_reads site host converts
    (constant site host converts rank X) (namedMap site host converts rank left)
    (namedMark site host converts rank left covered)

/-- Keep the original marked apex as constant in all parameter coordinates. -/
abbrev fromConstant :=
  (pullback site host converts rank left covered).lift left (constant site host converts rank U)
    (constant_natural site host converts rank left)

abbrev fromConstant_left :=
  (pullback site host converts rank left covered).lift_left left (constant site host converts rank U)
    (constant_natural site host converts rank left)

abbrev fromConstant_right :=
  (pullback site host converts rank left covered).lift_right left (constant site host converts rank U)
    (constant_natural site host converts rank left)

variable (next : (S site host converts).Hom V X) (nextCovered : marked site host converts next)
  (refines : (S site host converts).Hom U V) (leftTriangle : (S site host converts).thenDo refines next = left)

private abbrev first := pullback site host converts rank left covered
private abbrev second := pullback site host converts rank next nextCovered
private abbrev comparison := (Q site host converts rank).map refines

include leftTriangle in
private theorem square :
    (S site host converts).thenDo (first site host converts rank left covered).left (constant site host converts rank X) =
      (S site host converts).thenDo
        ((S site host converts).thenDo (first site host converts rank left covered).right (comparison site host converts rank refines))
        (namedMap site host converts rank next) :=
  let P := first site host converts rank left covered
  let F := Q site host converts rank
  let C := S site host converts
  P.square.trans ((congrArg (C.thenDo P.right)
    ((congrArg F.map leftTriangle.symm).trans (F.map_comp refines next))).trans
      (C.assoc P.right (F.map refines) (F.map next)).symm)

private abbrev bridge :=
  @relativeLift (S site host converts) X ((Q site host converts rank).obj U) ((Q site host converts rank).obj V)
    ((Q site host converts rank).obj X) (constant site host converts rank X)
    (namedMap site host converts rank left) (namedMap site host converts rank next)
    (first site host converts rank left covered) (second site host converts rank next nextCovered)
    (comparison site host converts rank refines)

/-- Keep the exact two strict triangles when refining over the same source. -/
abbrev mapRefinement :=
  bridge site host converts rank left covered next nextCovered refines
    (square site host converts rank left covered next refines leftTriangle)

abbrev mapRefinement_left :=
  @relative_left (S site host converts) X ((Q site host converts rank).obj U) ((Q site host converts rank).obj V)
    ((Q site host converts rank).obj X) (constant site host converts rank X)
    (namedMap site host converts rank left) (namedMap site host converts rank next)
    (first site host converts rank left covered) (second site host converts rank next nextCovered)
    (comparison site host converts rank refines) (square site host converts rank left covered next refines leftTriangle)

abbrev mapRefinement_right :=
  @relative_right (S site host converts) X ((Q site host converts rank).obj U) ((Q site host converts rank).obj V)
    ((Q site host converts rank).obj X) (constant site host converts rank X)
    (namedMap site host converts rank left) (namedMap site host converts rank next)
    (first site host converts rank left covered) (second site host converts rank next nextCovered)
    (comparison site host converts rank refines) (square site host converts rank left covered next refines leftTriangle)


/-- The induced arrow of an identity refinement is the strict identity. -/
theorem mapRefinement_id :
    mapRefinement site host converts rank left covered left covered ((S site host converts).id U)
      ((S site host converts).id_then left) =
      (S site host converts).id (pullback site host converts rank left covered).apex :=
  @relative_id (S site host converts) X ((Q site host converts rank).obj U) ((Q site host converts rank).obj X)
    (constant site host converts rank X) (namedMap site host converts rank left)
    (first site host converts rank left covered)
    (comparison site host converts rank ((S site host converts).id U)) ((Q site host converts rank).map_id U)
    (square site host converts rank left covered left ((S site host converts).id U) ((S site host converts).id_then left))

variable {W : (S site host converts).Obj} (last : (S site host converts).Hom W X)
  (lastCovered : marked site host converts last) (later : (S site host converts).Hom V W)
  (laterTriangle : (S site host converts).thenDo later last = next)

include leftTriangle laterTriangle in
private theorem combined_triangle :
    (S site host converts).thenDo ((S site host converts).thenDo refines later) last = left :=
  let C := S site host converts
  (C.assoc refines later last).trans ((congrArg (C.thenDo refines) laterTriangle).trans leftTriangle)

/-- The induced strict refinements compose at the same exterior rank. -/
theorem mapRefinement_comp :
    (S site host converts).thenDo
      (mapRefinement site host converts rank left covered next nextCovered refines leftTriangle)
      (mapRefinement site host converts rank next nextCovered last lastCovered later laterTriangle) =
    mapRefinement site host converts rank left covered last lastCovered ((S site host converts).thenDo refines later)
      (combined_triangle site host converts left next refines leftTriangle last later laterTriangle) :=
  @relative_comp (S site host converts) X ((Q site host converts rank).obj U) ((Q site host converts rank).obj V)
    ((Q site host converts rank).obj X) (constant site host converts rank X)
    (namedMap site host converts rank left) (namedMap site host converts rank next)
    (first site host converts rank left covered) (second site host converts rank next nextCovered)
    (comparison site host converts rank refines) (square site host converts rank left covered next refines leftTriangle)
    ((Q site host converts rank).obj W) (namedMap site host converts rank last)
    (pullback site host converts rank last lastCovered) (comparison site host converts rank later)
    (comparison site host converts rank ((S site host converts).thenDo refines later))
    (square site host converts rank next nextCovered last later laterTriangle)
    (square site host converts rank left covered last ((S site host converts).thenDo refines later)
      (combined_triangle site host converts left next refines leftTriangle last later laterTriangle))
    ((Q site host converts rank).map_comp refines later).symm

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusPreservingRelativeCotensor
