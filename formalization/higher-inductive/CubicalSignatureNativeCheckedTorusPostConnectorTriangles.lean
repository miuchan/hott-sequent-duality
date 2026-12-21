import CubicalSignatureNativeCheckedTorusCheckedPostConnector
import CubicalSignatureNativeCheckedTorusRecordedRefinement

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusPostConnectorTriangles

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeCheckedTorusPrefix (installed)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel RecordedArrow)
open SignatureNativeCheckedTorusConnectorLift (ReselectedConnector)
open SignatureNativeCheckedTorusFifthStrict (Diagram)
open SignatureNativeCheckedTorusRecordedArrows.Native (fifth presentation RecordedMarked)
open SignatureNativeCheckedTorusRecordedGlobal (global fifthGlobal mark_agrees)
open SignatureNativeCheckedTorusFifthFull (recordedLift)
open SignatureNativeCheckedTorusConnectorTriangles (RecordedRoof earlier_comp)
open SignatureNativeCheckedTorusRecordedRefinement (commonFrom)
open SignatureNativeCheckedTorusStationaryCommonRoof (motion)
open SignatureNativeCheckedTorusPhysicalFullAssembly (GeometricRoof)
open SignatureNativeCheckedTorusRoofGraphFunctor (posts)
open SignatureNativeCheckedTorusRoofPostConnector
  (common firstReadArrow nextReadArrow fixed_left_read fixed_right_read)
open SignatureNativeSmallAttachmentRoofConnector (Roof Marks)
open SignatureNativeSmallAttachmentRoofConnectorModels (normalRoof)
open SignatureNativeSmallAttachmentPhysicalRefinement (ReifiedMotion)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentModels (Model Arrow Marked category)
open SignatureNativeTorusRecordedModels (Globular)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open GuardedCarrierReflection
open OperationalHypercovers (Cocycle)
open SignatureLocalizedRoofRefinements (StrictLift)

universe u v w x y

noncomputable section

section Categorical

variable {S : SortCategory.{v,w}} {C : SortCategory.{x,y}} (render : Functor S C)
  (marked : ∀ {A B : C.Obj}, C.Hom A B → Prop) (weak : ∀ {A B : S.Obj}, S.Hom A B → Prop)
  (agrees : ∀ {A B : S.Obj} (f : S.Hom A B), marked (render.map f) ↔ weak f)
  (strict : StrictLift render)

private theorem cast_cover {A A' B : C.Obj} (arrow : C.Hom A B) (reads : A = A')
    (cover : marked arrow) : marked (MarkedComma.castArrow reads rfl arrow) := by
  cases reads
  exact cover

variable {X Y : S.Obj} (roof : Cocycle (D := C) marked (render.obj X) (render.obj Y))
  (label : S.Obj) (reads : roof.apex = render.obj label)

/-- Read each actual leg at a prescribed strict apex label. -/
private def readAt : Cocycle (D := S) weak X Y where
  apex := label
  left := strict.lift (MarkedComma.castArrow reads rfl roof.left)
  right := strict.lift (MarkedComma.castArrow reads rfl roof.right)
  cover := (agrees _).mp ((strict.reads _).symm ▸ cast_cover marked roof.left reads roof.cover)

private theorem reads_left : render.map (readAt render marked weak agrees strict roof label reads).left =
    MarkedComma.castArrow reads rfl roof.left := strict.reads _

private theorem reads_right : render.map (readAt render marked weak agrees strict roof label reads).right =
    MarkedComma.castArrow reads rfl roof.right := strict.reads _

private theorem cast_comp {U A B Z : C.Obj} (same : A = B) (first : C.Hom U A) (next : C.Hom A Z) :
    C.thenDo (MarkedComma.castArrow rfl same first) (MarkedComma.castArrow same rfl next) = C.thenDo first next := by
  cases same
  rfl

private def renderRoof (source : Cocycle (D := S) weak X Y) : Cocycle (D := C) marked (render.obj X) (render.obj Y) :=
  ⟨render.obj source.apex, render.map source.left, render.map source.right, (agrees source.left).mpr source.cover⟩

private theorem readAt_image :
    renderRoof render marked weak agrees (readAt render marked weak agrees strict roof label reads) = roof := by
  rcases roof with ⟨apex, left, right, cover⟩
  change apex = render.obj label at reads
  subst apex
  change Cocycle.mk (render.obj label) (render.map (strict.lift left)) (render.map (strict.lift right)) _ =
    Cocycle.mk (render.obj label) left right cover
  congr 1 <;> exact strict.reads _

private theorem read_triangle_left {source : C.Obj} (arm : C.Hom source roof.apex) :
    C.thenDo (MarkedComma.castArrow rfl reads arm)
      (render.map (readAt render marked weak agrees strict roof label reads).left) = C.thenDo arm roof.left :=
  (congrArg (C.thenDo (MarkedComma.castArrow rfl reads arm))
    (reads_left render marked weak agrees strict roof label reads)).trans (cast_comp reads arm roof.left)

private theorem read_triangle_right {source : C.Obj} (arm : C.Hom source roof.apex) :
    C.thenDo (MarkedComma.castArrow rfl reads arm)
      (render.map (readAt render marked weak agrees strict roof label reads).right) = C.thenDo arm roof.right :=
  (congrArg (C.thenDo (MarkedComma.castArrow rfl reads arm))
    (reads_right render marked weak agrees strict roof label reads)).trans (cast_comp reads arm roof.right)

end Categorical

private theorem connector_comp {C : SortCategory.{v,w}} {D : Diagram.{u,v,w} C}
    {marked : ∀ {A B}, C.Hom A B → Prop} {W : C.Obj} {A B Z : RecordedModel D}
    {left : C.Hom W A.old} {right : C.Hom W B.old}
    (connector : ReselectedConnector D marked left right) (first : RecordedArrow D A Z) (next : RecordedArrow D B Z)
    (same : C.thenDo left first.old = C.thenDo right next.old) :
    connector.toFirst.thenMap first = connector.toNext.thenMap next := by
  rcases connector with ⟨model, oldReads, toFirst, toNext, firstOld, nextOld, _⟩
  subst W
  cases eq_of_heq firstOld
  cases eq_of_heq nextOld
  exact RecordedArrow.ext same

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
attribute [local irreducible] SignatureNativeCheckedTorusRecordedGlobal.global
set_option allowUnsafeReducibility true in
attribute [local irreducible] SignatureNativeCheckedTorusPrefix.installed
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

private abbrev D := @diagram K P scope site host (@converts)
private abbrev view := @global K P scope site host (@converts)
private abbrev attached := attachment site.input Globular.{u}
private abbrev mark := @Marked K P site.input (attached site)
private abbrev weak := @RecordedMarked K P scope site host (@converts)
private abbrev old := @installed K P scope site host (@converts)

section Mixed

variable {X Y Z : RecordedModel (D site host converts)}
  {R : GeometricRoof site host converts X Y}
  (along : Arrow ((view site host converts).obj Y) ((view site host converts).obj Z))
  (first : ReifiedMotion site.input Globular.{u} R)
  (next : ReifiedMotion site.input Globular.{u} (@posts K P scope site
    ((view site host converts).obj X) ((view site host converts).obj Y) ((view site host converts).obj Z) along R))
  {A B : RecordedModel (D site host converts)}
  (firstReads : first.upper.apex = (view site host converts).obj A)
  (nextReads : next.upper.apex = (view site host converts).obj B)

private abbrev firstNormal := normalRoof site.input Globular.{u} first.physicalLine first.small
private abbrev nextNormal := normalRoof site.input Globular.{u} next.physicalLine next.small
private abbrev firstGeo := posts site along (firstNormal site host converts first)
private abbrev nextGeo := nextNormal site host converts along next
private abbrev shared := common site along first next

private abbrev firstEndpoint := (congrArg (fun q : GeometricRoof site host converts X Y => q.apex) first.upper_eq).trans firstReads
private abbrev nextEndpoint := (congrArg (fun q : GeometricRoof site host converts X Z => q.apex) next.upper_eq).trans nextReads

/-- Read the strict postcomposed upper roof at its original checked label. -/
abbrev firstRoof := @readAt (SignatureNativeCheckedTorusRecordedArrows.Native.recorded site host converts) (category (attached site))
  (view site host converts) (mark site) (weak site host converts) (@mark_agrees K P scope site host (@converts))
  (recordedLift site host converts) X Z (firstGeo site host converts along first) A (firstEndpoint site host converts first firstReads)

abbrev nextRoof := @readAt (SignatureNativeCheckedTorusRecordedArrows.Native.recorded site host converts) (category (attached site))
  (view site host converts) (mark site) (weak site host converts) (@mark_agrees K P scope site host (@converts))
  (recordedLift site host converts) X Z (nextGeo site host converts along next) B (nextEndpoint site host converts along next nextReads)

/-- These labeled strict roofs render to the actual two canonical upper roofs. -/
theorem first_rendered : renderRoof (view site host converts) (mark site) (weak site host converts)
    (@mark_agrees K P scope site host (@converts)) (firstRoof site host converts along first firstReads) = posts site along first.upper :=
  (readAt_image (view site host converts) (mark site) (weak site host converts)
    (@mark_agrees K P scope site host (@converts)) (recordedLift site host converts)
    (firstGeo site host converts along first) A (firstEndpoint site host converts first firstReads)).trans
      (congrArg (posts site along) first.upper_eq)

theorem next_rendered : renderRoof (view site host converts) (mark site) (weak site host converts)
    (@mark_agrees K P scope site host (@converts)) (nextRoof site host converts along next nextReads) = next.upper :=
  (readAt_image (view site host converts) (mark site) (weak site host converts)
    (@mark_agrees K P scope site host (@converts)) (recordedLift site host converts)
    (nextGeo site host converts along next) B (nextEndpoint site host converts along next nextReads)).trans next.upper_eq

private abbrev firstArm := MarkedComma.castArrow (A := category (attached site)) rfl
  (firstEndpoint site host converts first firstReads) (firstReadArrow site along first next)

private abbrev nextArm := MarkedComma.castArrow (A := category (attached site)) rfl
  (nextEndpoint site host converts along next nextReads) (nextReadArrow site along first next)

private abbrev firstAt := firstRoof site host converts along first firstReads
private abbrev nextAt := nextRoof site host converts along next nextReads

private theorem geometry_left : (firstArm site host converts along first next firstReads).thenDo
    ((view site host converts).map (firstAt site host converts along first firstReads).left) =
      (nextArm site host converts along first next nextReads).thenDo
        ((view site host converts).map (nextAt site host converts along next nextReads).left) :=
  (read_triangle_left (view site host converts) (mark site) (weak site host converts)
    (@mark_agrees K P scope site host (@converts)) (recordedLift site host converts)
    (firstGeo site host converts along first) A (firstEndpoint site host converts first firstReads)
    (firstReadArrow site along first next)).trans
    ((fixed_left_read site along first next).trans
      (read_triangle_left (view site host converts) (mark site) (weak site host converts)
        (@mark_agrees K P scope site host (@converts)) (recordedLift site host converts)
        (nextGeo site host converts along next) B (nextEndpoint site host converts along next nextReads)
        (nextReadArrow site along first next)).symm)

private theorem geometry_right : (firstArm site host converts along first next firstReads).thenDo
    ((view site host converts).map (firstAt site host converts along first firstReads).right) =
      (nextArm site host converts along first next nextReads).thenDo
        ((view site host converts).map (nextAt site host converts along next nextReads).right) :=
  (read_triangle_right (view site host converts) (mark site) (weak site host converts)
    (@mark_agrees K P scope site host (@converts)) (recordedLift site host converts)
    (firstGeo site host converts along first) A (firstEndpoint site host converts first firstReads)
    (firstReadArrow site along first next)).trans
    ((fixed_right_read site along first next).trans
      (read_triangle_right (view site host converts) (mark site) (weak site host converts)
        (@mark_agrees K P scope site host (@converts)) (recordedLift site host converts)
        (nextGeo site host converts along next) B (nextEndpoint site host converts along next nextReads)
        (nextReadArrow site along first next)).symm)

private abbrev earlierLeft :=
  @earlier_comp K P scope site host (@converts) (shared site host converts along first next).apex A B X
    (firstArm site host converts along first next firstReads) (nextArm site host converts along first next nextReads)
    (firstAt site host converts along first firstReads).left (nextAt site host converts along next nextReads).left
    (geometry_left site host converts along first next firstReads nextReads)

private abbrev earlierRight :=
  @earlier_comp K P scope site host (@converts) (shared site host converts along first next).apex A B Z
    (firstArm site host converts along first next firstReads) (nextArm site host converts along first next nextReads)
    (firstAt site host converts along first firstReads).right (nextAt site host converts along next nextReads).right
    (geometry_right site host converts along first next firstReads nextReads)

variable (keeps : along.display.value.Preserves
  ((view site host converts).obj Y).family.kan ((view site host converts).obj Z).family.kan)

abbrev connector := @SignatureNativeCheckedTorusCheckedPostConnector.readConnector K P scope site host (@converts)
  ((view site host converts).obj X) ((view site host converts).obj Y) ((view site host converts).obj Z)
  R along first next A B firstReads nextReads (@keeps)

/-- The two checked arms have the same strict composite to the original left endpoint. -/
abbrev outer_left := connector_comp (connector site host converts along first next firstReads nextReads keeps)
  (firstAt site host converts along first firstReads).left (nextAt site host converts along next nextReads).left
  (earlierLeft site host converts along first next firstReads nextReads)

/-- The two checked arms have the same strict composite to the new right endpoint. -/
abbrev outer_right := connector_comp (connector site host converts along first next firstReads nextReads keeps)
  (firstAt site host converts along first firstReads).right (nextAt site host converts along next nextReads).right
  (earlierRight site host converts along first next firstReads nextReads)

/-- Read the selected connector as an actual marked common refinement of both upper roofs. -/
abbrev commonRefinement :=
  @commonFrom (old site host converts).models (D site host converts)
    (@SignatureNativeMixedPrefixes.Prefix.Marked K (old site host converts)) X Z
    (firstAt site host converts along first firstReads) (nextAt site host converts along next nextReads)
    (fun {_ _ _ _ _} a b => (old site host converts).composeMarked a b) _ _ _
    (@connector K P scope site host (@converts) X Y Z R along first next A B firstReads nextReads (@keeps))
    (earlierLeft site host converts along first next firstReads nextReads)
    (earlierRight site host converts along first next firstReads nextReads)

end Mixed
section Canonical

variable (small : ∀ model : P.models.Obj, Small.{u} (site.input.space model))
  {X Y Z : RecordedModel (D site host converts)} (R : GeometricRoof site host converts X Y)
  (along : Arrow ((view site host converts).obj Y) ((view site host converts).obj Z))
  (keeps : along.display.value.Preserves ((view site host converts).obj Y).family.kan ((view site host converts).obj Z).family.kan)

private abbrev firstMotion := @motion K P scope site host (@converts) small X Y R
private abbrev nextMotion := @motion K P scope site host (@converts) small X Z (posts site along R)
private abbrev firstLabel := @SignatureNativeCheckedTorusCanonicalPostRoof.upperChosen K P scope site host (@converts) small X Y R
private abbrev nextLabel := @SignatureNativeCheckedTorusCanonicalPostRoof.upperAfterChosen K P scope site host (@converts) small X Y Z R along
private abbrev firstRead := @SignatureNativeCheckedTorusCanonicalPostRoof.upper_read K P scope site host (@converts) small X Y R
private abbrev nextRead := @SignatureNativeCheckedTorusCanonicalPostRoof.upperAfter_read K P scope site host (@converts) small X Y Z R along

abbrev canonicalFirstRoof := @firstRoof K P scope site host (@converts) X Y Z R along
  (firstMotion site host converts small R) (firstLabel site host converts small R) (firstRead site host converts small R)

abbrev canonicalNextRoof := @nextRoof K P scope site host (@converts) X Y Z R along
  (nextMotion site host converts small R along) (nextLabel site host converts small R along) (nextRead site host converts small R along)

abbrev canonicalLeft := @outer_left K P scope site host (@converts) X Y Z R along
  (firstMotion site host converts small R) (nextMotion site host converts small R along)
  (firstLabel site host converts small R) (nextLabel site host converts small R along)
  (firstRead site host converts small R) (nextRead site host converts small R along) (@keeps)

abbrev canonicalRight := @outer_right K P scope site host (@converts) X Y Z R along
  (firstMotion site host converts small R) (nextMotion site host converts small R along)
  (firstLabel site host converts small R) (nextLabel site host converts small R along)
  (firstRead site host converts small R) (nextRead site host converts small R along) (@keeps)

/-- Canonical postcomposition agrees through a strict marked common roof in the original recorded category. -/
abbrev canonical := @commonRefinement K P scope site host (@converts) X Y Z R along
  (firstMotion site host converts small R) (nextMotion site host converts small R along)
  (firstLabel site host converts small R) (nextLabel site host converts small R along)
  (firstRead site host converts small R) (nextRead site host converts small R along) (@keeps)

end Canonical

section Vertex

private abbrev S := fifth site host converts
private abbrev render := @fifthGlobal K P scope site host (@converts)
private abbrev record := @presentation K P scope site host (@converts)

variable (small : ∀ model : P.models.Obj, Small.{u} (site.input.space model))
  {X Y : (S site host converts).Obj} {rank : Nat} (vertex : CubeSub rank 0)

private abbrev cotensor := @SignatureNativeCheckedTorusSelectedCotensor.native K P scope site host (@converts) rank Y

variable (R : Roof site.input Globular.{u}
  (X := (render site host converts).obj X)
  (Y := (render site host converts).obj (@cotensor K P scope site host (@converts) Y rank)))

/-- Both exact outer triangles at a native cotensor vertex, through a single marked roof. -/
abbrev atVertex := @canonical K P scope site host (@converts) small
  ((record site host converts).obj X)
  ((record site host converts).obj (@cotensor K P scope site host (@converts) Y rank))
  ((record site host converts).obj Y) R
  (@SignatureNativeCheckedTorusCanonicalPostRoof.vertexArrow K P scope site host (@converts) Y rank vertex)
  (@SignatureNativeCheckedTorusCanonicalPostRoof.vertexArrow_keeps K P scope site host (@converts) Y rank vertex)

end Vertex

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusPostConnectorTriangles
