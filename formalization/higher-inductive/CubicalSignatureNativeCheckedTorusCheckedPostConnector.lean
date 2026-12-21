import CubicalSignatureNativeCheckedTorusPostConnectorSelection
import CubicalSignatureNativeCheckedTorusConnectorFromChart
import CubicalSignatureNativeCheckedTorusCanonicalPostRoof

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusCheckedPostConnector

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusPrefix (installed)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram checked)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel RecordedArrow PreservesHorns)
open SignatureNativeCheckedTorusRecordedGlobal (global fifthGlobal)
open SignatureNativeCheckedTorusRecordedArrows.Native (fifth presentation)
open SignatureNativeCheckedTorusPhysicalFullAssembly (GeometricRoof)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeCheckedTorusMarkedReplacement (recovered)
open SignatureNativeCheckedTorusRoofRetag (original nativeLeg nativeLeg_reads nativeLeg_horns nativeLeg_marked)
open SignatureNativeCheckedTorusRoofGraphFunctor (posts)
open SignatureNativeSmallAttachmentRoofConnector (Roof Marks normalKan)
open SignatureNativeSmallAttachmentRoofConnectorModels (normalModel)
open SignatureNativeSmallAttachmentPhysicalRefinement (ReifiedMotion)
open SignatureNativeCheckedTorusRoofPostMatching (step)
open SignatureNativeCheckedTorusRoofPostConnector
  (common firstIso nextIso connectorIso index connector_projection connector_first connector_next
    firstReadArrow nextReadArrow firstReadArrow_preserves nextReadArrow_preserves firstReadArrow_marked)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeSmallAttachmentModels (Attachment Model Arrow Marked category)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativePrefixRelativeMapSpaces (tensor)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open GuardedCarrierReflection
open OperationalHypercovers (Cocycle)
open CubicalMaps (Iso)

universe u

noncomputable section

section Retag

variable {K : Context.{u}} {P : Prefix K} {arity : Shape P.paths} {attached : Attachment arity}
  {W A B : Model attached} (same : A = B)

private def retag (arrow : Arrow W A) : Arrow W B :=
  MarkedComma.castArrow (A := category attached) rfl same arrow

private theorem retag_preserves (arrow : Arrow W A)
    (keeps : arrow.display.value.Preserves W.family.kan A.family.kan) :
    (retag same arrow).display.value.Preserves W.family.kan B.family.kan := by
  cases same
  intro d box allowed
  exact keeps box allowed

private theorem retag_marked (arrow : Arrow W A) (cert : Marked attached arrow) :
    Marked attached (retag same arrow) := by
  cases same
  exact cert

end Retag

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

private abbrev D := @diagram K P scope site host (@converts)
private abbrev attached := attachment site.input Globular.{u}
private abbrev view := @global K P scope site host (@converts)
private abbrev native := (@installed K P scope site host (@converts)).models

attribute [local irreducible] SignatureNativeCheckedTorusRecordedGlobal.global
attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
set_option allowUnsafeReducibility true in
attribute [local irreducible] SignatureNativeCheckedTorusPrefix.installed

section Mixed

variable {X Y Z : Model (attached site)} {R : Roof site.input Globular.{u} (X := X) (Y := Y)}
  (along : Arrow Y Z) (first : ReifiedMotion site.input Globular.{u} R)
  (next : ReifiedMotion site.input Globular.{u} (@posts K P scope site X Y Z along R))
  {A B : RecordedModel (D site host converts)}
  (firstReads : first.upper.apex = (view site host converts).obj A)
  (nextReads : next.upper.apex = (view site host converts).obj B)

private abbrev W := (common site along first next).apex
private abbrev old := recovered site host converts (W site along first next)
private abbrev change := step site R along
include firstReads in
private theorem firstEndpoint : normalModel site.input Globular.{u} first.physicalLine first.small =
    (view site host converts).obj A :=
  (congrArg (fun q : Roof site.input Globular.{u} (X := X) (Y := Y) => q.apex) first.upper_eq).trans firstReads

include nextReads in
private theorem nextEndpoint : normalModel site.input Globular.{u} next.physicalLine next.small =
    (view site host converts).obj B :=
  (congrArg (fun q : Roof site.input Globular.{u} (X := X) (Y := Z) => q.apex) next.upper_eq).trans nextReads

private abbrev firstEq := @firstEndpoint K P scope site host (@converts) X Y R first A firstReads
private abbrev nextEq := @nextEndpoint K P scope site host (@converts) X Y Z R along next B nextReads
private abbrev labelLeft := retag (firstEq site host converts first firstReads) (firstReadArrow site along first next)
private abbrev labelRight := retag (nextEq site host converts along next nextReads) (nextReadArrow site along first next)


variable (keeps : along.display.value.Preserves Y.family.kan Z.family.kan)

private theorem leftKeeps : (labelLeft site host converts along first next firstReads).display.value.Preserves
    (W site along first next).family.kan ((view site host converts).obj A).family.kan :=
  retag_preserves (firstEq site host converts first firstReads)
  (firstReadArrow site along first next) (firstReadArrow_preserves site along first next)

include keeps in
private theorem rightKeeps : (labelRight site host converts along first next nextReads).display.value.Preserves
    (W site along first next).family.kan ((view site host converts).obj B).family.kan :=
  retag_preserves (nextEq site host converts along next nextReads)
  (nextReadArrow site along first next) (nextReadArrow_preserves site along first next keeps)

private abbrev leftMarked := retag_marked (firstEq site host converts first firstReads)
  (firstReadArrow site along first next) (firstReadArrow_marked site along first next)

private abbrev coordinates := @SignatureNativeCheckedTorusPostConnectorSelection.chart K P scope site host (@converts)
  X Y Z R along first next A B firstReads nextReads

/-- The actual selected connector over the original two legs of mixed postcomposition. -/
abbrev readConnector := @SignatureNativeCheckedTorusConnectorFromChart.readConnector K P scope site host (@converts)
  (W site along first next) A B (labelLeft site host converts along first next firstReads)
  (labelRight site host converts along first next nextReads) _ _ _ _ _ _ _
  (change site along (R := R)) (coordinates site host converts along first next firstReads nextReads)
  (leftKeeps site host converts along first next firstReads) (rightKeeps site host converts along first next nextReads keeps)
  (normalKan site.input Globular.{u} (posts site along R)) (leftMarked site host converts along first next firstReads)

end Mixed

section Canonical

variable (small : ∀ model : P.models.Obj, Small.{u} (site.input.space model))
  {X Y Z : RecordedModel (D site host converts)} (R : GeometricRoof site host converts X Y)
  (along : Arrow ((view site host converts).obj Y) ((view site host converts).obj Z))
  (keeps : along.display.value.Preserves ((view site host converts).obj Y).family.kan ((view site host converts).obj Z).family.kan)

private abbrev firstAt := @SignatureNativeCheckedTorusStationaryCommonRoof.motion K P scope site host (@converts) small X Y R
private abbrev nextAt := @SignatureNativeCheckedTorusStationaryCommonRoof.motion K P scope site host (@converts) small X Z
  (posts site along R)

/-- The canonical checked intermediate between the two reselected upper roofs. -/
abbrev canonical := @readConnector K P scope site host (@converts)
  ((view site host converts).obj X) ((view site host converts).obj Y) ((view site host converts).obj Z)
  R along (firstAt site host converts small R) (nextAt site host converts small R along)
  (@SignatureNativeCheckedTorusCanonicalPostRoof.upperChosen K P scope site host (@converts) small X Y R)
  (@SignatureNativeCheckedTorusCanonicalPostRoof.upperAfterChosen K P scope site host (@converts) small X Y Z R along)
  (@SignatureNativeCheckedTorusCanonicalPostRoof.upper_read K P scope site host (@converts) small X Y R)
  (@SignatureNativeCheckedTorusCanonicalPostRoof.upperAfter_read K P scope site host (@converts) small X Y Z R along)
  (@keeps)

end Canonical

section Vertex

private abbrev S := fifth site host converts
private abbrev rendering := @fifthGlobal K P scope site host (@converts)
private abbrev record := @presentation K P scope site host (@converts)

variable (small : ∀ model : P.models.Obj, Small.{u} (site.input.space model))
  {X Y : (S site host converts).Obj} {rank : Nat} (vertex : CubeSub rank 0)

private abbrev cotensor := @SignatureNativeCheckedTorusSelectedCotensor.native K P scope site host (@converts) rank Y

variable (R : Roof site.input Globular.{u}
  (X := (rendering site host converts).obj X)
  (Y := (rendering site host converts).obj (@cotensor K P scope site host (@converts) Y rank)))

/-- The mixed connector is checked at every actual cotensor vertex. -/
abbrev atVertex := @canonical K P scope site host (@converts) small
  ((record site host converts).obj X)
  ((record site host converts).obj (@cotensor K P scope site host (@converts) Y rank))
  ((record site host converts).obj Y) R
  (@SignatureNativeCheckedTorusCanonicalPostRoof.vertexArrow K P scope site host (@converts) Y rank vertex)
  (@SignatureNativeCheckedTorusCanonicalPostRoof.vertexArrow_keeps K P scope site host (@converts) Y rank vertex)

end Vertex

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusCheckedPostConnector
