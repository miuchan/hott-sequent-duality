import CubicalSignatureNativeCheckedTorusStationaryCommonRoof
import CubicalSignatureNativeCheckedTorusRoofPostConnector
import CubicalSignatureNativeCheckedTorusSelectedCotensorKan

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusCanonicalPostRoof

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel)
open SignatureNativeCheckedTorusRecordedArrows.Native (fifth presentation)
open SignatureNativeCheckedTorusRecordedGlobal (global fifthGlobal)
open SignatureNativeCheckedTorusPhysicalFullAssembly (GeometricRoof)
open SignatureNativeCheckedTorusRoofGraphFunctor (posts)
open SignatureNativeSmallAttachmentModels (Arrow)
open SignatureNativeSmallAttachmentRoofConnector (Roof)
open SignatureNativeTorusRecordedModels (Globular)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)
  (small : ∀ model : P.models.Obj, Small.{u} (site.input.space model))

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
attribute [local irreducible] SignatureNativeCheckedTorusRecordedGlobal.global
set_option allowUnsafeReducibility true in
attribute [local irreducible] SignatureNativeCheckedTorusPrefix.installed
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

private abbrev D := @diagram K P scope site host (@converts)
private abbrev view := @global K P scope site host (@converts)

section Recorded

variable {X Y Z : RecordedModel (D site host converts)} (R : GeometricRoof site host converts X Y)
  (along : Arrow ((view site host converts).obj Y) ((view site host converts).obj Z))

abbrev postRoof : GeometricRoof site host converts X Z := posts site along R

private abbrev initial := @SignatureNativeCheckedTorusStationaryCommonRoof.motion K P scope site host (@converts) small X Y R
private abbrev next := @SignatureNativeCheckedTorusStationaryCommonRoof.motion K P scope site host (@converts) small X Z
  (postRoof site host converts R along)

abbrev upper := (initial site host converts small R).upper
abbrev upperAfter := (next site host converts small R along).upper

abbrev upperChosen := @SignatureNativeCheckedTorusStationaryCommonRoof.upper_apex K P scope site host (@converts) small X Y R
abbrev upperAfterChosen := @SignatureNativeCheckedTorusStationaryCommonRoof.upper_apex K P scope site host (@converts) small X Z
  (postRoof site host converts R along)

/-- The two target apices read as the actual canonical selected fifth models. -/
abbrev upper_read := @SignatureNativeCheckedTorusStationaryCommonRoof.upper_reads K P scope site host (@converts) small X Y R
abbrev upperAfter_read := @SignatureNativeCheckedTorusStationaryCommonRoof.upper_reads K P scope site host (@converts) small X Z
  (postRoof site host converts R along)

abbrev lower_read := @SignatureNativeCheckedTorusStationaryCommonRoof.lower_is_pushed K P scope site host (@converts) small X Y R
abbrev lowerAfter_read := @SignatureNativeCheckedTorusStationaryCommonRoof.lower_is_pushed K P scope site host (@converts) small X Z
  (postRoof site host converts R along)

/-- The canonical common roof between postcomposition of the upper and
    the upper of the postcomposed original roof. -/
abbrev common := @SignatureNativeCheckedTorusRoofPostConnector.common K P scope site
  ((view site host converts).obj X) ((view site host converts).obj Y) ((view site host converts).obj Z)
  R along (initial site host converts small R) (next site host converts small R along)

abbrev toPostUpper := @SignatureNativeCheckedTorusRoofPostConnector.toPostUpper K P scope site
  ((view site host converts).obj X) ((view site host converts).obj Y) ((view site host converts).obj Z)
  R along (initial site host converts small R) (next site host converts small R along)

abbrev toUpperPost := @SignatureNativeCheckedTorusRoofPostConnector.toUpperPost K P scope site
  ((view site host converts).obj X) ((view site host converts).obj Y) ((view site host converts).obj Z)
  R along (initial site host converts small R) (next site host converts small R along)

/-- Both canonical refinements preserve the same installed Kan choices
    whenever the right endpoint operation does. -/
abbrev toPostUpper_keeps := @SignatureNativeCheckedTorusRoofPostConnector.toPostUpper_preserves K P scope site
  ((view site host converts).obj X) ((view site host converts).obj Y) ((view site host converts).obj Z)
  R along (initial site host converts small R) (next site host converts small R along)

abbrev toUpperPost_keeps (keeps : along.display.value.Preserves
    ((view site host converts).obj Y).family.kan ((view site host converts).obj Z).family.kan) :=
  @SignatureNativeCheckedTorusRoofPostConnector.toUpperPost_preserves K P scope site
    ((view site host converts).obj X) ((view site host converts).obj Y) ((view site host converts).obj Z)
    R along (initial site host converts small R) (next site host converts small R along) (@keeps)

end Recorded

section Vertex

private abbrev S := fifth site host converts
private abbrev render := @fifthGlobal K P scope site host (@converts)
private abbrev record := @presentation K P scope site host (@converts)

variable {X Y : (S site host converts).Obj} {rank : Nat} (vertex : CubeSub rank 0)

private abbrev cotensor := @SignatureNativeCheckedTorusSelectedCotensor.native K P scope site host (@converts) rank Y
private abbrev evaluate := @SignatureNativeCheckedTorusSelectedCotensorArrows.evaluate K P scope site host (@converts) Y rank vertex

abbrev vertexArrow := (render site host converts).map (@evaluate K P scope site host (@converts) Y rank vertex)

/-- The original vertex operation preserves the actual chosen Kan operations. -/
abbrev vertexArrow_keeps := @SignatureNativeCheckedTorusSelectedCotensorKan.evaluate_kan K P scope site host (@converts) Y rank vertex

variable (R : Roof site.input Globular.{u}
  (X := (render site host converts).obj X)
  (Y := (render site host converts).obj (@cotensor K P scope site host (@converts) Y rank)))

private abbrev xRecorded := (record site host converts).obj X
private abbrev yRecorded := (record site host converts).obj (@cotensor K P scope site host (@converts) Y rank)
private abbrev zRecorded := (record site host converts).obj Y

abbrev vertexCommon := @common K P scope site host (@converts) small
  (xRecorded site host converts (X := X)) (yRecorded site host converts (Y := Y) (rank := rank)) (zRecorded site host converts (Y := Y))
  R (@vertexArrow K P scope site host (@converts) Y rank vertex)

abbrev vertexToPostUpper := @toPostUpper K P scope site host (@converts) small
  (xRecorded site host converts (X := X)) (yRecorded site host converts (Y := Y) (rank := rank)) (zRecorded site host converts (Y := Y))
  R (@vertexArrow K P scope site host (@converts) Y rank vertex)

abbrev vertexToUpperPost := @toUpperPost K P scope site host (@converts) small
  (xRecorded site host converts (X := X)) (yRecorded site host converts (Y := Y) (rank := rank)) (zRecorded site host converts (Y := Y))
  R (@vertexArrow K P scope site host (@converts) Y rank vertex)

/-- Source and target graph lower readbacks for the actual native vertex. -/
abbrev vertexLower_read := @lower_read K P scope site host (@converts) small
  (xRecorded site host converts (X := X)) (yRecorded site host converts (Y := Y) (rank := rank)) R

abbrev vertexLowerAfter_read := @lowerAfter_read K P scope site host (@converts) small
  (xRecorded site host converts (X := X)) (yRecorded site host converts (Y := Y) (rank := rank)) (zRecorded site host converts (Y := Y))
  R (@vertexArrow K P scope site host (@converts) Y rank vertex)

abbrev vertexUpper_read := @upper_read K P scope site host (@converts) small
  (xRecorded site host converts (X := X)) (yRecorded site host converts (Y := Y) (rank := rank)) R

abbrev vertexUpperAfter_read := @upperAfter_read K P scope site host (@converts) small
  (xRecorded site host converts (X := X)) (yRecorded site host converts (Y := Y) (rank := rank)) (zRecorded site host converts (Y := Y))
  R (@vertexArrow K P scope site host (@converts) Y rank vertex)

/-- No extra preservation assumption is needed at a native vertex. -/
abbrev vertexToPostUpper_keeps := @toPostUpper_keeps K P scope site host (@converts) small
  (xRecorded site host converts (X := X)) (yRecorded site host converts (Y := Y) (rank := rank)) (zRecorded site host converts (Y := Y))
  R (@vertexArrow K P scope site host (@converts) Y rank vertex)

abbrev vertexToUpperPost_keeps := @toUpperPost_keeps K P scope site host (@converts) small
  (xRecorded site host converts (X := X)) (yRecorded site host converts (Y := Y) (rank := rank)) (zRecorded site host converts (Y := Y))
  R (@vertexArrow K P scope site host (@converts) Y rank vertex)
  (@vertexArrow_keeps K P scope site host (@converts) Y rank vertex)

end Vertex

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusCanonicalPostRoof
