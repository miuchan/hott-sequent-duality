import CubicalSignatureRoofPostSelectedPullbacks
import CubicalSignatureCartesianLiftPullback
import CubicalSignatureNativeVaryingMarkedTransportInverses
import CubicalSignatureNativeMarkedTransportRowLifts
import CubicalSignatureNativeVaryingMarkedTransportRows
import CubicalSignatureNativeSignedVerticalPullback
import CubicalSignatureNativeCoarseLineRoofReplacement

namespace NatCubical.Glue.Sections.SignatureNativeLineRoofLocality

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow)
open SignatureNativeFixedCodeLineTransport (Line)
open SignatureNativeCodeLineFixedFibre (FibreArrow fixedEnds install read readMove installMove installMove_marked_iff)
open SignatureNativeMarkedTransportRowLifts (RelativeEndpointFills earlierLine lineLift)
open SignatureNativeVaryingMarkedTransportRows (lineMarks)
open SignatureNativeVaryingMarkedTransportInverses (verticalFactor)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Inverse)
open GuardedCarrierReflection
open SignatureSimplicialFibrantReduction (nativeRealization)
open SignatureRoofPostSelectedPullbacks (Choices realizedFactorInverse realizedCompositeInverse)
open SignatureMarkedRoofTargetChange (post)

universe u
noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} (ends : Bool → Endpoint S)
  (fills : RelativeEndpointFills ends) (source : Model ends)

private abbrev W := lineMarks ends
private abbrev Original := SignatureNativeMarkedTransportRowLifts.lineMarks ends

/-- The selected actual Cartesian line lift admits target pullbacks
    along arbitrary right legs of coarse line roofs. -/
def cartesianChoices {Z : Model ends} {old : P.models.Obj} (w : P.models.Hom old Z.old) (mark : P.Marked w) :
    Choices (W ends) source (lineLift ends Z w (fills w mark)).project := fun roof =>
  let base := P.markedPullback roof.right.native.old w mark
  let oldLeft := base.val.cone.left
  let left := lineLift ends roof.apex oldLeft (fills oldLeft base.property)
  ⟨SignatureCartesianLiftPullback.pullback (earlierLine ends) roof.right
    (lineLift ends Z w (fills w mark)) base.val.cone left, base.property⟩

/-- A vertical arrow with its original relative line mark admits
    the actual signed-family pullback on every receiving roof. -/
def verticalChoices {old : P.models.Obj} {L R : Line (fixedEnds ends old)} (b : FibreArrow L R)
    (marked : SignatureNativeMixedCodeLineExtension.Marked P ends b.val) : Choices (W ends) source b.val := by
  let fixed := readMove b
  have exactName : (installMove fixed).val = b.val :=
    Arrow.ext (SignatureNativePrefixUniverseModels.Arrow.ext b.property.symm rfl)
  let fill := Classical.choice ((installMove_marked_iff fixed).mp (exactName.symm ▸ marked))
  intro roof
  exact exactName ▸ ⟨SignatureNativeSignedVerticalPullback.pullback fixed roof.right fill,
    (SignatureNativeSignedVerticalPullback.left_marked fixed roof.right fill).1⟩

/-- Every strict vertical arrow acts invertibly on the realized
    coarse roof nerves. Its actual mapping-path factor has two
    originally marked vertical projections. -/
def verticalInverse {old : P.models.Obj} {L R : Line (fixedEnds ends old)} (f : FibreArrow L R) :
    Inverse (nativeRealization.nerveFunctor.map (post (W ends).weak source f.val)) := by
  let data := verticalFactor f
  let left : FibreArrow (read ends data.apex) L := ⟨data.left, rfl⟩
  let right : FibreArrow (read ends data.apex) R := ⟨data.right, rfl⟩
  exact realizedFactorInverse (W ends) source f.val data.graph data.left data.right data.graph_left data.graph_right
    (SignatureRoofPostSelectedPullbacks.realizedInverse (W ends) source data.left (verticalChoices ends source left data.left_marked))
    (SignatureRoofPostSelectedPullbacks.realizedInverse (W ends) source data.right (verticalChoices ends source right data.right_marked))

/-- The actual realized fixed-source line roof action inverts every
    earlier-marked arrow. A Cartesian lift and a split vertical
    path factor supply the comparison. -/
def postInverse {X Y : Model ends} (f : Arrow X Y) (mark : P.Marked f.native.old) :
    Inverse (nativeRealization.nerveFunctor.map (post (W ends).weak source f)) := by
  let chosen := lineLift ends Y f.native.old (fills _ mark)
  let equation : f.native.old = P.models.thenDo (P.models.id X.old) f.native.old := (P.models.id_then _).symm
  let v : FibreArrow (read ends X) (read ends chosen.source) := ⟨chosen.factor rfl (P.models.id X.old) f equation, rfl⟩
  have exactRead : v.val.thenMap chosen.project = f := chosen.factor_project rfl _ _ _
  exact exactRead ▸ realizedCompositeInverse (W ends) source v.val chosen.project (verticalInverse ends source v)
    (SignatureRoofPostSelectedPullbacks.realizedInverse (W ends) source chosen.project
      (cartesianChoices ends fills source f.native.old mark))

private abbrev widen (Y : Model ends) := SignatureMarkedRoofReplacement.includeOriginal
  (W := Original ends) (V := W ends) (X := source) Y (fun _ mark => mark.1)

private theorem widen_post {X Y : Model ends} (f : Arrow X Y) :
    (post (Original ends).weak source f).comp (widen ends source Y) =
      (widen ends source X).comp (post (W ends).weak source f) :=
  Functor.ext_pointwise (fun _ => rfl) (fun _ => HEq.rfl)

/-- The full original line roof action is local at every original
    relative mark, retaining arbitrary strict refinements. -/
def originalInverse {X Y : Model ends} (f : Arrow X Y) (marked : (Original ends).weak f) :
    Inverse (nativeRealization.nerveFunctor.map (post (Original ends).weak source f)) :=
  let R := nativeRealization.nerveFunctor
  InvertibleSquare.top ((R.map_comp (post (Original ends).weak source f) (widen ends source Y)).symm.trans
    ((congrArg R.map (widen_post ends source f)).trans (R.map_comp (widen ends source X) (post (W ends).weak source f))))
    (SignatureNativeCoarseLineRoofReplacement.realizedInverse source fills X)
    (SignatureNativeCoarseLineRoofReplacement.realizedInverse source fills Y) (postInverse ends fills source f marked.1)

end
end NatCubical.Glue.Sections.SignatureNativeLineRoofLocality
