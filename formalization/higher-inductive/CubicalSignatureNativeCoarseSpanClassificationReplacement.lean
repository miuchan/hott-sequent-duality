import CubicalSignatureNativeCoarseSpanBackwardFusion
import CubicalSignatureNativeCoarseSpanReindexTargetMark
import CubicalSignatureNativeSynchronizedPathMarkAction
import SyntacticCwFHammockMarkedClassificationReplacement

namespace NatCubical.Glue.Sections.SignatureNativeCoarseSpanClassificationReplacement

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativeVaryingReedySpans (JointSpan)
open SignatureNativeVaryingSpanFixedComparison (readSpan)
open SignatureNativePrefixUniverseVerticalMaps (read write_read write_marked)
open SignatureNativeMarkedSpanReindexing (endpointPairArrow joint_map_read)
open SignatureNativeEndpointSpanReedyFunctor (ReedySpan category)
open SignatureNativeUnrestrictedSpanArrowLifts (arrows reindex reindex_earlier vertical vertical_earlier)
open SignatureNativeUnrestrictedSpanArrowReplacement (diagram diagram_earlier graphNatural)
open SignatureNativeCoarseSpanBackwardFusion (replacement)
open SignatureNativeJointSpanMatching (JointMarked markedOfEarlierIso)
open SignatureNativeMarkedTransportRowLifts (RelativeEndpointFills)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open RoofLocalization (Inverse)
open SignatureSimplicialFibrantReduction (nativeRealization)
open SyntacticCwF.Hammock
open SyntacticCwF.Hammock.MarkedRowsCofinality (ActionAlongTarget)

universe u j

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} (ends : Bool → Endpoint S)
  (fills : RelativeEndpointFills ends)

private abbrev spans := SignatureNativeVaryingReedySpans.category ends
private abbrev strong := SignatureNativeJointSpanMatching.marks ends
private abbrev coarse := SignatureNativeVaryingMarkedTransportRows.spanMarks ends

private abbrev atOld (old : P.models.Obj) := fun side => (ends side).family old
private abbrev previous (r : (arrows ends).Obj) := r.source.span.middle.old
private abbrev receive (r : (arrows ends).Obj) := (reindex ends fills).obj r
private abbrev part (r : (arrows ends).Obj) := (vertical ends fills).component r

private def fixed (Z : JointSpan ends) : ReedySpan (atOld ends Z.span.middle.old) :=
  ⟨readSpan ends Z.span, Z.kan⟩

private def verticalAt (r : (arrows ends).Obj) :
    (category (atOld ends (previous ends r))).Hom (fixed ends r.source) (fixed ends (receive ends fills r)) where
  value := read (previous ends r) (part ends fills r).middle (vertical_earlier ends fills r)
  commutes side := FamilyMap.equal_of_value_eq fun point =>
    (congrArg (fun m => m.value.value.apply point) ((part ends fills r).signed side)).trans
      (congrArg (fun m => m.apply ((r.source.span.leg side).value.value.apply point))
        ((congrArg (fun k => ((ends side).change k).value) (vertical_earlier ends fills r)).trans
          ((ends side).map_id (previous ends r))))

variable {a b : (arrows ends).Obj} (move : (arrows ends).Hom a b)

private abbrev targetMove := (reindex ends fills).map move

private def targetFamily :
    FamilyMap (receive ends fills a).span.middle.projection (receive ends fills b).span.middle.projection
      (S.change move.source.middle.old) :=
  ⟨(targetMove ends fills move).middle.value.value,
    fun point => ((targetMove ends fills move).middle.value.over point).trans
      (congrArg (fun k => (S.change k).apply point.1) (reindex_earlier ends fills move))⟩

private def fixedAction : SignatureNativeReedySpanFactorAction.Move (verticalAt ends fills a)
    (verticalAt ends fills b) (S.change move.source.middle.old) where
  middle := ⟨move.source.middle.value, targetFamily ends fills move,
    congrArg (fun m : (spans ends).Hom a.source (receive ends fills b) => m.middle.value.value)
      ((vertical ends fills).natural move)⟩
  endpoints := (endpointPairArrow ends move.source.middle.old).value
  source_reads := joint_map_read b.source move.source
  target_reads := (joint_map_read (receive ends fills b) (targetMove ends fills move)).trans
    (congrArg (fun k =>
      (SignatureNativeEndpointSpanReedyReplacement.joint (readSpan ends (receive ends fills a).span)).value.thenMap
        (endpointPairArrow ends k).value.value) (reindex_earlier ends fills move))

private theorem literal_action :
    ((diagram ends fills).map move).middle.value.value =
      (SignatureNativeReedySpanFactorAction.action (verticalAt ends fills a) (verticalAt ends fills b)
        (fixedAction ends fills move)).value :=
  rfl

/-- The selected synchronized varying span still has its original
    joint mark on a joint-marked target square with identity source. -/
theorem actionAlongTarget : ActionAlongTarget (strong ends) (coarse ends) (replacement ends fills) := by
  intro a b move same identity marked
  have reindexed := SignatureNativeCoarseSpanReindexTargetMark.jointMarked ends fills move same identity marked
  rcases a with ⟨aSource, aTarget, aValue, aWeak⟩
  rcases b with ⟨bSource, bTarget, bValue, bWeak⟩
  change aSource = bSource at same
  subst bSource
  have sourceId : move.source = (spans ends).id aSource := eq_of_heq identity
  have sourceOld : move.source.middle.old = P.models.id aSource.span.middle.old :=
    congrArg (fun f : (spans ends).Hom aSource aSource => f.middle.old) sourceId
  have targetOld : (targetMove ends fills move).middle.old = P.models.id aSource.span.middle.old :=
    (reindex_earlier ends fills move).trans sourceOld
  let x := aSource.span.middle.old
  let targetArrow := read x (targetMove ends fills move).middle targetOld
  have targetUniform : UniformFillers (over := (targetMove ends fills move).middle.value.value) Cofibrations.original :=
    Classical.choice ((write_marked x targetArrow).mp ((write_read x (targetMove ends fills move).middle targetOld).symm ▸ reindexed.1))
  have baseRead := (congrArg S.change sourceOld).trans (S.change_id x)
  have wholeRead := congrArg (fun f : (spans ends).Hom aSource aSource => f.middle.value.value) sourceId
  have profileRead := (congrArg (fun old => (endpointPairArrow ends old).value.value) sourceOld).trans
    (SignatureNativeMarkedSpanTargetChange.profile_id ends x)
  let first : (arrows ends).Obj := ⟨aSource, aTarget, aValue, aWeak⟩
  let next : (arrows ends).Obj := ⟨aSource, bTarget, bValue, bWeak⟩
  let square := fixedAction ends fills (a := first) (b := next) move
  have targetKan : Kan Cofibrations.original square.middle.target.value := targetUniform.kan
  have uniform := SignatureNativeSynchronizedPathMarkAction.uniformOfBaseIdentity
    (verticalAt ends fills first) (verticalAt ends fills next) square
    baseRead wholeRead profileRead targetKan
  let native := ((diagram ends fills).map move).middle
  have atIdentity : native.old = P.models.id x := (diagram_earlier ends fills move).trans sourceOld
  let fixedNative := read x native atIdentity
  have originally : SignatureNativeVaryingSignedSpanCategory.Marked ends ((diagram ends fills).map move) := by
    show (P.adjoinUniverse S).Marked native
    exact write_read x native atIdentity ▸ (write_marked x fixedNative).mpr
      ⟨(literal_action ends fills move).symm ▸ uniform⟩
  have inv : Inverse (E := P.models) native.old :=
    atIdentity.symm ▸ ⟨P.models.id x, P.models.id_then _, P.models.id_then _⟩
  exact markedOfEarlierIso ((diagram ends fills).map move) inv originally

/-- The actual varying joint-to-coarse comparison is invertible on
    realized rows of every horizontal diagram shape. -/
def rowInverse (J : SortCategory.{j,j}) :=
  MarkedRowsCofinality.realizedInverse (strong ends) (coarse ends) (fun _ h => h.1.1)
    (replacement ends fills) (fun f => P.identityMarked f.source.span.middle.old) (actionAlongTarget ends fills) J

abbrev comparison :=
  MarkedClassificationReplacement.comparison (coarse ends) (strong ends) (fun _ h => h.1.1)

/-- The previous rowwise equivalences pertain to a single strict
    comparison of the actual varying classification diagrams. -/
def diagonalInverse : Inverse (nativeRealization.functor.map (comparison ends).diagonal) :=
  MarkedClassificationReplacement.diagonalInverse (coarse ends) (strong ends) (fun _ h => h.1.1)
    (replacement ends fills) (fun f => P.identityMarked f.source.span.middle.old) (actionAlongTarget ends fills)

end
end NatCubical.Glue.Sections.SignatureNativeCoarseSpanClassificationReplacement
