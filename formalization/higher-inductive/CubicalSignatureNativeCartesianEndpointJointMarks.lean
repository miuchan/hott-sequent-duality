import CubicalSignatureNativeCoarseSpanClassificationReplacement

namespace NatCubical.Glue.Sections.SignatureNativeCartesianEndpointJointMarks

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativeVaryingReedySpans (JointSpan)
open SignatureNativeVaryingSpanFixedComparison (readSpan)
open SignatureNativeEndpointSpanReedyReplacement (joint_coordinate endpointPair_ext endpointProjection)
open SignatureNativeMarkedSpanReindexing (endpointPairArrow_coordinate)
open SignatureNativePrefixUniverseModels (matchingTarget matchingMap)
open SignatureNativeJointSpanMatching (JointMarked marks Target matching change project)
open SignatureNativeCoarseSpanClassificationReplacement (actionAlongTarget)
open SignatureNativeCoarseSpanBackwardFusion (replacement)
open SignatureNativeMarkedTransportRowLifts (RelativeEndpointFills)
open SignatureKaposiKovacsDisplayedExternal (liftMap)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open CubicalMaps (Iso)
open RoofLocalization (Inverse)
open RoofNerves
open SignatureSimplicialFibrantReduction (nativeRealization)
open SyntacticCwF.Hammock

universe u j
noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} {ends : Bool → Endpoint S}
  {X Y : JointSpan ends} (f : (SignatureNativeVaryingReedySpans.category ends).Hom X Y)
  (cartesian : ∀ side, ((ends side).change f.middle.old).Lift)

private abbrev old := matchingTarget f.middle
private abbrev complete := Target f

/-- Forget the separately named source endpoints of a joint request. -/
def forget : Map (complete f) (old f) where
  apply point := ⟨(point.val.1, point.val.2.1), ((change f).over point.val.2).symm.trans
    ((congrArg Sigma.fst point.property).trans ((project Y).over point.val.1))⟩
  natural _ _ := rfl

private abbrev sourcePoint : Map (old f) (S.space X.span.middle.old) :=
  ⟨fun point => point.val.2, fun _ _ => rfl⟩

private abbrev receivingPoint : Map (old f) Y.span.middle.total :=
  ⟨fun point => point.val.1, fun _ _ => rfl⟩

private abbrev yLeg (side : Bool) := (readSpan ends Y.span).leg side

private abbrev data (side : Bool) := (receivingPoint f).thenMap (yLeg (Y := Y) side).value

private theorem memberFits (side : Bool) {d : Nat} (point : (old f).At d) :
    ((data f side).apply point).1 = (S.change f.middle.old).apply ((sourcePoint f).apply point) :=
  ((yLeg (Y := Y) side).over point.val.1).trans point.property.symm

private def recoverSide (side : Bool) : Map (old f) ((ends side).family X.span.middle.old).family.total :=
  liftMap (cartesian side) (sourcePoint f) (data f side) (memberFits f side)

private theorem side_base (side : Bool) {d : Nat} (point : (old f).At d) :
    ((recoverSide f cartesian side).apply point).1 = (sourcePoint f).apply point :=
  (cartesian side).lift_parameter _ _ (memberFits f side point)

private theorem side_read (side : Bool) {d : Nat} (point : (old f).At d) :
    ((ends side).change f.middle.old).value.apply ((recoverSide f cartesian side).apply point) =
      (data f side).apply point :=
  (cartesian side).lift_value _ _ (memberFits f side point)

private abbrev prof := SignatureNativeJointSpanMatching.endpointProfile ends X.span.middle.old

private abbrev first := (ends false).family X.span.middle.old
private abbrev second := (ends true).family X.span.middle.old

private theorem sameBase {d : Nat} (point : (old f).At d) :
    ((recoverSide f cartesian true).apply point).1 = ((recoverSide f cartesian false).apply point).1 :=
  (side_base f cartesian true point).trans (side_base f cartesian false point).symm

private def recoverPair : Map (old f) (prof (X := X)).family.total :=
  (liftMap ((second (X := X)).family.reindexLift (first (X := X)).family.projection)
    (recoverSide f cartesian false) (recoverSide f cartesian true) (sameBase f cartesian)).thenMap
      ⟨fun point => ⟨point.1.1, ⟨point.1.2, point.2⟩⟩, fun _ _ => rfl⟩

private theorem recoverPair_read (side : Bool) {d : Nat} (point : (old f).At d) :
    (endpointProjection (ends := fun side => (ends side).family X.span.middle.old) side).value.apply
      ((recoverPair f cartesian).apply point) = (recoverSide f cartesian side).apply point := by
  cases side
  · rfl
  · exact ((second (X := X)).family.reindexLift (first (X := X)).family.projection).lift_value
      ((recoverSide f cartesian false).apply point) ((recoverSide f cartesian true).apply point) (sameBase f cartesian point)

private theorem recoverPair_base {d : Nat} (point : (old f).At d) :
    ((recoverPair f cartesian).apply point).1 = point.val.2 :=
  side_base f cartesian false point

/-- Recover both originally prescribed names by the two chosen Cartesian lifts. -/
def recover : Map (old f) (complete f) where
  apply point := ⟨(point.val.1, (recoverPair f cartesian).apply point), by
    have read (side : Bool) := (endpointPairArrow_coordinate ends f.middle.old side ((recoverPair f cartesian).apply point)).trans
      ((congrArg ((ends side).change f.middle.old).value.apply (recoverPair_read f cartesian side point)).trans
        ((side_read f cartesian side point).trans
          (congrArg (fun map => map.value.apply point.val.1) (joint_coordinate (readSpan ends Y.span) side)).symm))
    exact endpointPair_ext (read false) (read true)⟩
  natural point sub := Subtype.ext (Prod.ext rfl ((recoverPair f cartesian).natural point sub))

private theorem forget_recover {d : Nat} (point : (old f).At d) :
    (forget f).apply ((recover f cartesian).apply point) = point :=
  Subtype.ext (Prod.ext rfl (recoverPair_base f cartesian point))

private theorem selectRead {d : Nat} (point : (complete f).At d) (side : Bool) :
    (recoverSide f cartesian side).apply ((forget f).apply point) =
      (endpointProjection (ends := fun side => (ends side).family X.span.middle.old) side).value.apply point.val.2 := by
  let known := (forget f).apply point
  exact (cartesian side).ext (by
    cases side
    · exact side_base f cartesian false known
    · exact side_base f cartesian true known)
    ((side_read f cartesian side known).trans
      ((congrArg (fun map => map.value.apply point.val.1)
        (joint_coordinate (readSpan ends Y.span) side)).symm.trans
        ((congrArg (endpointProjection side).value.apply point.property).symm.trans
          (endpointPairArrow_coordinate ends f.middle.old side point.val.2))))

private theorem recover_forget {d : Nat} (point : (complete f).At d) :
    (recover f cartesian).apply ((forget f).apply point) = point := by
  let known := (forget f).apply point
  apply Subtype.ext
  refine Prod.ext rfl (endpointPair_ext ?_ ?_)
  · exact (recoverPair_read f cartesian false known).trans (selectRead f cartesian point false)
  · exact (recoverPair_read f cartesian true known).trans (selectRead f cartesian point true)

def chart : Iso (complete f) (old f) :=
  ⟨forget f, recover f cartesian, recover_forget f cartesian, forget_recover f cartesian⟩

private theorem original_matches {d : Nat} (point : X.span.middle.total.At d) :
    (matchingMap f.middle).apply point = (forget f).apply ((matching f).apply point) :=
  Subtype.ext (Prod.ext rfl ((project X).over point).symm)

include cartesian in
/-- The arity-relative native mark already implies the joint-relative
    mark when both original endpoint changes are Cartesian. -/
theorem jointOfCartesian (marked : SignatureNativeVaryingSignedSpanCategory.Marked ends f) : JointMarked f :=
  ⟨marked, ⟨UniformFillers.retract (larger := matchingMap f.middle) {
    intoDomain := Map.identityMap _
    backDomain := Map.identityMap _
    intoBase := forget f
    backBase := recover f cartesian
    intoSquare := original_matches f
    backSquare point := (recover_forget f cartesian ((matching f).apply point)).symm.trans
      (congrArg (recover f cartesian).apply (original_matches f point).symm)
    domainCancel _ := rfl
    baseCancel := recover_forget f cartesian } (Classical.choice marked.2)⟩⟩

section Rows

variable (ends) (fills : RelativeEndpointFills ends)

/-- Use the actual endpoint lifts only along original marked earlier arrows. -/
abbrev EndpointCartesian := ∀ {A B}, (f : P.models.Hom A B) → P.Marked f →
  ∀ side, Nonempty (((ends side).change f).Lift)

private abbrev spans := SignatureNativeVaryingReedySpans.category ends
private abbrev nativeMarks := SignatureNativeMarkedTransportRowLifts.spanMarks ends
private abbrev jointMarks := SignatureNativeJointSpanMatching.marks ends
private abbrev coarse := SignatureNativeVaryingMarkedTransportRows.spanMarks ends

private theorem markExt {C : SortCategory.{u,u}} {U V : Marking C}
    (agrees : ∀ {X Y} (f : C.Hom X Y), U.weak f ↔ V.weak f) : U = V := by
  cases U with
  | mk f fid fcomp =>
    cases V with
    | mk g gid gcomp =>
      have names : @f = @g := funext fun _ => funext fun _ => funext fun arrow => propext (agrees arrow)
      cases names
      rfl

/-- The actual native relative mark and the joint relative mark coincide
    along earlier arrows with Cartesian signed endpoints. -/
theorem marks_eq (lifts : EndpointCartesian ends) : nativeMarks ends = jointMarks ends :=
  markExt (fun arrow => ⟨fun marked => jointOfCartesian arrow
    (fun side => Classical.choice (lifts arrow.middle.old marked.1 side)) marked, And.left⟩)

/-- The literal original-to-coarse native comparison, including all
    original horizontal arrows and both ordinal restriction directions. -/
abbrev comparison := MarkedClassificationReplacement.comparison (coarse ends) (nativeMarks ends) (fun _ h => h.1)

include fills in
/-- Under actual Cartesian endpoint hypotheses, every original row has
    the same realized nerve as its earlier-marked row. -/
def rowInverse (lifts : EndpointCartesian ends) (n : Nat) :
    Inverse (nativeRealization.functor.map ((comparison ends).row n)) :=
  let Property := fun mark : Marking (spans ends) => ∀ (keeps : ∀ {X Y} (f : (spans ends).Hom X Y),
    mark.weak f → (coarse ends).weak f), Inverse (nativeRealization.functor.map
      ((MarkedClassificationReplacement.comparison (coarse ends) mark keeps).row n))
  let joint : Property (jointMarks ends) := fun _ =>
    SignatureNativeCoarseSpanClassificationReplacement.rowInverse ends fills (Nerve.ordinal n)
  let original : Property (nativeMarks ends) := Eq.mpr (congrArg Property (marks_eq ends lifts)) joint
  original (fun _ h => h.1)

include fills in
def diagonalInverse (lifts : EndpointCartesian ends) :
    Inverse (nativeRealization.functor.map (comparison ends).diagonal) :=
  nativeRealization.rows (comparison ends) (rowInverse ends fills lifts)

end Rows
end
end NatCubical.Glue.Sections.SignatureNativeCartesianEndpointJointMarks
