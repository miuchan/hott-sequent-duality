import CubicalSignatureNativeEndpointSpanReedyReplacement
import CubicalSignatureBrownMappingPathFibration

namespace NatCubical.Glue.Sections.SignatureNativeTransportJointKan

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeCodeLinePullbacks (Cylinder endpointMap)
open SignatureNativeCodeLineTransportSpans (clock clock_endpoint)
open SignatureNativeUniverseRoofs (Model)
open SignatureNativeFixedCodeLineTransport (Line transportSpan include_trajectory)
open SignatureNativeEndpointSpanReedyReplacement (endpointPair endpointProjection endpointPair_ext joint joint_coordinate)
open SignatureNativeLinePathSpans (trajectory name trajectory_name)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (endpoint paths)
open BrownMappingPathFibration (RelativeEnds relativeEnds relativeEndsMap relativeEndsKan pullbackKan)
open CubicalMaps (Iso)

universe u

noncomputable section

variable {A : Context.{u}} {ends : Bool → Model A} (X : Line ends)

private abbrev S := transportSpan ends X
private abbrev F := X.whole.family
private abbrev P := (endpointPair ends).family

private def request : Map (P (ends := ends)).total (relativeEnds (F X).projection) where
  apply point := ⟨(clock A).line point.1,
    fun side => (X.include side).value.apply ((endpointProjection side).value.apply point),
    fun side => ((X.include side).over ((endpointProjection side).value.apply point)).trans
      ((congrArg (endpointMap A side).apply ((endpointProjection side).over point)).trans
        (congrArg (fun map => map.apply point.1) (clock_endpoint A side)).symm)⟩
  natural point sub := RelativeEnds.ext (F X).projection ((clock A).natural point.1 sub)
    (funext fun side => ((X.include side).value.natural _ sub).trans
      (congrArg (X.include side).value.apply ((endpointProjection side).value.natural point sub)))

private abbrev both := relativeEndsMap (F X).projection
private abbrev full := trajectory (clock A) X.whole
private abbrev literal := (both X).pullback (request X)

private theorem joint_reads (side : Bool) {d : Nat} (point : (S X).apex.family.total.At d) :
    (endpointProjection side).value.apply ((joint (S X)).value.apply point) = ((S X).leg side).value.apply point :=
  congrArg (fun map => map.value.apply point) (joint_coordinate (S X) side)

private def pack : Map (S X).apex.family.total (literal X) where
  apply point := ⟨((joint (S X)).value.apply point, (full X).apply point),
    RelativeEnds.ext (F X).projection
      (congrArg (clock A).line ((joint (S X)).over point)).symm
      (funext fun side => (include_trajectory ends X side point).symm.trans
        (congrArg (X.include side).value.apply (joint_reads X side point).symm))⟩
  natural point sub := Subtype.ext (Prod.ext ((joint (S X)).value.natural point sub) ((full X).natural point sub))

private def unpack : Map (literal X) (S X).apex.family.total where
  apply point := name (clock A) X.whole point.val.1.1 point.val.2 (congrArg RelativeEnds.named point.property)
  natural point sub := by
    apply SignatureNativeLinePathSpans.ext (clock A) X.whole
    · rfl
    exact ((full X).natural _ sub).symm.trans
      ((congrArg (fun value => (F X).total.restrict value sub.lift)
        (trajectory_name (clock A) X.whole _ _ (congrArg RelativeEnds.named point.property))).trans
          (trajectory_name (clock A) X.whole _ _
            (congrArg RelativeEnds.named ((literal X).restrict point sub).property)).symm)

private theorem unpack_full {d : Nat} (point : (literal X).At d) :
    (full X).apply ((unpack X).apply point) = point.val.2 :=
  trajectory_name (clock A) X.whole _ _ (congrArg RelativeEnds.named point.property)

private theorem unpack_joint {d : Nat} (point : (literal X).At d) :
    (joint (S X)).value.apply ((unpack X).apply point) = point.val.1 := by
  have reads (side : Bool) : (endpointProjection side).value.apply
        ((joint (S X)).value.apply ((unpack X).apply point)) = (endpointProjection side).value.apply point.val.1 := by
    apply X.include_injective side
    exact (congrArg (X.include side).value.apply (joint_reads X side ((unpack X).apply point))).trans
      ((include_trajectory ends X side ((unpack X).apply point)).trans
        ((congrArg (endpoint (F X).total side).apply (unpack_full X point)).trans
          (congrArg (fun values => values.point side) point.property)))
  exact endpointPair_ext (reads false) (reads true)

private def chart : Iso (S X).apex.family.total (literal X) where
  forward := pack X
  backward := unpack X
  backward_forward point := SignatureNativeLinePathSpans.ext (clock A) X.whole
    ((joint (S X)).over point) (unpack_full X ((pack X).apply point))
  forward_backward point := Subtype.ext (Prod.ext (unpack_joint X point) (unpack_full X point))

/-- Evaluation at both signed ends of the actual clock span has an
    original Kan operation over the simultaneous endpoint request. -/
def jointKan : Kan Cofibrations.original (joint (S X)).value :=
  let iso := chart X
  let back := pullbackKan (both X) (request X) (relativeEndsKan (F X).projection X.whole.kan)
  let over : iso.over (joint (S X)).value = (both X).pullbackProjection (request X) :=
    Map.equal_of_apply_eq (unpack_joint X)
  iso.readKan _ (over.symm ▸ back)

end
end NatCubical.Glue.Sections.SignatureNativeTransportJointKan
