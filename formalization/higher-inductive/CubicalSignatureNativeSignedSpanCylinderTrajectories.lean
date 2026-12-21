import CubicalSignatureNativeSignedSpanCylinderInterior
import CubicalSignatureNativePathInputExactness
import CubicalSignatureNativeCodeLineTransportSpans

namespace NatCubical.Glue.Sections.SignatureNativeSignedSpanCylinderTrajectories

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeCodeLinePullbacks (Cylinder endpointMap)
open SignatureNativeCodeLineGeometry (cylinderMap)
open SignatureNativeCodeLineTransportSpans (clock clock_endpoint)
open SignatureNativePathInputRule (newestClock)
open SignatureNativeClockEndpoints (newestClock_close newestClock_lift)
open SignatureNativePathInputExactness
  (Vertical verticalIndex verticalEndpoint verticalConstant verticalConstant_endpoint verticalContraction
    verticalContraction_lower verticalContraction_upper verticalMap)
open SignatureNativeSignedSpanCylinder (Clock total project track signed track_signed signedPullback signed_injective)
open SignatureNativeSignedSpanCylinderInterior
  (newestClock_offSign track_injective_offSign track_projection offSignRead offSignRead_track offSignRead_base offSignRead_unique)
open SignatureNativeAttachmentCylinder (atClock)
open SignatureNativeGuardedCellModelsPullbacks (TotalPullback)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths applyPaths endpoint)
open CubicalMaps (Iso)
open RoofLocalization (Inverse)
open SignatureCubicalElementPushout (elementMap Weak)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialFibrantReduction (nativeRealization)

universe u
noncomputable section

variable {A K : Context.{u}} {E : Bool → Context.{u}} (leg : ∀ s, Map A (E s))
  (base : Map A K) (endBase : ∀ s, Map (E s) K)
  (fits : ∀ s, (leg s).thenMap (endBase s) = base)

private abbrev raw := project leg base endBase fits
private abbrev clockMap (K : Context.{u}) : Map K (paths (Cylinder K)) := ⟨(clock K).line, (clock K).natural⟩

/-- The actual complete generic-clock trajectories of the raw
    double mapping cylinder, over their literal earlier arity. -/
abbrev Trajectories := (applyPaths (raw leg base endBase fits)).pullback (clockMap K)

/-- Place an original vertical apex path on the fresh generic
    clock of the double cylinder without changing its earlier name. -/
def encode : Map (Vertical base) (Trajectories leg base endBase fits) where
  apply {d} x := ⟨(x.val.1, (track leg).apply (x.val.2, ⟨newestClock d⟩)),
    (track_projection leg base endBase fits x.val.2 (newestClock d)).trans (Prod.ext x.property rfl)⟩
  natural _x sub := Subtype.ext (Prod.ext rfl (((track leg).natural _ sub.lift).trans
    (congrArg (track leg).apply (Prod.ext rfl (congrArg ULift.up (newestClock_lift _))))))

private def original {d : Nat} (x : (Trajectories leg base endBase fits).At d) : A.At (d+1) :=
  offSignRead leg base endBase fits x.val.2 (newestClock d) (newestClock_offSign d) (congrArg Prod.snd x.property)

private theorem original_reads {d : Nat} (x : (Trajectories leg base endBase fits).At d) :
    (track leg).apply (original leg base endBase fits x, ⟨newestClock d⟩) = x.val.2 :=
  offSignRead_track leg base endBase fits _ _ _ _

private theorem original_base {d : Nat} (x : (Trajectories leg base endBase fits).At d) :
    base.apply (original leg base endBase fits x) = K.restrict x.val.1 CubeSub.weaken :=
  (offSignRead_base leg base endBase fits _ _ _ _).trans (congrArg Prod.fst x.property)

/-- Recover a vertical path in the literal original apex using
    normal form at the full generic clock. -/
def decode : Map (Trajectories leg base endBase fits) (Vertical base) where
  apply x := ⟨(x.val.1, original leg base endBase fits x), original_base leg base endBase fits x⟩
  natural {d e} x sub := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    apply track_injective_offSign leg (newestClock e) (newestClock_offSign e)
    refine (congrArg (track leg).apply (Prod.ext rfl (congrArg ULift.up (newestClock_lift sub).symm))).trans ?_
    exact (((track leg).natural (original leg base endBase fits x, ⟨newestClock d⟩) sub.lift).symm).trans
      ((congrArg ((total leg).restrict · sub.lift) (original_reads leg base endBase fits x)).trans
        (original_reads leg base endBase fits ((Trajectories leg base endBase fits).restrict x sub)).symm)

/-- Strict identification of full double-cylinder trajectories with
    vertical paths in the original span apex. -/
def comparison : Iso (Vertical base) (Trajectories leg base endBase fits) where
  forward := encode leg base endBase fits
  backward := decode leg base endBase fits
  backward_forward {d} x := Subtype.ext (Prod.ext rfl (offSignRead_unique leg base endBase fits
    ((encode leg base endBase fits).apply x).val.2 (newestClock d) (newestClock_offSign d)
    (congrArg Prod.snd ((encode leg base endBase fits).apply x).property) x.val.2 rfl))
  forward_backward x := Subtype.ext (Prod.ext rfl (original_reads leg base endBase fits x))

private theorem path_at_end {d : Nat} (x : (Trajectories leg base endBase fits).At d) (side : Bool) :
    (raw leg base endBase fits).apply ((total leg).restrict x.val.2 (CubeSub.close side)) =
      (endpointMap K side).apply x.val.1 :=
  ((raw leg base endBase fits).natural _ _).symm.trans
    ((congrArg ((Cylinder K).restrict · (CubeSub.close side)) x.property).trans
      (congrArg (fun p => p.apply x.val.1) (clock_endpoint K side)))

private def signedRequest (side : Bool) :
    Map (Trajectories leg base endBase fits) ((endpointMap K side).pullback (raw leg base endBase fits)) :=
  let cap := ((applyPaths (raw leg base endBase fits)).pullbackForget (clockMap K)).thenMap (endpoint _ side)
  let earlier := (applyPaths (raw leg base endBase fits)).pullbackProjection (clockMap K)
  TotalPullback.pair (a := raw leg base endBase fits) (b := endpointMap K side) cap earlier
    (Map.equal_of_apply_eq (fun x => path_at_end leg base endBase fits x side))

/-- Evaluate the whole raw trajectory at an original endpoint, using
    the literal signed pullback of the double mapping cylinder. -/
def atEnd (side : Bool) : Map (Trajectories leg base endBase fits) (E side) :=
  (signedRequest leg base endBase fits side).thenMap (signedPullback leg base endBase fits side).unpack

private theorem atEnd_reads (side : Bool) {d : Nat} (x : (Trajectories leg base endBase fits).At d) :
    (signed leg side).apply ((atEnd leg base endBase fits side).apply x) =
      (total leg).restrict x.val.2 (CubeSub.close side) :=
  congrArg (fun map => map.apply ((signedRequest leg base endBase fits side).apply x))
    (signedPullback leg base endBase fits side).unpack_left

/-- The signed endpoints of the raw trajectory are the prescribed
    leg applied to the corresponding end of the original vertical
    apex path. -/
theorem atEnd_encode (side : Bool) :
    (encode leg base endBase fits).thenMap (atEnd leg base endBase fits side) =
      (verticalEndpoint base side).thenMap (leg side) := by
  apply Map.equal_of_apply_eq
  intro d x
  apply signed_injective leg side d
  refine (atEnd_reads leg base endBase fits side ((encode leg base endBase fits).apply x)).trans ?_
  refine ((track leg).natural (x.val.2, ⟨newestClock d⟩) (CubeSub.close side)).trans ?_
  have clock := SignatureNativeClockEndpoints.newestClock_close d side
  exact (congrArg (track leg).apply (Prod.ext rfl (congrArg ULift.up clock))).trans
    (congrArg (fun m => m.apply ((verticalEndpoint base side).apply x)) (track_signed leg side))

/-- The unit uses the literal constant path of each old apex cube
    and includes it as an entire trajectory of the raw cylinder. -/
def unit : Map A (Trajectories leg base endBase fits) :=
  (verticalConstant base).thenMap (encode leg base endBase fits)

theorem unit_atEnd (side : Bool) :
    (unit leg base endBase fits).thenMap (atEnd leg base endBase fits side) = leg side :=
  (congrArg (verticalConstant base).thenMap (atEnd_encode leg base endBase fits side)).trans
    (congrArg (fun m => m.thenMap (leg side)) (verticalConstant_endpoint base side))

private abbrev eval := nativeRealization.functor

private def constant_inverse : Inverse (eval.map (elementMap (verticalConstant base))) where
  inv := eval.map (elementMap (verticalEndpoint base false))
  forward_inv := (eval.map_comp _ _).symm.trans
    ((congrArg (fun m => eval.map (elementMap m)) (verticalConstant_endpoint base false)).trans
      ((congrArg eval.map (congrArg Simplicial.nerveMap (SignatureCubicalElements.map_id _))).trans (eval.map_id _)))
  inv_forward := (eval.map_comp _ _).symm.trans
    ((congrArg (fun m => eval.map (elementMap m)) (verticalContraction_lower base).symm).trans
      ((SignatureCubicalCylinderRealization.endpoints (verticalContraction base)).trans
        ((congrArg (fun m => eval.map (elementMap m)) (verticalContraction_upper base)).trans
          ((congrArg eval.map (congrArg Simplicial.nerveMap (SignatureCubicalElements.map_id _))).trans (eval.map_id _)))))

/-- The actual apex-to-trajectory unit is a native weak equivalence
    and reads the original endpoint legs on every cube. -/
theorem unit_weak : Weak (unit leg base endBase fits) := by
  let e := comparison leg base endBase fits
  have leftMap : e.forward.thenMap e.backward = Map.identityMap (Vertical base) :=
    Map.equal_of_apply_eq fun x => e.backward_forward x
  have rightMap : e.backward.thenMap e.forward = Map.identityMap (Trajectories leg base endBase fits) :=
    Map.equal_of_apply_eq fun x => e.forward_backward x
  have left : (elementMap e.forward).thenMap (elementMap e.backward) = Simplicial.Map.identity _ :=
    (congrArg elementMap leftMap).trans
      (congrArg Simplicial.nerveMap (SignatureCubicalElements.map_id _))
  have right : (elementMap e.backward).thenMap (elementMap e.forward) = Simplicial.Map.identity _ :=
    (congrArg elementMap rightMap).trans
      (congrArg Simplicial.nerveMap (SignatureCubicalElements.map_id _))
  exact ⟨nativeRealization.composed (f := elementMap (verticalConstant base)) (g := elementMap e.forward)
    (constant_inverse base) (nativeRealization.strictInverse _ _ left right)⟩

end
end NatCubical.Glue.Sections.SignatureNativeSignedSpanCylinderTrajectories
