import CubicalSignatureNativeGuardedAttachmentCandidates
import CubicalSignatureNativePrefixCartesianEndpoints
import CubicalSignatureNativePrefixDecodedMemberSites
import CubicalSignatureNativePointedRoofs

namespace NatCubical.Glue.Sections.SignatureNativeReindexedPointGuard

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape Morphism external)
open SignatureNativePrefixGuardedEndpoints (Rule)
open SignatureNativePrefixEndpointTotals (Motions total)
open SignatureNativePrefixExternalEndpointArguments (fixed)
open SignatureNativePrefixDecodedMemberSites (liftValue liftValue_over liftValue_reads)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions)
open SignatureNativePrefixRuleCompilation (guardInclusion)
open SignatureNativePointedRoofs (Model)
open SignatureNativePrefixCartesianEndpoints (fixedReindex)
open SignatureNativeGuardedCellModelsPullbacks (TotalPullback)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (constant constant_endpoint)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {D : Shape P.paths} {K : Context.{u}}
  (profile : Morphism D (external P.paths K)) (old : Model K)

private def fixedMotions : Motions (fixed (P := P.paths) old.family) where
  value _ := constant old.family.family.total
  projects _ := Map.equal_of_apply_eq fun point => (old.family.family.projection.natural point CubeSub.weaken).symm
  lower _ := constant_endpoint old.family.family.total false
  upper _ := constant_endpoint old.family.family.total true
  graph _ := rfl

private def point : Morphism (external P.paths K) (total (fixed old.family) (fixedMotions (P := P) old)) where
  map _ := old.point
  natural _ := rfl
  preserves _ := Map.equal_of_apply_eq fun probe => old.point.natural probe CubeSub.weaken

abbrev entry := reindex (fixed old.family) profile
abbrev motions := reindexMotions (fixed old.family) profile (fixedMotions (P := P) old)

def retained : Morphism D (total (entry profile old) (motions profile old)) :=
  liftValue (fixed old.family) (fixedMotions (P := P) old) profile (Morphism.id D)
    (profile.thenMap (point (P := P) old))
    (Morphism.ext (funext fun X => Map.equal_of_apply_eq fun probe => old.sectionAt ((profile.map X).apply probe)))

private theorem retained_over :
    (retained profile old).thenMap (SignatureNativePrefixEndpointTotals.projection (entry profile old) (motions profile old)) =
      Morphism.id D :=
  liftValue_over (fixed old.family) (fixedMotions (P := P) old) profile (Morphism.id D)
    (profile.thenMap (point (P := P) old)) _

theorem retained_reads (X : P.models.Obj) :
    ((retained profile old).map X).thenMap
      (SignatureNativePrefixCodeLineEndpointSubstitution.includeFamily (fixed old.family) profile X).value =
      (profile.map X).thenMap old.point :=
  congrArg (fun map => map.map X)
    (liftValue_reads (fixed old.family) (fixedMotions (P := P) old) profile (Morphism.id D)
      (profile.thenMap (point (P := P) old)) _)

/-- A selected earlier point gives an actual guarded rule in its pullback
    family at any varying evaluated profile. -/
def rule (face : CofibrantParameterFace Cofibrations.original K) : Rule (entry profile old) (motions profile old) where
  profile := K
  input := D
  parameter := profile
  face := face
  result := Morphism.id D
  boundary := (guardInclusion D profile face).thenMap (retained profile old)
  describes := (Morphism.ext rfl).trans
    (congrArg (guardInclusion D profile face).thenMap (retained_over profile old))

variable {X Y : P.models.Obj} (f : P.models.Hom X Y)

def inputCartesian :
    TotalPullback (D.change f) (Map.identityMap _) (Map.identityMap _) (D.change f) where
  square := rfl
  unpack := (Map.identityMap _).pullbackProjection (D.change f)
  unpack_left := rfl
  unpack_right := Map.equal_of_apply_eq fun point => point.property.symm
  unpack_pair _ := rfl

private abbrev seedLift := fixedReindex profile old.family f

def seedCartesian :
    TotalPullback (D.change f) ((entry profile old).family Y).family.projection
      ((entry profile old).family X).family.projection ((entry profile old).change f).value where
  square := (Map.equal_of_apply_eq ((entry profile old).change f).over).symm
  unpack := liftMap (seedLift profile old f)
    (((entry profile old).family Y).family.projection.pullbackProjection (D.change f))
    (((entry profile old).family Y).family.projection.pullbackForget (D.change f))
    (fun point => point.property)
  unpack_left := Map.equal_of_apply_eq fun point => (seedLift profile old f).lift_parameter point.val.1 point.val.2 point.property
  unpack_right := Map.equal_of_apply_eq fun point => (seedLift profile old f).lift_value point.val.1 point.val.2 point.property
  unpack_pair point :=
    let seedMap := (entry profile old).change f
    (seedLift profile old f).ext
      ((seedLift profile old f).lift_parameter point.1 (seedMap.value.apply point) (seedMap.over point))
      ((seedLift profile old f).lift_value point.1 (seedMap.value.apply point) (seedMap.over point))

end
end NatCubical.Glue.Sections.SignatureNativeReindexedPointGuard
