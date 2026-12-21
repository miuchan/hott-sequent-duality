import CubicalSignatureNativeReedySpanFactorAction
import CubicalSignatureNativeMappingPathMarkAction
import CubicalSignatureProfileMatchingBaseChange
import CubicalSignatureRelativeProfileMatchingComposition

namespace NatCubical.Glue.Sections.SignatureNativeSynchronizedPathMarkAction

open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Model Arrow Marked)
open SignatureNativeEndpointSpanReedyFunctor (ReedySpan category joint_commutes)
open SignatureNativeEndpointSpanReedyReplacement (endpointPair joint)
open SignatureNativeReedySpanMarkedFactor (synchronization sourceTrack targetTrack)
open SignatureNativeReedySpanFactorAction (Move action source_reads target_reads)
open SignatureNativeMappingPathBaseChange (Square mapped mapped_id mapped_values)
open SignatureNativeGuardedCellModelsPullbacks (TotalPullback universeTotalPullback)
open SignatureRelativeProfileMatchingComposition (uniformFromAbsolute)
open SignatureNativeTargetMappingPaths (mapUniform)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open CubicalMaps (Iso)

universe u
noncomputable section

section Pullback

variable {A B C D X Y : Presheaf.{u}} {a : Map A C} {b : Map B C} {d : Map D C}
  {x : Map X A} {y : Map X B} {x' : Map Y A} {y' : Map Y D}
  (first : TotalPullback a b x y) (last : TotalPullback a d x' y')
  (move : Map B D) (change : Map X Y)
  (keepsSource : change.thenMap x' = x) (keepsTarget : change.thenMap y' = y.thenMap move)
  (commutes : move.thenMap d = b)

private def swap {Z A B C : Presheaf.{u}} {a : Map A C} {b : Map B C} {l : Map Z A} {r : Map Z B}
    (cone : TotalPullback a b l r) : TotalPullback b a r l where
  square := cone.square.symm
  unpack := (⟨fun point => ⟨(point.val.2, point.val.1), point.property.symm⟩, fun _ _ => rfl⟩ :
    Map (a.pullback b) (b.pullback a)).thenMap cone.unpack
  unpack_left := Map.equal_of_apply_eq fun point =>
    congrArg (fun map => map.apply ⟨(point.val.2, point.val.1), point.property.symm⟩) cone.unpack_right
  unpack_right := Map.equal_of_apply_eq fun point =>
    congrArg (fun map => map.apply ⟨(point.val.2, point.val.1), point.property.symm⟩) cone.unpack_left
  unpack_pair := cone.unpack_pair

/-- A target action on two actual common-profile pullbacks is uniform
    when its varying map is uniform and the shared map is fixed. -/
def fixedProjectionUniform (old : UniformFillers (over := move) Cofibrations.original) :
    UniformFillers (over := change) Cofibrations.original :=
  let original := uniformFromAbsolute (p := b) (q := d) (a := move) (i := Map.identityMap C) commutes
    ⟨Map.identityMap C, Map.identityMap C, fun _ => rfl, fun _ => rfl⟩ rfl old
  SignatureProfileMatchingBaseChange.uniform b d move a (Map.identityMap C) commutes
    (swap first) (swap last) change keepsTarget keepsSource original

end Pullback

variable {A : Context.{u}} {ends : Bool → Model A} {S T U : ReedySpan ends}
  (f : (category ends).Hom S T) (g : (category ends).Hom S U)
  (move : Move f g (Map.identityMap A))

private abbrev idSource : Arrow S.span.apex S.span.apex := FamilyMap.identityFamily _

private def firstSquare : Square (idSource (S := S)) (idSource (S := S)) (Map.identityMap A) :=
  ⟨move.middle.source, move.middle.source, rfl⟩

set_option backward.isDefEq.respectTransparency false in
private def exactCone {W : ReedySpan ends} (a : (category ends).Hom S W) :
    TotalPullback (sourceTrack S).value (targetTrack a).value (synchronization a).left.value (synchronization a).right.value :=
  universeTotalPullback (sourceTrack S) (targetTrack a) (mapUniform (joint W.span) (joint_commutes a) W.kan)

include move in
private theorem sourceSame (fixed : move.middle.source.value = Map.identityMap S.span.apex.family.total) :
    (action f g move).value.thenMap (synchronization g).left.value = (synchronization f).left.value := by
  have exact : (mapped (firstSquare f g move)).value = Map.identityMap _ :=
    (mapped_values (firstSquare f g move) (SignatureNativeMappingPathBaseChange.identity (idSource (S := S))) fixed fixed).trans
      (mapped_id (f := idSource (S := S)))
  exact (source_reads f g move).trans (congrArg (synchronization f).left.value.thenMap exact)

private theorem targetSquare (fixed : move.middle.source.value = Map.identityMap S.span.apex.family.total)
    (fixedProfile : move.endpoints.value = Map.identityMap (endpointPair ends).family.total) :
    (mapped move.middle).value.thenMap (targetTrack g).value =
    (targetTrack f).value := by
  let common : Square (joint S.span) (joint S.span) (Map.identityMap A) :=
    ⟨move.middle.source, move.endpoints, move.source_reads⟩
  have held := SignatureNativeMappingPathBaseChange.mapped_identity common fixed fixedProfile
  exact (SignatureNativeSynchronizedMappingPathBaseChange.change_projection
    (joint T.span) (joint_commutes f) (joint U.span) (joint_commutes g)
    move.middle common rfl move.target_reads).trans (congrArg (targetTrack f).value.thenMap held)

/-- The complete synchronized span path replacement is originally
    uniform on moving targets with a fixed source and profile. -/
def uniform (fixed : move.middle.source.value = Map.identityMap S.span.apex.family.total)
    (fixedProfile : move.endpoints.value = Map.identityMap (endpointPair ends).family.total)
    (targetKan : Kan Cofibrations.original move.middle.target.value) :
    UniformFillers (over := (action f g move).value) Cofibrations.original :=
  fixedProjectionUniform (exactCone f) (exactCone g) (mapped move.middle).value (action f g move).value
    (sourceSame f g move fixed) (target_reads f g move) (targetSquare f g move fixed fixedProfile)
    (SignatureNativeMappingPathMarkAction.uniform move.middle
      (fixed.symm ▸ UniformFillers.identity S.span.apex.family.total Cofibrations.original) targetKan)

/-- The same statement uses the actual base map when it is presented
    by an identity equation rather than by definitional unfolding. -/
def uniformOfBaseIdentity {base : Map A A} (moved : Move f g base) (baseRead : base = Map.identityMap A)
    (fixed : moved.middle.source.value = Map.identityMap S.span.apex.family.total)
    (fixedProfile : moved.endpoints.value = Map.identityMap (endpointPair ends).family.total)
    (targetKan : Kan Cofibrations.original moved.middle.target.value) :
    UniformFillers (over := (action f g moved).value) Cofibrations.original := by
  cases baseRead
  exact uniform f g moved fixed fixedProfile targetKan

end
end NatCubical.Glue.Sections.SignatureNativeSynchronizedPathMarkAction
