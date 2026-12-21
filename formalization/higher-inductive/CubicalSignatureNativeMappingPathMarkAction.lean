import CubicalSignatureNativeMappingPathBaseChange
import CubicalSignatureNativeSourceMappingPaths

namespace NatCubical.Glue.Sections.SignatureNativeMappingPathMarkAction

open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Model Arrow)
open SignatureNativeMappingPathBaseChange (Square mapped mapped_trans)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)

universe u
noncomputable section

variable {K : Context.{u}} {A B A' B' : Model K}
  {a : Arrow A B} {b : Arrow A' B'} (square : Square a b (Map.identityMap K))

private abbrev middle := a.thenFamily square.target

private abbrev toTarget : Square a (middle square) (Map.identityMap K) :=
  ⟨FamilyMap.identityFamily _, square.target, rfl⟩

private abbrev toSource : Square (middle square) b (Map.identityMap K) :=
  ⟨square.source, FamilyMap.identityFamily _, square.commutes⟩

private theorem source_fits : square.source.thenFamily b = middle square :=
  FamilyMap.equal_of_value_eq fun point => congrArg (fun map => map.apply point) square.commutes

private theorem target_reads :
    (mapped (toTarget square)).value = (SignatureNativeTargetMappingPaths.map square.target
      (rfl : a.thenFamily square.target = middle square)).value :=
  rfl

private theorem source_reads :
    (mapped (toSource square)).value = (SignatureNativeSourceMappingPaths.map square.source (source_fits square)).value :=
  rfl

/-- The moving relative mapping path preserves original uniformity.
    Only the source change needs to be uniform. The target change
    supplies a Kan filler for the whole target trajectory. -/
def uniform (source : UniformFillers (over := square.source.value) Cofibrations.original)
    (target : Kan Cofibrations.original square.target.value) :
    UniformFillers (over := (mapped square).value) Cofibrations.original :=
  let head := SignatureNativeTargetMappingPaths.mapUniform square.target
    (rfl : a.thenFamily square.target = middle square) target
  let tail := SignatureNativeSourceMappingPaths.mapUniform square.source (source_fits square) source
  (mapped_trans (toTarget square) (toSource square) square rfl rfl).symm ▸
    (target_reads square).symm ▸ (source_reads square).symm ▸ head.compose tail

end
end NatCubical.Glue.Sections.SignatureNativeMappingPathMarkAction
