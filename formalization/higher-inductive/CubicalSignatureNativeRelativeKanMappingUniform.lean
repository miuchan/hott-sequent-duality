import CubicalSignatureNativeRelativeKanMappingFaces
import CubicalSignatureNativeUniformFaceLifting
import CubicalSignatureNativeRelativeKanSmallness

namespace NatCubical.Glue.Sections.SignatureNativeRelativeKanMappingUniform

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower (Object Move)
open SignatureNativeRelativeKanCompletion (free seedUnit)
open SignatureNativePrefixRelativeMapSpaces (Space restrict)
open SignatureNativeRelativeKanMappingFaces (restriction faceLifts)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open CubicalMaps (Iso)
open BrownDenominators (UniformFillers ContractedFibres)
open SignatureNativeRelativeKanSmallness
  (Small nativeModel nativeChart nativeChart_over nativeSeedUnit nativeSeedUnit_over nativeSeedUnit_reads)

universe u

noncomputable section

variable {A : Context.{u}} (seed target : Object A)

/-- The actual restriction on ordinary relative map presheaves has
uniform lifts against original faces for every native Kan target. -/
def uniform (kan : Kan Cofibrations.original target.project) :
    UniformFillers (over := restriction seed target) Cofibrations.original :=
  SignatureNativeUniformFaceLifting.uniform (restriction seed target) (faceLifts seed target kan)

variable {small : Object A} (chart : Iso small.total (free seed).carrier.total)
  (over : chart.forward.thenMap (free seed).carrier.project = small.project)
  (incoming : Move seed small) (unit_reads : incoming.val.thenMap chart.forward = (seedUnit seed).val)

include over in
private theorem reverse_over : chart.backward.thenMap small.project = (free seed).carrier.project := by
  apply Map.equal_of_apply_eq
  intro d point
  exact (congrArg (fun map => map.apply (chart.backward.apply point)) over).symm.trans
    (congrArg (free seed).carrier.project.apply (chart.forward_backward point))

private abbrev toLarge := restrict (free seed).carrier.project target.project small.project chart.backward (reverse_over seed chart over)
private abbrev toSmall := restrict small.project target.project (free seed).carrier.project chart.forward over

/-- A strict representative of the completed unit has the same
uniform extension operation on the ordinary mapping presheaves. -/
def uniformOfIso (kan : Kan Cofibrations.original target.project) :
    UniformFillers (over := restrict seed.project target.project small.project incoming.val incoming.property) Cofibrations.original :=
  UniformFillers.retract (larger := restriction seed target) {
    intoDomain := toLarge seed target chart over
    backDomain := toSmall seed target chart over
    intoBase := Map.identityMap _
    backBase := Map.identityMap _
    intoSquare := fun cube => by
      apply Subtype.ext
      apply Map.equal_of_apply_eq
      intro d point
      exact congrArg (fun value => cube.val.apply (value, point.2))
        ((congrArg (fun map => chart.backward.apply (map.apply point.1)) unit_reads).symm.trans
          (chart.backward_forward (incoming.val.apply point.1)))
    backSquare := fun cube => by
      apply Subtype.ext
      apply Map.equal_of_apply_eq
      intro d point
      exact congrArg (fun value => cube.val.apply (value, point.2)) (congrArg (fun map => map.apply point.1) unit_reads)
    domainCancel := fun cube => by
      apply Subtype.ext
      apply Map.equal_of_apply_eq
      intro d point
      exact congrArg (fun value => cube.val.apply (value, point.2)) (chart.backward_forward point.1)
    baseCancel _ := rfl } (uniform seed target kan)

section Native

variable (base : Small.{u} A) (input : Small.{u} seed.total)

abbrev nativeRestriction := restrict seed.project target.project (nativeModel seed base input).family.projection
  (nativeSeedUnit seed base input) (nativeSeedUnit_over seed base input)

def nativeUniform (kan : Kan Cofibrations.original target.project) :
    UniformFillers (over := nativeRestriction seed target base input) Cofibrations.original :=
  let small : Object A := ⟨(nativeModel seed base input).family.total, (nativeModel seed base input).family.projection⟩
  let incoming : Move seed small := ⟨nativeSeedUnit seed base input, nativeSeedUnit_over seed base input⟩
  uniformOfIso seed target (small := small) (nativeChart seed base input) (nativeChart_over seed base input)
    incoming (nativeSeedUnit_reads seed base input) kan

def nativeContracted (kan : Kan Cofibrations.original target.project) :
    ContractedFibres (nativeRestriction seed target base input) :=
  (nativeUniform seed target base input kan).contractedFibres

end Native

end
end NatCubical.Glue.Sections.SignatureNativeRelativeKanMappingUniform
