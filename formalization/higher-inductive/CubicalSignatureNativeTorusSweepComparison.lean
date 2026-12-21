import CubicalSignatureNativeTorusSweepMaps

namespace NatCubical.Glue.Sections.SignatureNativeTorusSweepComparison

open SignatureIdentityCompiler (Context)
open SignatureNativeTorusHornAttachment (FilledWedge)
open SignatureNativeTorusCommonAttachments (base collapse rotate)
open SignatureNativeTorusSweepMaps (restrictEnd uniform)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators
  (UniformFillers ContractedFibres)

universe u

noncomputable section

variable {E : Context.{u}} (selected : Map FilledWedge.{u} E)

private abbrev collapseEnd := restrictEnd selected collapse true
private abbrev rotateStart := restrictEnd selected rotate false

/-- Retain the two lower-to-upper square motions with exactly the same
    complete witness at their common adjacent-edge endpoint. -/
abbrev Comparison := (collapseEnd selected).pullback (rotateStart selected)

private def reverse : Map (Comparison selected) ((rotateStart selected).pullback (collapseEnd selected)) where
  apply point := ⟨(point.val.2, point.val.1), point.property.symm⟩
  natural _ _ := rfl

abbrev geometric := ((collapseEnd selected).pullbackForget (rotateStart selected)).thenMap
  (restrictEnd selected collapse false)

abbrev globular := ((collapseEnd selected).pullbackProjection (rotateStart selected)).thenMap
  (restrictEnd selected rotate true)

variable (kan : Kan Cofibrations.original (base E))

/-- The original four-sided square has the full uniform comparison to
    the common space, with the two recorded whole horns fixed. -/
def geometricUniform : UniformFillers (over := geometric selected) Cofibrations.original :=
  let lift : UniformFillers (over := (collapseEnd selected).pullbackForget (rotateStart selected)) Cofibrations.original :=
    UniformFillers.retract (larger := (rotateStart selected).pullbackProjection (collapseEnd selected))
      { intoDomain := reverse selected
        backDomain := ⟨fun point => ⟨(point.val.2, point.val.1), point.property.symm⟩, fun _ _ => rfl⟩
        intoBase := Map.identityMap _
        backBase := Map.identityMap _
        intoSquare _ := rfl
        backSquare _ := rfl
        domainCancel _ := rfl
        baseCancel _ := rfl }
      ((uniform selected rotate false kan).pullback (collapseEnd selected))
  lift.compose (uniform selected collapse false kan)

/-- The other observation reads the written globular square after both
    boundary motions and has the same uniform lifting property. -/
def globularUniform : UniformFillers (over := globular selected) Cofibrations.original :=
  ((uniform selected collapse true kan).pullback (rotateStart selected)).compose (uniform selected rotate true kan)

def geometricContracted : ContractedFibres (geometric selected) :=
  (geometricUniform selected kan).contractedFibres

def globularContracted : ContractedFibres (globular selected) :=
  (globularUniform selected kan).contractedFibres

end
end NatCubical.Glue.Sections.SignatureNativeTorusSweepComparison
