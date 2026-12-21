import CubicalSignatureNativeReachableCodeLineInitiality
import CubicalSignatureNativeComputedEndpointRoofAdmission
import CubicalSignatureNativeDependentSortInitiality
import CubicalSignatureNativePrefixCodeLineUnitPullbacks

namespace NatCubical.Glue.Sections.SignatureNativeReachableCodeLineExample

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (indices)
open SignatureNativePrefixCodeLineModels (Endpoint Model)
open SignatureNativePrefixDisplayPresentation (native)
open SignatureNativePrefixCodeLineUnitPullbacks (unitEndpoint unit_ext)
open SignatureNativePointedRoofs (unitFamily)
open SignatureNativeDependentSortInitiality (emptyOver)
open SignatureNativeCodeLineInitiality (emptyFamily)
open SignatureNativePrefixMemberIdentityTerminal (SingletonAlong)
open SignatureNativeCodeProjectionUniform (Modelwise)
open SignatureNativeCheckedEndpointMatchingUniform (Preserves)
open SignatureNativeComputedEndpointRoofAdmission (carrierPreserves matching_iff_projection)
open SignatureNativeReachableCodeLineInitiality (Fill lowerOfUpper)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)

universe u

noncomputable section

variable (B : Context.{u})

private abbrev P := Prefix.native B
private abbrev input := indices (P B).paths

/-- Compare the actual native carrier with the unit at the very same
    evaluated index. The lower display is allowed to be empty there. -/
def ends : Bool → Endpoint (input B)
  | false => (native (P B).paths).endpoint
  | true => unitEndpoint (input B)

private def unitSingleton (A : Context.{u}) :
    SingletonAlong (unitFamily A).family.projection (Map.identityMap A) :=
  ⟨fun point => ⟨⟨point, PUnit.unit⟩, rfl⟩, fun _ _ _ first next => unit_ext (first.trans next.symm)⟩

private def upperFill (X : (P B).models.Obj) : Fill (ends := ends B) X true :=
  let singleton := unitSingleton ((input B).space X)
  UniformFillers.retract (larger := Map.identityMap ((input B).space X)) {
    intoDomain := _
    backDomain := singleton.sectionMap
    intoBase := Map.identityMap _
    backBase := Map.identityMap _
    intoSquare _ := rfl
    backSquare point := (singleton.chosen point).property
    domainCancel point := unit_ext (singleton.chosen point.1).property
    baseCancel _ := rfl } (UniformFillers.identity _ _)

theorem relative (side : Bool) : Preserves (P := P B) (ends B side) := by
  cases side
  · exact carrierPreserves
  · intro X Y f _
    exact (matching_iff_projection (ends B true) f (unitSingleton ((input B).space Y))).mpr ⟨upperFill B X⟩

/-- Every actual line target has the locally required lower fillers. -/
theorem targets (target : Model (ends B)) : Nonempty (Fill (ends := ends B) target.old false) :=
  ⟨lowerOfUpper target (upperFill B target.old)⟩

private abbrev bad := emptyOver (unitFamily B)

/-- A native old model has a real index and no corresponding member.
    Its carrier projection is not uniform even though the target-only
    condition holds and the same endpoints preserve all original marks. -/
theorem not_modelwise (point : B.At 0) : ¬ Modelwise (P := P B) (ends B false) := by
  intro every
  let filled := Classical.choice (every (bad B))
  let chosen := filled.contractedFibres.centre.apply ⟨point, PUnit.unit⟩
  exact chosen.2.val.elim

private abbrev start : (P B).models.Obj := emptyOver (emptyFamily B)

private def startingFill (side : Bool) : Fill (ends := ends B) (start B) side := by
  cases side
  · exact {
      lifts := fun _ _ point _ _ => point.2.elim
      natural := fun _ point _ _ _ _ => point.2.elim }
  · exact upperFill B (start B)

/-- The local endpoint condition coexists with an actual selected line. -/
def selectedLine : Model (ends B) :=
  SignatureNativePrefixCodeLineCanonicalTables.model (start B) (startingFill B)

theorem selectedLine_old : (selectedLine B).old = start B := rfl

end
end NatCubical.Glue.Sections.SignatureNativeReachableCodeLineExample
