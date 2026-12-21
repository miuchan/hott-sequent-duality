import CubicalSignatureNativeMarkedSpanGlueRealization
import CubicalSignatureNativeNonSingletonEndpointUniformExample

namespace NatCubical.Glue.Sections.SignatureNativeNonIsomorphicSpanGlueExample

open SignatureIdentityCompiler (Context)
open SignatureNativePointedRoofs (unitFamily)
open SignatureNativeUniverseRoofs (Arrow Model category)
open SignatureNativeNonSingletonEndpointUniformExample (labels labelContraction different_labels)
open SignatureNativeFixedCodeLineTransport (EndpointSpan Line transport fraction)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Inverse)
open BrownDenominators (UniformFillers)

noncomputable section

variable (A : Context.{0})

def ends : Bool → Model A
  | false => unitFamily A
  | true => labels A

private def unitName : Map A (unitFamily A).family.total :=
  ⟨fun parameter => ⟨parameter, PUnit.unit⟩, fun _ _ => rfl⟩

private def forgetLabels : Arrow (labels A) (unitFamily A) :=
  ⟨(labels A).family.projection.thenMap (unitName A), fun _ => rfl⟩

private theorem unit_ext {d : Nat} {first next : (unitFamily A).family.total.At d} (same : first.1 = next.1) : first = next := by
  obtain ⟨first, ⟨⟩⟩ := first
  obtain ⟨next, ⟨⟩⟩ := next
  exact congrArg (fun point => (⟨point, PUnit.unit⟩ : (unitFamily A).family.total.At d)) same

private def labelUniform : UniformFillers (over := (forgetLabels A).value) Cofibrations.original :=
  UniformFillers.retract (larger := (labels A).family.projection) {
    intoDomain := Map.identityMap _
    backDomain := Map.identityMap _
    intoBase := (unitFamily A).family.projection
    backBase := unitName A
    intoSquare _ := rfl
    backSquare _ := rfl
    domainCancel _ := rfl
    baseCancel _ := unit_ext A rfl } ((labelContraction A).toUniformFillers (labels A).kan)

def span : EndpointSpan (ends A) where
  apex := labels A
  leg
    | false => forgetLabels A
    | true => (category A).id (labels A)
  cover
    | false => ⟨labelUniform A⟩
    | true => ⟨UniformFillers.identity _ Cofibrations.original⟩

theorem no_strict_isomorphism (parameter : A.At 0) :
    ¬ ∃ forward : Arrow (ends A false) (ends A true), Nonempty (Inverse (E := category A) forward) := by
  rintro ⟨forward, ⟨inverse⟩⟩
  let first : (labels A).family.total.At 0 := ⟨parameter, fun _ => false⟩
  let next : (labels A).family.total.At 0 := ⟨parameter, fun _ => true⟩
  have same : inverse.inv.value.apply first = inverse.inv.value.apply next :=
    unit_ext A ((inverse.inv.over first).trans (inverse.inv.over next).symm)
  have reads (point : (labels A).family.total.At 0) : forward.value.apply (inverse.inv.value.apply point) = point :=
    congrArg (fun arrow : Arrow (labels A) (labels A) => arrow.value.apply point) inverse.inv_forward
  exact different_labels parameter ((reads first).symm.trans ((congrArg forward.value.apply same).trans (reads next)))

/-- The marked projection from the labelled family to the unit has a
    Glue realization with the original endpoints. -/
def line : Line (ends A) := SignatureNativeMarkedSpanGlueRealization.realize (span A)

theorem transport_reads : transport (ends A) (line A) = fraction (ends A) (span A) :=
  SignatureNativeMarkedSpanGlueRealization.realized_transport (span A)

end
end NatCubical.Glue.Sections.SignatureNativeNonIsomorphicSpanGlueExample
