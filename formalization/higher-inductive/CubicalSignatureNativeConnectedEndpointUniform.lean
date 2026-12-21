import CubicalSignatureNativeFixedUniformLineTerminal

namespace NatCubical.Glue.Sections.SignatureNativeConnectedEndpointUniform

open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Model)
open SignatureNativeFixedCodeLineTransport (EndpointSpan Line transportSpan)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open RoofLocalization (Inverse)
open SignatureSimplicialFibrantReduction (nativeRealization)

universe u
noncomputable section

variable {U V W : Presheaf.{u}} (f : Map U V) (p : Map V W)

/-- Original uniformity descends along a uniformly split first leg.
    The actual chosen fibre centre is the section in the arrow retract. -/
def descend (first : UniformFillers (over := f) Cofibrations.original)
    (composite : UniformFillers (over := f.thenMap p) Cofibrations.original) :
    UniformFillers (over := p) Cofibrations.original :=
  let centre := first.contractedFibres
  UniformFillers.retract {
    intoDomain := centre.centre
    backDomain := f
    intoBase := Map.identityMap _
    backBase := Map.identityMap _
    intoSquare x := congrArg p.apply (centre.sectionAt x)
    backSquare _ := rfl
    domainCancel := centre.sectionAt
    baseCancel _ := rfl } composite

variable {A : Context.{u}} {ends : Bool → Model A} (span : EndpointSpan ends)

private theorem sameBase (first next : Bool) :
    (span.leg first).value.thenMap (ends first).family.projection =
      (span.leg next).value.thenMap (ends next).family.projection :=
  Map.equal_of_apply_eq fun point => ((span.leg first).over point).trans ((span.leg next).over point).symm

/-- Either endpoint's original uniform fillers determine fillers at
    the other endpoint via the two actual original marked legs. -/
def fills (side : Bool) (one : UniformFillers (over := (ends side).family.projection) Cofibrations.original)
    (next : Bool) : UniformFillers (over := (ends next).family.projection) Cofibrations.original :=
  descend (span.leg next).value (ends next).family.projection (Classical.choice (span.cover next))
    (sameBase span side next ▸ (Classical.choice (span.cover side)).compose one)

open SignatureNativeFixedLineHammockEntrance (entrance hammockTransport)

variable (X Y : Line ends) (side : Bool)
  (one : UniformFillers (over := (ends side).family.projection) Cofibrations.original)

/-- A single uniform endpoint suffices for the full native fixed-line
    entrance in the component of any actual signed line. -/
def entranceInverse : Inverse (nativeRealization.functor.map (entrance ends X Y)) :=
  SignatureNativeFixedUniformLineTerminal.entranceInverse ends (fills (transportSpan ends X) side one) X Y

/-- The two full fixed saturated hammocks compare under the same
    one-sided condition, using the actual signed transport functor. -/
def hammockTransportInverse : Inverse (nativeRealization.functor.map (hammockTransport ends X Y)) :=
  SignatureNativeFixedUniformLineTerminal.hammockTransportInverse ends (fills (transportSpan ends X) side one) X Y

end
end NatCubical.Glue.Sections.SignatureNativeConnectedEndpointUniform
