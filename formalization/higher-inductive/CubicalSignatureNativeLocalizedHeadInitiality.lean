import CubicalSignatureRoofSourceLocalization
import CubicalSignatureNativeGuardedMarkedCentreChange

namespace NatCubical.Glue.Sections.SignatureNativeLocalizedHeadInitiality

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawType)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeRawTapeCompiler (Head)
open SignatureNativeRawRoofInitiality (Model)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixEndpointPathNames (Naming)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativePrefixGuardedEndpoints (Rule Arrow hypercovers)
open SignatureNativeGuardedMarkedCentreChange (Initial beforeMark)
open SignatureNativeGuardedStationaryFieldPaths (Field model left right)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open GuardedCarrierReflection.Localization (category includeMaps)
open RoofLocalization (Inverse)
open BrownDenominators (UniformFillers)
open SignatureRoofSourceLocalization (transport transportForward)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B}

section CheckedHead

variable {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope} {written : RawType}

/-- A strict candidate for the actual checked head inherits all outgoing
    roof contractions from an existing centre through an equivalence in
    the same original localization. Its lexical restriction is retained. -/
def adoptHead (head : Head host site written) (prior : Model P)
    (known : Model head.next) (candidate : head.next.models.Obj)
    (retains : head.installation.restriction.functor.obj candidate = prior.object)
    (comparison : (category (D := head.next.models) head.next.Marked).Hom candidate known.object)
    (invertible : Inverse comparison) :
    { result : Model head.next // head.installation.restriction.functor.obj result.object = prior.object } :=
  ⟨⟨candidate, transport head.next.Marked head.next.hypercovers comparison invertible known.outgoing⟩, retains⟩

theorem adoptHead_object (head : Head host site written) (prior : Model P)
    (known : Model head.next) (candidate : head.next.models.Obj)
    (retains : head.installation.restriction.functor.obj candidate = prior.object)
    (comparison : (category (D := head.next.models) head.next.Marked).Hom candidate known.object)
    (invertible : Inverse comparison) :
    (adoptHead head prior known candidate retains comparison invertible).val.object = candidate := rfl

end CheckedHead

section FieldPath

variable {D : Shape P.paths} {entry : Endpoint D} {motion : Motions entry} {rule : Rule entry motion}
  (base : P.Supported D) (support : EndpointSupport P entry)
  {X : P.models.Obj} (first next : Field rule X) (names : Naming entry motion)
  (uniform : UniformFillers (over := (entry.family X).family.projection) Cofibrations.original)

private abbrev marks {source target : SignatureNativePrefixGuardedEndpoints.Model rule}
    (move : Arrow source target) := P.Marked move.old

/-- The right evaluation of the guarded field path may be any arrow
    inverted by the original localization. The left evaluation remains
    its original marked map, with the same two guarded fields. -/
def alongFieldPath
    (rightInverse : Inverse ((includeMaps (D := SignatureNativePrefixGuardedEndpoints.category rule)
      (marks (rule := rule))).map (right first next names uniform)))
    (known : Initial (model first)) : Initial (model next) :=
  let atPath := beforeMark base support (left first next names uniform) (P.leftMarked (P.models.id X)) known
  transportForward (C := SignatureNativePrefixGuardedEndpoints.category rule)
    (marks (rule := rule)) (hypercovers base support)
    ((includeMaps (D := SignatureNativePrefixGuardedEndpoints.category rule) (marks (rule := rule))).map
      (right first next names uniform)) rightInverse atPath

end FieldPath

end
end NatCubical.Glue.Sections.SignatureNativeLocalizedHeadInitiality
