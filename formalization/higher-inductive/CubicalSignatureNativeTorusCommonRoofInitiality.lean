import CubicalSignatureNativeRestrictedCompletionRoofs
import CubicalSignatureNativeTorusCommonInitialModel
import CubicalSignatureNativeSmallAttachmentProductPrefix
import CubicalSignatureNativeRawRoofInitiality

namespace NatCubical.Glue.Sections.SignatureNativeTorusCommonRoofInitiality

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeTorusRecordedModels (Geometric Globular)
open SignatureNativeRawTorusProduct (Torus)
open SignatureNativeRawTorusInitiality (torusSmall)
open SignatureNativeTorusCommonInitialModel
  (Common commonSmall model original geometric globular originalLifts geometricLifts globularLifts)
open SignatureNativeSmallAttachmentProducts (attachment restrictSeeded)
open SignatureNativeSmallAttachmentRelativeInitiality (Seeded mark category)
open SignatureNativeSmallAttachmentProductPrefix (extended)
open SignatureNativeRawRoofInitiality (Model)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeRestrictedCompletionRoofs (seededOutgoing)
open SignatureCocycleNerveInitiality (Contraction)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)

universe u

noncomputable section

private theorem geometricSmall : Small.{u} Geometric.{u} :=
  SignatureNativeTorusCommonAttachments.attachSmall SignatureNativeTorusCommonAttachments.geometric.{u}

private theorem globularSmall : Small.{u} Globular.{u} :=
  SignatureNativeTorusCommonAttachments.attachSmall SignatureNativeTorusCommonAttachments.globular.{u}

variable {B : Context.{u}} {P : Prefix B} (arity : Shape P.paths) (seed : P.models.Obj)
variable (base : ∀ X : P.models.Obj, Small.{u} (arity.space X))

/-- Forget the recorded horns from the actual common completed torus.
Every original marked roof nerve under the old seed contracts, with
both original signed axes and the full relation square in its name. -/
def originalRoofs (target : Seeded (attachment arity Torus.{u}) seed) :
    Contraction (Cocycle.category (D := category (attachment arity Torus.{u}) seed)
      (mark (attachment arity Torus.{u}) seed)
      ((restrictSeeded arity original seed).obj (model arity seed base)) target) :=
  seededOutgoing arity original base torusSmall commonSmall (fun X => originalLifts (arity.space X)) seed target

/-- The original geometric shape reads both complete recorded horns on
the same common completion. Its whole relative roof nerves contract. -/
def geometricRoofs (target : Seeded (attachment arity Geometric.{u}) seed) :
    Contraction (Cocycle.category (D := category (attachment arity Geometric.{u}) seed)
      (mark (attachment arity Geometric.{u}) seed)
      ((restrictSeeded arity geometric seed).obj (model arity seed base)) target) :=
  seededOutgoing arity geometric base geometricSmall commonSmall (fun X => geometricLifts (arity.space X)) seed target

/-- The globular shape reads the two selected composition fillers and
the dependent relation square on the very same completed display. Its
whole relative roof nerves contract under the original matching marks. -/
def globularRoofs (target : Seeded (attachment arity Globular.{u}) seed) :
    Contraction (Cocycle.category (D := category (attachment arity Globular.{u}) seed)
      (mark (attachment arity Globular.{u}) seed)
      ((restrictSeeded arity globular seed).obj (model arity seed base)) target) :=
  seededOutgoing arity globular base globularSmall commonSmall (fun X => globularLifts (arity.space X)) seed target

/-- An already roof-initial prefix can be extended by the actual globular
torus attachment at a fixed small external arity. It uses the same common
completion as the relative raw and recorded comparisons. -/
def globularAfter (P : Prefix B) (parameters : Context.{u}) (size : Small.{u} parameters) (prior : Model P) :
    Model (extended (SignatureNativePrefixExpressions.external P.paths parameters) Globular.{u}) :=
  let arity := SignatureNativePrefixExpressions.external P.paths parameters
  let small (_ : P.models.Obj) := size
  let underlying := SignatureNativeRestrictedCompletionRoofs.model arity globular small commonSmall prior.object
  ⟨underlying, SignatureNativeRestrictedCompletionRoofs.fromEarlier arity globular small globularSmall commonSmall
    (fun _ => globularLifts parameters) (fun _ _ => ⟨⟨Map.identityMap parameters, Map.identityMap parameters,
      fun _ => rfl, fun _ => rfl⟩, rfl⟩) prior.outgoing⟩

theorem globularAfter_retains (P : Prefix B) (parameters : Context.{u}) (size : Small.{u} parameters) (prior : Model P) :
    (globularAfter P parameters size prior).object.old = prior.object := rfl

end
end NatCubical.Glue.Sections.SignatureNativeTorusCommonRoofInitiality
