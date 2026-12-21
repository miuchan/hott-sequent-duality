import CubicalSignatureNativeCompactPiUniform
import CubicalSignatureNativePrefixCartesianEndpoints
import CubicalSignatureNativePrefixCodeLineEndpointMatching
import CubicalSignatureNativePrefixCodeDerivation
import CubicalSignatureNativeRawTapeCompiler

namespace NatCubical.Glue.Sections.SignatureNativeCheckedEndpointMatchingUniform

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixUniverseModels (matchingMap)
open SignatureNativePrefixCodeLineEndpointPaths (interpretedArrow)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex)
open SignatureNativePrefixCodeMeaningSubstitution
  (freshUniverse_endpoint retainUniverse_endpoint shiftVariable_endpoint along_endpoint)
open SignatureNativePrefixExternalEndpointArguments (Frame opened lower upper cartesian)
open SignatureNativePrefixExternalEndpointArguments.Native (readOpenedMorphism lowerMotions upperEndpoint_eq)
open SignatureNativePrefixSigmaEndpoints (upperEndpoint)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning product product_endpoint)
open SignatureNativePrefixCodeDerivation (CodeDerivation)
open SignatureNativeRawNamedCodeIdentity (Checked)
open SignatureNativeRawTapeCompiler (RepresentedLine)
open SignatureNativeCheckedMixedTelescope (lineEnds)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators
  (UniformFillers)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B}

section Endpoint

variable {D : Shape P.paths}

/-- The original relative matching tests on an interpreted endpoint.
    These tests use the genuine earlier marked arrows and retain each
    old evaluated arity, even when its own change is not invertible. -/
abbrev Preserves (entry : Endpoint D) : Prop :=
  ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y), P.Marked f →
    Nonempty (UniformFillers (over := matchingMap (interpretedArrow entry f)) Cofibrations.original)

theorem cartesian_preserves (entry : Endpoint D)
    (pull : ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y), P.Marked f → (entry.change f).Lift) :
    Preserves (P := P) entry :=
  fun f mark => ⟨SignatureNativePrefixCartesianEndpoints.matchingUniform entry f (pull f mark)⟩

theorem reindex_preserves {A : Shape P.paths} (entry : Endpoint D) (sub : Morphism A D)
    (certified : Preserves (P := P) entry) : Preserves (P := P) (reindex entry sub) := by
  intro X Y f mark
  obtain ⟨chosen⟩ := certified f mark
  exact ⟨SignatureNativePrefixCodeLineEndpointMatching.uniform entry sub f chosen⟩

end Endpoint

section Product

variable {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope} {source : RawTerm} {token : Nat}
  {domain : Fibrant.{u+1,u} scope.base}

theorem product_preserves (lookup : host.external.type scope.base token = some domain)
    (body : Meaning host (opened site domain) source) (certified : Preserves (P := P) body.endpoint) :
    Preserves (P := P) (product lookup body).endpoint := by
  rw [product_endpoint]
  intro X Y f mark
  let frame := Frame.ofSite site
  let actual := upperEndpoint (lower site domain) (upper site domain body.endpoint) (lowerMotions frame domain)
  have upperFilled : Nonempty (UniformFillers (over := matchingMap (interpretedArrow actual f)) Cofibrations.original) := by
    rw [show actual = reindex body.endpoint (readOpenedMorphism frame domain) from upperEndpoint_eq frame domain body.endpoint]
    exact reindex_preserves body.endpoint (readOpenedMorphism frame domain) certified f mark
  obtain ⟨chosen⟩ := upperFilled
  exact ⟨SignatureNativeCompactPiUniform.uniform ((lower site domain).change f)
    ((upper site domain body.endpoint).change f) (cartesian site domain f) chosen⟩

end Product

variable {host : Host.{u}}

/-- Fresh and retained declarations inherit the original native marks.
    A checked cut, weakening or external product needs no new marked
    matching evidence. Opaque host reads provide their own local tests. -/
def Certificate {scope : Scope.{u}} {site : Site P.paths scope} {source : RawTerm}
    (tree : CodeDerivation host site source) : Prop := by
  induction tree with
  | @known old scope site source meaning => exact Preserves (P := old) meaning.endpoint
  | fresh _ => exact True
  | retainUniverse _ recursive => exact recursive
  | shift _ _ _ _ recursive => exact recursive
  | positive _ _ recursive => exact recursive
  | decodedPositive _ _ recursive => exact recursive
  | externalProduct _ _ recursive => exact recursive

/-- Every soundness step follows the complete chosen family on the
    actual model arrows, rather than replacing the endpoint by its fibres
    up to equivalence. -/
theorem preserves {scope : Scope.{u}} {site : Site P.paths scope} {source : RawTerm}
    (tree : CodeDerivation host site source) : Certificate tree → Preserves (P := P) tree.evaluate.endpoint := by
  induction tree with
  | known _ => exact id
  | @fresh old scope site =>
    intro _
    change Preserves (P := old.adjoinUniverse site.input) (SignatureNativePrefixCodeMeaningSubstitution.freshUniverse host site).endpoint
    rw [freshUniverse_endpoint]
    exact fun _ mark => mark.2
  | @retainUniverse old scope site _ tree ih =>
    intro cert
    change Preserves (P := old.adjoinUniverse site.input) (SignatureNativePrefixCodeMeaningSubstitution.retainUniverse tree.evaluate).endpoint
    rw [retainUniverse_endpoint]
    exact fun f mark => ih cert f.old mark.1
  | shift sub weakens fits tree ih =>
    intro cert
    change Preserves (P := _) (SignatureNativePrefixCodeMeaningSubstitution.shiftVariable sub _ tree.evaluate weakens fits).endpoint
    rw [shiftVariable_endpoint]
    exact reindex_preserves tree.evaluate.endpoint sub.arity (ih cert)
  | positive step tree ih =>
    intro cert
    change Preserves (P := _) (step.interpret tree.evaluate).endpoint
    rw [show (step.interpret tree.evaluate).endpoint = reindex tree.evaluate.endpoint step.substitution.arity from
      (step.body tree.evaluate).apply_endpoint step.operand step.picked step.index]
    exact reindex_preserves tree.evaluate.endpoint step.substitution.arity (ih cert)
  | decodedPositive step tree ih =>
    intro cert
    change Preserves (P := _) (step.interpret tree.evaluate).endpoint
    rw [show (step.interpret tree.evaluate).endpoint = reindex tree.evaluate.endpoint step.substitution.arity from
      along_endpoint tree.evaluate step.substitution (step.interpret tree.evaluate).checked (step.name tree.evaluate)]
    exact reindex_preserves tree.evaluate.endpoint step.substitution.arity (ih cert)
  | externalProduct selected tree ih =>
    exact fun cert => product_preserves selected tree.evaluate (ih cert)

section Signed

variable {scope : Scope.{u}} {site : Site P.paths scope} {first last : RawTerm}

/-- The named compiler head uses precisely these two original endpoint
    matching maps, with the original order of its signed reads. -/
theorem namedEnds (head : Checked host site first last)
    (lower : Certificate head.lower.tree) (upper : Certificate head.upper.tree) :
    ∀ side, Preserves (P := P) (head.ends side)
  | false => preserves head.lower.tree lower
  | true => preserves head.upper.tree upper

theorem representedEnds (head : RepresentedLine host site first last)
    (lower : Certificate head.lower) (upper : Certificate head.upper) :
    ∀ side, Preserves (P := P) (lineEnds head.lower.evaluate head.upper.evaluate side)
  | false => preserves head.lower lower
  | true => preserves head.upper upper

end Signed

end
end NatCubical.Glue.Sections.SignatureNativeCheckedEndpointMatchingUniform
