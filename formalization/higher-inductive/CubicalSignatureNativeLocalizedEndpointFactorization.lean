import CubicalSignatureNativeComputedEndpointIdentityReads
import CubicalSignatureNativeLocalizedPointSelection

namespace NatCubical.Glue.Sections.SignatureNativeLocalizedEndpointFactorization

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Morphism)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativeLocalizedPointSelection (Selection)
open SignatureNativeComputedEndpointIdentityReads (Factor)
open SignatureNativeCodeLineGeometry (classify_reindex)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (applyPaths)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {written : RawTerm} (selection : Selection site)

private theorem section_read (X : P.models.Obj) {d : Nat} (point : (site.input.space X).At d) :
    (selection.resolution.toArgument.map X).apply ((selection.select X).apply point) = point :=
  congrArg (fun move => move.apply point) (selection.over X)

/-- Fibrewise injectivity upgrades the actual chosen objectwise section
    to an evaluated morphism. The entire path comparison follows by
    cancelling its original resolution projection one dimension higher. -/
def strictSection (injective : ∀ X d, Function.Injective (@(selection.resolution.toArgument.map X).apply d)) :
    Morphism site.input selection.resolution.arity where
  map := selection.select
  natural {X Y} f := by
    apply Map.equal_of_apply_eq
    intro d point
    apply injective Y d
    exact (congrArg (fun map => map.apply ((selection.select X).apply point))
      (selection.resolution.toArgument.natural f)).symm.trans
      ((congrArg (site.input.change f).apply (section_read selection X point)).trans
        (section_read selection Y ((site.input.change f).apply point)).symm)
  preserves {X Y} f := by
    apply Map.equal_of_apply_eq
    intro d point
    apply injective Y (d+1)
    exact (congrArg (fun map => map.apply ((selection.select (P.paths f).apex).apply point))
      (selection.resolution.toArgument.preserves f)).symm.trans
      ((congrArg (site.input.motion f).apply (section_read selection (P.paths f).apex point)).trans
        (section_read selection Y ((site.input.motion f).apply point)).symm)

theorem strictSection_reads (injective : ∀ X d, Function.Injective (@(selection.resolution.toArgument.map X).apply d))
    (X : P.models.Obj) : (strictSection selection injective).map X = selection.select X :=
  rfl

theorem strictSection_over (injective : ∀ X d, Function.Injective (@(selection.resolution.toArgument.map X).apply d)) :
    (strictSection selection injective).thenMap selection.resolution.toArgument = Morphism.id site.input :=
  Morphism.ext (funext selection.over)

/-- When an actual localized result has strictly unique lifts at each
    cube, reading it at its original arity requires no extra chart. -/
def ofUniqueSelection (point : SignatureNativeLocalizedDecodedPoint.Checked host site written)
    (choice : selection.resolution = point.resolution)
    (same : HEq selection.select point.select)
    (injective : ∀ X d, Function.Injective (@(selection.resolution.toArgument.map X).apply d)) :
    Factor host site written := by
  let derived : Morphism site.input point.resolution.arity := choice ▸ strictSection selection injective
  have reads : ∀ X, derived.map X = point.select X := by
    dsimp only [derived]
    have recover {a b : SignatureNativePrefixSharedResolutions.Resolution site.input}
        (e : a = b) (lift : Morphism site.input a.arity)
        (selected : ∀ X, Map (site.input.space X) (b.arity.space X))
        (eq : HEq lift.map selected) : ∀ X, (e ▸ lift : Morphism site.input b.arity).map X = selected X := by
      cases e
      exact congrFun (eq_of_heq eq)
    exact recover choice (strictSection selection injective) point.select same
  exact Factor.ofLocalized point derived reads

variable (factor : Factor host site written)

private abbrev original := reindex factor.entry factor.evaluation

private theorem selectedOnResolution (X : P.models.Obj) :
    (((reindex (original factor) selection.resolution.toArgument).family X).reindex (selection.select X)).classify =
      (site.chart X).thenMap factor.code.name := by
  change ((((original factor).family X).reindex (selection.resolution.toArgument.map X)).reindex
    (selection.select X)).classify = _
  exact (classify_reindex _ (selection.select X)).trans
    ((congrArg (selection.select X).thenMap (classify_reindex _ (selection.resolution.toArgument.map X))).trans
      ((congrArg (fun move => move.thenMap ((original factor).family X).classify) (selection.over X)).trans (factor.observes X)))

/-- A result already given by an original strict computed factor
    transports to every localized resolution above that caller. It
    reads the original checked code through any chosen section of the
    resolution; the sections need not form a morphism. -/
def localize : SignatureNativeLocalizedDecodedPoint.Checked host site written :=
  SignatureNativeLocalizedPointSelection.checked selection
    (reindex (original factor) selection.resolution.toArgument)
    (reindexMotions (original factor) selection.resolution.toArgument
      (reindexMotions factor.entry factor.evaluation factor.moves))
    ((factor.certificate.reindex factor.evaluation (P.generated_supported site.generated) factor.supported).reindex
      selection.resolution.toArgument selection.supported (P.generated_supported site.generated))
    factor.checked (selectedOnResolution selection factor)

theorem localize_code : (localize selection factor).code = factor.code := rfl

theorem localize_display :
    (localize selection factor).endpoint = reindex (original factor) selection.resolution.toArgument := rfl

theorem localize_reads (X : P.models.Obj) :
    (((localize selection factor).endpoint.family X).reindex ((localize selection factor).select X)).classify =
      ((original factor).family X).classify :=
  (selectedOnResolution selection factor X).trans (factor.observes X).symm

end
end NatCubical.Glue.Sections.SignatureNativeLocalizedEndpointFactorization
