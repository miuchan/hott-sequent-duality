import CubicalSignatureNativeReachedPathArity

namespace NatCubical.Glue.Sections.SignatureNativePathArityLocalization

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeCheckedArityTransport (UniformArity)
open SignatureNativePrefixCodeMeaningSubstitution (freshSite)
open SignatureNativeVaryingEndpointRealization (elementMap)
open NatCubical.Glue.Sections.SignatureSimplicialKanRealization (evaluation)
open NatCubical.Glue.Sections.SignatureSimplicialFibrantReduction (nativeRealization)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Inverse)
open GuardedCarrierReflection (mapInverse)
open GuardedCarrierReflection.Localization (category includeMaps inverts descend descend_graph)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} (S : Shape P.paths)

private def inputFunctor : Functor P.models SignatureCubicalElements.presheaves where
  obj := S.space
  map := S.change
  map_id := S.change_id
  map_comp := S.change_comp

/-- A native arity is a genuine functor into completed Kan models; its
    maps are the element nerves of the original cube substitutions. -/
def realized :=
  (inputFunctor S).comp (SignatureCubicalElements.realize nativeRealization)

theorem realized_map {X Y : P.models.Obj} (f : P.models.Hom X Y) :
    (realized S).map f = evaluation.map (elementMap (S.change f)) := rfl

/-- The realised variation on all original arrows has an exact extension
    across the ordinary localization whenever its changes at marks are uniform. -/
def localized (uniform : UniformArity (P := P) S) :
    Functor (category P.Marked) SignatureSimplicialKanHomotopyCategory.category :=
  descend P.Marked (realized S) fun f mark =>
    SignatureCubicalElements.inverse (S.change f) (Classical.choice (uniform f mark)).contractedFibres nativeRealization

theorem localized_reads (uniform : UniformArity (P := P) S) :
    (includeMaps P.Marked).comp (localized S uniform) = realized S :=
  descend_graph P.Marked _ _

private def inverseOfFactor {F : Functor P.models SignatureSimplicialKanHomotopyCategory.category}
    (G : Functor (category P.Marked) SignatureSimplicialKanHomotopyCategory.category)
    (agrees : (includeMaps P.Marked).comp G = F)
    {X Y : P.models.Obj} (f : P.models.Hom X Y) (mark : P.Marked f) :
    Inverse (F.map f) := by
  subst F
  exact mapInverse G (inverts P.Marked f mark)

/-- An exact descent forces the actual realised arity change at each
    original mark to be invertible. -/
def inverseOfLocalized
    (G : Functor (category P.Marked) SignatureSimplicialKanHomotopyCategory.category)
    (agrees : (includeMaps P.Marked).comp G = realized S)
    {X Y : P.models.Obj} (f : P.models.Hom X Y) (mark : P.Marked f) :
    Inverse (evaluation.map (elementMap (S.change f))) :=
  inverseOfFactor G agrees f mark

end

section Actual

noncomputable section

open SignatureNativeCompatibilityWeakEquivalenceObstruction (declaration)
open SignatureNativeReachedPathArity (pathSite reachedArityUniform)
open SignatureNativeCheckedArityUniformityObstruction
  (obstructedSite liftedCollapse liftedMarked reachedArity_not_inverted)

private abbrev pathPrefix := declaration.next.adjoinUniverse pathSite.input
private abbrev strictPrefix := declaration.next.adjoinUniverse obstructedSite.input

/-- The path-valued reached input extends across all original marks in
    its installed native prefix, with its actual object and arrow values. -/
def reachedLocalized :=
  localized (P := pathPrefix) (freshSite pathSite).input reachedArityUniform

theorem reachedLocalized_reads :
    (includeMaps pathPrefix.Marked).comp reachedLocalized = realized (P := pathPrefix) (freshSite pathSite).input :=
  localized_reads (P := pathPrefix) _ reachedArityUniform

/-- The original strict reached input cannot extend across its native
    localization with the stated realized values. The obstruction is the
    actual marked collapse in the installed prefix. -/
theorem strictReached_not_localizable :
    ¬ ∃ G : Functor (category strictPrefix.Marked) SignatureSimplicialKanHomotopyCategory.category,
      (includeMaps strictPrefix.Marked).comp G = realized (P := strictPrefix) (freshSite obstructedSite).input := by
  rintro ⟨G, agrees⟩
  exact reachedArity_not_inverted ⟨inverseOfLocalized (P := strictPrefix) _ G agrees liftedCollapse liftedMarked⟩

end
end Actual
end NatCubical.Glue.Sections.SignatureNativePathArityLocalization
