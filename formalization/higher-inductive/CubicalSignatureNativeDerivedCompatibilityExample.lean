import CubicalSignatureNativeDerivedCompatibility
import CubicalSignatureNativeCheckedArityUniformityObstruction

namespace NatCubical.Glue.Sections.SignatureNativeDerivedCompatibilityExample

open SignatureNativeCompatibilityWeakEquivalenceObstruction
  (declaration endpoint sourceModel targetModel collapse collapse_marked compatibility)
open SignatureNativeCheckedArityUniformityObstruction (reachedArity_not_inverted)
open SignatureNativePrefixExpressions (indices totals)
open SignatureNativeDerivedCompatibility
  (interpretation indexUniform totalUniform invariantOfUniform marked hammock compare compare_natural compareInverseOfUniform
    cospan cospanChange)
open SignatureNativeVaryingEndpointRealization (elementMap)
open SignatureSimplicialKanRealization (evaluation)
open SignatureSimplicialFunctorialDerivedPullback (resolvedMap resolvedInverse)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Inverse Transformation)
open GuardedCarrierReflection (mapInverse)
open GuardedCarrierReflection.Localization (category includeMaps inverts)
open BrownDenominators (UniformFillers)

noncomputable section

private abbrev P := declaration.next

/-- The operation's two original signed arguments give the same
    cospan as in the strict arity counterexample. Its resolved value is
    now defined on all original native models and maps of that prefix. -/
abbrev resolvedArity := interpretation (endpoint false) (endpoint true)

theorem resolvedArity_marked {X Y : P.models.Obj} (f : P.models.Hom X Y) (mark : P.Marked f) :
    (SignatureNativeArityHammocks.kanMarks.{0}).weak (resolvedArity.map f) :=
  marked (endpoint false) (endpoint true) (invariantOfUniform (indexUniform P))
    (invariantOfUniform (indexUniform P)) (invariantOfUniform (totalUniform P)) f mark

def resolvedArityHammocks (X Y : P.models.Obj) :=
  hammock (endpoint false) (endpoint true) (invariantOfUniform (indexUniform P))
    (invariantOfUniform (indexUniform P)) (invariantOfUniform (totalUniform P)) X Y

def collapseInverse :
    Inverse (evaluation.map (resolvedMap (cospanChange (endpoint false) (endpoint true) collapse))) :=
  resolvedInverse _ (Classical.choice (invariantOfUniform (indexUniform P) collapse collapse_marked))
    (Classical.choice (invariantOfUniform (totalUniform P) collapse collapse_marked))
    (Classical.choice (invariantOfUniform (indexUniform P) collapse collapse_marked))

/-- At the target the actual endpoint maps reduce to the same identity;
    the strict and homotopy-coherent compatibility comparisons agree
    there up to inversion. -/
def targetComparison :
    Inverse (evaluation.map (compare (endpoint false) (endpoint true) targetModel)) :=
  compareInverseOfUniform (endpoint false) (endpoint true) targetModel (UniformFillers.identity _ Cofibrations.original)

/-- At the source the canonical comparison cannot be inverted. This
    uses the real collapse and previously checked empty-to-inhabited
    obstruction, via the strict naturality square at the chosen models. -/
theorem sourceComparison_not_inverted :
    ¬ Nonempty (Inverse (evaluation.map (compare (endpoint false) (endpoint true) sourceModel))) := by
  rintro ⟨atSource⟩
  let natural := compare_natural (endpoint false) (endpoint true) collapse
  have square := (evaluation.map_comp (elementMap (compatibility.change collapse))
    (compare (endpoint false) (endpoint true) targetModel)).symm.trans
      ((congrArg evaluation.map natural).trans
        (evaluation.map_comp (compare (endpoint false) (endpoint true) sourceModel)
          (resolvedMap (cospanChange (endpoint false) (endpoint true) collapse))))
  exact reachedArity_not_inverted ⟨GuardedCarrierReflection.InvertibleSquare.top square
    atSource targetComparison collapseInverse⟩

/-- The same original collapse excludes descent of the strict
    compatibility interpretation even up to natural isomorphism. -/
theorem strictArity_noDescent :
    ¬ ∃ descended : Functor (category P.Marked) SignatureSimplicialKanHomotopyCategory.category,
      ∃ compare : Transformation (SignatureNativePathArityLocalization.realized compatibility)
        ((includeMaps P.Marked).comp descended), ∀ X, Nonempty (Inverse (compare.component X)) := by
  rintro ⟨descended, natural, components⟩
  have below := mapInverse descended (inverts P.Marked collapse collapse_marked)
  exact reachedArity_not_inverted ⟨GuardedCarrierReflection.InvertibleSquare.top (natural.natural collapse)
    (Classical.choice (components sourceModel)) (Classical.choice (components targetModel)) below⟩

end
end NatCubical.Glue.Sections.SignatureNativeDerivedCompatibilityExample
