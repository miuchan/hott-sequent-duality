import CubicalSignatureSimplicialFunctorialSections
import CubicalSignatureNativeDerivedCompatibility
import CubicalSignatureNativePrefixUniverseMatchingComposition

namespace NatCubical.Glue.Sections.SignatureNativeGuardedSectionRealization

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixGuardedEndpoints (Rule Model Arrow)
open SignatureNativePrefixCodeLineEndpointPaths (interpretedArrow)
open SignatureNativePrefixUniverseMatchingComposition (totalUniform)
open SignatureNativeCheckedEndpointMatchingUniform (Preserves)
open SignatureNativeCheckedArityTransport (UniformArity)
open SignatureNativeVaryingEndpointRealization (elements elementMap)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialFunctorialHornCompletion (completeStrict)
open SignatureSimplicialKanHomotopyCategory (complete)
open SignatureSimplicialFibrantReduction (nativeRealization quotientInverse)
open SignatureSimplicialFunctorialDerivedPullback
  (Cospan Change resolvedFunctor resolvedMap resolvedInverse resolved factored atBase)
open SignatureSimplicialFunctorialSections (name name_natural sectionOver)
open SignatureSimplicialDependentSections (right)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {D : Shape P.paths}
  {entry : Endpoint D} {motion : Motions entry} (rule : Rule entry motion)

def cospan (X : P.models.Obj) : Cospan.{u+1} :=
  ⟨elements ((entry.family X).family.total), elements (D.space X), elements (rule.input.space X),
    elementMap (entry.family X).family.projection, elementMap (rule.result.map X)⟩

def cospanChange {X Y : P.models.Obj} (f : P.models.Hom X Y) : Change (cospan rule X) (cospan rule Y) where
  source := elementMap (entry.change f).value
  base := elementMap (D.change f)
  parameter := elementMap (rule.input.change f)
  sourceReads := by
    have reads : (entry.change f).value.thenMap (entry.family Y).family.projection =
        (entry.family X).family.projection.thenMap (D.change f) :=
      Map.equal_of_apply_eq (entry.change f).over
    exact congrArg elementMap reads
  parameterReads := congrArg elementMap (rule.result.natural f).symm

def cospans : Functor P.models SignatureSimplicialFunctorialDerivedPullback.diagrams where
  obj := cospan rule
  map := cospanChange rule
  map_id X := Change.ext (congrArg elementMap (entry.map_id X)) (congrArg elementMap (D.change_id X))
    (congrArg elementMap (rule.input.change_id X))
  map_comp f g := Change.ext (congrArg elementMap (entry.map_comp f g)) (congrArg elementMap (D.change_comp f g))
    (congrArg elementMap (rule.input.change_comp f g))

abbrev KanDisplay := (cospans rule).comp resolvedFunctor

/-- The actual constructor value gives a section of the functorially
    resolved result display over its original argument presheaf. -/
def resolvedSection (X : Model rule) : Simplicial.Map (complete (elements (rule.input.space X.old))).val
    (resolved (cospan rule X.old)) :=
  sectionOver (cospan rule X.old) (elementMap X.value) (congrArg elementMap X.over)

theorem section_splits (X : Model rule) :
    (resolvedSection rule X).thenMap (right (factored (cospan rule X.old)) (atBase (cospan rule X.old))) =
      Simplicial.Map.identity _ :=
  SignatureSimplicialFunctorialSections.sectionOver_splits (cospan rule X.old) (elementMap X.value) _

private theorem boundary_over (X : P.models.Obj) :
    (elementMap (rule.boundary.map X)).thenMap (cospan rule X).projection =
      (elementMap (rule.includeGuard.map X)).thenMap (cospan rule X).argument :=
  congrArg (fun m : Morphism rule.guard D => elementMap (m.map X)) rule.describes

def boundary (X : P.models.Obj) : Simplicial.Map (complete (elements (rule.guard.space X))).val
    (resolved (cospan rule X)) :=
  name (cospan rule X) (elementMap (rule.includeGuard.map X)) (elementMap (rule.boundary.map X)) (boundary_over rule X)

theorem section_boundary (X : Model rule) :
    (completeStrict (elementMap (rule.includeGuard.map X.old))).thenMap (resolvedSection rule X) = boundary rule X.old :=
  SignatureSimplicialFunctorialSections.sectionOver_boundary (cospan rule X.old) _ _ (boundary_over rule X.old)
    (elementMap X.value) _ (congrArg elementMap X.onBoundary)

theorem section_natural {X Y : Model rule} (f : Arrow X Y) :
    (resolvedSection rule X).thenMap (resolvedMap (cospanChange rule f.old)) =
      (completeStrict (elementMap (rule.input.change f.old))).thenMap (resolvedSection rule Y) :=
  name_natural (cospan rule X.old) (Simplicial.Map.identity _) (elementMap X.value) (congrArg elementMap X.over)
    (cospanChange rule f.old) (elementMap (rule.input.change f.old))
    (Simplicial.Map.identity _) (elementMap Y.value) (congrArg elementMap Y.over)
    rfl (congrArg elementMap f.preserves)

theorem boundary_natural {X Y : P.models.Obj} (f : P.models.Hom X Y) :
    (boundary rule X).thenMap (resolvedMap (cospanChange rule f)) =
      (completeStrict (elementMap (rule.guard.change f))).thenMap (boundary rule Y) :=
  name_natural (cospan rule X) _ _ (boundary_over rule X) (cospanChange rule f)
    (elementMap (rule.guard.change f)) _ _ (boundary_over rule Y)
    (congrArg elementMap (rule.includeGuard.natural f)) (congrArg elementMap (rule.boundary.natural f))

set_option maxHeartbeats 1300000 in
/-- When the actual input, result index, and relative result matching
    maps carry the original marks, the resolved constructor display
    is itself a marked diagram of Kan spaces. -/
theorem display_marked (indices : UniformArity (P := P) D)
    (arguments : UniformArity (P := P) rule.input) (relative : Preserves (P := P) entry)
    {X Y : P.models.Obj} (f : P.models.Hom X Y) (mark : P.Marked f) :
    SignatureNativeArityHammocks.kanMarks.{u}.weak ((KanDisplay rule).map f) := by
  let base := Classical.choice (indices f mark)
  let argument := Classical.choice (arguments f mark)
  let family := totalUniform (interpretedArrow entry f) base (Classical.choice (relative f mark))
  have inv := resolvedInverse (cospanChange rule f) (SignatureCubicalElements.inverse _ family.contractedFibres nativeRealization)
    (SignatureCubicalElements.inverse _ base.contractedFibres nativeRealization)
    (SignatureCubicalElements.inverse _ argument.contractedFibres nativeRealization)
  exact ⟨quotientInverse (A := (KanDisplay rule).obj X) (B := (KanDisplay rule).obj Y) _ inv⟩

end
end NatCubical.Glue.Sections.SignatureNativeGuardedSectionRealization
