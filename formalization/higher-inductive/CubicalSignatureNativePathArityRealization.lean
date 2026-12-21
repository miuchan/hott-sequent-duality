import CubicalSignatureNativePrefixPathCompatibility
import CubicalSignatureNativeVaryingEndpointRealization

namespace NatCubical.Glue.Sections.SignatureNativePathArityRealization

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixPathCompatibility (withPath request observe absoluteObservationIso withPathUniform)
open SignatureNativeArityMotionPullbacks (literalPullback)
open SignatureNativeGuardedCellCorners (onePoint)
open SignatureNativePointedEndpointFilling (relativeEndsUniform)
open SignatureNativeVaryingEndpointRealization (realizeCone realizeConeInverse elementMap)
open NatCubical.Glue.Sections.SignatureSimplicialKanRealization (evaluation)
open NatCubical.Glue.Sections.SignatureSimplicialFibrantReduction (nativeRealization)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open BrownMappingPathFibration (relativeEndsMap RelativeEnds)
open RoofLocalization (Functor Inverse)

universe u x y

noncomputable section

/-- The unique map to the terminal cubical presheaf. -/
def toPoint (A : Context.{u}) : Map A onePoint.{u+1} :=
  ⟨fun _ => PUnit.unit, fun _ _ => rfl⟩

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {L R D : Shape P}

/-- If the common coordinate has uniform boundary extensions over the
    point, the two signed restrictions of its whole paths do as well. -/
def observationUniform (X : C.Obj)
    (common : UniformFillers (over := toPoint (D.space X)) Cofibrations.original) :
    UniformFillers (over := (observe D).map X) Cofibrations.original :=
  let chart := absoluteObservationIso X D
  UniformFillers.retract (larger := relativeEndsMap (toPoint (D.space X))) {
    intoDomain := Map.identityMap _
    backDomain := Map.identityMap _
    intoBase := chart.forward
    backBase := chart.backward
    intoSquare _ := RelativeEnds.ext _ rfl rfl
    backSquare _ := rfl
    domainCancel _ := rfl
    baseCancel := chart.backward_forward } (relativeEndsUniform _ common)

variable (l : Morphism L D) (r : Morphism R D) (X : C.Obj)

private abbrev cone := literalPullback ((request l r).map X) ((observe D).map X)

/-- The comparison uses the original operand coordinates and the actual
    whole-path witness in the relatively completed signed pullback. -/
def comparison := realizeCone (cone l r X)

def comparisonInverse (common : UniformFillers (over := toPoint (D.space X)) Cofibrations.original) :
    Inverse (evaluation.map (comparison l r X)) :=
  realizeConeInverse (cone l r X) (observationUniform X common)

variable {X} {Y : C.Obj} (f : C.Hom X Y)

/-- Marking the three coordinate changes is enough to invert the realised
    compatibility change. The endpoint expressions themselves need no
    relative matching operations. -/
def changeInverse
    (leftInput : UniformFillers (over := L.change f) Cofibrations.original)
    (rightInput : UniformFillers (over := R.change f) Cofibrations.original)
    (common : UniformFillers (over := D.change f) Cofibrations.original) :
    Inverse (evaluation.map (elementMap ((withPath l r).change f))) :=
  SignatureCubicalElements.inverse ((withPath l r).change f)
    (withPathUniform l r f leftInput rightInput common).contractedFibres nativeRealization

end
end NatCubical.Glue.Sections.SignatureNativePathArityRealization
