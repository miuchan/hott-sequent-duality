import CubicalSignatureNativeRelativeReedyStationaryDiagram
import CubicalSignatureNativeRelativeStationaryFlagHomotopy

namespace NatCubical.Glue.Sections.SignatureNativeRelativeFlagCompletionComparison

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Model)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeRoofExteriorProfiles (category)
open SignatureNativeRelativeReedyRoofRendering (BoundaryCase)
open SignatureSubdivisionBoundaryAnchor (Flag OnBoundary)
open SignatureNativeRelativeKanSmallness (Small SmallAt)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation)
open BrownOutgoingMatchingKan (Assoc)
open RoofNerves
open GuardedHomotopyZigzags (SimplicialZigzag)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} (arity : Shape P.paths) (cell : Context.{u})
  {X Y : Model (attachment arity cell)} {V : Type (u+1)} (precedes : V → V → Prop) (boundary : V → Bool)
  (input : Functor (SignatureSubdivisionBoundaryAnchor.category precedes) (category arity cell X Y))
  (cut : Nat) (boundaryBound : ∀ i : Flag precedes, OnBoundary boundary i → i.vertices.length < cut)

abbrev shape := SignatureSubdivisionBoundaryCatalogue.shape arity cell precedes boundary input cut boundaryBound
abbrev assoc : Assoc (shape arity cell precedes boundary input cut boundaryBound) :=
  SignatureSubdivisionBoundaryCatalogue.assoc arity cell precedes boundary input cut boundaryBound

variable (extra : Nat)
  (bound : ∀ i, (shape arity cell precedes boundary input cut boundaryBound).rank i < cut+extra)
  (coverage : ∀ i, cut ≤ (shape arity cell precedes boundary input cut boundaryBound).rank i →
    BoundaryCase arity cell (shape arity cell precedes boundary input cut boundaryBound)
      (assoc arity cell precedes boundary input cut boundaryBound) cut extra i (bound i))
  (left : ∀ j, (shape arity cell precedes boundary input cut boundaryBound).rank j < cut →
    (input.obj j).left.display.value.Preserves (input.obj j).apex.family.kan X.family.kan)
  (right : ∀ j, (shape arity cell precedes boundary input cut boundaryBound).rank j < cut →
    (input.obj j).right.display.value.Preserves (input.obj j).apex.family.kan Y.family.kan)
  (edgeKan : ∀ {j k} (edge : (SignatureSubdivisionBoundaryAnchor.inverseShape precedes).Edge j k),
    (shape arity cell precedes boundary input cut boundaryBound).rank j < cut →
    (input.map ((SignatureSubdivisionBoundaryAnchor.inverseShape precedes).arrow edge)).value.display.value.Preserves
      (input.obj j).apex.family.kan (input.obj k).apex.family.kan)
  (smallArity : ∀ old : P.models.Obj, Small.{u} (arity.space old))
  (smallSlots : ∀ j, SmallAt.{u} (Σ k, (SignatureSubdivisionBoundaryAnchor.inverseShape precedes).Edge j k))

local notation "I" => shape arity cell precedes boundary input cut boundaryBound
local notation "A" => assoc arity cell precedes boundary input cut boundaryBound
local notation "R" => SignatureNativeRelativeReedyRoofDiagram.completedShape arity cell I A cut extra
  left right (@edgeKan) smallArity smallSlots bound coverage

def completedData : SignatureInverseFlagFunctors.Data precedes (category arity cell X Y) :=
  ⟨(R).sort, (R).arrow, (R).arrow_compose⟩

local notation "C" => completedData arity cell precedes boundary input cut boundaryBound extra bound coverage
  left right (@edgeKan) smallArity smallSlots

private def comparisonData : Transformation (SignatureInverseFlagFunctors.functor (SignatureInverseFlagFunctors.fromFunctor input))
    (SignatureInverseFlagFunctors.functor C) :=
  SignatureInverseFlagFunctors.transformation (SignatureInverseFlagFunctors.fromFunctor input) C
    (SignatureNativeRelativeReedyRoofDiagram.lower arity cell I A cut extra left right (@edgeKan) smallArity smallSlots bound coverage)
    (fun edge => (SignatureNativeRelativeReedyRoofDiagram.lower_natural arity cell I A cut extra left right (@edgeKan)
      smallArity smallSlots bound coverage edge).symm)

private def retagSource {D E : PrincipalMatching.SortCategory} {F G H : Functor D E}
    (same : F = G) (under : Transformation F H) : Transformation G H := same ▸ under

private def retagTarget {D E : PrincipalMatching.SortCategory} {F G H : Functor D E}
    (same : G = H) (under : Transformation F G) : Transformation F H := same ▸ under

private theorem source_read {D E : PrincipalMatching.SortCategory} {F G H : Functor D E}
    (same : F = G) (under : Transformation F H) (i : D.Obj) :
    HEq ((retagSource same under).component i) (under.component i) := by
  cases same
  rfl

private theorem target_read {D E : PrincipalMatching.SortCategory} {F G H : Functor D E}
    (same : G = H) (under : Transformation F G) (i : D.Obj) :
    HEq ((retagTarget same under).component i) (under.component i) := by
  cases same
  rfl

/-- The original flag diagram maps to its relative Reedy completion by
    the genuine natural transformation of completed roofs. -/
def completionComparison : Transformation input (SignatureInverseFlagFunctors.functor C) :=
  retagSource (SignatureInverseFlagFunctors.functor_from input)
    (comparisonData arity cell precedes boundary input cut boundaryBound extra bound coverage left right (@edgeKan) smallArity smallSlots)

variable (L : SignatureNativeRelativeReedyStationaryDiagram.Lines arity cell
  (shape arity cell precedes boundary input cut boundaryBound) (assoc arity cell precedes boundary input cut boundaryBound)
  cut extra bound coverage)

local notation "S" => SignatureNativeRelativeReedyStationaryDiagram.diagram arity cell I A cut extra bound coverage
  left right (@edgeKan) smallArity smallSlots L
local notation "Ends" => SignatureNativeRelativeStationaryFlagHomotopy.endpointFunctor arity cell precedes boundary input cut boundaryBound S

private theorem sameLower : SignatureInverseFlagFunctors.functor C = Ends false :=
  (congrArg SignatureInverseFlagFunctors.functor (SignatureInverseFlagFunctors.Data.ext
    (funext fun i => SignatureNativeRelativeReedyStationaryDiagram.lower_roof arity cell I A cut extra bound coverage
      left right (@edgeKan) smallArity smallSlots L i |>.symm)
    (fun edge => (SignatureNativeRelativeReedyStationaryDiagram.lower_arrow arity cell I A cut extra bound coverage
      left right (@edgeKan) smallArity smallSlots L edge).symm)))

def toLower : Transformation input (Ends false) :=
  retagTarget (sameLower arity cell precedes boundary input cut boundaryBound extra bound coverage left right (@edgeKan) smallArity smallSlots L)
    (completionComparison arity cell precedes boundary input cut boundaryBound extra bound coverage left right (@edgeKan) smallArity smallSlots)

theorem toLower_kept (i : Flag precedes) (hit : (I).rank i < cut) :
    HEq ((toLower arity cell precedes boundary input cut boundaryBound extra bound coverage left right (@edgeKan) smallArity smallSlots L).component i)
      ((category arity cell X Y).id (input.obj i)) :=
  let compare := completionComparison arity cell precedes boundary input cut boundaryBound extra bound coverage left right (@edgeKan) smallArity smallSlots
  let proper := comparisonData arity cell precedes boundary input cut boundaryBound extra bound coverage left right (@edgeKan) smallArity smallSlots
  (target_read (sameLower arity cell precedes boundary input cut boundaryBound extra bound coverage left right (@edgeKan) smallArity smallSlots L)
    compare i).trans ((source_read (SignatureInverseFlagFunctors.functor_from input) proper i).trans
    (SignatureNativeRelativeReedyRoofDiagram.kept_lower arity cell I A cut extra left right (@edgeKan) smallArity smallSlots bound coverage i hit))

/-- Start at the original flag diagram and reach the actual upper
    endpoint diagram by the Reedy comparison and the two marked
    evaluations of the common path diagram. -/
theorem homotopy : SimplicialZigzag input (Ends true) :=
  .trans (.step (Nerve.transformationHomotopy
    (toLower arity cell precedes boundary input cut boundaryBound extra bound coverage left right (@edgeKan) smallArity smallSlots L)))
    (SignatureNativeRelativeStationaryFlagHomotopy.homotopy arity cell precedes boundary input cut boundaryBound S)

end
end NatCubical.Glue.Sections.SignatureNativeRelativeFlagCompletionComparison
