import CubicalSignatureNativeRelativeSectionCubes
import CubicalSignatureNativePrefixFillerMotiveBaseChange
import CubicalSignatureNativeOrdinaryPathUniformity
import CubicalSignatureAlgebraMapPathComposition

namespace NatCubical.Glue.Sections.SignatureNativePrefixFillerComparisons

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixArityLimits (endpointMorphism)
open SignatureNativeRelativeSectionCubes (join join_end evaluate evaluate_end parallel parallel_end pathMap)
open SignatureNativeOrdinaryPathUniformity (pathUniform)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open BrownDenominators (UniformFillers)
open BrownMappingPaths (applyPaths)
open BrownMappingPathFibration (relativeEndsMap)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {S F : Shape P} (argument : Morphism F S)

/-- Each model chooses a section of the actual filler projection. The
    uniform lift concerns all possible fillers over the same input. -/
structure Choices where
  value : ∀ X, Map (S.space X) (F.space X)
  reads : ∀ X, (value X).thenMap (argument.map X) = Map.identityMap (S.space X)
  uniform : ∀ X, UniformFillers (over := argument.map X) Cofibrations.original

namespace Choices

variable {argument} (chosen : Choices argument) {X Y Z : C.Obj} (f : C.Hom X Y)

abbrev transported := (chosen.value X).thenMap (F.change f)
abbrev goal := (S.change f).thenMap (chosen.value Y)

private theorem transported_base : (chosen.transported f).thenMap (argument.map Y) = S.change f :=
  (congrArg (chosen.value X).thenMap (argument.natural f).symm).trans
    (congrArg (fun map => map.thenMap (S.change f)) (chosen.reads X))

private theorem goal_base : (chosen.goal f).thenMap (argument.map Y) = S.change f :=
  congrArg (S.change f).thenMap (chosen.reads Y)

/-- The actual model arrow compares the transported choice with the
    target choice in the same original argument fibre. -/
def arrow : RelativeMapHomotopy (S.change f) (argument.map Y) :=
  join (chosen.uniform Y) (S.change f) (chosen.transported f) (chosen.goal f)
    (chosen.transported_base f) (chosen.goal_base f)

theorem arrow_end (side : Bool) : ((chosen.arrow f).atEnd side).value =
    if side then chosen.goal f else chosen.transported f :=
  join_end (chosen.uniform Y) (S.change f) (chosen.transported f) (chosen.goal f)
    (chosen.transported_base f) (chosen.goal_base f) side

abbrev transportedMotion := (chosen.value (P f).apex).thenMap (F.motion f)
abbrev goalMotion := (S.motion f).thenMap (applyPaths (chosen.value Y))

private theorem transported_motion_base : (chosen.transportedMotion f).thenMap (applyPaths (argument.map Y)) = S.motion f :=
  (congrArg (chosen.value (P f).apex).thenMap (argument.preserves f).symm).trans
    (congrArg (fun map => map.thenMap (S.motion f)) (chosen.reads (P f).apex))

private theorem goal_motion_base : (chosen.goalMotion f).thenMap (applyPaths (argument.map Y)) = S.motion f :=
  congrArg (fun move => (S.motion f).thenMap (applyPaths move)) (chosen.reads Y)

/-- Compare the entire chosen trajectories along the independent model
    axis. The base is the original evaluated model-path motion. -/
def motion : RelativeMapHomotopy (S.motion f) (applyPaths (argument.map Y)) :=
  join (pathUniform (argument.map Y) (chosen.uniform Y)) (S.motion f)
    (chosen.transportedMotion f) (chosen.goalMotion f) (chosen.transported_motion_base f) (chosen.goal_motion_base f)

theorem motion_end (side : Bool) : ((chosen.motion f).atEnd side).value =
    if side then chosen.goalMotion f else chosen.transportedMotion f :=
  join_end (pathUniform (argument.map Y) (chosen.uniform Y)) (S.motion f)
    (chosen.transportedMotion f) (chosen.goalMotion f) (chosen.transported_motion_base f) (chosen.goal_motion_base f) side

section Composition

variable (g : C.Hom Y Z)

private abbrev combinedBase := (S.change f).thenMap (S.change g)

private def firstLeg : RelativeMapHomotopy (combinedBase f g) (argument.map Z) :=
  evaluate (S.change f) (chosen.arrow f) (F.change g) (S.change g) (argument.natural g).symm

private def nextLeg : RelativeMapHomotopy (combinedBase f g) (argument.map Z) :=
  (chosen.arrow g).precompose (S.change f)

private theorem joins : (chosen.firstLeg f g).atEnd true = (chosen.nextLeg f g).atEnd false := by
  apply FamilyMap.equal_of_value_eq
  intro d point
  exact (congrArg (fun map => map.apply point)
    (evaluate_end (S.change f) (chosen.arrow f) (F.change g) (S.change g) (argument.natural g).symm true)).trans
    ((congrArg (fun map => (F.change g).apply (map.apply point)) (chosen.arrow_end f true)).trans
      (congrArg (fun map => map.apply ((S.change f).apply point)) (chosen.arrow_end g false).symm))

/-- Compose the comparisons using the actual target filler projection's
    uniform-lift Kan structure. -/
def successive : RelativeMapHomotopy (combinedBase f g) (argument.map Z) :=
  RelativeMapHomotopy.concatenate (chosen.uniform Z).kan (chosen.firstLeg f g) (chosen.nextLeg f g) (chosen.joins f g)

private def rebase {A E Q : Context.{u}} {first next : Map A Q} {p : Map E Q} (same : first = next)
    (line : RelativeMapHomotopy first p) : RelativeMapHomotopy next p := same ▸ line

private theorem rebase_end {A E Q : Context.{u}} {first next : Map A Q} {p : Map E Q} (same : first = next)
    (line : RelativeMapHomotopy first p) (side : Bool) : ((rebase same line).atEnd side).value = (line.atEnd side).value := by
  cases same
  rfl

def direct : RelativeMapHomotopy (combinedBase f g) (argument.map Z) :=
  rebase (S.change_comp f g) (chosen.arrow (C.thenDo f g))

theorem sameEnds (side : Bool) : ((chosen.direct f g).atEnd side).value = ((chosen.successive f g).atEnd side).value := by
  cases side
  · rw [direct, rebase_end, arrow_end, successive, RelativeMapHomotopy.concatenate_left]
    rw [firstLeg, evaluate_end, arrow_end]
    exact congrArg (chosen.value X).thenMap (F.change_comp f g)
  · rw [direct, rebase_end, arrow_end, successive, RelativeMapHomotopy.concatenate_right]
    exact (congrArg (fun map => map.thenMap (chosen.value Z)) (S.change_comp f g)).trans
      (congrArg (S.change f).thenMap (chosen.arrow_end g true).symm)

/-- A direct arrow comparison and its successive comparison are joined
    by a square with both original endpoints fixed. -/
def composition := parallel (chosen.uniform Z) (combinedBase f g) (chosen.direct f g) (chosen.successive f g) (chosen.sameEnds f g)

theorem composition_end (side : Bool) : ((chosen.composition f g).atEnd side).value =
    if side then pathMap _ (chosen.successive f g) else pathMap _ (chosen.direct f g) :=
  parallel_end (chosen.uniform Z) _ (chosen.direct f g) (chosen.successive f g) (chosen.sameEnds f g) side

end Composition

end Choices

end
end NatCubical.Glue.Sections.SignatureNativePrefixFillerComparisons
