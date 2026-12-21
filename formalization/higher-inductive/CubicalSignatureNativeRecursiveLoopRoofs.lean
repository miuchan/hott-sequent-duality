import CubicalSignatureNativeRecursiveLoopCell
import CubicalSignatureNativeGuardedCellModelsPullbacks

namespace NatCubical.Glue.Sections.SignatureNativeRecursiveLoopRoofs

open SignatureIdentityCompiler (Context)
open SignatureNativeRecursiveLoopCell (Cell Loop Total arity arityMap rule emptyCell strictInitial)
open SignatureNativeGuardedCellModels (Arrow category)
open SignatureNativeGuardedCellModelsPullbacks (nativeHypercovers)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle HypercoverSystem Pullback)
open GuardedDerivedInitiality (centerCocycle centerRefinement centerRefinement_unique constantCocycle contract_at_center nerveContraction)
open RoofNerves

universe u

noncomputable section

variable {B : Context.{u}} {X Y Z : Cell B}

abbrev Marked (arrow : Arrow X Y) := SignatureNativeGuardedCellModels.Marked (rule B) SignatureNativeDependentSorts.Marked arrow

def hypercovers (B : Context.{u}) : HypercoverSystem (D := category (rule B)) (Marked (B := B)) :=
  nativeHypercovers (rule B)

abbrev roofs (target : Cell B) := Cocycle.category (D := category (rule B)) (Marked (B := B)) (emptyCell B) target

variable (target : Cell B)

private theorem marked_identity : Marked ((category (rule B)).id (emptyCell B)) :=
  (hypercovers B).identities (emptyCell B)

def center : (roofs target).Obj := centerCocycle (strictInitial B) Marked marked_identity target

theorem center_graph : center target =
    SignatureHypercoverSpanComposition.graph (hypercovers B) ((strictInitial B).arrow target) := rfl

def contractingRefinement (roof : (roofs target).Obj) : (roofs target).Hom (center target) roof :=
  centerRefinement (strictInitial B) Marked marked_identity target roof

theorem contractingRefinement_unique (roof : (roofs target).Obj) (other : (roofs target).Hom (center target) roof) :
    other = contractingRefinement target roof :=
  centerRefinement_unique (strictInitial B) Marked marked_identity target roof other

theorem contractingRefinement_at_center : contractingRefinement target (center target) = (roofs target).id (center target) :=
  contract_at_center (strictInitial B) Marked marked_identity target

/-- The genuine recursive-loop roof nerve contracts in every simplicial degree. -/
def contraction : Nerve.SimplicialHomotopy (constantCocycle (strictInitial B) Marked marked_identity target)
    (Nerve.identity (roofs target)) := nerveContraction (strictInitial B) Marked marked_identity target

theorem contraction_at_zero {d : Nat} (simplex : Nerve.Simplex (roofs target) d) :
    (contraction target).value simplex (Nerve.constantTime d false) =
      Nerve.map (constantCocycle (strictInitial B) Marked marked_identity target) simplex :=
  (contraction target).atZero simplex

theorem contraction_at_one {d : Nat} (simplex : Nerve.Simplex (roofs target) d) :
    (contraction target).value simplex (Nerve.constantTime d true) = simplex :=
  (contraction target).atOne simplex

theorem contraction_restrict {d e : Nat} (simplex : Nerve.Simplex (roofs target) d)
    (time : Nerve.OrdinalMap d 1) (change : Nerve.OrdinalMap e d) :
    (contraction target).value (Nerve.restrict simplex change) (change.comp time) =
      Nerve.restrict ((contraction target).value simplex time) change :=
  (contraction target).natural simplex time change

section MarkedPullback

variable (left : Arrow X Z) (right : Arrow Y Z) (covered : Marked right)

abbrev chosenPullback : Pullback (D := category (rule B)) left right := ((hypercovers B).baseChange left right covered).val

theorem pullback_marked : Marked (chosenPullback left right covered).left := ((hypercovers B).baseChange left right covered).property

/-- Both projections of the actual marked pullback read the chosen loops as whole generalized lines. -/
theorem pullback_left_line {d : Nat} (point : (Total (chosenPullback left right covered).apex.old).At d) :
    (chosenPullback left right covered).left.old.total.value.apply
      ((Loop.read (chosenPullback left right covered).apex).path.line point) =
    (Loop.read X).path.line ((chosenPullback left right covered).left.old.total.value.apply point) :=
  (Loop.readArrow (chosenPullback left right covered).left).preserves point

theorem pullback_right_line {d : Nat} (point : (Total (chosenPullback left right covered).apex.old).At d) :
    (chosenPullback left right covered).right.old.total.value.apply
      ((Loop.read (chosenPullback left right covered).apex).path.line point) =
    (Loop.read Y).path.line ((chosenPullback left right covered).right.old.total.value.apply point) :=
  (Loop.readArrow (chosenPullback left right covered).right).preserves point

theorem pullback_left_value {d : Nat} (point : (arity (chosenPullback left right covered).apex.old).At d) :
    (chosenPullback left right covered).left.old.total.value.apply ((chosenPullback left right covered).apex.value.apply point) =
      X.value.apply ((arityMap (chosenPullback left right covered).left.old).apply point) :=
  (chosenPullback left right covered).left.preserves_at point

theorem pullback_right_value {d : Nat} (point : (arity (chosenPullback left right covered).apex.old).At d) :
    (chosenPullback left right covered).right.old.total.value.apply ((chosenPullback left right covered).apex.value.apply point) =
      Y.value.apply ((arityMap (chosenPullback left right covered).right.old).apply point) :=
  (chosenPullback left right covered).right.preserves_at point

end MarkedPullback

end
end NatCubical.Glue.Sections.SignatureNativeRecursiveLoopRoofs
