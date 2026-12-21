import SyntacticCwFHoTTJudgmentalReversalBaseChange
import SyntacticCwFCartesianCommaRealization

namespace SyntacticCwF.HoTTComprehension.Judgmental.FunctionalReversals

open SyntacticCwF.CartesianCommaRealization (Comma CartesianCommaLift)
open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor Inverse)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers (Cocycle)
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial Realization)

local infixr:70 " ≫ " => Judgmental.comp
private abbrev D := Judgmental.category

/-- Include the actual strict reversal fibre in the under-comma of the
    projection, with the original identity weak square on the base. -/
noncomputable def includeComma (arrow : WeakArrow) : Functor arrow.fibre (Comma forget arrow) where
  obj point := ⟨(includeFibre arrow).obj point, WeakArrow.identity arrow⟩
  map move := ⟨(includeFibre arrow).map move, WeakArrow.category.id_then _⟩
  map_id _ := Subtype.ext rfl
  map_comp f g := Subtype.ext ((includeFibre arrow).map_comp f g)

variable {arrow : WeakArrow}

noncomputable def vertical {first next : arrow.Reversal}
    (move : Object.Move ((includeFibre arrow).obj first) ((includeFibre arrow).obj next))
    (base : move.square = WeakArrow.identity arrow) : arrow.fibre.Hom first next := by
  have leftRead : move.middle ≫ next.roof.val.left = first.roof.val.left :=
    move.left.trans ((congrArg (fun s : WeakArrow.Square arrow arrow => first.roof.val.left ≫ s.target) base).trans
      (D.then_id first.roof.val.left))
  have rightRead : move.middle ≫ next.roof.val.right = first.roof.val.right :=
    move.right.trans ((congrArg (fun s : WeakArrow.Square arrow arrow => first.roof.val.right ≫ s.source) base).trans
      (D.then_id first.roof.val.right))
  have unitRead : first.unit ≫ move.middle = next.unit :=
    move.unit.trans ((congrArg (fun s : WeakArrow.Square arrow arrow => s.source ≫ next.unit) base).trans
      (D.id_then next.unit))
  refine ⟨⟨move.middle, leftRead, rightRead⟩, ?_⟩
  apply Cocycle.Refinement.ext (D := D) (fun {_ _} f => Weak f)
  exact unitRead

theorem vertical_reads {first next : arrow.Reversal}
    (move : Object.Move ((includeFibre arrow).obj first) ((includeFibre arrow).obj next))
    (base : move.square = WeakArrow.identity arrow) :
    (includeFibre arrow).map (vertical move base) = move :=
  Object.Move.ext base.symm rfl

private theorem baseAgreement {source : arrow.Reversal} {target : (Comma forget arrow).Obj}
    (move : (Comma forget arrow).Hom ((includeComma arrow).obj source) target) :
    WeakArrow.thenDo (WeakArrow.identity arrow) target.route = move.val.square :=
  (WeakArrow.category.id_then target.route).trans
    (move.property.symm.trans (WeakArrow.category.id_then move.val.square))

private noncomputable def lifted {source : arrow.Reversal} {target : (Comma forget arrow).Obj}
    (move : (Comma forget arrow).Hom ((includeComma arrow).obj source) target) :
    arrow.fibre.Hom source (BaseChange.pull target.route).reversed :=
  vertical (BaseChange.lift target.route move.val (WeakArrow.identity arrow) (baseAgreement move)) rfl

/-- Chosen Cartesian lifts into the literal strict fibres of the
    reversal projection. They use the two projection equations and
    uniqueness from the original joint pullbacks. -/
noncomputable def cartesianComma (arrow : WeakArrow) : CartesianCommaLift (includeComma arrow) where
  object point := (BaseChange.pull point.route).reversed
  counit point := ⟨BaseChange.comparison point.route, WeakArrow.category.id_then point.route⟩
  lift move := lifted move
  lift_factors {source target} move := by
    apply Subtype.ext
    exact (congrArg (fun step => Object.thenDo step (BaseChange.comparison target.route))
      (vertical_reads (BaseChange.lift target.route move.val (WeakArrow.identity arrow) (baseAgreement move)) rfl)).trans
        (BaseChange.lift_factors target.route move.val (WeakArrow.identity arrow) (baseAgreement move))
  lift_unique {source target} move other factors := by
    have same := BaseChange.lift_unique target.route move.val (WeakArrow.identity arrow) (baseAgreement move)
      ((includeFibre arrow).map other) rfl (congrArg Subtype.val factors)
    apply Subtype.ext
    apply Cocycle.Refinement.ext (D := D) (fun {_ _} f => Weak f)
    exact congrArg (fun step => step.middle) same

/-- The originally decorated comparison has a contractible under-comma
    at every original weak arrow. -/
noncomputable def commaContraction (arrow : WeakArrow) :
    NatCubical.Glue.Sections.SignatureCocycleNerveInitiality.Contraction (Comma forget arrow) :=
  (cartesianComma arrow).contraction arrow.fibreContraction

universe v w

/-- This is the projection used in Low's reversal resolution, with the
    geometric factorization and comma contractions supplied by the
    actual judgmental category. -/
noncomputable def realizedProjection {T : SortCategory.{v,w}} (eval : Realization.{0,v,w} T) :
    Inverse (eval.functor.map (Simplicial.nerveMap forget)) :=
  SyntacticCwF.CartesianCommaRealization.realizedInverse forget eval WeakArrow.fibre includeComma cartesianComma
    WeakArrow.fibreContraction

end SyntacticCwF.HoTTComprehension.Judgmental.FunctionalReversals
