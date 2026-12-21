import SyntacticCwFHammockMappingSpaces

namespace SyntacticCwF.Hammock

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)
open NatCubical.SimpleFunctions (ReductionPath)

universe u

variable {C : SortCategory.{u,u}} (M : Marking C) (X Y : C.Obj)

/-- The simplicial set of finite hammock words before horizontal
    reduction. Its restriction changes only the rows. -/
def rawMappingSpace : Simplicial.{u} where
  grade n := Word (Column.marking M n) (Column.constant M n X) (Column.constant M n Y)
  restrict shape word := word.map (Column.marking M _) (Column.restrictFunctor M shape)
    (fun _ marked => Column.restrict_marked shape marked)
  ident word := Word.map_identity word
  comp first next word := Word.map_comp (Column.marking M _) (Column.marking M _)
    (Column.restrictFunctor M next) (Column.restrictFunctor M first)
    (fun _ marked => Column.restrict_marked next marked) (fun _ marked => Column.restrict_marked first marked) word

/-- Horizontal reduction preserves all faces and degeneracies. -/
noncomputable def normalization : Simplicial.Map (rawMappingSpace M X Y) (mappingSpace M X Y) where
  apply := Word.reduce
  natural shape word := (restrict_word M shape word).symm

variable {T : Simplicial.{u}}

/-- A cocone on raw words must agree on a single deletion or fusion
    at any fixed pair of endpoint columns. -/
def RespectsReduction (f : Simplicial.Map (rawMappingSpace M X Y) T) : Prop :=
  ∀ {n} {first next : (rawMappingSpace M X Y).grade n}, Word.Step first next → f.apply first = f.apply next

namespace RespectsReduction

variable {M X Y} {f : Simplicial.Map (rawMappingSpace M X Y) T}

theorem steps (respects : RespectsReduction M X Y f) {n} {first next : (rawMappingSpace M X Y).grade n}
    (path : Word.Steps first next) : f.apply first = f.apply next := by
  induction path with
  | refl => rfl
  | more step _ rest => exact (respects step).trans rest

/-- Every such cocone restricts to the reduced hammocks, with the
    original map on all normal words. -/
noncomputable def descend (respects : RespectsReduction M X Y f) :
    Simplicial.Map (mappingSpace M X Y) T where
  apply word := f.apply word.val
  natural shape word :=
    (respects.steps (Word.toReduced ((rawMappingSpace M X Y).restrict shape word.val))).symm.trans
      (f.natural shape word.val)

theorem reads (respects : RespectsReduction M X Y f) :
    (normalization M X Y).thenMap respects.descend = f :=
  Simplicial.Map.ext fun word => (respects.steps (Word.toReduced word)).symm

theorem unique (respects : RespectsReduction M X Y f)
    (other : Simplicial.Map (mappingSpace M X Y) T)
    (reads : (normalization M X Y).thenMap other = f) : other = respects.descend := by
  apply Simplicial.Map.ext
  intro n word
  have value := congrArg (fun map : Simplicial.Map (rawMappingSpace M X Y) T => map.apply word.val) reads
  exact (congrArg other.apply (Word.reduce_reduced word)).symm.trans value

end RespectsReduction

/-- Reduction presents the quotient by precisely the horizontal moves,
    using all finite lengths and every simplicial degree. -/
theorem normalization_universal (f : Simplicial.Map (rawMappingSpace M X Y) T) :
    RespectsReduction M X Y f ↔
      ∃ g : Simplicial.Map (mappingSpace M X Y) T, (normalization M X Y).thenMap g = f := by
  constructor
  · intro respects
    exact ⟨respects.descend, respects.reads⟩
  · rintro ⟨g, rfl⟩ n first next step
    exact congrArg g.apply (Word.reduce_eq_of_steps (.single step))

end SyntacticCwF.Hammock
