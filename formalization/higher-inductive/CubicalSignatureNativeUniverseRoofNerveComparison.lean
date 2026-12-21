import CubicalSignatureNativeUniverseEnrichedRoofs

namespace NatCubical.Glue.Sections.SignatureNativeUniverseEnrichedRoofs

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Model)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves

universe u

noncomputable section

variable {B : Context.{u}} {source target : Model B} {m rank : Nat}

namespace RankedRoof

theorem restrict_id (value : RankedRoof source target rank) : value.restrict CubeSub.identity = value := by
  cases value with
  | mk apex left cover right => exact congrArg (RankedRoof.mk apex left cover) (right.restrict_id)

theorem restrict_compose {d e : Nat} (value : RankedRoof source target rank) (one : CubeSub rank d) (two : CubeSub d e) :
    (value.restrict one).restrict two = value.restrict (one.thenDo two) := by
  cases value with
  | mk apex left cover right => exact congrArg (RankedRoof.mk apex left cover) (right.restrict_compose one two)

theorem restrict_congruent {d : Nat} (value : RankedRoof source target rank) {one two : CubeSub rank d}
    (same : CubeEquivalent one two) : value.restrict one = value.restrict two := by
  cases value with
  | mk apex left cover right => exact congrArg (RankedRoof.mk apex left cover) (right.restrict_congruent same)

theorem simplex_ext {first next : Nerve.Simplex (category source target rank) m}
    (objects : first.obj = next.obj)
    (arrows : ∀ {a b} (edge : (Nerve.ordinal m).Hom a b), HEq (first.map edge).value (next.map edge).value) :
    first = next := by
  cases first with
  | mk firstObj firstMap firstId firstComp =>
    cases next with
    | mk nextObj nextMap nextId nextComp =>
      cases objects
      have maps : @firstMap = @nextMap := by
        funext a b arrow
        exact Refinement.ext (eq_of_heq (arrows arrow))
      cases maps
      rfl

end RankedRoof

/-- Keep an actual simplicial string of roof refinements while varying all exterior cube coordinates. -/
def rankedNerve (source target : Model B) (m : Nat) : Presheaf.{u+1} where
  At rank := Nerve.Simplex (RankedRoof.category source target rank) m
  restrict value sub := Nerve.map (RankedRoof.restrictFunctor source target sub) value
  identity value := by
    apply RankedRoof.simplex_ext
    · funext position
      exact (value.obj position).restrict_id
    · intro a b edge
      exact heq_of_eq ((value.map edge).value.restrict_id)
  compose value one two := by
    apply RankedRoof.simplex_ext
    · funext position
      exact (value.obj position).restrict_compose one two
    · intro a b edge
      exact heq_of_eq ((value.map edge).value.restrict_compose one two)
  congruent := by
    intro d e value one two same
    apply RankedRoof.simplex_ext
    · funext position
      exact (value.obj position).restrict_congruent same
    · intro a b edge
      exact heq_of_eq ((value.map edge).value.restrict_congruent same)

def sectionedNerve (source target : Model B) (m : Nat) : Presheaf.{u+1} where
  At rank := Nerve.Simplex (SectionedRoof.category source target rank) m
  restrict value sub := Nerve.map (SectionedRoof.restrictFunctor source target sub) value
  identity value := by
    apply SectionedRoof.simplex_ext
    · funext position
      exact SectionedRoof.ext (value.obj position).toRankedRoof.restrict_id
        (heq_of_eq (value.obj position).selected.restrict_id)
    · intro a b edge
      exact heq_of_eq ((value.map edge).underlying.value.restrict_id)
  compose value one two := by
    apply SectionedRoof.simplex_ext
    · funext position
      exact SectionedRoof.ext ((value.obj position).toRankedRoof.restrict_compose one two)
        (heq_of_eq ((value.obj position).selected.restrict_compose one two))
    · intro a b edge
      exact heq_of_eq ((value.map edge).underlying.value.restrict_compose one two)
  congruent := by
    intro d e value one two same
    apply SectionedRoof.simplex_ext
    · funext position
      exact SectionedRoof.ext ((value.obj position).toRankedRoof.restrict_congruent same)
        (heq_of_eq ((value.obj position).selected.restrict_congruent same))
    · intro a b edge
      exact heq_of_eq ((value.map edge).underlying.value.restrict_congruent same)

def forgetNerve (source target : Model B) (m : Nat) :
    Map (sectionedNerve source target m) (rankedNerve source target m) where
  apply value := Nerve.map (SectionedRoof.forgetSections source target _) value
  natural _ _ := rfl

private def firstVertex (m : Nat) : Fin (m+1) := ⟨0, Nat.zero_lt_succ m⟩

/-- Over an entire parametrized roof simplex, the additional datum is exactly a right inverse of
    the original left leg at the first vertex. -/
abbrev FirstSection (simplex : (rankedNerve source target m).At rank) :=
  {chosen : Cube source (simplex.obj (firstVertex m)).apex rank //
    chosen.thenMap (Cube.constant (simplex.obj (firstVertex m)).left) = Cube.identity source rank}

abbrev SectionFibre (simplex : (rankedNerve source target m).At rank) :=
  {selected : (sectionedNerve source target m).At rank // (forgetNerve source target m).apply selected = simplex}

def chooseSimplex (simplex : (rankedNerve source target m).At rank) (sectionValue : FirstSection simplex) :
    SectionFibre simplex :=
  ⟨SectionedRoof.selectSimplex simplex sectionValue.val sectionValue.property,
    SectionedRoof.selectSimplex_forget simplex sectionValue.val sectionValue.property⟩

def firstSection (simplex : (rankedNerve source target m).At rank) (selected : SectionFibre simplex) :
    FirstSection simplex :=
  cast (congrArg FirstSection selected.property)
    ⟨(selected.val.obj (firstVertex m)).selected, (selected.val.obj (firstVertex m)).splits⟩

theorem firstSection_choose (simplex : (rankedNerve source target m).At rank) (chosen : FirstSection simplex) :
    firstSection simplex (chooseSimplex simplex chosen) = chosen :=
  Subtype.ext (SectionedRoof.selectSimplex_start simplex chosen.val chosen.property)

theorem chooseSimplex_firstSection (simplex : (rankedNerve source target m).At rank) (lift : SectionFibre simplex) :
    chooseSimplex simplex (firstSection simplex lift) = lift := by
  rcases lift with ⟨original, reads⟩
  cases reads
  exact Subtype.ext (SectionedRoof.selectSimplex_exact original)

/-- Evaluation applies the first actual section. The reading is independent of which
    vertex of the nerve simplex is chosen. -/
def evaluateNerve (source target : Model B) (m : Nat) :
    Map (sectionedNerve source target m) (Cube.presheaf source target) where
  apply value := (value.obj (firstVertex m)).evaluate
  natural value sub := ((value.obj (firstVertex m)).evaluate_restrict sub).symm

theorem evaluateNerve_vertex (value : (sectionedNerve source target m).At rank) (position : Fin (m+1)) :
    (evaluateNerve source target m).apply value = (value.obj position).evaluate :=
  SectionedRoof.Refinement.evaluate_eq (value.map ⟨Nat.zero_le position.val⟩)

theorem evaluateNerve_ordinal {a b : Nat} (value : (sectionedNerve source target b).At rank) (shape : Nerve.OrdinalMap a b) :
    (evaluateNerve source target a).apply (Nerve.restrict value shape) = (evaluateNerve source target b).apply value :=
  (evaluateNerve_vertex value (shape.value (firstVertex a))).symm

def graphSimplex (value : Cube source target rank) (m : Nat) :
    Nerve.Simplex (SectionedRoof.category source target rank) m where
  obj _ := SectionedRoof.graph value
  map _ := SectionedRoof.Refinement.identity _
  map_id _ := rfl
  map_comp _ _ := ((SectionedRoof.category source target rank).id_then _).symm

def graphNerve (source target : Model B) (m : Nat) :
    Map (Cube.presheaf source target) (sectionedNerve source target m) where
  apply value := graphSimplex value m
  natural value sub := by
    apply SectionedRoof.simplex_ext
    · rfl
    · intros
      rfl

theorem evaluate_graph (value : Cube source target rank) :
    (evaluateNerve source target m).apply ((graphNerve source target m).apply value) = value :=
  SectionedRoof.graph_evaluates value

end
end NatCubical.Glue.Sections.SignatureNativeUniverseEnrichedRoofs
