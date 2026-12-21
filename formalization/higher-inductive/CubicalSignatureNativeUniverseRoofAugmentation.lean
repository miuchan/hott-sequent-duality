import CubicalSignatureNativeUniverseRoofNerveComparison

namespace NatCubical.Glue.Sections.SignatureNativeUniverseEnrichedRoofs.SectionedRoof

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Model)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor Transformation)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves

universe u

noncomputable section

variable {B : Context.{u}} {source target : Model B} {rank : Nat}

abbrev discrete (α : Type (u+1)) : SortCategory.{u+1,0} where
  Obj := α
  Hom a b := PLift (a = b)
  id _ := ⟨rfl⟩
  thenDo a b := ⟨a.down.trans b.down⟩
  id_then _ := Subsingleton.elim _ _
  then_id _ := Subsingleton.elim _ _
  assoc _ _ _ := Subsingleton.elim _ _

def evaluateFunctor (source target : Model B) (rank : Nat) :
    Functor (category source target rank) (discrete (Cube source target rank)) where
  obj := evaluate
  map arrow := ⟨arrow.evaluate_eq⟩
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

def graphFunctor (source target : Model B) (rank : Nat) :
    Functor (discrete (Cube source target rank)) (category source target rank) where
  obj := graph
  map {a b} arrow := graphRefinement a (graph b) ((graph_evaluates b).trans arrow.down.symm)
  map_id value := (graphRefinement_unique value (graph value) (graph_evaluates value) (Refinement.identity _)).symm
  map_comp {a _ c} first next :=
    (graphRefinement_unique a (graph c) ((graph_evaluates c).trans (first.down.trans next.down).symm)
      ((graphRefinement a _ ((graph_evaluates _).trans first.down.symm)).thenMap
        (graphRefinement _ (graph c) ((graph_evaluates c).trans next.down.symm)))).symm

theorem evaluate_graph_functor (source target : Model B) (rank : Nat) :
    (graphFunctor source target rank).comp (evaluateFunctor source target rank) = Nerve.identity _ := by
  apply Functor.ext
  · rfl
  · apply heq_of_eq
    funext a b arrow
    exact Subsingleton.elim _ _

/-- The selected section produces a natural refinement from the graph of the evaluated map.
    This transformation acts on the full nerve, including every higher refinement string. -/
def graphAugmentation (source target : Model B) (rank : Nat) :
    Transformation ((evaluateFunctor source target rank).comp (graphFunctor source target rank)) (Nerve.identity _) where
  component roof := graphRefinement roof.evaluate roof rfl
  natural {a b} arrow := by
    let names := arrow.evaluate_eq.symm
    exact (graphRefinement_unique a.evaluate b names _).trans (graphRefinement_unique a.evaluate b names _).symm

def restrictDiscrete (source target : Model B) {degree : Nat} (sub : CubeSub rank degree) :
    Functor (discrete (Cube source target rank)) (discrete (Cube source target degree)) where
  obj value := value.restrict sub
  map arrow := ⟨congrArg (fun value => Cube.restrict value sub) arrow.down⟩
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

theorem evaluateFunctor_restrict {degree : Nat} (sub : CubeSub rank degree) :
    (restrictFunctor source target sub).comp (evaluateFunctor source target degree) =
      (evaluateFunctor source target rank).comp (restrictDiscrete source target sub) := by
  apply Functor.ext
  · rfl
  · apply heq_of_eq
    funext a b arrow
    exact Subsingleton.elim _ _

theorem graphFunctor_restrict {degree : Nat} (sub : CubeSub rank degree) :
    (graphFunctor source target rank).comp (restrictFunctor source target sub) =
      (restrictDiscrete source target sub).comp (graphFunctor source target degree) := by
  apply Functor.ext
  · rfl
  · apply heq_of_eq
    funext a b arrow
    exact Refinement.ext rfl

theorem graphAugmentation_restrict {degree : Nat} (sub : CubeSub rank degree) (roof : SectionedRoof source target rank) :
    HEq (((restrictFunctor source target sub).map ((graphAugmentation source target rank).component roof)).underlying.value)
      (((graphAugmentation source target degree).component (roof.restrict sub)).underlying.value) :=
  HEq.rfl

end
end NatCubical.Glue.Sections.SignatureNativeUniverseEnrichedRoofs.SectionedRoof
