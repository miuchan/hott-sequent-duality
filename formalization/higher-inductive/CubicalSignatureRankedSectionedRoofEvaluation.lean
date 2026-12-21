import CubicalSignatureRankedSectionedRoofNerve

namespace NatCubical.Glue.Sections.SignatureRankedSectionedRoofNerve

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation)
open SignatureRankedArrowCalculus (Cotensor Restriction)
open SignatureRankedArrowCalculus.Cotensor (Cube thenCube unit_then then_assoc)
open RoofNerves

universe u v

noncomputable section

variable {C : SortCategory.{u,v}} {T : Cotensor C} {weak : ∀ {X Y : C.Obj}, C.Hom X Y → Prop}
  {X Y : C.Obj}

/-- Evaluate the entire ranked right leg on the chosen whole section. -/
def evaluate (roof : SectionedRoof T weak X Y) : Cube T X Y :=
  thenCube T roof.chosen.value roof.roof.right

theorem evaluate_eq {first next : SectionedRoof T weak X Y} (move : Refinement first next) :
    evaluate first = evaluate next :=
  (congrArg (thenCube T first.chosen.value) move.underlying.right.symm).trans
    ((then_assoc T _ _ _).symm.trans (congrArg (fun arrow => thenCube T arrow next.roof.right) move.keeps))

def evaluateSimplex {m : Nat} (chain : Nerve.Simplex (category T weak X Y) m) : Cube T X Y :=
  evaluate (chain.obj (startingVertex m))

theorem evaluate_vertex {m : Nat} (chain : Nerve.Simplex (category T weak X Y) m) (position : Fin (m+1)) :
    evaluateSimplex chain = evaluate (chain.obj position) :=
  evaluate_eq (chain.map (fromStart position))

theorem evaluate_ordinal {a b : Nat} (chain : Nerve.Simplex (category T weak X Y) b) (shape : Nerve.OrdinalMap a b) :
    evaluateSimplex (Nerve.restrict chain shape) = evaluateSimplex chain :=
  (evaluate_vertex chain (shape.value (startingVertex a))).symm

abbrev discrete (α : Type v) : SortCategory.{v,0} where
  Obj := α
  Hom first next := PLift (first = next)
  id _ := ⟨rfl⟩
  thenDo first next := ⟨first.down.trans next.down⟩
  id_then _ := Subsingleton.elim _ _
  then_id _ := Subsingleton.elim _ _
  assoc _ _ _ := Subsingleton.elim _ _

private theorem discrete_ext {D : SortCategory} {α : Type v} {F G : Functor D (discrete α)}
    (objects : F.obj = G.obj) : F = G := by
  cases F with
  | mk _ firstMap _ _ =>
    cases G with
    | mk _ nextMap _ _ =>
      cases objects
      have maps : @firstMap = @nextMap := by
        funext a b edge
        exact Subsingleton.elim _ _
      cases maps
      rfl

def discreteSimplex {α : Type v} (vertex : α) (m : Nat) : Nerve.Simplex (discrete α) m where
  obj _ := vertex
  map _ := ⟨rfl⟩
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

theorem discreteSimplex_vertex {α : Type v} {m : Nat} (simplex : Nerve.Simplex (discrete α) m) :
    discreteSimplex (simplex.obj (startingVertex m)) m = simplex :=
  discrete_ext (funext fun i => (simplex.map (fromStart i)).down)

def evaluation : Functor (category T weak X Y) (discrete (Cube T X Y)) where
  obj := evaluate
  map move := ⟨evaluate_eq move⟩
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

variable (identity : weak (C.id X))

/-- The graph of a whole cube has the marked identity as its left leg
    and the identity cube as its section. -/
def graph (arrow : Cube T X Y) : SectionedRoof T weak X Y :=
  ⟨⟨X, C.id X, arrow, identity⟩, ⟨T.constant X, (congrArg (C.thenDo (T.constant X)) (T.power.map_id X)).trans (C.then_id _)⟩⟩

theorem evaluate_graph (arrow : Cube T X Y) : evaluate (graph identity arrow) = arrow :=
  unit_then T arrow

def graphRefinement (arrow : Cube T X Y) (roof : SectionedRoof T weak X Y)
    (same : evaluate roof = arrow) : Refinement (graph identity arrow) roof :=
  ⟨⟨roof.chosen.value, roof.chosen.splits.trans (C.id_then _).symm, same⟩, unit_then T roof.chosen.value⟩

private theorem graphRefinement_unique {arrow : Cube T X Y} {roof : SectionedRoof T weak X Y}
    (first next : Refinement (graph identity arrow) roof) : first = next :=
  Refinement.ext ((unit_then T first.underlying.value).symm.trans
    (first.keeps.trans (next.keeps.symm.trans (unit_then T next.underlying.value))))

def graphFunctor : Functor (discrete (Cube T X Y)) (category T weak X Y) where
  obj := graph identity
  map {first next} same := graphRefinement identity first (graph identity next) ((evaluate_graph identity next).trans same.down.symm)
  map_id _ := graphRefinement_unique identity _ _
  map_comp _ _ := graphRefinement_unique identity _ _

theorem evaluation_graph :
    (graphFunctor identity).comp (evaluation (T := T) (weak := weak) (X := X) (Y := Y)) = Nerve.identity _ :=
  discrete_ext (funext (evaluate_graph identity))

/-- The graph of the selected evaluation refines the original roof.
    The transformation acts on complete chains in every degree. -/
def augmentation :
    Transformation ((evaluation (T := T) (weak := weak) (X := X) (Y := Y)).comp (graphFunctor identity))
      (Nerve.identity (category T weak X Y)) where
  component roof := graphRefinement identity (evaluate roof) roof rfl
  natural _ := graphRefinement_unique identity _ _

section Exterior

variable {U : Cotensor C} (σ : Restriction T U)

theorem evaluate_restrict (roof : SectionedRoof T weak X Y) :
    evaluate (roof.restrict σ) = σ.cube (evaluate roof) :=
  (σ.cube_then roof.chosen.value roof.roof.right).symm

theorem evaluateSimplex_restrict {m : Nat} (chain : Nerve.Simplex (category T weak X Y) m) :
    evaluateSimplex (Nerve.map (restrictFunctor weak σ X Y) chain) = σ.cube (evaluateSimplex chain) :=
  evaluate_restrict σ _

theorem graph_restrict (arrow : Cube T X Y) :
    (graph identity arrow).restrict σ = graph identity (σ.cube arrow) :=
  SectionedRoof.ext rfl (heq_of_eq (σ.constant X))

theorem augmentation_restrict (roof : SectionedRoof T weak X Y) :
    HEq (((restrictFunctor weak σ X Y).map ((augmentation identity).component roof)).underlying.value)
      (((augmentation identity).component (roof.restrict σ)).underlying.value) :=
  HEq.rfl

end Exterior

end
end NatCubical.Glue.Sections.SignatureRankedSectionedRoofNerve
