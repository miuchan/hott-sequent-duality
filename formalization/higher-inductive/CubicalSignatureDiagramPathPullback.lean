import CubicalSignatureCocycleNerveInitiality

namespace NatCubical.Glue.Sections.SignatureDiagramPathPullback

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Pullback)
open RoofLocalization (Functor Transformation)
open RoofNerves

universe j u

variable {J : SortCategory.{j,j}} {C : SortCategory.{u,u}} {F G : Functor J C}
  (paths : Functor C C) (lower upper : Transformation paths (Nerve.identity C))
  (incoming : Transformation F G)

local infixr:75 " ≫ " => C.thenDo

variable (chosen : ∀ i, Pullback (D := C) (incoming.component i) (lower.component (G.obj i)))

private theorem same {i : J.Obj} {A : C.Obj} (a b : C.Hom A (chosen i).apex)
    (first : a ≫ (chosen i).left = b ≫ (chosen i).left)
    (last : a ≫ (chosen i).right = b ≫ (chosen i).right) : a = b := by
  let P := chosen i
  have agrees : (a ≫ P.left) ≫ incoming.component i = (a ≫ P.right) ≫ lower.component (G.obj i) := by
    erw [C.assoc, P.square, ← C.assoc] <;> rfl
  exact (P.unique _ _ agrees a rfl rfl).trans (P.unique _ _ agrees b first.symm last.symm).symm

private theorem square {i j : J.Obj} (f : J.Hom i j) :
    ((chosen i).left ≫ F.map f) ≫ incoming.component j =
      ((chosen i).right ≫ paths.map (G.map f)) ≫ lower.component (G.obj j) := by
  erw [C.assoc, incoming.natural f, ← C.assoc, (chosen i).square,
    C.assoc, ← lower.natural (G.map f), ← C.assoc] <;> rfl

private def arrow {i j : J.Obj} (f : J.Hom i j) : C.Hom (chosen i).apex (chosen j).apex :=
  (chosen j).lift ((chosen i).left ≫ F.map f) ((chosen i).right ≫ paths.map (G.map f))
    (square paths lower incoming chosen f)

private theorem arrow_left {i j : J.Obj} (f : J.Hom i j) :
    arrow paths lower incoming chosen f ≫ (chosen j).left = (chosen i).left ≫ F.map f :=
  (chosen j).lift_left _ _ _

private theorem arrow_right {i j : J.Obj} (f : J.Hom i j) :
    arrow paths lower incoming chosen f ≫ (chosen j).right = (chosen i).right ≫ paths.map (G.map f) :=
  (chosen j).lift_right _ _ _

/-- The pointwise chosen pullbacks form a strict diagram, even when
    the incoming maps vary along arbitrary arrows of the indexing category. -/
def diagram : Functor J C where
  obj i := (chosen i).apex
  map := arrow paths lower incoming chosen
  map_id i := by
    apply same paths lower incoming chosen
    · erw [arrow_left, F.map_id, C.then_id, C.id_then]
    · erw [arrow_right, G.map_id, paths.map_id, C.then_id, C.id_then]
  map_comp {i j k} f g := by
    apply same paths lower incoming chosen
    · erw [arrow_left, F.map_comp, C.assoc (arrow paths lower incoming chosen f), arrow_left,
        ← C.assoc (arrow paths lower incoming chosen f), arrow_left]
      exact (C.assoc _ _ _).symm
    · erw [arrow_right, G.map_comp, paths.map_comp, C.assoc (arrow paths lower incoming chosen f), arrow_right,
        ← C.assoc (arrow paths lower incoming chosen f), arrow_right]
      exact (C.assoc _ _ _).symm

def back : Transformation (diagram paths lower incoming chosen) F :=
  ⟨fun i => (chosen i).left, arrow_left paths lower incoming chosen⟩

/-- Follow the path coordinate to its other endpoint. -/
def forward : Transformation (diagram paths lower incoming chosen) G where
  component i := (chosen i).right ≫ upper.component (G.obj i)
  natural f := by
    change arrow paths lower incoming chosen f ≫ _ ≫ _ = _
    erw [← C.assoc, arrow_right, C.assoc, upper.natural, ← C.assoc] <;> rfl

variable (sectionMap : Transformation (Nerve.identity C) paths)
  (splitLower : ∀ X : C.Obj,
    @C.thenDo X (paths.obj X) X (sectionMap.component X) (lower.component X) = C.id X)

include splitLower in
private theorem section_square (i : J.Obj) :
    C.id (F.obj i) ≫ incoming.component i =
      (incoming.component i ≫ sectionMap.component (G.obj i)) ≫ lower.component (G.obj i) := by
  erw [C.id_then, C.assoc, splitLower, C.then_id] <;> rfl

private def graphAt (i : J.Obj) : C.Hom (F.obj i) (chosen i).apex :=
  (chosen i).lift (C.id _) (incoming.component i ≫ sectionMap.component (G.obj i))
    (section_square paths lower incoming sectionMap splitLower i)

private theorem graph_left (i : J.Obj) :
    graphAt paths lower incoming chosen sectionMap splitLower i ≫ (chosen i).left = C.id (F.obj i) :=
  (chosen i).lift_left _ _ _

private theorem graph_right (i : J.Obj) :
    graphAt paths lower incoming chosen sectionMap splitLower i ≫ (chosen i).right =
      incoming.component i ≫ sectionMap.component (G.obj i) := (chosen i).lift_right _ _ _

/-- The common constant path section supplies a strict natural
    refinement from the original source to the chosen pullback. -/
def graph : Transformation F (diagram paths lower incoming chosen) where
  component := graphAt paths lower incoming chosen sectionMap splitLower
  natural {i j} f := by
    change F.map f ≫ graphAt paths lower incoming chosen sectionMap splitLower j =
      graphAt paths lower incoming chosen sectionMap splitLower i ≫ arrow paths lower incoming chosen f
    apply same paths lower incoming chosen
    · erw [C.assoc, graph_left, C.then_id, C.assoc, arrow_left, ← C.assoc, graph_left, C.id_then] <;> rfl
    · erw [C.assoc, graph_right, ← C.assoc, incoming.natural, C.assoc,
        sectionMap.natural, ← C.assoc, ← graph_right paths lower incoming chosen sectionMap splitLower,
        C.assoc, ← arrow_right, ← C.assoc] <;> rfl

theorem graph_back (i : J.Obj) :
    (graph paths lower incoming chosen sectionMap splitLower).component i ≫
      (back paths lower incoming chosen).component i = C.id (F.obj i) :=
  graph_left paths lower incoming chosen sectionMap splitLower i

theorem graph_forward (splitUpper : ∀ X : C.Obj,
    @C.thenDo X (paths.obj X) X (sectionMap.component X) (upper.component X) = C.id X) (i : J.Obj) :
    (graph paths lower incoming chosen sectionMap splitLower).component i ≫
      (forward paths lower upper incoming chosen).component i = incoming.component i := by
  change graphAt paths lower incoming chosen sectionMap splitLower i ≫ _ ≫ _ = _
  erw [← C.assoc, graph_right, C.assoc, splitUpper, C.then_id] <;> rfl

end NatCubical.Glue.Sections.SignatureDiagramPathPullback
