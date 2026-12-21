import SyntacticCwFHammockMovingDiagramEvaluation
import SyntacticCwFHammockMovingRoofComparisons
import SyntacticCwFHammockMovingSixColumns

namespace SyntacticCwF.Hammock.FramedRoofNerve

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation)
open OperationalHypercovers (Cocycle)
open RoofNerves
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)
open MovingSixColumns (marks)

universe u
noncomputable section

variable {C J : SortCategory.{u,u}} (V M : Marking C) (K : Marking J) (A E : Functor J C)
local infixr:70 " ≫ " => C.thenDo

abbrev roofs := Cocycle.category (D := DiagramHypercovers.category (C := C) J) (marks (J := J) V).weak A E

def apex : Functor (roofs V A E) (DiagramHypercovers.category (C := C) J) where
  obj r := r.apex
  map r := r.value
  map_id _ := rfl
  map_comp _ _ := rfl

variable (keep : ∀ {X Y} (f : C.Hom X Y), V.weak f → M.weak f)
  (cancel : ∀ {X Y Z} (f : C.Hom X Y) (g : C.Hom Y Z), M.weak g → M.weak (C.thenDo f g) → M.weak f)
  (beforeMarked : ∀ {X Y} (f : J.Hom X Y), K.weak f → M.weak (A.map f))
  (afterMarked : ∀ {X Y} (f : J.Hom X Y), K.weak f → M.weak (E.map f))

include keep cancel beforeMarked in
private theorem apex_marked (r : (roofs V A E).Obj) {i j : J.Obj} (f : J.Hom i j) (h : K.weak f) : M.weak (r.apex.map f) :=
  cancel _ _ (keep _ (r.cover j)) ((r.left.natural f).symm ▸ M.compose (keep _ (r.cover i)) (beforeMarked f h))

include keep cancel in
private theorem refine_marked {r s : (roofs V A E).Obj} (f : (roofs V A E).Hom r s) (i : J.Obj) :
    M.weak (f.value.component i) := by
  have reads : f.value.component i ≫ s.left.component i = r.left.component i :=
    congrArg (fun map : (DiagramHypercovers.category (C := C) J).Hom r.apex A => map.component i) f.left
  exact cancel _ _ (keep _ (s.cover i)) (reads.symm ▸ keep _ (r.cover i))

variable {n : Nat} (old : Column K n) (phase : Nerve.Simplex (roofs V A E) n)

/-- The whole apex column with both original and refinement-time
    arrows, using cancellation only in the ambient vertical mark. -/
def column : Column M n where
  diagram := MovingDiagramEvaluation.diagram (apex V A E) old.diagram phase
  marked {i j} f := M.compose (apex_marked V M K A E keep cancel beforeMarked (phase.obj i) (old.diagram.map f) (old.marked f))
    (refine_marked V M A E keep cancel (phase.map f) (old.diagram.obj j))

def cover : Column.Hom (column V M K A E keep cancel beforeMarked old phase) (Column.mapColumn M A beforeMarked old) where
  component i := (phase.obj i).left.component (old.diagram.obj i)
  natural {i j} f := by
    change (_ ≫ _) ≫ _ = _
    have reads := congrArg (fun g : (DiagramHypercovers.category (C := C) J).Hom (phase.obj i).apex A =>
      g.component (old.diagram.obj j)) (phase.map f).left
    exact (C.assoc _ _ _).trans ((congrArg (C.thenDo _) reads).trans ((phase.obj i).left.natural (old.diagram.map f)))

def exit : Column.Hom (column V M K A E keep cancel beforeMarked old phase) (Column.mapColumn M E afterMarked old) where
  component i := (phase.obj i).right.component (old.diagram.obj i)
  natural {i j} f := by
    change (_ ≫ _) ≫ _ = _
    have reads := congrArg (fun g : (DiagramHypercovers.category (C := C) J).Hom (phase.obj i).apex E =>
      g.component (old.diagram.obj j)) (phase.map f).right
    exact (C.assoc _ _ _).trans ((congrArg (C.thenDo _) reads).trans ((phase.obj i).right.natural (old.diagram.map f)))

/-- An arbitrary simplex of moving roof refinements renders the
    actual strong two-column hammock at its diagonal input ranks. -/
def word : Word (Column.marking M n) (Column.mapColumn M A beforeMarked old) (Column.mapColumn M E afterMarked old) :=
  .cons .backward ⟨cover V M K A E keep cancel beforeMarked old phase,
    fun i => keep _ ((phase.obj i).cover (old.diagram.obj i))⟩
    (.cons .forward (exit V M K A E keep cancel beforeMarked afterMarked old phase)
      (Word.nil (M := Column.marking M n) (Column.mapColumn M E afterMarked old)))

theorem word_restrict {m : Nat} (shape : Nerve.OrdinalMap m n) :
    (word V M K A E keep cancel beforeMarked afterMarked old phase).map (Column.marking M m)
      (Column.restrictFunctor M shape) (fun _ h => Column.restrict_marked shape h) =
    word V M K A E keep cancel beforeMarked afterMarked (old.restrict shape) (Nerve.restrict phase shape) := rfl

variable (X Y : C.Obj)
open MovingRoofComparisons (contexts framedWord framedStrong framed_restrict)
open HorizontalReplacement (horizontalSubcomplex)

/-- A strict phase simplex of moving roofs gives an actual simplex
    over any moving exterior frame. This retains strong horizontal
    marks and the prescribed ambient vertical marking. -/
def framed : Simplicial.Map (simplicialProduct (contexts V A E K M beforeMarked afterMarked X Y)
    (Simplicial.nerve (roofs V A E))) (horizontalSubcomplex M V X Y).domain where
  apply x :=
    let draw := word V M K A E keep cancel beforeMarked afterMarked x.1.core x.2
    ⟨Word.reduce (framedWord V A E K M beforeMarked afterMarked X Y x.1 draw),
      HorizontalReplacement.reduce_strong M V _ (framedStrong V A E K M beforeMarked afterMarked X Y x.1
        ⟨fun i => (x.2.obj i).cover (x.1.core.diagram.obj i), trivial⟩)⟩
  natural shape x := Subtype.ext <| by
    let draw := word V M K A E keep cancel beforeMarked afterMarked x.1.core x.2
    exact (congrArg Word.reduce (framed_restrict V A E K M beforeMarked afterMarked X Y shape x.1 draw)).symm.trans
      (restrict_word M shape (framedWord V A E K M beforeMarked afterMarked X Y x.1 draw)).symm

/-- Regard a strict moving roof as a cocycle in the full diagram
    category, with its usual pointwise strong marking. -/
def fromFamily (r : MovingRoofComparisons.Family V A E) : (roofs V A E).Obj :=
  ⟨r.apex, ⟨r.cover, fun _ => trivial⟩, ⟨r.exit, fun _ => trivial⟩, r.strong⟩

/-- The fixed-exterior refinement acts on actual pointwise cocycles by
    its original components and both strict triangles. -/
def fromRefinement {r s : MovingRoofComparisons.Family V A E} (theta : MovingRoofComparisons.Refinement V A E r s) :
    (roofs V A E).Hom (fromFamily V A E r) (fromFamily V A E s) := by
  refine ⟨⟨theta.move, fun _ => trivial⟩, ?_, ?_⟩
  · apply DiagramHypercovers.diagramExt J
    exact theta.cover
  · apply DiagramHypercovers.diagramExt J
    exact theta.exit

end
end SyntacticCwF.Hammock.FramedRoofNerve
