import SyntacticCwFHammockReversalData
import SyntacticCwFHammockReductionUniversal

namespace SyntacticCwF.Hammock.HorizontalReplacement

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation)
open RoofNerves
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)
open Reversals (WeakArrow)

universe u
noncomputable section

variable {C : SortCategory.{u,u}} (M : Marking C)

def source : Functor (WeakArrow.category M) C where
  obj f := f.source
  map s := s.source
  map_id _ := rfl
  map_comp _ _ := rfl

def target : Functor (WeakArrow.category M) C where
  obj f := f.target
  map s := s.target
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev Marks := ∀ {A B : C.Obj}, C.Hom A B → Prop

/-- A coherent choice of a stronger backward leg and one forward
    return, with all selected apex changes marked in the ambient
    hammock marking. -/
structure Setup (V : Marks (C := C)) where
  apex : Functor (WeakArrow.category M) C
  cover : Transformation apex (target M)
  exit : Transformation apex (source M)
  coverIn : ∀ f, V (cover.component f)
  coverMarked : ∀ f, M.weak (cover.component f)
  apexMarked : ∀ {f g} (s : (WeakArrow.category M).Hom f g), M.weak (apex.map s)

/-- In addition to expanding the backwards column, draw a marked
    section from the old apex to the selected apex, retaining its
    original backward arrow and its original identity return. -/
structure Sweep {V : Marks (C := C)} (setup : Setup M V) where
  graph : Transformation (source M) setup.apex
  graphMarked : ∀ f, M.weak (graph.component f)
  coverReads : ∀ f, C.thenDo (graph.component f) (setup.cover.component f) = f.value
  exitReads : ∀ f, C.thenDo (graph.component f) (setup.exit.component f) = C.id f.source

variable {V : Marks (C := C)} (setup : Setup M V)

private theorem squareExt {f g : WeakArrow M} {s t : WeakArrow.Square f g}
    (first : s.source = t.source) (next : s.target = t.target) : s = t := by
  cases s
  cases t
  cases first
  cases next
  rfl

section Column

variable {n : Nat} {left right : Column M n}
  (arrow : Edge (Column.marking M n) .backward left right)

def rows : Nerve.Simplex (WeakArrow.category M) n where
  obj i := ⟨right.diagram.obj i, left.diagram.obj i, arrow.val.component i, arrow.property i⟩
  map f := ⟨right.diagram.map f, left.diagram.map f, right.marked f, left.marked f, (arrow.val.natural f).symm⟩
  map_id i := squareExt M (right.diagram.map_id i) (left.diagram.map_id i)
  map_comp f g := squareExt M (right.diagram.map_comp f g) (left.diagram.map_comp f g)

/-- The chosen apex of the whole marked backward column uses the
    original row squares at every ordinal arrow. -/
def apexColumn : Column M n :=
  ⟨(rows M arrow).comp setup.apex, fun step => setup.apexMarked ((rows M arrow).map step)⟩

def coverColumn : Column.Hom (apexColumn M setup arrow) left where
  component i := setup.cover.component ((rows M arrow).obj i)
  natural step := setup.cover.natural ((rows M arrow).map step)

def exitColumn : Column.Hom (apexColumn M setup arrow) right where
  component i := setup.exit.component ((rows M arrow).obj i)
  natural step := setup.exit.natural ((rows M arrow).map step)

/-- The actual original ladder’s backward column is replaced by
    its chosen stronger backward cover followed by its forward
    return. The exterior columns do not change. -/
def backwardColumns : Word (Column.marking M n) left right :=
  .cons .backward ⟨coverColumn M setup arrow, fun i => setup.coverMarked ((rows M arrow).obj i)⟩
    (.cons .forward (exitColumn M setup arrow) (.nil _))

theorem backwardColumns_restrict {m : Nat} (shape : Nerve.OrdinalMap m n) :
    (backwardColumns M setup arrow).map (Column.marking M m) (Column.restrictFunctor M shape)
      (fun _ mark => Column.restrict_marked shape mark) =
    backwardColumns M setup
      (Edge.map (Column.marking M n) (Column.marking M m) (Column.restrictFunctor M shape)
        (fun _ mark => Column.restrict_marked shape mark) arrow) := rfl

end Column

/-- Replace the backwards positions of an actual finite word. The
    forward columns are left literally unchanged. -/
def expand {n : Nat} : ∀ {A B : Column M n}, Word (Column.marking M n) A B → Word (Column.marking M n) A B
  | _, _, .nil A => .nil A
  | _, _, .cons .forward arrow tail => .cons .forward arrow (expand tail)
  | _, _, .cons .backward arrow tail => (backwardColumns M setup arrow).append (expand tail)

theorem expand_restrict {m n : Nat} (shape : Nerve.OrdinalMap m n) :
    ∀ {A B : Column M n} (word : Word (Column.marking M n) A B),
    (expand M setup word).map (Column.marking M m) (Column.restrictFunctor M shape)
      (fun _ mark => Column.restrict_marked shape mark) =
    expand M setup (word.map (Column.marking M m) (Column.restrictFunctor M shape)
      (fun _ mark => Column.restrict_marked shape mark))
  | _, _, .nil _ => rfl
  | _, _, .cons .forward _ tail => congrArg (Word.cons .forward _) (expand_restrict shape tail)
  | _, _, .cons .backward arrow tail =>
    (Word.map_append (Column.marking M m) (Column.restrictFunctor M shape)
      (fun _ mark => Column.restrict_marked shape mark) _ _).trans
        ((congrArg (fun w => w.append ((expand M setup tail).map
          (Column.marking M m) (Column.restrictFunctor M shape) (fun _ mark => Column.restrict_marked shape mark)))
          (backwardColumns_restrict M setup arrow shape)).trans
          (congrArg (backwardColumns M setup
            (Edge.map (Column.marking M n) (Column.marking M m) (Column.restrictFunctor M shape)
              (fun _ mark => Column.restrict_marked shape mark) arrow)).append (expand_restrict shape tail)))

/-- A check on an unreduced word, requiring that every backward
    component lies in the stronger denominator class. -/
def strongBackwards {n : Nat} :
    ∀ {A B : Column M n}, Word (Column.marking M n) A B → Prop
  | _, _, .nil _ => True
  | _, _, .cons .forward _ tail => strongBackwards tail
  | _, _, .cons .backward arrow tail => (∀ i, V (arrow.val.component i)) ∧ strongBackwards tail

theorem expands_strong {n : Nat} :
    ∀ {A B : Column M n} (word : Word (Column.marking M n) A B),
    strongBackwards M (V := V) (expand M setup word)
  | _, _, .nil _ => trivial
  | _, _, .cons .forward _ tail => expands_strong tail
  | _, _, .cons .backward arrow tail => ⟨fun i => setup.coverIn ((rows M arrow).obj i), expands_strong tail⟩

/-- The horizontal replacement is a strict map of the unreduced
    simplicial word spaces, before any identification by deletion
    or fusion. It keeps all original ambient marked vertical arrows
    as the exterior comparisons of the chosen squares. -/
def expandRaw (X Y : C.Obj) : Simplicial.Map (rawMappingSpace M X Y) (rawMappingSpace M X Y) where
  apply := expand M setup
  natural shape word := (expand_restrict M setup shape word).symm

end
end SyntacticCwF.Hammock.HorizontalReplacement
