import SyntacticCwFHammockMovingDiagramEvaluation
import SyntacticCwFHammockSixColumnDiagrams

namespace SyntacticCwF.Hammock.MovingSixColumns

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation)
open RoofNerves
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)
open DiagramHypercovers (pointwise)
open HorizontalReplacement (horizontalSubcomplex strongBackwards)

universe u
noncomputable section

variable {C J H : SortCategory.{u,u}} (V M : Marking C)
local infixr:70 " ≫ " => C.thenDo
private abbrev D := DiagramHypercovers.category (C := C) J

/-- A marked map of diagrams is marked in every original row. -/
def marks : Marking (D (C := C) (J := J)) where
  weak := pointwise V.weak
  identity A i := V.identity (A.obj i)
  compose f g i := V.compose (f i) (g i)

variable {A E : Functor J C}
private abbrev Shapes := SixColumnDiagrams.category (marks (J := J) V) A E

inductive Position | first | firstSeam | second | secondSeam | third

def node (s : Position) (r : (Shapes V (A := A) (E := E)).Obj) : Functor J C :=
  match s with
  | .first => r.first
  | .firstSeam => r.firstSeam
  | .second => r.second
  | .secondSeam => r.secondSeam
  | .third => r.third

private def nodeMap (s : Position) {r r' : (Shapes V (A := A) (E := E)).Obj} (f : (Shapes V).Hom r r') :
    (D (C := C) (J := J)).Hom (node V s r) (node V s r') :=
  match s with
  | .first => f.first
  | .firstSeam => f.firstSeam
  | .second => f.second
  | .secondSeam => f.secondSeam
  | .third => f.third

/-- Project one of the five moving interior diagrams. -/
def vertex (s : Position) : Functor (Shapes V (A := A) (E := E)) (D (C := C) (J := J)) where
  obj := node V s
  map := nodeMap V s
  map_id _ := by cases s <;> rfl
  map_comp _ _ := by cases s <;> rfl

variable (K : Marking J) (F : Functor H (Shapes V (A := A) (E := E)))
  (keep : ∀ {X Y} (f : C.Hom X Y), V.weak f → M.weak f)
  (keepsPhase : ∀ {i j} (f : H.Hom i j), SixColumnDiagrams.Marked (marks (J := J) V) A E
    (marks (J := J) V) (F.map f))
  (keepsRow : ∀ (i : H.Obj) (s : Position) {X Y}, (f : J.Hom X Y) → K.weak f → M.weak ((node V s (F.obj i)).map f))
  (beforeMarked : ∀ {X Y} (f : J.Hom X Y), K.weak f → M.weak (A.map f))
  (afterMarked : ∀ {X Y} (f : J.Hom X Y), K.weak f → M.weak (E.map f))

abbrev part (s : Position) := F.comp (vertex V s)

include keepsPhase in
private theorem phaseMark (s : Position) {i j : H.Obj} (f : H.Hom i j) (k : J.Obj) :
    V.weak (((part V F s).map f).component k) := by
  have marked := keepsPhase f
  cases s
  · exact marked.first k
  · exact marked.firstSeam k
  · exact marked.second k
  · exact marked.secondSeam k
  · exact marked.third k

section Degree
variable {n : Nat} (input : Column K n) (phase : Nerve.Simplex H n)

def column (s : Position) : Column M n where
  diagram := MovingDiagramEvaluation.diagram (part V F s) input.diagram phase
  marked {i j} f := M.compose (keepsRow (phase.obj i) s (input.diagram.map f) (input.marked f))
    (keep _ (phaseMark V F keepsPhase s (phase.map f) (input.diagram.obj j)))

def entering : Column.Hom (column V M K F keep keepsPhase keepsRow input phase .first)
    (Column.mapColumn M A beforeMarked input) where
  component i := (F.obj (phase.obj i)).before.component (input.diagram.obj i)
  natural {i j} f := by
    change (_ ≫ _) ≫ _ = _
    have reads := congrArg (fun move => move.component (input.diagram.obj j)) (F.map (phase.map f)).before
    exact (C.assoc _ _ _).trans ((congrArg (C.thenDo _) reads).trans
      ((F.obj (phase.obj i)).before.natural (input.diagram.map f)))

def leaving : Column.Hom (column V M K F keep keepsPhase keepsRow input phase .third)
    (Column.mapColumn M E afterMarked input) where
  component i := (F.obj (phase.obj i)).after.component (input.diagram.obj i)
  natural {i j} f := by
    change (_ ≫ _) ≫ _ = _
    have reads := congrArg (fun move => move.component (input.diagram.obj j)) (F.map (phase.map f)).after
    exact (C.assoc _ _ _).trans ((congrArg (C.thenDo _) reads).trans
      ((F.obj (phase.obj i)).after.natural (input.diagram.map f)))

def across : Transformation (part V F .first) (part V F .firstSeam) :=
  ⟨fun i => (F.obj i).across, fun f => (F.map f).across⟩
def next : Transformation (part V F .second) (part V F .firstSeam) :=
  ⟨fun i => (F.obj i).next, fun f => (F.map f).next⟩
def onward : Transformation (part V F .second) (part V F .secondSeam) :=
  ⟨fun i => (F.obj i).onward, fun f => (F.map f).onward⟩
def last : Transformation (part V F .third) (part V F .secondSeam) :=
  ⟨fun i => (F.obj i).last, fun f => (F.map f).last⟩

abbrev move (s t : Position) (f : Transformation (part V F s) (part V F t)) :
    Column.Hom (column V M K F keep keepsPhase keepsRow input phase s) (column V M K F keep keepsPhase keepsRow input phase t) :=
  MovingDiagramEvaluation.transform input.diagram phase f

/-- Transpose a whole phase simplex and a moving-parameter simplex
    together. The original exterior diagrams remain literal. -/
def word : Word (Column.marking M n) (Column.mapColumn M A beforeMarked input) (Column.mapColumn M E afterMarked input) :=
  .cons .backward ⟨entering V M K F keep keepsPhase keepsRow beforeMarked input phase,
    fun i => keep _ ((F.obj (phase.obj i)).beforeMarked (input.diagram.obj i))⟩
  (.cons .forward (move V M K F keep keepsPhase keepsRow input phase .first .firstSeam (across V F))
    (.cons .backward ⟨move V M K F keep keepsPhase keepsRow input phase .second .firstSeam (next V F),
      fun i => keep _ ((F.obj (phase.obj i)).nextMarked (input.diagram.obj i))⟩
    (.cons .forward (move V M K F keep keepsPhase keepsRow input phase .second .secondSeam (onward V F))
      (.cons .backward ⟨move V M K F keep keepsPhase keepsRow input phase .third .secondSeam (last V F),
        fun i => keep _ ((F.obj (phase.obj i)).lastMarked (input.diagram.obj i))⟩
        (.cons .forward (leaving V M K F keep keepsPhase keepsRow afterMarked input phase)
          (Word.nil (M := Column.marking M n) (Column.mapColumn M E afterMarked input)))))))

theorem word_strong : strongBackwards M (V := V.weak)
    (word V M K F keep keepsPhase keepsRow beforeMarked afterMarked input phase) :=
  ⟨fun i => (F.obj (phase.obj i)).beforeMarked (input.diagram.obj i),
    ⟨fun i => (F.obj (phase.obj i)).nextMarked (input.diagram.obj i),
      ⟨fun i => (F.obj (phase.obj i)).lastMarked (input.diagram.obj i), trivial⟩⟩⟩

theorem word_restrict {m : Nat} (shape : Nerve.OrdinalMap m n) :
    (word V M K F keep keepsPhase keepsRow beforeMarked afterMarked input phase).map
      (Column.marking M m) (Column.restrictFunctor M shape) (fun _ h => Column.restrict_marked shape h) =
    word V M K F keep keepsPhase keepsRow beforeMarked afterMarked (input.restrict shape) (Nerve.restrict phase shape) := rfl

end Degree

variable (X Y : C.Obj)
private abbrev FContext := MovingRoofComparisons.contexts V A E K M beforeMarked afterMarked X Y

/-- The actual diagonal family in arbitrary marked moving exterior
    frames. Both ordinal restrictions act on the original inputs. -/
def framed : Simplicial.Map (simplicialProduct
    (FContext V M K beforeMarked afterMarked X Y) (Simplicial.nerve H)) (horizontalSubcomplex M V X Y).domain where
  apply x :=
    let w := word V M K F keep keepsPhase keepsRow beforeMarked afterMarked x.1.core x.2
    ⟨Word.reduce (MovingRoofComparisons.framedWord V A E K M beforeMarked afterMarked X Y x.1 w),
      HorizontalReplacement.reduce_strong M V _
        (MovingRoofComparisons.framedStrong V A E K M beforeMarked afterMarked X Y x.1
          (word_strong V M K F keep keepsPhase keepsRow beforeMarked afterMarked x.1.core x.2))⟩
  natural shape x := Subtype.ext <| by
    let w := word V M K F keep keepsPhase keepsRow beforeMarked afterMarked x.1.core x.2
    have draw := MovingRoofComparisons.framed_restrict V A E K M beforeMarked afterMarked X Y shape x.1 w
    exact (congrArg Word.reduce draw).symm.trans (restrict_word M shape (MovingRoofComparisons.framedWord V A E K M beforeMarked afterMarked X Y x.1 w)).symm

end
end SyntacticCwF.Hammock.MovingSixColumns
