import SyntacticCwFHammockDiagramHypercovers
import SyntacticCwFHammockMovingSixColumns
import SyntacticCwFHammockTimedColumns
import CubicalSignatureBisimplicialSkeletalAttachment

namespace SyntacticCwF.Hammock.MovingBinaryCompression

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open RoofNerves
open OperationalHypercovers (Cocycle HypercoverSystem)
open NatCubical.Glue.Sections.SignatureHypercoverSpanComposition (pair compose)
open MovingSixColumns (marks)
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)
open NatCubical.Glue.Sections.SignatureBisimplicialSkeletalAttachment (representable)

universe u
noncomputable section

variable {C J : SortCategory.{u,u}} (V M : Marking C) (K : Marking J)
  (covers : HypercoverSystem (D := C) V.weak) {A B D : Functor J C}
local infixr:70 " ≫ " => C.thenDo

private abbrev Selected := @(marks (J := J) V).weak
variable (first : Cocycle (Selected V) A B) (next : Cocycle (Selected V) B D)

abbrev system := DiagramHypercovers.system (J := J) V.weak covers
abbrev pairOf := pair (system V covers) first next

/-- Marked vertical input arrows in the five diagrams used by the
    binary sweep. The cross-time maps are the actual strong first
    pullback projection and the second roof denominator. -/
structure Keeps where
  firstApex : ∀ {i j} (f : J.Hom i j), K.weak f → M.weak (first.apex.map f)
  nextApex : ∀ {i j} (f : J.Hom i j), K.weak f → M.weak (next.apex.map f)
  joint : ∀ {i j} (f : J.Hom i j), K.weak f → M.weak ((pairOf V covers first next).apex.map f)
  middle : ∀ {i j} (f : J.Hom i j), K.weak f → M.weak (B.map f)
  leftEnd : ∀ {i j} (f : J.Hom i j), K.weak f → M.weak (A.map f)
  rightEnd : ∀ {i j} (f : J.Hom i j), K.weak f → M.weak (D.map f)

variable (keep : ∀ {X Y} (f : C.Hom X Y), V.weak f → M.weak f) (marksAt : Keeps V M K covers first next)

private abbrev leftMap := (pairOf V covers first next).left.toTransformation
private abbrev middleMap := next.left.toTransformation
private abbrev lower := (pairOf V covers first next).right.toTransformation
private abbrev upper := first.right.toTransformation

private theorem square (i : J.Obj) : (leftMap V covers first next).component i ≫ (upper V first).component i =
    (lower V covers first next).component i ≫ (middleMap V next).component i :=
  congrArg (fun arrow => arrow.component i) (pairOf V covers first next).square

private abbrev leftMark (i : J.Obj) :=
  keep _ (((system V covers).baseChange first.right next.left next.cover).property i)
private abbrev middleMark (i : J.Obj) := keep _ (next.cover i)

variable {n : Nat} (input : Column K n) (time : Nerve.OrdinalMap n 1)

abbrev start := Column.mapColumn M A marksAt.leftEnd input
abbrev finish := Column.mapColumn M D marksAt.rightEnd input
abbrev tip := Column.mapColumn M next.apex marksAt.nextApex input

abbrev firstColumn := TimedColumns.column K M (pairOf V covers first next).apex first.apex
  (leftMap V covers first next) marksAt.joint marksAt.firstApex (leftMark V M covers first next keep) time input
abbrev middleColumn := TimedColumns.column K M next.apex B (middleMap V next) marksAt.nextApex marksAt.middle
  (middleMark V M next keep) time input

private abbrev toFirst := TimedColumns.toLast K M (pairOf V covers first next).apex first.apex
  (leftMap V covers first next) marksAt.joint marksAt.firstApex (leftMark V M covers first next keep) time input

private def firstLeg : Column.Hom (Column.mapColumn M first.apex marksAt.firstApex input) (start V M K covers first next marksAt input) :=
  ⟨fun i => first.left.component (input.diagram.obj i), fun f => first.left.natural (input.diagram.map f)⟩

def left : Column.Hom (firstColumn V M K covers first next keep marksAt input time) (start V M K covers first next marksAt input) :=
  Column.thenDo (toFirst V M K covers first next keep marksAt input time) (firstLeg V M K covers first next marksAt input)

def center : Column.Hom (firstColumn V M K covers first next keep marksAt input time)
    (middleColumn V M K covers first next keep marksAt input time) :=
  TimedColumns.between K M (pairOf V covers first next).apex first.apex (leftMap V covers first next)
    marksAt.joint marksAt.firstApex (leftMark V M covers first next keep) time next.apex B (middleMap V next)
    marksAt.nextApex marksAt.middle (middleMark V M next keep) (lower V covers first next) (upper V first)
    (square V covers first next) input

def back : Column.Hom (tip V M K covers first next marksAt input) (middleColumn V M K covers first next keep marksAt input time) :=
  TimedColumns.fromFirst K M next.apex B (middleMap V next) marksAt.nextApex marksAt.middle (middleMark V M next keep) time input

def exit : Column.Hom (tip V M K covers first next marksAt input) (finish V M K covers first next marksAt input) :=
  ⟨fun i => next.right.component (input.diagram.obj i), fun f => next.right.natural (input.diagram.map f)⟩

private theorem leftStrong (i : Fin (n+1)) : V.weak ((left V M K covers first next keep marksAt input time).component i) :=
  TimedColumns.toLast_component_cases K M (pairOf V covers first next).apex first.apex (leftMap V covers first next)
    marksAt.joint marksAt.firstApex (leftMark V M covers first next keep) time input i
    (fun {_} f => V.weak (f ≫ first.left.component (input.diagram.obj i)))
    ((compose (system V covers) first next).cover (input.diagram.obj i))
    ((C.id_then _).symm ▸ first.cover (input.diagram.obj i))

private theorem backStrong (i : Fin (n+1)) : V.weak ((back V M K covers first next keep marksAt input time).component i) :=
  TimedColumns.fromFirst_component_cases K M next.apex B (middleMap V next) marksAt.nextApex marksAt.middle
    (middleMark V M next keep) time input i (fun {_} f => V.weak f) (V.identity _) (next.cover _)

def four {X P T Q Y : Column M n} (f : Edge (Column.marking M n) .backward X P)
    (g : Column.Hom P T) (h : Edge (Column.marking M n) .backward T Q) (k : Column.Hom Q Y) : Word (Column.marking M n) X Y :=
  Word.cons (M := Column.marking M n) (X := X) (Y := P) (Z := Y) .backward f
    (Word.cons (M := Column.marking M n) (X := P) (Y := T) (Z := Y) .forward g
      (Word.cons (M := Column.marking M n) (X := T) (Y := Q) (Z := Y) .backward h
        (Word.cons (M := Column.marking M n) (X := Q) (Y := Y) (Z := Y) .forward k (Word.nil (M := Column.marking M n) Y))))

theorem four_eq {X P T Q P' T' Q' Y : Column M n}
    (f : Edge (Column.marking M n) .backward X P) (g : Column.Hom P T)
    (h : Edge (Column.marking M n) .backward T Q) (k : Column.Hom Q Y)
    (f' : Edge (Column.marking M n) .backward X P') (g' : Column.Hom P' T')
    (h' : Edge (Column.marking M n) .backward T' Q') (k' : Column.Hom Q' Y)
    (a : P = P') (b : T = T') (c : Q = Q') (u : HEq f.val f'.val) (v : HEq g g')
    (w : HEq h.val h'.val) (z : HEq k k') : four M f g h k = four M f' g' h' k' := by
  cases a
  cases b
  cases c
  have first : f = f' := Subtype.ext (eq_of_heq u)
  have third : h = h' := Subtype.ext (eq_of_heq w)
  cases first
  cases third
  cases v
  cases z
  rfl

/-- Independently render the binary compression using the ordinary
    timed-column primitives on the chosen pointwise pullback. -/
def word : Word (Column.marking M n) (start V M K covers first next marksAt input) (finish V M K covers first next marksAt input) :=
  four M ⟨left V M K covers first next keep marksAt input time,
    fun i => keep _ (leftStrong V M K covers first next keep marksAt input time i)⟩
    (center V M K covers first next keep marksAt input time)
    ⟨back V M K covers first next keep marksAt input time,
      fun i => keep _ (backStrong V M K covers first next keep marksAt input time i)⟩
    (exit V M K covers first next marksAt input)

theorem word_restrict {m : Nat} (shape : Nerve.OrdinalMap m n) :
    (word V M K covers first next keep marksAt input time).map (Column.marking M m) (Column.restrictFunctor M shape)
      (fun _ h => Column.restrict_marked shape h) =
    word V M K covers first next keep marksAt (input.restrict shape) (shape.comp time) := rfl

theorem word_strong : HorizontalReplacement.strongBackwards M (V := V.weak)
    (word V M K covers first next keep marksAt input time) :=
  ⟨leftStrong V M K covers first next keep marksAt input time, ⟨backStrong V M K covers first next keep marksAt input time, trivial⟩⟩


private theorem appendPoint {X X' Y Z : C.Obj} (same : X = X') {f : C.Hom X Y} {g : C.Hom X' Y}
    (maps : HEq f g) (tail : C.Hom Y Z) : HEq (f ≫ tail) (g ≫ tail) := by
  cases same
  cases maps
  rfl

/-- Read the chosen composed cover at any lower row of the binary
    sweep, including a mixed-time simplex. -/
theorem left_zero (i : Fin (n+1)) (atZero : time.value i = 0) :
    HEq ((left V M K covers first next keep marksAt input time).component i)
      ((compose (system V covers) first next).left.component (input.diagram.obj i)) := by
  have source : (firstColumn V M K covers first next keep marksAt input time).diagram.obj i =
      (pairOf V covers first next).apex.obj (input.diagram.obj i) :=
    congrArg (fun v : Fin 2 => if (if v.val = 0 then false else true) then first.apex.obj (input.diagram.obj i)
      else (pairOf V covers first next).apex.obj (input.diagram.obj i)) atZero
  exact appendPoint (f := (toFirst V M K covers first next keep marksAt input time).component i)
    (g := (leftMap V covers first next).component (input.diagram.obj i)) source (TimedColumns.toLast_zero K M (pairOf V covers first next).apex first.apex
    (leftMap V covers first next) marksAt.joint marksAt.firstApex (leftMark V M covers first next keep) time input i atZero)
    (first.left.component (input.diagram.obj i))

theorem left_one (i : Fin (n+1)) (atOne : time.value i = 1) :
    HEq ((left V M K covers first next keep marksAt input time).component i) (first.left.component (input.diagram.obj i)) := by
  have source : (firstColumn V M K covers first next keep marksAt input time).diagram.obj i =
      first.apex.obj (input.diagram.obj i) :=
    congrArg (fun v : Fin 2 => if (if v.val = 0 then false else true) then first.apex.obj (input.diagram.obj i)
      else (pairOf V covers first next).apex.obj (input.diagram.obj i)) atOne
  have read := appendPoint (f := (toFirst V M K covers first next keep marksAt input time).component i)
    (g := C.id (first.apex.obj (input.diagram.obj i))) source (TimedColumns.toLast_one K M (pairOf V covers first next).apex first.apex
    (leftMap V covers first next) marksAt.joint marksAt.firstApex (leftMark V M covers first next keep) time input i atOne)
    (first.left.component (input.diagram.obj i))
  exact read.trans (heq_of_eq (C.id_then _))

theorem back_zero (i : Fin (n+1)) (atZero : time.value i = 0) :
    HEq ((back V M K covers first next keep marksAt input time).component i) (C.id (next.apex.obj (input.diagram.obj i))) :=
  TimedColumns.fromFirst_zero K M next.apex B (middleMap V next) marksAt.nextApex marksAt.middle
    (middleMark V M next keep) time input i atZero

theorem back_one (i : Fin (n+1)) (atOne : time.value i = 1) :
    HEq ((back V M K covers first next keep marksAt input time).component i) (next.left.component (input.diagram.obj i)) :=
  TimedColumns.fromFirst_one K M next.apex B (middleMap V next) marksAt.nextApex marksAt.middle
    (middleMark V M next keep) time input i atOne



/-- The original center projection of a binary sweep in a lower row. -/
theorem center_zero (i : Fin (n+1)) (atZero : time.value i = 0) :
    HEq ((center V M K covers first next keep marksAt input time).component i)
      ((pairOf V covers first next).right.component (input.diagram.obj i)) :=
  TimedColumns.between_zero K M (pairOf V covers first next).apex first.apex (leftMap V covers first next)
    marksAt.joint marksAt.firstApex (leftMark V M covers first next keep) time next.apex B (middleMap V next)
    marksAt.nextApex marksAt.middle (middleMark V M next keep) (lower V covers first next) (upper V first)
    (square V covers first next) input i atZero

theorem center_one (i : Fin (n+1)) (atOne : time.value i = 1) :
    HEq ((center V M K covers first next keep marksAt input time).component i)
      (first.right.component (input.diagram.obj i)) :=
  TimedColumns.between_one K M (pairOf V covers first next).apex first.apex (leftMap V covers first next)
    marksAt.joint marksAt.firstApex (leftMark V M covers first next keep) time next.apex B (middleMap V next)
    marksAt.nextApex marksAt.middle (middleMark V M next keep) (lower V covers first next) (upper V first)
    (square V covers first next) input i atOne

/-- Render the original two-column roof on a moving input and with
    its originally marked denominator, without a compression step. -/
def stationary {S T : Functor J C} (roof : Cocycle (Selected V) S T)
    (leftMarked : ∀ {X Y} (f : J.Hom X Y), K.weak f → M.weak (S.map f))
    (apexMarked : ∀ {X Y} (f : J.Hom X Y), K.weak f → M.weak (roof.apex.map f))
    (rightMarked : ∀ {X Y} (f : J.Hom X Y), K.weak f → M.weak (T.map f)) :
    Word (Column.marking M n) (Column.mapColumn M S leftMarked input) (Column.mapColumn M T rightMarked input) :=
  let cap : Column.Hom (Column.mapColumn M roof.apex apexMarked input) (Column.mapColumn M S leftMarked input) :=
    ⟨fun i => roof.left.component (input.diagram.obj i), fun f => roof.left.natural (input.diagram.map f)⟩
  let ret : Column.Hom (Column.mapColumn M roof.apex apexMarked input) (Column.mapColumn M T rightMarked input) :=
    ⟨fun i => roof.right.component (input.diagram.obj i), fun f => roof.right.natural (input.diagram.map f)⟩
  .cons .backward ⟨cap, fun i => keep _ (roof.cover (input.diagram.obj i))⟩
    (.cons .forward ret (Word.nil (M := Column.marking M n) (Column.mapColumn M T rightMarked input)))

variable (X Y : C.Obj)
private abbrev frames := MovingRoofComparisons.contexts V A D K M marksAt.leftEnd marksAt.rightEnd X Y

/-- The genuine simplicial homotopy of the independent binary
    compression, inserted into an arbitrary moving external frame. -/
def framed : Simplicial.Map
    (simplicialProduct (frames V M K covers first next marksAt X Y) (representable 1))
    (HorizontalReplacement.horizontalSubcomplex M V X Y).domain where
  apply x :=
    let middle := word V M K covers first next keep marksAt x.1.core x.2.down
    ⟨Word.reduce (MovingRoofComparisons.framedWord V A D K M marksAt.leftEnd marksAt.rightEnd X Y x.1 middle),
      HorizontalReplacement.reduce_strong M V _
        (MovingRoofComparisons.framedStrong V A D K M marksAt.leftEnd marksAt.rightEnd X Y x.1
          (word_strong V M K covers first next keep marksAt x.1.core x.2.down))⟩
  natural shape x := Subtype.ext <| by
    let middle := word V M K covers first next keep marksAt x.1.core x.2.down
    have exactFrame := MovingRoofComparisons.framed_restrict V A D K M marksAt.leftEnd marksAt.rightEnd X Y shape x.1 middle
    exact (congrArg Word.reduce exactFrame).symm.trans
      (restrict_word M shape (MovingRoofComparisons.framedWord V A D K M marksAt.leftEnd marksAt.rightEnd X Y x.1 middle)).symm

end
end SyntacticCwF.Hammock.MovingBinaryCompression
