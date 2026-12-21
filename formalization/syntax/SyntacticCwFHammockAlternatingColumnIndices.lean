import SyntacticCwFHammockMovingForward
import SyntacticCwFHammockMarkedTail
import SyntacticCwFHammockDerivedRoofEntrance

namespace SyntacticCwF.Hammock.AlternatingColumnIndices

open NatCubical.Glue.Sections
open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation)
open RoofNerves
open GuardedCarrierReflection.LocalizedEquivalence (compose)
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)
open NatCubical.Glue.Sections.SignatureSimplicialDiagramMapping (transformation_ext)
open NatCubical.Glue.Sections.SignatureSimplicialRepresentableBar (Simplex diagram)
open NatCubical.Glue.Sections.SignatureCocycleNerveInitiality (constant)
open RepresentableDegrees (nameLast readLast_names)

universe u
noncomputable section

variable {C : SortCategory.{u,u}} (M : Marking C)

/-- A represented index together with its actual original marked
    changes of representing domain. -/
structure Index where
  sorts : SortCategory.{u,u}
  domains : Functor sorts C
  marked : ∀ {a b} (f : sorts.Hom a b), M.weak (domains.map f)

/-- Extend the index by one actual original column. Only the
    backward horizontal direction carries a marking requirement. -/
def extend (P : Index M) : Direction → Index M
  | .forward => ⟨MovingForward.category M P.domains, MovingForward.domains M P.domains,
      MovingForward.domains_marked M P.domains⟩
  | .backward => ⟨MarkedTail.category M P.domains, MarkedTail.domains M P.domains, fun f => f.marked⟩

/-- Finite iteration retains every earlier object and strict column
    square. An alternating list is allowed without requiring a
    premature restriction to reduced words. -/
def iterate (P : Index M) : List Direction → Index M
  | [] => P
  | d :: tail => iterate (extend M P d) tail

variable (P : Index M) {n : Nat}

abbrev column (s : Nerve.Simplex P.sorts n) : Column M n :=
  ⟨s.comp P.domains, fun f => P.marked (s.map f)⟩

/-- Forget just the new slot, retaining all earlier columns
    and their original strict squares. -/
def previous : (d : Direction) → Functor (extend M P d).sorts P.sorts
  | .forward => MovingForward.forget M P.domains
  | .backward => MarkedTail.forget M P.domains

/-- Read the newly appended literal signed column. -/
def edge : ∀ (d : Direction) (s : Nerve.Simplex (extend M P d).sorts n),
    Edge (Column.marking M n) d (column M P (s.comp (previous M P d))) (column M (extend M P d) s)
  | .forward, s => MovingForward.arrowColumn M P.domains P.marked s
  | .backward, s => ⟨⟨fun i => (s.obj i).back, fun f => (s.map f).square.symm⟩, fun i => (s.obj i).marked⟩

/-- Exact restriction on a single signed slot, for all original
    ordinal maps and every previous retained prefix. -/
theorem edge_restrict {m : Nat} (d : Direction) (s : Nerve.Simplex (extend M P d).sorts n) (a : Nerve.OrdinalMap m n) :
    Edge.map (Column.marking M n) (Column.marking M m) (Column.restrictFunctor M a)
      (fun _ h => Column.restrict_marked a h) (edge M P d s) = edge M P d (Nerve.restrict s a) := by
  cases d <;> rfl

variable (X : C.Obj)

/-- A strict drawing of the already retained prefix. The terminal
    column of its word is the actual represented column. -/
structure Drawing where
  word {n : Nat} (s : Nerve.Simplex P.sorts n) : Word (Column.marking M n) (Column.constant M n X) (column M P s)
  restrict {m n : Nat} (a : Nerve.OrdinalMap m n) (s : Nerve.Simplex P.sorts n) :
    (word s).map (Column.marking M m) (Column.restrictFunctor M a) (fun _ h => Column.restrict_marked a h) = word (Nerve.restrict s a)

/-- Append the actual new signed column to the original raw word. -/
def extendDrawing (old : Drawing M P X) (d : Direction) : Drawing M (extend M P d) X where
  word {n} s := (old.word (s.comp (previous M P d))).append
    (Word.cons (M := Column.marking M n) d (edge M P d s) (Word.nil (M := Column.marking M n) (column M (extend M P d) s)))
  restrict {m n} a s := by
    let new := Word.cons (M := Column.marking M n) d (edge M P d s)
      (Word.nil (M := Column.marking M n) (column M (extend M P d) s))
    let shorter := Nerve.restrict s a
    let shape := (Column.restrictFunctor M a)
    let marks : ∀ {A B : Column M n} (f : Column.Hom A B),
        (Column.marking M n).weak f → (Column.marking M m).weak (shape.map f) :=
      fun f h => Column.restrict_marked a (arrow := f) h
    let reduced := new.map (Column.marking M m) shape marks
    have mapAll := Word.map_append (Column.marking M m) shape marks (old.word (s.comp (previous M P d))) new
    have earlier := congrArg (fun w => w.append reduced) (old.restrict a (s.comp (previous M P d)))
    have later := congrArg (fun e => (old.word (shorter.comp (previous M P d))).append
      (Word.cons d e (Word.nil (M := Column.marking M m) (column M (extend M P d) shorter)))) (edge_restrict M P d s a)
    exact mapAll.trans (earlier.trans later)

def iterateDrawing : ∀ {P : Index M}, Drawing M P X → (signs : List Direction) →
    Drawing M (iterate M P signs) X
  | _, old, [] => old
  | P, old, d :: signs => iterateDrawing (extendDrawing M P X old d) signs

private def pointCategory : SortCategory.{u,u} where
  Obj := PUnit
  Hom _ _ := PUnit
  id _ := PUnit.unit
  thenDo _ _ := PUnit.unit
  id_then _ := rfl
  then_id _ := rfl
  assoc _ _ _ := rfl

/-- The empty original prefix with its constant represented column. -/
def origin : Index M := ⟨pointCategory, constant pointCategory C X, fun _ => M.identity X⟩

def originDrawing : Drawing M (origin M X) X where
  word {_} _ := Word.nil (M := Column.marking M _) (Column.constant M _ X)
  restrict _ _ := rfl

abbrev signedIndex (signs : List Direction) := iterate M (origin M X) signs
abbrev signedDrawing (signs : List Direction) := iterateDrawing M X (originDrawing M X) signs

section Render

variable (D : Drawing M P X)

/-- Append the complete ordinary return of the bar name at the
    literal last row, before performing any width reduction. -/
def wholeWord {Y : C.Obj} {n : Nat} (s : Simplex P.domains Y n) :
    Word (Column.marking M n) (Column.constant M n X) (Column.constant M n Y) :=
  (D.word s.1).append (Word.cons (M := Column.marking M n) .forward
    (nameLast M (A := column M P s.1) s.2) (Word.nil (M := Column.marking M n) (Column.constant M n Y)))

private theorem whole_restrict {Y : C.Obj} {m n : Nat} (a : Nerve.OrdinalMap m n) (s : Simplex P.domains Y n) :
    (wholeWord M P X D s).map (Column.marking M m) (Column.restrictFunctor M a) (fun _ h => Column.restrict_marked a h) =
    wholeWord M P X D (SignatureSimplicialRepresentableBar.restrict P.domains a s) := by
  let f := nameLast M (A := column M P s.1) s.2
  let final := Word.cons (M := Column.marking M n) .forward f (Word.nil (M := Column.marking M n) (Column.constant M n Y))
  let shorter := SignatureSimplicialRepresentableBar.restrict P.domains a s
  let reducedLeg := (Column.restrictFunctor M a).map f
  have same : reducedLeg = nameLast M (A := column M P shorter.1) shorter.2 := (readLast_names M reducedLeg).symm
  exact (Word.map_append (Column.marking M m) (Column.restrictFunctor M a) (fun _ h => Column.restrict_marked a h) (D.word s.1) final).trans
    ((congrArg (fun w => w.append (.cons .forward reducedLeg (Word.nil (M := Column.marking M m) (Column.constant M m Y))))
      (D.restrict a s.1)).trans (congrArg (fun f => (D.word shorter.1).append (.cons .forward f
        (Word.nil (M := Column.marking M m) (Column.constant M m Y)))) same))

private def renderAt (Y : C.Obj) : Simplicial.Map ((diagram P.domains).obj Y) (mappingSpace M X Y) :=
  ⟨fun s => Word.reduce (wholeWord M P X D s), fun a s =>
    ((restrict_word M a (wholeWord M P X D s)).trans (congrArg Word.reduce (whole_restrict M P X D a s))).symm⟩

private theorem render_post {Y Z : C.Obj} (f : C.Hom Y Z) : ((diagram P.domains).map f).thenMap (renderAt M P X D Z) =
    (renderAt M P X D Y).thenMap (postPoint M X (forward M f)) := by
  apply Simplicial.Map.ext
  intro n s
  let oldLeg := nameLast M (A := column M P s.1) s.2
  let tail := Word.nil (M := Column.marking M n) (Column.constant M n Z)
  let old := wholeWord M P X D s
  let next := forwardWord M n f
  let oldEnd := Word.cons (M := Column.marking M n) .forward oldLeg (Word.nil (M := Column.marking M n) (Column.constant M n Y))
  have fuse : Word.Step ((D.word s.1).append (oldEnd.append next))
      ((D.word s.1).append (.cons .forward (Column.thenDo oldLeg (Column.constantHom M n f)) tail)) :=
    (Word.Step.fuse (M := Column.marking M n) (direction := .forward) oldLeg (Column.constantHom M n f) tail).append_left (D.word s.1)
  have combines : Column.thenDo oldLeg (Column.constantHom M n f) = nameLast M (C.thenDo s.2 f) :=
    Column.hom_ext fun _ => C.assoc _ _ _
  change Word.reduce (wholeWord M P X D (((diagram P.domains).map f).apply s)) = _
  exact (congrArg (fun leg => Word.reduce ((D.word s.1).append (.cons .forward leg tail))) combines).symm.trans
    ((Word.reduce_eq_of_steps (.single fuse)).symm.trans
      ((congrArg Word.reduce (Word.append_assoc (D.word s.1) oldEnd next)).symm.trans
        (Word.reduce_append old next).symm))

/-- The exact represented raw-word renderer on any finite index
    prefix, followed by the original hammock's literal reduction. -/
def render : Transformation (diagram P.domains) (DerivedRoofEntrance.hammockDiagram M X) :=
  ⟨renderAt M P X D, render_post M P X D⟩

/-- Appending a moving forward column renders the same reduced
    hammock as the exact bar fusion to the previous prefix. -/
theorem render_forward : render M (extend M P .forward) X (extendDrawing M P X D .forward) =
    compose (MovingForward.fuse M P.domains) (render M P X D) := by
  apply transformation_ext
  intro Y
  apply Simplicial.Map.ext
  intro n s
  let left := D.word (s.1.comp (MovingForward.forget M P.domains))
  let new := edge M P .forward s.1
  let newWord := Word.cons (M := Column.marking M n) .forward new (Word.nil (M := Column.marking M n) _)
  let lastWord := Word.cons (M := Column.marking M n) .forward
    (nameLast M (A := column M (extend M P .forward) s.1) s.2) (Word.nil (M := Column.marking M n) (Column.constant M n Y))
  change Word.reduce ((left.append newWord).append lastWord) =
    Word.reduce (left.append (.cons .forward (nameLast M (A := column M P (s.1.comp (MovingForward.forget M P.domains)))
      (C.thenDo (s.1.obj (Fin.last n)).forward s.2)) (Word.nil (M := Column.marking M n) (Column.constant M n Y))))
  exact (congrArg Word.reduce (Word.append_assoc left newWord lastWord)).trans
    (MovingForward.reduce_fuse M P.domains P.marked s.1 left s.2)

/-- The literal identity-tail chart of a backward slot renders the
    same original reduced word as the previous prefix. -/
theorem render_backward_identity : compose (MarkedTail.includeIdentity M P.domains P.marked)
    (render M (extend M P .backward) X (extendDrawing M P X D .backward)) = render M P X D := by
  apply transformation_ext
  intro Y
  apply Simplicial.Map.ext
  intro n s
  let left := D.word s.1
  let backwardWord := Word.cons (M := Column.marking M n) .backward
    (Edge.identity (Column.marking M n) .backward (column M P s.1)) (Word.nil (M := Column.marking M n) (column M P s.1))
  let finalWord := Word.cons (M := Column.marking M n) .forward (nameLast M (A := column M P s.1) s.2)
    (Word.nil (M := Column.marking M n) (Column.constant M n Y))
  change Word.reduce ((left.append backwardWord).append finalWord) = Word.reduce (left.append finalWord)
  exact (congrArg Word.reduce (Word.append_assoc left backwardWord finalWord)).trans
    (Word.reduce_eq_of_steps (.single ((Word.Step.drop .backward finalWord).append_left left)))

/-- The renderer for a finite original sign list from a fixed start. -/
def renderSigned (signs : List Direction) : Transformation (diagram (signedIndex M X signs).domains)
    (DerivedRoofEntrance.hammockDiagram M X) := render M (signedIndex M X signs) X (signedDrawing M X signs)

end Render
end
end SyntacticCwF.Hammock.AlternatingColumnIndices
