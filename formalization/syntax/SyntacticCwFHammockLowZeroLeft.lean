import SyntacticCwFHammockFixedShapes
import CubicalSignatureAdaptiveRoofRowImage

namespace SyntacticCwF.Hammock.LowCompression.ZeroLeft

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Functor Transformation)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves
open FixedShapes (Diagram Move Square)

universe u
namespace WithTail

variable {C : SortCategory.{u,u}} (M : Marking C) {l : Nat} (suffix : Fin l → Direction) {X Y : C.Obj}

local infixr:70 " ≫ " => C.thenDo

/-- The actual backward column followed by any finite signed tail. -/
def shortSigns : Fin (l+1) → Direction := Fin.cases .backward suffix

/-- Duplicate the first backward position and keep the signs of the tail. -/
def longSigns : Fin (l+2) → Direction := Fin.cases .backward (shortSigns suffix)

abbrev Short (X Y : C.Obj) := Diagram M (shortSigns suffix) X Y
abbrev Long (X Y : C.Obj) := Diagram M (longSigns suffix) X Y
abbrev shortCategory (X Y : C.Obj) := FixedShapes.category M (shortSigns suffix) X Y
abbrev longCategory (X Y : C.Obj) := FixedShapes.category M (longSigns suffix) X Y

private theorem idle {A B : C.Obj} {direction : Direction} (edge : Edge M direction A B) :
    Square M (C.id A) (C.id B) edge edge := by
  cases direction
  · exact (C.id_then _).trans (C.then_id _).symm
  · exact (C.id_then _).trans (C.then_id _).symm

private abbrev one {l : Nat} : Fin (l+2) := (0 : Fin (l+1)).succ
private abbrev firstEdgeAfter {l : Nat} : Fin (l+2) := (0 : Fin (l+1)).succ

private def insertIndex (l : Nat) : Fin (l+3) → Fin (l+2) :=
  fun j => Fin.cases 0 (fun i => Fin.cases one (fun h => h.succ) i) j

private def collapseIndex (l : Nat) : Fin (l+2) → Fin (l+3) :=
  fun j => Fin.cases 0 (fun i => i.succ.succ) j

/-- Duplicate the original first interior vertex and insert its
    marked backward identity. This is the zero-left DK insertion. -/
def insert (row : Short M suffix X Y) : Long M suffix X Y where
  vertex i := row.vertex (insertIndex l i)
  start := row.start
  finish := row.finish
  edge i := by
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => ?_) i) i
    · exact row.edge 0
    · exact Edge.identity M .backward (row.vertex one)
    · exact row.edge j.succ

/-- Collapse the two adjacent original backward arrows, using their
    marked composition. The entire forward suffix is untouched. -/
def collapse (row : Long M suffix X Y) : Short M suffix X Y where
  vertex i := row.vertex (collapseIndex l i)
  start := row.start
  finish := row.finish
  edge i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Edge.join M (direction := .backward) (row.edge 0) (row.edge firstEdgeAfter)
    · exact row.edge j.succ.succ

def insertMove {a b : Short M suffix X Y} (move : Move a b) : Move (insert M suffix a) (insert M suffix b) where
  value i := move.value (insertIndex l i)
  marked i := move.marked (insertIndex l i)
  start := move.start
  finish := move.finish
  squares i := by
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => ?_) i) i
    · exact move.squares 0
    · exact (C.then_id (move.value one)).trans (C.id_then (move.value one)).symm
    · exact move.squares j.succ

def collapseMove {a b : Long M suffix X Y} (move : Move a b) : Move (collapse M suffix a) (collapse M suffix b) where
  value i := move.value (collapseIndex l i)
  marked i := move.marked (collapseIndex l i)
  start := move.start
  finish := move.finish
  squares := by
    intro i
    refine Fin.cases ?_ (fun i => move.squares i.succ.succ) i
    let a0 := (a.edge 0).val
    let a1 := (a.edge firstEdgeAfter).val
    let b0 := (b.edge 0).val
    let b1 := (b.edge firstEdgeAfter).val
    let x := move.value 0
    let p := move.value firstEdgeAfter.castSucc
    let y := move.value firstEdgeAfter.succ
    change y ≫ b1 ≫ b0 = (a1 ≫ a0) ≫ x
    have low : y ≫ b1 = a1 ≫ p := move.squares firstEdgeAfter
    have high : p ≫ b0 = a0 ≫ x := move.squares 0
    exact (C.assoc y b1 b0).symm.trans
      ((congrArg (fun f => f ≫ b0) low).trans
        ((C.assoc a1 p b0).trans ((congrArg (C.thenDo a1) high).trans (C.assoc a1 a0 x).symm)))

def insertion : Functor (shortCategory M suffix X Y) (longCategory M suffix X Y) where
  obj := insert M suffix
  map := insertMove M suffix
  map_id _ := Move.ext fun i => Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) i
  map_comp _ _ := Move.ext fun i => Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) i

def compression : Functor (longCategory M suffix X Y) (shortCategory M suffix X Y) where
  obj := collapse M suffix
  map := collapseMove M suffix
  map_id _ := Move.ext fun i => Fin.cases rfl (fun _ => rfl) i
  map_comp _ _ := Move.ext fun i => Fin.cases rfl (fun _ => rfl) i

theorem collapse_insert (row : Short M suffix X Y) : collapse M suffix (insert M suffix row) = row := by
  refine Diagram.ext (first := collapse M suffix (insert M suffix row)) (next := row) ?_ ?_
  · funext i
    exact Fin.cases rfl (fun _ => rfl) i
  intro i
  refine Fin.cases ?_ (fun _ => HEq.rfl) i
  exact heq_of_eq (Edge.join_identity M (direction := .backward) (row.edge 0))

theorem insertion_compression :
    (insertion M suffix (X := X) (Y := Y)).comp (compression M suffix) = Nerve.identity (shortCategory M suffix X Y) := by
  refine Functor.ext_pointwise (first := (insertion M suffix).comp (compression M suffix))
    (next := Nerve.identity (shortCategory M suffix X Y)) (collapse_insert M suffix) ?_
  intro a b move
  exact Move.heq (collapse_insert M suffix a) (collapse_insert M suffix b) (fun i => Fin.cases HEq.rfl (fun _ => HEq.rfl) i)

/-- The only nonidentity component from the inserted collapsed row
    to the original row is its original second backward arrow. -/
def toOriginalAt (row : Long M suffix X Y) : Move (insert M suffix (collapse M suffix row)) row where
  value i := by
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => ?_) i) i
    · exact C.id (row.vertex 0)
    · exact (row.edge firstEdgeAfter).val
    · exact C.id (row.vertex j.succ.succ)
  marked i := by
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => ?_) i) i
    · exact M.identity _
    · exact (row.edge firstEdgeAfter).property
    · exact M.identity _
  start := by
    change HEq (C.id (row.vertex 0)) (C.id X)
    rw [row.start]
  finish := by
    change HEq (C.id (row.vertex (Fin.last (l+2)))) (C.id Y)
    rw [row.finish]
  squares := by
    intro i
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => ?_) i) i
    · exact (C.then_id _).symm
    · rfl
    · exact idle M (row.edge j.succ.succ)

/-- The strict natural comparison in the long zero-left shape. -/
def toOriginal :
    Transformation ((compression M suffix (X := X) (Y := Y)).comp (insertion M suffix)) (Nerve.identity (longCategory M suffix X Y)) where
  component := toOriginalAt M suffix
  natural move := Move.ext fun i =>
    Fin.cases ((C.then_id _).trans (C.id_then _).symm)
      (Fin.cases (move.squares firstEdgeAfter) (fun _ => (C.then_id _).trans (C.id_then _).symm)) i

/-- The actual all-degree simplicial homotopy for the zero-left
    case, whose other composite is strictly the identity. -/
def compressionHomotopy :=
  Nerve.transformationHomotopy (toOriginal M suffix (X := X) (Y := Y))

end WithTail

variable {C : SortCategory.{u,u}} (M : Marking C) (l : Nat) {X Y : C.Obj}

private abbrev forwardTail (l : Nat) : Fin l → Direction := fun _ => .forward

abbrev shortSigns (l : Nat) := WithTail.shortSigns (forwardTail l)
abbrev longSigns (l : Nat) := WithTail.longSigns (forwardTail l)
abbrev Short (X Y : C.Obj) := WithTail.Short M (forwardTail l) X Y
abbrev Long (X Y : C.Obj) := WithTail.Long M (forwardTail l) X Y
abbrev shortCategory (X Y : C.Obj) := WithTail.shortCategory M (forwardTail l) X Y
abbrev longCategory (X Y : C.Obj) := WithTail.longCategory M (forwardTail l) X Y

abbrev insert := WithTail.insert M (forwardTail l) (X := X) (Y := Y)
abbrev collapse := WithTail.collapse M (forwardTail l) (X := X) (Y := Y)
abbrev insertMove {a b : Short M l X Y} := WithTail.insertMove M (forwardTail l) (a := a) (b := b)
abbrev collapseMove {a b : Long M l X Y} := WithTail.collapseMove M (forwardTail l) (a := a) (b := b)
abbrev insertion := WithTail.insertion M (forwardTail l) (X := X) (Y := Y)
abbrev compression := WithTail.compression M (forwardTail l) (X := X) (Y := Y)
theorem collapse_insert (row : Short M l X Y) : collapse M l (insert M l row) = row :=
  WithTail.collapse_insert M (forwardTail l) row

theorem insertion_compression :
    (insertion M l (X := X) (Y := Y)).comp (compression M l) = Nerve.identity (shortCategory M l X Y) :=
  WithTail.insertion_compression M (forwardTail l)

abbrev toOriginalAt := WithTail.toOriginalAt M (forwardTail l) (X := X) (Y := Y)
abbrev toOriginal := WithTail.toOriginal M (forwardTail l) (X := X) (Y := Y)
abbrev compressionHomotopy := WithTail.compressionHomotopy M (forwardTail l) (X := X) (Y := Y)

end SyntacticCwF.Hammock.LowCompression.ZeroLeft
