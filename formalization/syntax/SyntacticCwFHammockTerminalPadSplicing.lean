import SyntacticCwFHammockFixedShapeTail
import SyntacticCwFHammockMovingEndpointTail

namespace SyntacticCwF.Hammock.TerminalPadSplicing

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Functor)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves

universe u

variable {C : SortCategory.{u,u}} (M : Marking C) {p n : Nat}
  (head : Fin (p+1) → Direction) (tail : Fin n → Direction) (X Y terminal : C.Obj)

abbrev width (p : Nat) := p+1

def paddedSigns (head : Fin (p+1) → Direction) : Fin (p+2) → Direction := Fin.lastCases .forward head

def signs (head : Fin (p+1) → Direction) (tail : Fin n → Direction) : Fin ((p+1)+n) → Direction :=
  Fin.addCases head tail

abbrev leadV (i : Fin (p+2)) : Fin (((p+1)+n)+1) :=
  ⟨i.val, by have h := i.isLt; omega⟩

abbrev tailV (i : Fin (n+1)) : Fin (((p+1)+n)+1) := i.natAdd (p+1)

abbrev Lead := FixedShapes.Diagram M (paddedSigns head) X terminal
abbrev Tail := FixedShapeTail.Diagram M tail Y
abbrev Full := FixedShapes.Diagram M (signs head tail) X Y

/-- The old moving vertex immediately before its unique terminal pad. -/
def penultimate : Functor (FixedShapes.category M (paddedSigns head) X terminal) C :=
  FixedShapes.vertexFunctor M (paddedSigns head) X terminal (Fin.last (p+1)).castSucc

abbrev Joined := MovingEndpointTail.category (penultimate M head X terminal) (FixedShapeTail.start M tail Y)

private theorem terminalEq {v v' : C.Obj} (same : v = v') : HEq (C.id v) (C.id v') := by
  cases same
  rfl

private def edgeCast {d e : Direction} {A B A' B' : C.Obj}
    (sign : d = e) (left : A = A') (right : B = B') (edge : Edge M d A B) : Edge M e A' B' := by
  cases sign
  cases left
  cases right
  exact edge

private theorem edgeCast_heq {d e : Direction} {A B A' B' : C.Obj}
    (sign : d = e) (left : A = A') (right : B = B') (edge : Edge M d A B) :
    HEq (edgeCast M sign left right edge) edge := by
  cases sign
  cases left
  cases right
  rfl

variable (nameTerminal : ∀ A : C.Obj, C.Hom A terminal)

def leadVertex (full : Full M head tail X Y) : Fin (p+3) → C.Obj :=
  Fin.lastCases terminal (fun i => full.vertex (leadV (n := n) i))

@[simp] theorem leadVertex_old (full : Full M head tail X Y) (i : Fin (p+2)) :
    leadVertex M head tail X Y terminal full i.castSucc = full.vertex (leadV (n := n) i) :=
  Fin.lastCases_castSucc i

@[simp] private theorem leadVertex_end (full : Full M head tail X Y) :
    leadVertex M head tail X Y terminal full (Fin.last (p+2)) = terminal := Fin.lastCases_last

private theorem readHeadSign (i : Fin (p+1)) : signs head tail (i.castAdd n) = paddedSigns head i.castSucc :=
  (Fin.addCases_left i).trans (show paddedSigns head i.castSucc = head i from Fin.lastCases_castSucc i).symm

private theorem readTailSign (i : Fin n) : signs head tail (i.natAdd (p+1)) = tail i := Fin.addCases_right i

def splitLead (nameTerminal : ∀ A : C.Obj, C.Hom A terminal) (full : Full M head tail X Y) : Lead M head X terminal where
  vertex := leadVertex M head tail X Y terminal full
  start := (leadVertex_old M head tail X Y terminal full 0).trans full.start
  finish := leadVertex_end M head tail X Y terminal full
  edge := by
    refine Fin.lastCases ?_ (fun i => ?_)
    · exact edgeCast M (show paddedSigns head (Fin.last (p+1)) = Direction.forward from Fin.lastCases_last).symm
        rfl (leadVertex_end M head tail X Y terminal full).symm
        (nameTerminal (leadVertex M head tail X Y terminal full (Fin.last (p+1)).castSucc))
    · exact edgeCast M (readHeadSign head tail i)
        (leadVertex_old M head tail X Y terminal full i.castSucc).symm
        (leadVertex_old M head tail X Y terminal full i.succ).symm
        (full.edge (i.castAdd n))

def splitTail (full : Full M head tail X Y) : Tail M tail Y where
  vertex i := full.vertex (tailV (p := p) i)
  finish := full.finish
  edge i := edgeCast M (readTailSign head tail i) rfl rfl (full.edge (i.natAdd (p+1)))

def splitObject (full : Full M head tail X Y) : (Joined M head tail X Y terminal).Obj :=
  ⟨splitLead M head tail X Y terminal nameTerminal full, splitTail M head tail X Y full,
    (leadVertex_old M head tail X Y terminal full (Fin.last (p+1))).symm⟩

def spliceVertex (joined : (Joined M head tail X Y terminal).Obj) : Fin (((p+1)+n)+1) → C.Obj :=
  Fin.addCases (m := p+1) (n := n+1) (fun i => joined.old.vertex i.castSucc.castSucc) joined.tail.vertex

private theorem splice_right_aux (joined : (Joined M head tail X Y terminal).Obj) :
    spliceVertex M head tail X Y terminal joined (tailV (p := p) (0 : Fin (n+1))) = joined.tail.vertex 0 :=
  Fin.addCases_right (0 : Fin (n+1))

@[simp] theorem splice_left (joined : (Joined M head tail X Y terminal).Obj) (i : Fin (p+2)) :
    spliceVertex M head tail X Y terminal joined (leadV (n := n) i) = joined.old.vertex i.castSucc := by
  refine Fin.lastCases ?_ (fun index => ?_) i
  · exact (splice_right_aux M head tail X Y terminal joined).trans joined.joint
  · exact Fin.addCases_left index

@[simp] theorem splice_right (joined : (Joined M head tail X Y terminal).Obj) (i : Fin (n+1)) :
    spliceVertex M head tail X Y terminal joined (tailV (p := p) i) = joined.tail.vertex i :=
  Fin.addCases_right i

def spliceObject (joined : (Joined M head tail X Y terminal).Obj) : Full M head tail X Y where
  vertex := spliceVertex M head tail X Y terminal joined
  start := (splice_left M head tail X Y terminal joined 0).trans joined.old.start
  finish := (splice_right M head tail X Y terminal joined (Fin.last n)).trans joined.tail.finish
  edge := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_)
    · exact edgeCast M (readHeadSign head tail i).symm
        (splice_left M head tail X Y terminal joined i.castSucc).symm
        (splice_left M head tail X Y terminal joined i.succ).symm
        (joined.old.edge i.castSucc)
    · exact edgeCast M (readTailSign head tail i).symm
        (splice_right M head tail X Y terminal joined i.castSucc).symm
        (splice_right M head tail X Y terminal joined i.succ).symm
        (joined.tail.edge i)

theorem splitLead_edge (full : Full M head tail X Y) (i : Fin (p+1)) :
    HEq ((splitLead M head tail X Y terminal nameTerminal full).edge i.castSucc) (full.edge (i.castAdd n)) := by
  simp only [splitLead, Fin.lastCases_castSucc]
  exact edgeCast_heq _ _ _ _ _

theorem splitTail_edge (full : Full M head tail X Y) (i : Fin n) :
    HEq ((splitTail M head tail X Y full).edge i) (full.edge (i.natAdd (p+1))) :=
  edgeCast_heq M (readTailSign head tail i) rfl rfl (full.edge (i.natAdd (p+1)))

theorem splice_left_edge (joined : (Joined M head tail X Y terminal).Obj) (i : Fin (p+1)) :
    HEq ((spliceObject M head tail X Y terminal joined).edge (i.castAdd n)) (joined.old.edge i.castSucc) := by
  simp only [spliceObject, Fin.addCases_left]
  exact edgeCast_heq _ _ _ _ _

theorem splice_right_edge (joined : (Joined M head tail X Y terminal).Obj) (i : Fin n) :
    HEq ((spliceObject M head tail X Y terminal joined).edge (i.natAdd (p+1))) (joined.tail.edge i) := by
  simp only [spliceObject, Fin.addCases_right]
  exact edgeCast_heq _ _ _ _ _

private def arrowCast {A B A' B' : C.Obj} (first : A = A') (next : B = B') (arrow : C.Hom A B) :
    C.Hom A' B' := by
  cases first
  cases next
  exact arrow

private theorem arrowCast_heq {A B A' B' : C.Obj} (first : A = A') (next : B = B') (arrow : C.Hom A B) :
    HEq (arrowCast first next arrow) arrow := by
  cases first
  cases next
  rfl

private theorem markedOfHEq {A B A' B' : C.Obj} (first : A = A') (next : B = B')
    {a : C.Hom A B} {b : C.Hom A' B'} (same : HEq a b) (marked : M.weak b) : M.weak a := by
  cases first
  cases next
  cases eq_of_heq same
  exact marked

private theorem squareOfHEq {A B E F A' B' E' F' : C.Obj} {d e : Direction}
    (sign : d = e) (a : A = A') (b : B = B') (c : E = E') (f : F = F')
    {first : Edge M d A B} {next : Edge M d E F}
    {first' : Edge M e A' B'} {next' : Edge M e E' F'}
    {left : C.Hom A E} {right : C.Hom B F} {left' : C.Hom A' E'} {right' : C.Hom B' F'}
    (leftEq : HEq left left') (rightEq : HEq right right') (firstEq : HEq first first') (nextEq : HEq next next')
    (square : FixedShapes.Square M left' right' first' next') :
    FixedShapes.Square M left right first next := by
  cases sign
  cases a
  cases b
  cases c
  cases f
  cases eq_of_heq leftEq
  cases eq_of_heq rightEq
  cases eq_of_heq firstEq
  cases eq_of_heq nextEq
  exact square

private def leadMove {first next : Full M head tail X Y} (move : FixedShapes.Move first next) (i : Fin (p+3)) :
    C.Hom (leadVertex M head tail X Y terminal first i) (leadVertex M head tail X Y terminal next i) :=
  Fin.lastCases
    (arrowCast (leadVertex_end M head tail X Y terminal first).symm
      (leadVertex_end M head tail X Y terminal next).symm (C.id terminal))
    (fun j => arrowCast (leadVertex_old M head tail X Y terminal first j).symm
      (leadVertex_old M head tail X Y terminal next j).symm (move.value (leadV (n := n) j))) i

theorem leadMove_old {first next : Full M head tail X Y} (move : FixedShapes.Move first next) (j : Fin (p+2)) :
    HEq (leadMove M head tail X Y terminal move j.castSucc) (move.value (leadV (n := n) j)) := by
  simp only [leadMove, Fin.lastCases_castSucc]
  exact arrowCast_heq _ _ _

private theorem leadMove_end {first next : Full M head tail X Y} (move : FixedShapes.Move first next) :
    HEq (leadMove M head tail X Y terminal move (Fin.last (p+2))) (C.id terminal) := by
  simp only [leadMove, Fin.lastCases_last]
  exact arrowCast_heq _ _ _

variable (uniqueTerminal : ∀ {A : C.Obj} (f g : C.Hom A terminal), f = g)

private theorem terminalSquare (uniqueTerminal : ∀ {A : C.Obj} (f g : C.Hom A terminal), f = g) {A B H K : C.Obj} (a : B = terminal) (b : K = terminal)
    (first : Edge M .forward A B) (next : Edge M .forward H K) (left : C.Hom A H) (right : C.Hom B K) :
    FixedShapes.Square M left right first next := by
  cases a
  cases b
  exact uniqueTerminal _ _

private def splitLeadMove (uniqueTerminal : ∀ {A : C.Obj} (f g : C.Hom A terminal), f = g) {first next : Full M head tail X Y} (move : FixedShapes.Move first next) :
    FixedShapes.Move (splitLead M head tail X Y terminal nameTerminal first)
      (splitLead M head tail X Y terminal nameTerminal next) where
  value := leadMove M head tail X Y terminal move
  marked i := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact markedOfHEq M (leadVertex_end M head tail X Y terminal first)
        (leadVertex_end M head tail X Y terminal next) (leadMove_end M head tail X Y terminal move)
        (M.identity terminal)
    · exact markedOfHEq M (leadVertex_old M head tail X Y terminal first j)
        (leadVertex_old M head tail X Y terminal next j) (leadMove_old M head tail X Y terminal move j)
        (move.marked (leadV (n := n) j))
  start := (leadMove_old M head tail X Y terminal move 0).trans move.start
  finish := leadMove_end M head tail X Y terminal move
  squares := by
    refine Fin.lastCases ?_ (fun j => ?_)
    · have direction : paddedSigns head (Fin.last (p+1)) = .forward := Fin.lastCases_last
      let oldEdge := (splitLead M head tail X Y terminal nameTerminal first).edge (Fin.last (p+1))
      let nextEdge := (splitLead M head tail X Y terminal nameTerminal next).edge (Fin.last (p+1))
      exact squareOfHEq M direction rfl rfl rfl rfl HEq.rfl HEq.rfl
        (edgeCast_heq M direction rfl rfl oldEdge).symm
        (edgeCast_heq M direction rfl rfl nextEdge).symm
        (terminalSquare M terminal uniqueTerminal (leadVertex_end M head tail X Y terminal first)
          (leadVertex_end M head tail X Y terminal next) _ _ _ _)
    · exact squareOfHEq M (readHeadSign head tail j).symm
        (leadVertex_old M head tail X Y terminal first j.castSucc)
        (leadVertex_old M head tail X Y terminal first j.succ)
        (leadVertex_old M head tail X Y terminal next j.castSucc)
        (leadVertex_old M head tail X Y terminal next j.succ)
        (leadMove_old M head tail X Y terminal move j.castSucc)
        (leadMove_old M head tail X Y terminal move j.succ)
        (splitLead_edge M head tail X Y terminal nameTerminal first j)
        (splitLead_edge M head tail X Y terminal nameTerminal next j) (move.squares (j.castAdd n))

private def splitTailMove {first next : Full M head tail X Y} (move : FixedShapes.Move first next) :
    FixedShapeTail.Move (splitTail M head tail X Y first) (splitTail M head tail X Y next) where
  value i := move.value (tailV (p := p) i)
  marked i := move.marked (tailV (p := p) i)
  finish := move.finish
  squares i := squareOfHEq M (readTailSign head tail i).symm rfl rfl rfl rfl
    HEq.rfl HEq.rfl (splitTail_edge M head tail X Y first i) (splitTail_edge M head tail X Y next i)
    (move.squares (i.natAdd (p+1)))

def splitMove (uniqueTerminal : ∀ {A : C.Obj} (f g : C.Hom A terminal), f = g) {first next : Full M head tail X Y} (move : FixedShapes.Move first next) :
    MovingEndpointTail.Move (splitObject M head tail X Y terminal nameTerminal first)
      (splitObject M head tail X Y terminal nameTerminal next) :=
  ⟨splitLeadMove M head tail X Y terminal nameTerminal uniqueTerminal move,
    splitTailMove M head tail X Y move,
    (leadMove_old M head tail X Y terminal move (Fin.last (p+1))).symm⟩

private def spliceMoveValue {first next : (Joined M head tail X Y terminal).Obj}
    (move : MovingEndpointTail.Move first next) (i : Fin (((p+1)+n)+1)) :
    C.Hom (spliceVertex M head tail X Y terminal first i) (spliceVertex M head tail X Y terminal next i) :=
  Fin.addCases (m := p+1) (n := n+1)
    (fun j => arrowCast (by simp only [spliceVertex, Fin.addCases_left])
      (by simp only [spliceVertex, Fin.addCases_left]) (move.old.value j.castSucc.castSucc))
    (fun j => arrowCast (splice_right M head tail X Y terminal first j).symm
      (splice_right M head tail X Y terminal next j).symm (move.tail.value j)) i

theorem spliceValue_right {first next : (Joined M head tail X Y terminal).Obj}
    (move : MovingEndpointTail.Move first next) (j : Fin (n+1)) :
    HEq (spliceMoveValue M head tail X Y terminal move (tailV (p := p) j)) (move.tail.value j) := by
  simp only [spliceMoveValue, Fin.addCases_right]
  exact arrowCast_heq _ _ _

theorem spliceValue_left {first next : (Joined M head tail X Y terminal).Obj}
    (move : MovingEndpointTail.Move first next) (j : Fin (p+2)) :
    HEq (spliceMoveValue M head tail X Y terminal move (leadV (n := n) j)) (move.old.value j.castSucc) := by
  refine Fin.lastCases ?_ (fun i => ?_) j
  · exact (spliceValue_right M head tail X Y terminal move 0).trans move.joint
  · change HEq (spliceMoveValue M head tail X Y terminal move (i.castAdd (n+1))) _
    simp only [spliceMoveValue, Fin.addCases_left]
    exact arrowCast_heq _ _ _

def spliceMove {first next : (Joined M head tail X Y terminal).Obj}
    (move : MovingEndpointTail.Move first next) :
    FixedShapes.Move (spliceObject M head tail X Y terminal first) (spliceObject M head tail X Y terminal next) where
  value := spliceMoveValue M head tail X Y terminal move
  marked := by
    refine Fin.addCases (m := p+1) (n := n+1) (fun i => ?_) (fun i => ?_)
    · exact markedOfHEq M (splice_left M head tail X Y terminal first i.castSucc)
        (splice_left M head tail X Y terminal next i.castSucc)
        (spliceValue_left M head tail X Y terminal move i.castSucc) (move.old.marked _)
    · exact markedOfHEq M (splice_right M head tail X Y terminal first i)
        (splice_right M head tail X Y terminal next i)
        (spliceValue_right M head tail X Y terminal move i) (move.tail.marked i)
  start := (spliceValue_left M head tail X Y terminal move 0).trans move.old.start
  finish := (spliceValue_right M head tail X Y terminal move (Fin.last n)).trans move.tail.finish
  squares := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_)
    · exact squareOfHEq M (readHeadSign head tail i)
        (splice_left M head tail X Y terminal first i.castSucc)
        (splice_left M head tail X Y terminal first i.succ)
        (splice_left M head tail X Y terminal next i.castSucc)
        (splice_left M head tail X Y terminal next i.succ)
        (spliceValue_left M head tail X Y terminal move i.castSucc)
        (spliceValue_left M head tail X Y terminal move i.succ)
        (splice_left_edge M head tail X Y terminal first i)
        (splice_left_edge M head tail X Y terminal next i) (move.old.squares i.castSucc)
    · exact squareOfHEq M (readTailSign head tail i)
        (splice_right M head tail X Y terminal first i.castSucc)
        (splice_right M head tail X Y terminal first i.succ)
        (splice_right M head tail X Y terminal next i.castSucc)
        (splice_right M head tail X Y terminal next i.succ)
        (spliceValue_right M head tail X Y terminal move i.castSucc)
        (spliceValue_right M head tail X Y terminal move i.succ)
        (splice_right_edge M head tail X Y terminal first i)
        (splice_right_edge M head tail X Y terminal next i) (move.tail.squares i)

private theorem comp_heq {A B D A' B' D' : C.Obj} (a : A = A') (b : B = B') (d : D = D')
    {f : C.Hom A B} {g : C.Hom B D} {f' : C.Hom A' B'} {g' : C.Hom B' D'}
    (first : HEq f f') (next : HEq g g') :
    HEq (C.thenDo f g) (C.thenDo f' g') := by
  cases a
  cases b
  cases d
  cases eq_of_heq first
  cases eq_of_heq next
  rfl

/-- Drop only the terminal padding, and splice the exact two
    original ladders through their shared moving vertex. -/
def splice :
    Functor (Joined M head tail X Y terminal) (FixedShapes.category M (signs head tail) X Y) where
  obj := spliceObject M head tail X Y terminal
  map := spliceMove M head tail X Y terminal
  map_id point := by
    apply FixedShapes.Move.ext
    refine Fin.addCases (m := p+1) (n := n+1) (fun i => ?_) (fun i => ?_)
    · exact eq_of_heq ((spliceValue_left M head tail X Y terminal (MovingEndpointTail.Move.identity point) i.castSucc).trans
        (terminalEq (splice_left M head tail X Y terminal point i.castSucc).symm))
    · exact eq_of_heq ((spliceValue_right M head tail X Y terminal (MovingEndpointTail.Move.identity point) i).trans
        (terminalEq (splice_right M head tail X Y terminal point i).symm))
  map_comp {first next last} f g := by
    apply FixedShapes.Move.ext
    refine Fin.addCases (m := p+1) (n := n+1) (fun i => ?_) (fun i => ?_)
    · exact eq_of_heq ((spliceValue_left M head tail X Y terminal (MovingEndpointTail.Move.thenDo f g) i.castSucc).trans
        (comp_heq (splice_left M head tail X Y terminal first i.castSucc).symm
          (splice_left M head tail X Y terminal next i.castSucc).symm
          (splice_left M head tail X Y terminal last i.castSucc).symm
          (spliceValue_left M head tail X Y terminal f i.castSucc).symm
          (spliceValue_left M head tail X Y terminal g i.castSucc).symm))
    · exact eq_of_heq ((spliceValue_right M head tail X Y terminal (MovingEndpointTail.Move.thenDo f g) i).trans
        (comp_heq (splice_right M head tail X Y terminal first i).symm
          (splice_right M head tail X Y terminal next i).symm
          (splice_right M head tail X Y terminal last i).symm
          (spliceValue_right M head tail X Y terminal f i).symm
          (spliceValue_right M head tail X Y terminal g i).symm))

/-- Split the original word at the chosen junction. The only new
    column is the unique forward arrow to the chosen terminal object. -/
def split (nameTerminal : ∀ A : C.Obj, C.Hom A terminal)
    (uniqueTerminal : ∀ {A : C.Obj} (f g : C.Hom A terminal), f = g) :
    Functor (FixedShapes.category M (signs head tail) X Y) (Joined M head tail X Y terminal) where
  obj := splitObject M head tail X Y terminal nameTerminal
  map := splitMove M head tail X Y terminal nameTerminal uniqueTerminal
  map_id point := by
    apply MovingEndpointTail.Move.ext
    · apply FixedShapes.Move.ext
      refine Fin.lastCases ?_ (fun i => ?_)
      · exact eq_of_heq ((leadMove_end M head tail X Y terminal _).trans
          (terminalEq (leadVertex_end M head tail X Y terminal point).symm))
      · exact eq_of_heq ((leadMove_old M head tail X Y terminal _ i).trans
          (terminalEq (leadVertex_old M head tail X Y terminal point i).symm))
    · apply FixedShapeTail.Move.ext
      intro i
      rfl
  map_comp {first next last} f g := by
    apply MovingEndpointTail.Move.ext
    · apply FixedShapes.Move.ext
      refine Fin.lastCases ?_ (fun i => ?_)
      · exact eq_of_heq ((leadMove_end M head tail X Y terminal _).trans
          ((heq_of_eq (C.id_then (C.id terminal))).symm.trans
            (comp_heq (leadVertex_end M head tail X Y terminal first).symm
              (leadVertex_end M head tail X Y terminal next).symm
              (leadVertex_end M head tail X Y terminal last).symm
              (leadMove_end M head tail X Y terminal f).symm (leadMove_end M head tail X Y terminal g).symm)))
      · exact eq_of_heq ((leadMove_old M head tail X Y terminal _ i).trans
          (comp_heq (leadVertex_old M head tail X Y terminal first i).symm
            (leadVertex_old M head tail X Y terminal next i).symm
            (leadVertex_old M head tail X Y terminal last i).symm
            (leadMove_old M head tail X Y terminal f i).symm (leadMove_old M head tail X Y terminal g i).symm))
    · apply FixedShapeTail.Move.ext
      intro i
      rfl

private theorem splice_split_object (full : Full M head tail X Y) :
    spliceObject M head tail X Y terminal (splitObject M head tail X Y terminal nameTerminal full) = full := by
  apply FixedShapes.Diagram.ext
  · funext i
    refine Fin.addCases (m := p+1) (n := n+1) (fun j => ?_) (fun j => ?_) i
    · exact (splice_left M head tail X Y terminal _ j.castSucc).trans
        (leadVertex_old M head tail X Y terminal full j.castSucc)
    · exact splice_right M head tail X Y terminal _ j
  · refine Fin.addCases (fun i => ?_) (fun i => ?_)
    · exact (splice_left_edge M head tail X Y terminal _ i).trans
        (splitLead_edge M head tail X Y terminal nameTerminal full i)
    · exact (splice_right_edge M head tail X Y terminal _ i).trans
        (splitTail_edge M head tail X Y full i)

private theorem tailExt {first next : Tail M tail Y} (vertices : first.vertex = next.vertex)
    (edges : ∀ i, HEq (first.edge i) (next.edge i)) : first = next := by
  cases first
  cases next
  cases vertices
  cases funext (fun i => eq_of_heq (edges i))
  rfl

private theorem joinedExt {first next : (Joined M head tail X Y terminal).Obj}
    (old : first.old = next.old) (suffix : first.tail = next.tail) : first = next := by
  cases first
  cases next
  cases old
  cases suffix
  rfl

private theorem forwardTerminalHEq (uniqueTerminal : ∀ {A : C.Obj} (f g : C.Hom A terminal), f = g)
    {A B A' B' : C.Obj} {d : Direction} (dEq : d = .forward) (a : A = A')
    (b : B = terminal) (b' : B' = terminal) (f : Edge M d A B) (g : Edge M d A' B') : HEq f g := by
  cases dEq
  cases a
  cases b
  cases b'
  exact heq_of_eq (uniqueTerminal f g)

private theorem split_splice_object
    (uniqueTerminal : ∀ {A : C.Obj} (f g : C.Hom A terminal), f = g)
    (joined : (Joined M head tail X Y terminal).Obj) :
    splitObject M head tail X Y terminal nameTerminal (spliceObject M head tail X Y terminal joined) = joined := by
  let full := spliceObject M head tail X Y terminal joined
  apply joinedExt M head tail X Y terminal
  · apply FixedShapes.Diagram.ext
    · funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · exact (leadVertex_end M head tail X Y terminal full).trans joined.old.finish.symm
      · exact (leadVertex_old M head tail X Y terminal full j).trans (splice_left M head tail X Y terminal joined j)
    · refine Fin.lastCases ?_ (fun i => ?_)
      · exact forwardTerminalHEq M terminal uniqueTerminal Fin.lastCases_last
          ((leadVertex_old M head tail X Y terminal full (Fin.last (p+1))).trans
            (splice_left M head tail X Y terminal joined (Fin.last (p+1))))
          (leadVertex_end M head tail X Y terminal full) joined.old.finish _ _
      · exact (splitLead_edge M head tail X Y terminal nameTerminal full i).trans
          (splice_left_edge M head tail X Y terminal joined i)
  · apply tailExt M tail Y
    · funext i
      exact splice_right M head tail X Y terminal joined i
    · intro i
      exact (splitTail_edge M head tail X Y full i).trans (splice_right_edge M head tail X Y terminal joined i)

theorem split_splice :
    (split M head tail X Y terminal nameTerminal uniqueTerminal).comp (splice M head tail X Y terminal) =
      Nerve.identity (FixedShapes.category M (signs head tail) X Y) := by
  apply Functor.ext_pointwise (splice_split_object M head tail X Y terminal nameTerminal)
  intro first next move
  apply FixedShapes.Move.heq (splice_split_object M head tail X Y terminal nameTerminal first)
    (splice_split_object M head tail X Y terminal nameTerminal next)
  refine Fin.addCases (m := p+1) (n := n+1) (fun i => ?_) (fun i => ?_)
  · exact (spliceValue_left M head tail X Y terminal _ i.castSucc).trans
      (leadMove_old M head tail X Y terminal move i.castSucc)
  · exact spliceValue_right M head tail X Y terminal _ i

private theorem joinedMoveHEq {first next first' next' : (Joined M head tail X Y terminal).Obj}
    {a : MovingEndpointTail.Move first next} {b : MovingEndpointTail.Move first' next'}
    (atStart : first = first') (atEnd : next = next')
    (old : ∀ i, HEq (a.old.value i) (b.old.value i))
    (suffix : ∀ i, HEq (a.tail.value i) (b.tail.value i)) : HEq a b := by
  cases atStart
  cases atEnd
  exact heq_of_eq (MovingEndpointTail.Move.ext (FixedShapes.Move.ext (fun i => eq_of_heq (old i)))
    (FixedShapeTail.Move.ext (fun i => eq_of_heq (suffix i))))

theorem splice_split :
    (splice M head tail X Y terminal).comp (split M head tail X Y terminal nameTerminal uniqueTerminal) =
      Nerve.identity (Joined M head tail X Y terminal) := by
  apply Functor.ext_pointwise (split_splice_object M head tail X Y terminal nameTerminal uniqueTerminal)
  intro first next move
  apply joinedMoveHEq M head tail X Y terminal
    (split_splice_object M head tail X Y terminal nameTerminal uniqueTerminal first)
    (split_splice_object M head tail X Y terminal nameTerminal uniqueTerminal next)
  · refine Fin.lastCases ?_ (fun i => ?_)
    · exact (leadMove_end M head tail X Y terminal _).trans move.old.finish.symm
    · exact (leadMove_old M head tail X Y terminal _ i).trans (spliceValue_left M head tail X Y terminal move i)
  · intro i
    exact spliceValue_right M head tail X Y terminal move i

end SyntacticCwF.Hammock.TerminalPadSplicing
