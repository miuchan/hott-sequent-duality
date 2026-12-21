import SyntacticCwFHammockIdentitySubsets

namespace SyntacticCwF.Hammock.FixedShapes

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open IdentitySubsets (Padding preserveAll)

universe u

variable {C : SortCategory.{u,u}} {M : Marking C} {X Y : C.Obj} {k : Nat}
  {source : Fin k → Direction} {target : Fin (k+1) → Direction}

/-- Exact numbered readings for a new backward identity. The source vertex
at the insertion position is retained on both sides of the new edge. -/
structure UnitInsertionReads (first : Diagram M source X Y) (next : Diagram M target X Y) (slot : Fin (k+1)) where
  beforeVertex : ∀ j : Fin (k+1), j.val ≤ slot.val → first.vertex j = next.vertex j.castSucc
  afterVertex : ∀ j : Fin (k+1), slot.val ≤ j.val → first.vertex j = next.vertex j.succ
  beforeSign : ∀ j : Fin k, j.val < slot.val → source j = target j.castSucc
  afterSign : ∀ j : Fin k, slot.val ≤ j.val → source j = target j.succ
  beforeEdge : ∀ j : Fin k, j.val < slot.val → HEq (first.edge j) (next.edge j.castSucc)
  afterEdge : ∀ j : Fin k, slot.val ≤ j.val → HEq (first.edge j) (next.edge j.succ)
  unitSign : target slot = .backward
  unitEdge : HEq (Edge.identity M .backward (first.vertex slot)) (next.edge slot)

private def moveWordStart {A A' B : C.Obj} (same : A = A') (word : Word M A B) : Word M A' B :=
  same ▸ word

private def moveStart {A A' B : C.Obj} {sign : Fin k → Direction} (same : A = A')
    (diagram : Diagram M sign A B) : Diagram M sign A' B :=
  ⟨diagram.vertex, diagram.start.trans same, diagram.finish, diagram.edge⟩

private theorem toWord_moveStart {A A' B : C.Obj} {sign : Fin k → Direction} (same : A = A')
    (diagram : Diagram M sign A B) : toWord (moveStart same diagram) = moveWordStart same (toWord diagram) := by
  cases same
  rfl

private theorem allKept {A B : C.Obj} (word : Word M A B) : Padding (preserveAll (wordSigns word)) word word := by
  induction word with
  | nil A => exact .nil A
  | cons direction edge _ ih => exact .keep direction edge ih

private theorem padUnit {A B Z : C.Obj} {d : Direction} {small : Word M A Z} {whole : Word M B Z}
    {edge : Edge M d A B} {mask : IdentitySubsets.Layout} (direction : d = .backward) (middle : A = B)
    (identity : HEq (Edge.identity M .backward A) edge) (reads : Padding mask small (moveWordStart middle.symm whole)) :
    Padding ((.backward, true) :: mask) small (.cons d edge whole) := by
  cases direction
  cases middle
  cases eq_of_heq identity
  exact .unit .backward reads

private theorem keepFirst {A Z Z' B : C.Obj} {d d' : Direction} {small : Word M Z B} {whole : Word M Z' B}
    {first : Edge M d A Z} {next : Edge M d' A Z'} {mask : IdentitySubsets.Layout}
    (signs : d = d') (middle : Z = Z') (edge : HEq first next) (reads : Padding mask small (moveWordStart middle.symm whole)) :
    Padding ((d, false) :: mask) (.cons d first small) (.cons d' next whole) := by
  cases signs
  cases middle
  cases eq_of_heq edge
  exact .keep d first reads

private theorem sameWord {sign sign' : Fin k → Direction} {first : Diagram M sign X Y} {next : Diagram M sign' X Y}
    (signs : ∀ j, sign j = sign' j) (vertices : ∀ j, first.vertex j = next.vertex j)
    (edges : ∀ j, HEq (first.edge j) (next.edge j)) : toWord first = toWord next := by
  have equal := funext signs
  cases equal
  exact congrArg toWord (Diagram.ext (funext vertices) edges)

private theorem padding_at_zero (first : Diagram M source X Y) (next : Diagram M target X Y)
    (reads : UnitInsertionReads first next 0) :
    Padding ((.backward, true) :: preserveAll (List.ofFn source)) (toWord first) (toWord next) := by
  let middle := first.start.symm.trans (reads.afterVertex 0 (Nat.le_refl 0))
  have sameTail : toWord first = toWord (moveStart middle.symm (tail next)) :=
    sameWord (fun j => reads.afterSign j (Nat.zero_le _)) (fun j => reads.afterVertex j (Nat.zero_le _))
      (fun j => reads.afterEdge j (Nat.zero_le _))
  have kept : Padding (preserveAll (List.ofFn source)) (toWord first) (toWord (moveStart middle.symm (tail next))) :=
    (toWord_signs first) ▸ (sameTail ▸ allKept (toWord first))
  have moved := (congrArg (Padding (preserveAll (List.ofFn source)) (toWord first))
    (toWord_moveStart middle.symm (tail next))).mp kept
  have identityAtStart : HEq (Edge.identity M .backward X) (Edge.identity M .backward (first.vertex 0)) := by
    rw [first.start]
  rw [toWord_front_tail next]
  exact padUnit reads.unitSign middle (identityAtStart.trans (reads.unitEdge.trans (front_reads next).symm)) moved

/-- The original numbered arrays serialize to literal padding at the
specified position, with the prefix and suffix both retained in order. -/
theorem paddingOfInsertedSlot (first : Diagram M source X Y) (next : Diagram M target X Y)
    (slot : Fin (k+1)) (reads : UnitInsertionReads first next slot) :
    Padding (preserveAll ((List.ofFn source).take slot.val) ++ (.backward, true) :: preserveAll ((List.ofFn source).drop slot.val))
      (toWord first) (toWord next) := by
  induction k generalizing X Y with
  | zero =>
    have isZero : slot = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ slot.isLt))
    subst slot
    exact padding_at_zero first next reads
  | succ k ih =>
    cases slot using Fin.cases with
    | zero => exact padding_at_zero first next reads
    | succ prior =>
      have middle : (tail first).vertex 0 = (tail next).vertex 0 :=
        reads.beforeVertex (0 : Fin (k+1)).succ (Nat.succ_le_succ (Nat.zero_le _))
      let smaller := moveStart middle.symm (tail next)
      have smallerReads : UnitInsertionReads (tail first) smaller prior :=
        { beforeVertex := fun j before => reads.beforeVertex j.succ (Nat.succ_le_succ before)
          afterVertex := fun j after => reads.afterVertex j.succ (Nat.succ_le_succ after)
          beforeSign := fun j before => reads.beforeSign j.succ (Nat.succ_lt_succ before)
          afterSign := fun j after => reads.afterSign j.succ (Nat.succ_le_succ after)
          beforeEdge := fun j before => reads.beforeEdge j.succ (Nat.succ_lt_succ before)
          afterEdge := fun j after => reads.afterEdge j.succ (Nat.succ_le_succ after)
          unitSign := reads.unitSign
          unitEdge := reads.unitEdge }
      have inner := ih (tail first) smaller prior smallerReads
      let tailSigns := List.ofFn (fun j => source j.succ)
      let mask := preserveAll (tailSigns.take prior.val) ++ (.backward, true) :: preserveAll (tailSigns.drop prior.val)
      have moved := (congrArg (Padding mask (toWord (tail first))) (toWord_moveStart middle.symm (tail next))).mp inner
      rw [List.ofFn_succ, toWord_front_tail first, toWord_front_tail next]
      exact keepFirst (reads.beforeSign 0 (Nat.succ_pos _)) middle
        ((front_reads first).trans ((reads.beforeEdge 0 (Nat.succ_pos _)).trans (front_reads next).symm)) moved

/-- A different arithmetic expression for the chart length only renames its
numbered positions. -/
def retagLength {l : Nat} {sign : Fin l → Direction} (length : l = k) (diagram : Diagram M sign X Y) :
    Diagram M (fun j : Fin k => sign (j.cast length.symm)) X Y := by
  cases length
  exact diagram

theorem retagLength_toWord {l : Nat} {sign : Fin l → Direction} (length : l = k) (diagram : Diagram M sign X Y) :
    toWord (retagLength length diagram) = toWord diagram := by
  cases length
  rfl

theorem retagLength_signs {l : Nat} {sign : Fin l → Direction} (length : l = k) :
    List.ofFn (fun j : Fin k => sign (j.cast length.symm)) = List.ofFn sign := by
  cases length
  rfl

/-- These readings are stated on the original target diagram, even when its
edge count is written as a different arithmetic expression. -/
structure UnitInsertionReadsAtLength {l : Nat} {longSign : Fin l → Direction} (length : l = k+1)
    (first : Diagram M source X Y) (next : Diagram M longSign X Y) (slot : Fin (k+1)) where
  beforeVertex : ∀ j : Fin (k+1), j.val ≤ slot.val →
    first.vertex j = next.vertex (j.castSucc.cast (congrArg Nat.succ length.symm))
  afterVertex : ∀ j : Fin (k+1), slot.val ≤ j.val →
    first.vertex j = next.vertex (j.succ.cast (congrArg Nat.succ length.symm))
  beforeSign : ∀ j : Fin k, j.val < slot.val → source j = longSign (j.castSucc.cast length.symm)
  afterSign : ∀ j : Fin k, slot.val ≤ j.val → source j = longSign (j.succ.cast length.symm)
  beforeEdge : ∀ j : Fin k, j.val < slot.val → HEq (first.edge j) (next.edge (j.castSucc.cast length.symm))
  afterEdge : ∀ j : Fin k, slot.val ≤ j.val → HEq (first.edge j) (next.edge (j.succ.cast length.symm))
  unitSign : longSign (slot.cast length.symm) = .backward
  unitEdge : HEq (Edge.identity M .backward (first.vertex slot)) (next.edge (slot.cast length.symm))

theorem paddingOfInsertedSlotAtLength {l : Nat} {longSign : Fin l → Direction} (length : l = k+1)
    {first : Diagram M source X Y} {next : Diagram M longSign X Y} {slot : Fin (k+1)}
    (reads : UnitInsertionReadsAtLength length first next slot) :
    Padding (preserveAll ((List.ofFn source).take slot.val) ++ (.backward, true) :: preserveAll ((List.ofFn source).drop slot.val))
      (toWord first) (toWord next) := by
  cases length
  exact paddingOfInsertedSlot first next slot
    ⟨reads.beforeVertex, reads.afterVertex, reads.beforeSign, reads.afterSign,
      reads.beforeEdge, reads.afterEdge, reads.unitSign, reads.unitEdge⟩

end SyntacticCwF.Hammock.FixedShapes
