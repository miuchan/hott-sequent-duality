import SyntacticCwFHammockUnpaddedLowCharts
import SyntacticCwFHammockDistinguishedNumberedInsertion

namespace SyntacticCwF.Hammock.LowCompression.UnpaddedCharts

open SyntacticCwF.Hammock
open SyntacticCwF.Hammock.TerminalPadSplicing (leadV tailV)
open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Functor Inverse)
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial Realization)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves

private theorem ofFn_constant {D : Type} (value : D) (n : Nat) :
    List.ofFn (fun _ : Fin n => value) = List.replicate n value := by
  induction n with
  | zero => rfl
  | succ n ih => exact List.ofFn_succ.trans (congrArg (List.cons value) ih)

private theorem splicedSigns {p n : Nat} (head : Fin (p+1) → Direction) (tail : Fin n → Direction) :
    List.ofFn (TerminalPadSplicing.signs head tail) = List.ofFn head ++ List.ofFn tail := by
  rw [List.ofFn_add]
  have headRead (i : Fin (p+1)) : TerminalPadSplicing.signs head tail (i.castAdd n) = head i :=
    Fin.addCases_left i
  have tailRead (i : Fin n) : TerminalPadSplicing.signs head tail (i.natAdd (p+1)) = tail i :=
    Fin.addCases_right i
  exact (congrArg (· ++ _) (congrArg List.ofFn (funext headRead))).trans
    (congrArg (_ ++ ·) (congrArg List.ofFn (funext tailRead)))

private theorem shortHead_word (k : Nat) :
    List.ofFn (shortHead k) = .backward :: List.replicate (k+1) .forward := by
  rw [List.ofFn_succ]
  exact congrArg (List.cons .backward) (ofFn_constant Direction.forward (k+1))

private theorem longHead_initial (k : Nat) (i : Fin (k+2)) :
    longHead k i.castSucc = shortHead k i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact (LongLayout.signs_backward _).mpr (.inl rfl)
  · have notBack : longHead k j.succ.castSucc ≠ .backward := by
      intro reads
      have alternatives := (LongLayout.signs_backward (k := k) (l := 1) _).mp reads
      change j.val+1 = 0 ∨ j.val+1 = k+2 at alternatives
      have bounded := j.isLt
      omega
    change longHead k j.succ.castSucc = .forward
    cases reads : longHead k j.succ.castSucc with
    | forward => rfl
    | backward => exact (notBack reads).elim

private theorem longHead_word (k : Nat) :
    List.ofFn (longHead k) = .backward :: (List.replicate (k+1) .forward ++ [.backward]) := by
  rw [List.ofFn_succ_last]
  have initial : (fun i : Fin (k+2) => longHead k i.castSucc) = shortHead k :=
    funext (longHead_initial k)
  rw [initial, shortHead_word]
  have last : longHead k (Fin.last (k+2)) = .backward :=
    (LongLayout.signs_backward _).mpr (.inr rfl)
  simp only [last, List.cons_append]

/-- The unpadded short chart has the original forward prefix and every
    sign of the supplied continuation. -/
theorem shortSigns_word (k : Nat) {n : Nat} (suffix : Fin n → Direction) :
    List.ofFn (TerminalPadSplicing.signs (shortHead k) suffix) =
      .backward :: (List.replicate (k+1) .forward ++ List.ofFn suffix) := by
  simp only [splicedSigns, shortHead_word, List.cons_append]

/-- The additional backward sign lies immediately before the original
    continuation. The terminal padding contributes no sign. -/
theorem longSigns_word (k : Nat) {n : Nat} (suffix : Fin n → Direction) :
    List.ofFn (TerminalPadSplicing.signs (longHead k) suffix) =
      .backward :: (List.replicate (k+1) .forward ++ .backward :: List.ofFn suffix) := by
  simp only [splicedSigns, longHead_word, List.cons_append, List.append_assoc, List.nil_append]

universe u v w

variable {C : SortCategory.{u,u}} (M : Marking C) (unit : C.Obj)
variable (terminalName : ∀ A : C.Obj, C.Hom A unit)
variable (terminalUnique : ∀ {A : C.Obj} (first next : C.Hom A unit), first = next)

variable {n : Nat} (k : Nat) (X Z : C.Obj) (signs : Fin n → Direction)

private abbrev SourceSign := TerminalPadSplicing.signs (shortHead k) signs
private abbrev TargetSign := TerminalPadSplicing.signs (longHead k) signs

private abbrev Source := FixedShapes.category M (SourceSign k signs) X Z

private theorem diagramEdges {D : SortCategory.{u,u}} {mark : Marking D} {A B : D.Obj}
    {m : Nat} {sign : Fin m → Direction} {first next : FixedShapes.Diagram mark sign A B}
    (same : first = next) (i : Fin m) : HEq (first.edge i) (next.edge i) := by
  cases same
  rfl

private theorem atRow {D : SortCategory.{u,u}} {mark : Marking D} {A B : D.Obj} {m rank : Nat}
    {sign : Fin m → Direction} (simplex : Nerve.Simplex (FixedShapes.category mark sign A B) rank)
    (i : Fin m) (r : Fin (rank+1)) :
    HEq (Edge.map (Column.marking mark rank) mark (FixedShapes.rowFunctor mark r)
      (FixedShapes.rowFunctor_marked r) ((FixedShapes.transpose simplex).edge i)) ((simplex.obj r).edge i) :=
  diagramEdges (congrArg (fun s => s.obj r) (FixedShapes.read_transpose simplex)) i

private theorem columnEdgeHEq {D : SortCategory.{u,u}} {mark : Marking D} {rank : Nat}
    {A B A' B' : Column mark rank} {d d' : Direction}
    (dir : d = d') (a : A = A') (b : B = B')
    {edge : Edge (Column.marking mark rank) d A B} {edge' : Edge (Column.marking mark rank) d' A' B'}
    (rows : ∀ r : Fin (rank+1), HEq
      (Edge.map (Column.marking mark rank) mark (FixedShapes.rowFunctor mark r) (FixedShapes.rowFunctor_marked r) edge)
      (Edge.map (Column.marking mark rank) mark (FixedShapes.rowFunctor mark r) (FixedShapes.rowFunctor_marked r) edge')) :
    HEq edge edge' := by
  cases dir
  cases a
  cases b
  cases d with
  | forward => exact heq_of_eq (Column.hom_ext (fun r => eq_of_heq (rows r)))
  | backward =>
    exact heq_of_eq (Subtype.ext (Column.hom_ext fun r => congrArg Subtype.val (eq_of_heq (rows r))))

/-- Original numbered prefix vertices in the complete transposed
    marked column diagrams. -/
theorem column_left {rank : Nat} (simplex : Nerve.Simplex (Source M k X Z signs) rank) (i : Fin (k+3)) :
    (FixedShapes.transpose (simplex.comp (insertion M unit terminalName terminalUnique k X Z signs))).vertex (leadV (n := n) (p := k+2) i.castSucc) =
      (FixedShapes.transpose simplex).vertex (leadV (n := n) (p := k+1) i) := by
  apply Column.ext
  exact Functor.ext_pointwise (fun r => vertex_left M unit terminalName terminalUnique k X Z signs (simplex.obj r) i)
    (fun move => move_left M unit terminalName terminalUnique k X Z signs (simplex.map move) i)

/-- The original tail vertices in the full transposed diagram,
    beginning at the newly duplicated junction. -/
theorem column_right {rank : Nat} (simplex : Nerve.Simplex (Source M k X Z signs) rank) (i : Fin (n+1)) :
    (FixedShapes.transpose (simplex.comp (insertion M unit terminalName terminalUnique k X Z signs))).vertex (tailV (p := k+2) i) =
      (FixedShapes.transpose simplex).vertex (tailV (p := k+1) i) := by
  apply Column.ext
  exact Functor.ext_pointwise (fun r => vertex_right M unit terminalName terminalUnique k X Z signs (simplex.obj r) i)
    (fun move => move_right M unit terminalName terminalUnique k X Z signs (simplex.map move) i)

theorem column_edge_left {rank : Nat} (simplex : Nerve.Simplex (Source M k X Z signs) rank) (i : Fin (k+2)) :
    HEq ((FixedShapes.transpose (simplex.comp (insertion M unit terminalName terminalUnique k X Z signs))).edge (i.castSucc.castAdd n))
      ((FixedShapes.transpose simplex).edge (i.castAdd n)) := by
  apply columnEdgeHEq (direction_left k signs i)
    (column_left M unit terminalName terminalUnique k X Z signs simplex i.castSucc) (column_left M unit terminalName terminalUnique k X Z signs simplex i.succ)
  intro r
  exact (atRow (simplex.comp (insertion M unit terminalName terminalUnique k X Z signs)) (i.castSucc.castAdd n) r).trans
    ((edge_left M unit terminalName terminalUnique k X Z signs (simplex.obj r) i).trans (atRow simplex (i.castAdd n) r).symm)

theorem column_edge_right {rank : Nat} (simplex : Nerve.Simplex (Source M k X Z signs) rank) (i : Fin n) :
    HEq ((FixedShapes.transpose (simplex.comp (insertion M unit terminalName terminalUnique k X Z signs))).edge (i.natAdd (k+3)))
      ((FixedShapes.transpose simplex).edge (i.natAdd (k+2))) := by
  apply columnEdgeHEq (direction_right k signs i)
    (column_right M unit terminalName terminalUnique k X Z signs simplex i.castSucc) (column_right M unit terminalName terminalUnique k X Z signs simplex i.succ)
  intro r
  exact (atRow (simplex.comp (insertion M unit terminalName terminalUnique k X Z signs)) (i.natAdd (k+3)) r).trans
    ((edge_right M unit terminalName terminalUnique k X Z signs (simplex.obj r) i).trans (atRow simplex (i.natAdd (k+2)) r).symm)

theorem column_edge_seam {rank : Nat} (simplex : Nerve.Simplex (Source M k X Z signs) rank) :
    HEq ((FixedShapes.transpose (simplex.comp (insertion M unit terminalName terminalUnique k X Z signs))).edge ((Fin.last (k+2)).castAdd n))
      (Edge.identity (Column.marking M rank) .backward
        ((FixedShapes.transpose simplex).vertex (leadV (n := n) (p := k+1) (Fin.last (k+2))))) := by
  apply columnEdgeHEq (direction_seam k signs) (column_left M unit terminalName terminalUnique k X Z signs simplex (Fin.last (k+2)))
    (column_right M unit terminalName terminalUnique k X Z signs simplex 0)
  intro r
  refine (atRow (simplex.comp (insertion M unit terminalName terminalUnique k X Z signs)) ((Fin.last (k+2)).castAdd n) r).trans
    ((edge_seam M unit terminalName terminalUnique k X Z signs (simplex.obj r)).trans ?_)
  have identity := Edge.map_identity (Column.marking M rank) M (FixedShapes.rowFunctor M r)
    (FixedShapes.rowFunctor_marked r) .backward
    ((FixedShapes.transpose simplex).vertex (leadV (n := n) (p := k+1) (Fin.last (k+2))))
  exact heq_of_eq identity.symm

private theorem widthEq : (k+3)+n = ((k+2)+n)+1 := by omega

private def slot : Fin (((k+2)+n)+1) := ⟨k+2, by omega⟩

private def beforeVertexIndex (j : Fin (((k+2)+n)+1)) (earlier : j.val ≤ k+2) : Fin (k+3) :=
  ⟨j.val, by omega⟩

private def afterVertexIndex (j : Fin (((k+2)+n)+1)) (later : k+2 ≤ j.val) : Fin (n+1) :=
  ⟨j.val-(k+2), by have bound := j.isLt; omega⟩

private def beforeEdgeIndex (j : Fin ((k+2)+n)) (earlier : j.val < k+2) : Fin (k+2) :=
  ⟨j.val, earlier⟩

private def afterEdgeIndex (j : Fin ((k+2)+n)) (later : k+2 ≤ j.val) : Fin n :=
  ⟨j.val-(k+2), by have bound := j.isLt; omega⟩

private theorem afterVertex_source (j : Fin (((k+2)+n)+1)) (later : k+2 ≤ j.val) :
    tailV (p := k+1) (afterVertexIndex k j later) = j := by
  apply Fin.ext
  change k+2+(j.val-(k+2)) = j.val
  omega

private theorem afterVertex_target (j : Fin (((k+2)+n)+1)) (later : k+2 ≤ j.val) :
    tailV (p := k+2) (afterVertexIndex k j later) = j.succ.cast (congrArg Nat.succ (widthEq k (n := n)).symm) := by
  apply Fin.ext
  change k+3+(j.val-(k+2)) = j.val+1
  omega

private theorem afterEdge_source (j : Fin ((k+2)+n)) (later : k+2 ≤ j.val) :
    (afterEdgeIndex k j later).natAdd (k+2) = j := by
  apply Fin.ext
  change k+2+(j.val-(k+2)) = j.val
  omega

private theorem afterEdge_target (j : Fin ((k+2)+n)) (later : k+2 ≤ j.val) :
    (afterEdgeIndex k j later).natAdd (k+3) = j.succ.cast (widthEq k (n := n)).symm := by
  apply Fin.ext
  change k+3+(j.val-(k+2)) = j.val+1
  omega

/-- Original transposed marked ladders have exactly one inserted
    backward identity at the protected positive slot. -/
theorem numberedReads {rank : Nat} (simplex : Nerve.Simplex (Source M k X Z signs) rank) :
    FixedShapes.UnitInsertionReadsAtLength (widthEq k (n := n)) (FixedShapes.transpose simplex)
      (FixedShapes.transpose (simplex.comp (insertion M unit terminalName terminalUnique k X Z signs))) (slot k (n := n)) where
  beforeVertex j earlier := by
    let i := beforeVertexIndex k j earlier
    have source : leadV (n := n) (p := k+1) i = j := Fin.ext rfl
    have target : leadV (n := n) (p := k+2) i.castSucc =
        j.castSucc.cast (congrArg Nat.succ (widthEq k (n := n)).symm) := Fin.ext rfl
    simpa only [source, target] using (column_left M unit terminalName terminalUnique k X Z signs simplex i).symm
  afterVertex j later := by
    have reads := (column_right M unit terminalName terminalUnique k X Z signs simplex (afterVertexIndex k j later)).symm
    rw [afterVertex_source k j later, afterVertex_target k j later] at reads
    exact reads
  beforeSign j earlier := by
    let i := beforeEdgeIndex k j earlier
    have source : i.castAdd n = j := Fin.ext rfl
    have target : i.castSucc.castAdd n = j.castSucc.cast (widthEq k (n := n)).symm := Fin.ext rfl
    simpa only [source, target] using (direction_left k signs i).symm
  afterSign j later := by
    have reads := (direction_right k signs (afterEdgeIndex k j later)).symm
    rw [afterEdge_source k j later, afterEdge_target k j later] at reads
    exact reads
  beforeEdge j earlier := by
    let i := beforeEdgeIndex k j earlier
    have source : i.castAdd n = j := Fin.ext rfl
    have target : i.castSucc.castAdd n = j.castSucc.cast (widthEq k (n := n)).symm := Fin.ext rfl
    have reads := (column_edge_left M unit terminalName terminalUnique k X Z signs simplex i).symm
    rw [source, target] at reads
    exact reads
  afterEdge j later := by
    have reads := (column_edge_right M unit terminalName terminalUnique k X Z signs simplex (afterEdgeIndex k j later)).symm
    rw [afterEdge_source k j later, afterEdge_target k j later] at reads
    exact reads
  unitSign := by
    have target : (Fin.last (k+2)).castAdd n = (slot k (n := n)).cast (widthEq k (n := n)).symm := Fin.ext rfl
    simpa only [target] using direction_seam k signs
  unitEdge := by
    have source : leadV (n := n) (p := k+1) (Fin.last (k+2)) = slot k (n := n) := Fin.ext rfl
    have target : (Fin.last (k+2)).castAdd n = (slot k (n := n)).cast (widthEq k (n := n)).symm := Fin.ext rfl
    have reads := (column_edge_seam M unit terminalName terminalUnique k X Z signs simplex).symm
    rw [source, target] at reads
    exact reads

/-- Serialization gives the literal protected insertion on every
    original unpadded contextual ladder, in every nerve degree. -/
theorem literalPadding {rank : Nat} (simplex : Nerve.Simplex (Source M k X Z signs) rank) :
    IdentitySubsets.Padding ((.backward, false) ::
      DistinguishedColumn.oneBackward (List.replicate (k+1) .forward) (List.ofFn signs))
      (FixedShapes.nerveWord simplex) (FixedShapes.nerveWord (simplex.comp (insertion M unit terminalName terminalUnique k X Z signs))) :=
  DistinguishedColumn.protectedPaddingOfInsertedSlotAtLength (Column.marking M rank)
    (Column.constant M rank X) (Column.constant M rank Z) (widthEq k)
    (List.replicate (k+1) .forward) (List.ofFn signs) (shortSigns_word k signs)
    (by simp [slot]) (numberedReads M unit terminalName terminalUnique k X Z signs simplex)

variable {T : SortCategory.{v,w}} (eval : Realization.{u,v,w} T)

/-- Transfer a numbered inverse to the literal protected insertion. -/
noncomputable def realizedPositiveInsertion
    (actual : Inverse (eval.functor.map (Simplicial.nerveMap (insertion M unit terminalName terminalUnique k X Z signs)))) :
    Inverse (eval.functor.map
      (DistinguishedColumn.insertBackward M X Z (List.replicate (k+1) .forward) (List.ofFn signs))) :=
  DistinguishedColumn.realizedInsertionOfNumbered M X Z eval
    (List.replicate (k+1) .forward) (List.ofFn signs) (shortSigns_word k signs) (longSigns_word k signs)
    (Simplicial.nerveMap (insertion M unit terminalName terminalUnique k X Z signs))
    (literalPadding M unit terminalName terminalUnique k X Z signs) actual

end SyntacticCwF.Hammock.LowCompression.UnpaddedCharts
