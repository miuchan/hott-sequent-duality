import SyntacticCwFHammockFixedShapes

namespace SyntacticCwF.Hammock.FixedShapes

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)

universe u
variable {C : SortCategory.{u,u}} {M : Marking C} {k : Nat} {sign : Fin k → Direction} {X Y : C.Obj}

theorem wordSigns_numbered (word : Word M X Y) : wordSigns word = List.ofFn (wordDirection word) := by
  induction word with
  | nil => exact List.ofFn_zero.symm
  | cons direction arrow tail ih =>
    let signs : Fin (tail.length+1) → Direction := Fin.cases direction (wordDirection tail)
    change direction :: wordSigns tail = List.ofFn signs
    exact (congrArg (List.cons direction) ih).trans (List.ofFn_succ (f := signs)).symm

theorem wordSigns_length (word : Word M X Y) : (wordSigns word).length = word.length := by
  rw [wordSigns_numbered, List.length_ofFn]

theorem toWord_length (diagram : Diagram M sign X Y) : (toWord diagram).length = k :=
  (wordSigns_length (toWord diagram)).symm.trans
    ((congrArg List.length (toWord_signs diagram)).trans List.length_ofFn)

/-- The numbered reading recovers each supplied chart sign at its actual raw length. -/
theorem wordDirection_toWord (diagram : Diagram M sign X Y) (i : Fin k) :
    wordDirection (toWord diagram) (i.cast (toWord_length diagram).symm) = sign i := by
  have signs := (wordSigns_numbered (toWord diagram)).symm.trans (toWord_signs diagram)
  have same := congrArg (fun directions : List Direction => directions[i.val]?) signs
  have bound : i.val < (toWord diagram).length := (toWord_length diagram).symm ▸ i.isLt
  rw [List.getElem?_ofFn, List.getElem?_ofFn, dite_eq_left bound, dite_eq_left i.isLt] at same
  exact Option.some.inj same

private abbrev secondVertex (diagram : Diagram M (sign := sign) X Y) (h : 0 < k) : C.Obj :=
  diagram.vertex ⟨1, Nat.succ_lt_succ h⟩

def front {sign : Fin (k+1) → Direction} (diagram : Diagram M sign X Y) :
    Edge M (sign 0) X (secondVertex diagram (Nat.succ_pos k)) := by
  have actual : Edge M (sign 0) (diagram.vertex 0) (secondVertex diagram (Nat.succ_pos k)) := diagram.edge 0
  exact cast (congrArg (fun start => Edge M (sign 0) start (secondVertex diagram (Nat.succ_pos k))) diagram.start) actual

def tail {sign : Fin (k+1) → Direction} (diagram : Diagram M sign X Y) :
    Diagram M (fun i : Fin k => sign i.succ) (secondVertex diagram (Nat.succ_pos k)) Y :=
  ⟨fun i => diagram.vertex i.succ, rfl, diagram.finish, fun i => diagram.edge i.succ⟩

theorem toWord_front_tail {sign : Fin (k+1) → Direction} (diagram : Diagram M sign X Y) :
    toWord diagram = .cons (sign 0) (front diagram) (toWord (tail diagram)) := by
  obtain ⟨vertices, start, finish, edges⟩ := diagram
  subst X
  subst Y
  rfl

theorem front_reads {sign : Fin (k+1) → Direction} (diagram : Diagram M sign X Y) :
    HEq (front diagram) (diagram.edge 0) := by
  obtain ⟨vertices, start, finish, edges⟩ := diagram
  subst X
  rfl

private theorem cons_data {Y Y' : C.Obj} {direction : Direction}
    {left : Edge M direction X Y} {right : Edge M direction X Y'} {first : Word M Y R} {last : Word M Y' R}
    (same : Word.cons direction left first = .cons direction right last) : Y = Y' ∧ HEq left right ∧ HEq first last := by
  cases same
  exact ⟨rfl, HEq.rfl, HEq.rfl⟩

private theorem same_vertex {X' Y' : C.Obj} {first : Diagram M sign X Y} {next : Diagram M sign X' Y'}
    (starts : X = X') (ends : Y = Y') (equal : HEq first next) (i : Fin (k+1)) : first.vertex i = next.vertex i := by
  cases starts
  cases ends
  exact congrArg (fun chart => chart.vertex i) (eq_of_heq equal)

private theorem same_edge {X' : C.Obj} {first : Diagram M sign X Y} {next : Diagram M sign X' Y}
    (starts : X = X') (equal : HEq first next) (i : Fin k) : HEq (first.edge i) (next.edge i) := by
  cases starts
  cases equal
  rfl

/-- Serialization recovers the entire fixed-sign diagram from its original raw word. -/
theorem toWord_injective {first next : Diagram M sign X Y} (equal : toWord first = toWord next) : first = next := by
  induction k generalizing X Y with
  | zero =>
    apply Diagram.ext
    · funext i
      have zero : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))
      subst i
      exact first.start.trans next.start.symm
    · intro i
      exact i.elim0
  | succ k ih =>
    have read := (toWord_front_tail first).symm.trans (equal.trans (toWord_front_tail next))
    obtain ⟨middle, frontSame, tailSame⟩ := cons_data read
    have injectTail {middle middle' : C.Obj} {sgn : Fin k → Direction}
        {left : Diagram M sgn middle Y} {right : Diagram M sgn middle' Y}
        (sameMiddle : middle = middle') (sameWord : HEq (toWord left) (toWord right)) : HEq left right := by
      cases sameMiddle
      exact heq_of_eq (ih (eq_of_heq sameWord))
    have sameTail := injectTail middle tailSame
    apply Diagram.ext
    · funext i
      refine Fin.cases (first.start.trans next.start.symm) (fun prior => ?_) i
      exact same_vertex middle rfl sameTail prior
    · intro i
      refine Fin.cases ((front_reads first).symm.trans (frontSame.trans (front_reads next))) (fun prior => ?_) i
      exact same_edge middle sameTail prior

/-- Two charts of the same length that serialize to the same word have the same numbered signs. -/
theorem signs_eq_of_toWord_eq {other : Fin k → Direction} {first : Diagram M sign X Y} {next : Diagram M other X Y}
    (equal : toWord first = toWord next) : sign = other := by
  have lists := (toWord_signs first).symm.trans ((congrArg wordSigns equal).trans (toWord_signs next))
  funext i
  have values := congrArg (fun directions : List Direction => directions[i.val]?) lists
  rw [List.getElem?_ofFn, List.getElem?_ofFn, dite_eq_left i.isLt, dite_eq_left i.isLt] at values
  exact Option.some.inj values

/-- Equal raw words identify the whole dependent chart, including length and signs. -/
theorem toWord_chart_eq {l : Nat} {other : Fin l → Direction} {first : Diagram M sign X Y} {next : Diagram M other X Y}
    (equal : toWord first = toWord next) :
    (⟨k, sign, first⟩ : Σ size : Nat, Σ directions : Fin size → Direction, Diagram M directions X Y) = ⟨l, other, next⟩ := by
  have lengths : k = l := (toWord_length first).symm.trans ((congrArg Word.length equal).trans (toWord_length next))
  subst l
  have sameSign := signs_eq_of_toWord_eq equal
  subst other
  exact congrArg (fun chart =>
    (⟨k, sign, chart⟩ : Σ size : Nat, Σ directions : Fin size → Direction, Diagram M directions X Y)) (toWord_injective equal)

end SyntacticCwF.Hammock.FixedShapes
