import CubicalComposedContextReduction
import CubicalComposedFaceReindex
import CubicalParallelBeta

namespace NatCubical.Glue.Sections.ComposedKanInference

open BoundSides (CubeSub Dimension)
open SimpleFunctions (ReductionPath)

variable {family first second result : Family}

private def faceFull (guard : Dimension d) : Bool :=
  (guard.subst CubeSub.identity).erase.holds []

/-- The test only uses the written guards. In particular, reducing a
cap or a side body cannot create a new head redex at the same cube. -/
def Rows.hasFull : Rows family d → Bool
  | .nil => false
  | .cons guard _ rest => faceFull guard || rest.hasFull

def Term.readMember (term : Term family d) : Option (family.At d) :=
  term.inferCode.map family.codes.denote

theorem Term.readMember_of_infer {term : Term family d} {field : family.Field d}
    (inferred : term.infer = some field) :
    term.readMember = some (family.codes.denote field.code) := by
  simp [readMember, Term.inferCode_exact, inferred]

mutual

/-- Contextual boundary contraction with the checked code at the
outer face. Atoms do not expose implementation details of ready graphs. -/
inductive Term.FaceStep : {family : Family} → {d : Nat} → Term family d → Term family d → Prop
  | full {family : Family} {d : Nat} (base : family.context.Code (d+1)) (cap : Term family d) (sides : Rows family d)
      (code : family.Code d) (exposed : sides.hasFull = true)
      (accepted : (Term.compose base cap sides).inferCode = some code) :
      Term.FaceStep (.compose base cap sides) (.given code)
  | unary {first family : Family} {d : Nat} (rule : Unary first family) {source target : Term first d} (step : Term.FaceStep source target) :
      Term.FaceStep (.unary rule source) (.unary rule target)
  | binaryLeft {first second family : Family} {d : Nat} (rule : Binary first second family) {source target : Term first d}
      (step : Term.FaceStep source target) (right : Term second d) :
      Term.FaceStep (.binary rule source right) (.binary rule target right)
  | binaryRight {first second family : Family} {d : Nat} (rule : Binary first second family) (left : Term first d)
      {source target : Term second d} (step : Term.FaceStep source target) :
      Term.FaceStep (.binary rule left source) (.binary rule left target)
  | cap {family : Family} {d : Nat} (base : family.context.Code (d+1)) {source target : Term family d}
      (step : Term.FaceStep source target) (sides : Rows family d) :
      Term.FaceStep (.compose base source sides) (.compose base target sides)
  | sides {family : Family} {d : Nat} (base : family.context.Code (d+1)) (cap : Term family d)
      {source target : Rows family d} (step : Rows.FaceStep source target) :
      Term.FaceStep (.compose base cap source) (.compose base cap target)

inductive Rows.FaceStep : {family : Family} → {d : Nat} → Rows family d → Rows family d → Prop
  | line {family : Family} {d : Nat} (guard : Dimension d) {source target : Term family (d+1)}
      (step : Term.FaceStep source target) (tail : Rows family d) :
      Rows.FaceStep (.cons guard source tail) (.cons guard target tail)
  | tail {family : Family} {d : Nat} (guard : Dimension d) (line : Term family (d+1))
      {source target : Rows family d} (step : Rows.FaceStep source target) :
      Rows.FaceStep (.cons guard line source) (.cons guard line target)

end

mutual

def Term.faceWeight : {family : Family} → {d : Nat} → Term family d → Nat
  | _, _, .known _ | _, _, .given _ => 0
  | _, _, .unary _ inside => inside.faceWeight
  | _, _, .binary _ left right => left.faceWeight + right.faceWeight
  | _, _, .compose _ cap sides => cap.faceWeight + sides.faceWeight + 1

def Rows.faceWeight : {family : Family} → {d : Nat} → Rows family d → Nat
  | _, _, .nil => 0
  | _, _, .cons _ line tail => line.faceWeight + tail.faceWeight

end

mutual

theorem Term.FaceStep.decreases {family : Family} {d : Nat} {source target : Term family d} (step : source.FaceStep target) :
    target.faceWeight < source.faceWeight :=
  match step with
  | .full .. => Nat.zero_lt_succ _
  | .unary _ step => step.decreases
  | .binaryLeft _ step _ => Nat.add_lt_add_right step.decreases _
  | .binaryRight _ _ step => Nat.add_lt_add_left step.decreases _
  | .cap _ step _ => Nat.succ_lt_succ (Nat.add_lt_add_right step.decreases _)
  | .sides _ _ step => Nat.succ_lt_succ (Nat.add_lt_add_left step.decreases _)

theorem Rows.FaceStep.decreases {family : Family} {d : Nat} {source target : Rows family d} (step : source.FaceStep target) :
    target.faceWeight < source.faceWeight :=
  match step with
  | .line _ step _ => Nat.add_lt_add_right step.decreases _
  | .tail _ _ step => Nat.add_lt_add_left step.decreases _

end

theorem Term.faceStrongNormalization (family : Family) (d : Nat) :
    WellFounded (fun next before : Term family d => before.FaceStep next) :=
  Subrelation.wf (fun step => step.decreases) (measure Term.faceWeight).wf

theorem Rows.FaceStep.exposed {source target : Rows family d} (step : source.FaceStep target) :
    source.hasFull = target.hasFull :=
  match step with
  | .line .. => rfl
  | .tail guard _ step => congrArg (fun rest => faceFull guard || rest) step.exposed

mutual

/-- The collapse keeps the code emitted by the accepted box. Thus
contextual reduction preserves the input codes of every enclosing
rule, even when several codes denote the same actual value. -/
theorem Term.FaceStep.inferCode_eq {family : Family} {d : Nat} {source target : Term family d}
    (step : source.FaceStep target) : source.inferCode = target.inferCode :=
  match step with
  | .full _ _ _ _ _ accepted => accepted
  | .unary _ inside => by simp only [Term.inferCode, inside.inferCode_eq]
  | .binaryLeft _ inside _ => by simp only [Term.inferCode, inside.inferCode_eq]
  | .binaryRight _ _ inside => by simp only [Term.inferCode, inside.inferCode_eq]
  | .cap _ inside _ => by simp only [Term.inferCode, inside.inferCode_eq]
  | .sides _ _ inside => by simp only [Term.inferCode, inside.inferCode_eq]

theorem Rows.FaceStep.inferCode_eq {family : Family} {d : Nat} {source target : Rows family d}
    (step : source.FaceStep target) : source.inferCode = target.inferCode :=
  match step with
  | .line _ inside _ => by simp only [Rows.inferCode, inside.inferCode_eq]
  | .tail _ _ inside => by simp only [Rows.inferCode, inside.inferCode_eq]

end

mutual

/-- Keep all unreduced constructors and guards, but at atoms compare
interpreted members rather than graph allocation or code representatives. -/
inductive FaceTree : Family → Nat → Type 1
  | atom {family : Family} {d : Nat} : family.At d → FaceTree family d
  | unary {first family : Family} {d : Nat} : Unary first family → FaceTree first d → FaceTree family d
  | binary {first second family : Family} {d : Nat} : Binary first second family → FaceTree first d → FaceTree second d → FaceTree family d
  | compose {family : Family} {d : Nat} : family.context.Code (d+1) → FaceTree family d → FaceRows family d → FaceTree family d

inductive FaceRows : Family → Nat → Type 1
  | nil {family : Family} {d : Nat} : FaceRows family d
  | cons {family : Family} {d : Nat} : Dimension d → FaceTree family (d+1) → FaceRows family d → FaceRows family d

end

mutual

/-- The normal tree collapses precisely the accepted full-face boxes. -/
def Term.faceTree (contract : Bool) : {family : Family} → {d : Nat} → Term family d → FaceTree family d
  | family, _, .known field => .atom (family.codes.denote field.code)
  | family, _, .given code => .atom (family.codes.denote code)
  | _, _, .unary rule inside => .unary rule (inside.faceTree contract)
  | _, _, .binary rule left right => .binary rule (left.faceTree contract) (right.faceTree contract)
  | _, _, term@(.compose base cap sides) =>
    if contract && sides.hasFull then
      match term.readMember with
      | some value => .atom value
      | none => .compose base (cap.faceTree contract) (sides.faceTree contract)
    else .compose base (cap.faceTree contract) (sides.faceTree contract)

def Rows.faceTree (contract : Bool) : {family : Family} → {d : Nat} → Rows family d → FaceRows family d
  | _, _, .nil => .nil
  | _, _, .cons face line tail => .cons face (line.faceTree contract) (tail.faceTree contract)

end

abbrev Term.FaceSteps {family : Family} {d : Nat} :=
  ReductionPath (Term.FaceStep (family := family) (d := d))

abbrev Rows.FaceSteps {family : Family} {d : Nat} :=
  ReductionPath (Rows.FaceStep (family := family) (d := d))

def Term.FaceTerminal (term : Term family d) : Prop := ∀ next, ¬ term.FaceStep next
def Rows.FaceTerminal (rows : Rows family d) : Prop := ∀ next, ¬ rows.FaceStep next

theorem Term.FaceSteps.inferCode_eq {source target : Term family d} (steps : source.FaceSteps target) :
    source.inferCode = target.inferCode := by
  induction steps with
  | refl => rfl
  | more move _ induction => exact move.inferCode_eq.trans induction

theorem Rows.FaceSteps.exposed {source target : Rows family d} (steps : source.FaceSteps target) :
    source.hasFull = target.hasFull := by
  induction steps with
  | refl => rfl
  | more move _ induction => exact move.exposed.trans induction

mutual

def Term.faceNormalize : {family : Family} → {d : Nat} → Term family d → Term family d
  | _, _, .known field => .known field
  | _, _, .given code => .given code
  | _, _, .unary rule inside => .unary rule inside.faceNormalize
  | _, _, .binary rule left right => .binary rule left.faceNormalize right.faceNormalize
  | _, _, term@(.compose base cap sides) =>
    if sides.hasFull then
      match term.inferCode with
      | some code => .given code
      | none => .compose base cap.faceNormalize sides.faceNormalize
    else .compose base cap.faceNormalize sides.faceNormalize

def Rows.faceNormalize : {family : Family} → {d : Nat} → Rows family d → Rows family d
  | _, _, .nil => .nil
  | _, _, .cons face line tail => .cons face line.faceNormalize tail.faceNormalize

end

private theorem Term.normalize_under_compose (base : family.context.Code (d+1))
    {cap newCap : Term family d} {rows newRows : Rows family d}
    (capSteps : cap.FaceSteps newCap) (rowsSteps : rows.FaceSteps newRows) :
    (Term.compose base cap rows).FaceSteps (.compose base newCap newRows) :=
  (capSteps.lift (fun cap => Term.compose base cap rows)
    (fun step => .single (.cap base step rows))).trans
    (rowsSteps.lift (Term.compose base newCap) (fun step => .single (.sides base newCap step)))

mutual

theorem Term.faceNormalize_reaches : {family : Family} → {d : Nat} → (term : Term family d) →
    term.FaceSteps term.faceNormalize
  | _, _, .known _ => .refl _
  | _, _, .given _ => .refl _
  | _, _, .unary rule inside => inside.faceNormalize_reaches.lift (Term.unary rule) (fun move => ReductionPath.single (Term.FaceStep.unary rule move))
  | _, _, .binary rule left right =>
    (left.faceNormalize_reaches.lift (fun left => Term.binary rule left right)
      (fun move => .single (.binaryLeft rule move right))).trans
      (right.faceNormalize_reaches.lift (Term.binary rule left.faceNormalize)
        (fun move => .single (.binaryRight rule left.faceNormalize move)))
  | _, _, .compose base cap sides => by
    cases outer : sides.hasFull with
    | false =>
      simpa only [Term.faceNormalize, outer, Bool.false_eq_true, ite_false] using
        Term.normalize_under_compose base cap.faceNormalize_reaches sides.faceNormalize_reaches
    | true =>
      cases checked : (Term.compose base cap sides).inferCode with
      | none =>
        simpa only [Term.faceNormalize, outer, ite_true, checked] using
          Term.normalize_under_compose base cap.faceNormalize_reaches sides.faceNormalize_reaches
      | some code =>
        simpa only [Term.faceNormalize, outer, ite_true, checked] using
          ReductionPath.single (Term.FaceStep.full base cap sides code outer checked)

theorem Rows.faceNormalize_reaches : {family : Family} → {d : Nat} → (rows : Rows family d) →
    rows.FaceSteps rows.faceNormalize
  | _, _, .nil => .refl _
  | _, _, .cons guard line tail =>
    (line.faceNormalize_reaches.lift (fun line => Rows.cons guard line tail)
      (fun move => .single (.line guard move tail))).trans
      (tail.faceNormalize_reaches.lift (Rows.cons guard line.faceNormalize)
        (fun move => .single (.tail guard line.faceNormalize move)))

end

private theorem Term.normalize_compose_terminal (base : family.context.Code (d+1))
    (cap : Term family d) (sides : Rows family d)
    (capTerm : cap.faceNormalize.FaceTerminal) (sidesTerm : sides.faceNormalize.FaceTerminal)
    (noRoot : sides.hasFull = false ∨ (Term.compose base cap sides).inferCode = none) :
    (Term.compose base cap.faceNormalize sides.faceNormalize).FaceTerminal := by
  intro next move
  cases move with
  | cap _ move _ => exact capTerm _ move
  | sides _ _ move => exact sidesTerm _ move
  | full _ _ _ code active accepted =>
    have sameExposure := sides.faceNormalize_reaches.exposed
    rcases noRoot with noFace | noCode
    · rw [← sameExposure, noFace] at active
      contradiction
    · have same := (Term.normalize_under_compose base cap.faceNormalize_reaches sides.faceNormalize_reaches).inferCode_eq
      rw [noCode, accepted] at same
      contradiction

mutual

theorem Term.faceNormalize_terminal : {family : Family} → {d : Nat} → (term : Term family d) →
    term.faceNormalize.FaceTerminal
  | _, _, .known _ => fun _ move => by cases move
  | _, _, .given _ => fun _ move => by cases move
  | _, _, .unary rule inside => fun _ move => by
    cases move with
    | unary _ step => exact inside.faceNormalize_terminal _ step
  | _, _, .binary rule left right => fun _ move => by
    cases move with
    | binaryLeft _ step _ => exact left.faceNormalize_terminal _ step
    | binaryRight _ _ step => exact right.faceNormalize_terminal _ step
  | _, _, .compose base cap sides => by
    cases outer : sides.hasFull with
    | false =>
      simpa only [Term.faceNormalize, outer, Bool.false_eq_true, ite_false] using
        Term.normalize_compose_terminal base cap sides cap.faceNormalize_terminal sides.faceNormalize_terminal (.inl outer)
    | true =>
      cases checked : (Term.compose base cap sides).inferCode with
      | none =>
        simpa only [Term.faceNormalize, outer, ite_true, checked] using
          Term.normalize_compose_terminal base cap sides cap.faceNormalize_terminal sides.faceNormalize_terminal (.inr checked)
      | some code =>
        simp only [Term.faceNormalize, outer, ite_true, checked]
        intro next move
        cases move

theorem Rows.faceNormalize_terminal : {family : Family} → {d : Nat} → (rows : Rows family d) →
    rows.faceNormalize.FaceTerminal
  | _, _, .nil => fun _ move => by cases move
  | _, _, .cons guard line tail => fun _ move => by
    cases move with
    | line _ step _ => exact line.faceNormalize_terminal _ step
    | tail _ _ step => exact tail.faceNormalize_terminal _ step

end

mutual

theorem Term.faceNormalize_tree : {family : Family} → {d : Nat} → (term : Term family d) →
    term.faceTree true = term.faceNormalize.faceTree false
  | _, _, .known _ => rfl
  | _, _, .given _ => rfl
  | _, _, .unary _ inside => by simp [Term.faceTree, Term.faceNormalize, inside.faceNormalize_tree]
  | _, _, .binary _ left right => by
    simp [Term.faceTree, Term.faceNormalize, left.faceNormalize_tree, right.faceNormalize_tree]
  | _, _, .compose base cap sides => by
    cases outer : sides.hasFull with
    | false =>
      simp [Term.faceTree, Term.faceNormalize, outer, cap.faceNormalize_tree, sides.faceNormalize_tree]
    | true =>
      cases checked : (Term.compose base cap sides).inferCode with
      | none =>
        simp [Term.faceTree, Term.faceNormalize, Term.readMember, outer, checked,
          cap.faceNormalize_tree, sides.faceNormalize_tree]
      | some code => simp [Term.faceTree, Term.faceNormalize, Term.readMember, outer, checked]

theorem Rows.faceNormalize_tree : {family : Family} → {d : Nat} → (rows : Rows family d) →
    rows.faceTree true = rows.faceNormalize.faceTree false
  | _, _, .nil => rfl
  | _, _, .cons _ line tail => by
    simp [Rows.faceTree, Rows.faceNormalize, line.faceNormalize_tree, tail.faceNormalize_tree]

end

private theorem Rows.hasFull_checked : (rows : Rows family d) → {fields : family.codes.RowFields d} →
    rows.infer = some fields →
    rows.hasFull = fields.rows.any (fun row => faceFull row.guard)
  | .nil, _, accepted => by
    cases Option.some.inj accepted
    rfl
  | .cons guard line tail, fields, accepted => by
    cases lineReady : line.infer with
    | none => simp [Rows.infer, lineReady] at accepted
    | some lineField =>
      cases restReady : tail.infer with
      | none => simp [Rows.infer, lineReady, restReady] at accepted
      | some tailFields =>
        have chosen : tailFields.cons guard lineField = fields := by
          simpa [Rows.infer, lineReady, restReady] using accepted
        subst fields
        simp only [Rows.hasFull, RecursiveKanJudgements.Codes.RowFields.cons, List.any_cons]
        rw [tail.hasFull_checked restReady]

/-- Every contextual root contraction is an instance of the actual
written-face rule, compared by the interpreted member of the reduct. -/
theorem Term.face_root_exact (base : family.context.Code (d+1)) (cap : Term family d)
    (rows : Rows family d) {code : family.Code d} (active : rows.hasFull = true)
    (accepted : (Term.compose base cap rows).inferCode = some code) :
    ∃ reduced, (Term.compose base cap rows).reduceOnFace CubeSub.identity = some reduced ∧
      reduced.readMember = some (family.codes.denote code) := by
  rw [Term.inferCode_exact, Option.map_eq_some_iff] at accepted
  obtain ⟨field, checked, rfl⟩ := accepted
  cases rowReady : rows.infer with
  | none =>
    cases capReady : cap.infer <;> simp [Term.infer, capReady, rowReady] at checked
  | some fields =>
    rw [Rows.hasFull_checked rows rowReady, List.any_eq_true] at active
    obtain ⟨row, listed, exposed⟩ := active
    obtain ⟨index, rfl⟩ := List.get_of_mem listed
    have onFace := (Extent.formula_holds _ CubeSub.identity).mpr exposed
    obtain ⟨reduced, found⟩ :=
      Term.reduceOnFace_complete base cap rows checked rowReady CubeSub.identity index onFace
    obtain ⟨result, inferred, same⟩ :=
      Term.reduceOnFace_exact_of_infer _ CubeSub.identity checked found
    refine ⟨reduced, found, (Term.readMember_of_infer inferred).trans (congrArg some ?_)⟩
    exact same.trans (family.type.family.total.identity _)

mutual

theorem Term.FaceStep.literal_normal_eq {family : Family} {d : Nat} {source target : Term family d}
    (step : source.FaceStep target) : source.faceNormalize = target.faceNormalize :=
  match step with
  | .full _ _ _ _ exposed accepted => by simp [Term.faceNormalize, exposed, accepted]
  | .unary _ inside => by simp [Term.faceNormalize, inside.literal_normal_eq]
  | .binaryLeft _ inside _ => by simp [Term.faceNormalize, inside.literal_normal_eq]
  | .binaryRight _ _ inside => by simp [Term.faceNormalize, inside.literal_normal_eq]
  | .cap base inside sides => by
    have code := (Term.FaceStep.cap base inside sides).inferCode_eq
    simp [Term.faceNormalize, code, inside.literal_normal_eq]
  | .sides base cap inside => by
    have code := (Term.FaceStep.sides base cap inside).inferCode_eq
    simp [Term.faceNormalize, code, inside.literal_normal_eq, inside.exposed]

theorem Rows.FaceStep.literal_normal_eq {family : Family} {d : Nat} {source target : Rows family d}
    (step : source.FaceStep target) : source.faceNormalize = target.faceNormalize :=
  match step with
  | .line _ inside _ => by simp [Rows.faceNormalize, inside.literal_normal_eq]
  | .tail _ _ inside => by simp [Rows.faceNormalize, inside.literal_normal_eq]

end

theorem Term.FaceSteps.literal_normal_eq {source target : Term family d}
    (steps : source.FaceSteps target) : source.faceNormalize = target.faceNormalize := by
  induction steps with
  | refl => rfl
  | more move _ induction => exact move.literal_normal_eq.trans induction

theorem Term.faceLiteralConfluence {source left right : Term family d}
    (first : source.FaceSteps left) (second : source.FaceSteps right) :
    ∃ common, left.FaceSteps common ∧ right.FaceSteps common ∧ common.FaceTerminal := by
  have same := first.literal_normal_eq.symm.trans second.literal_normal_eq
  refine ⟨left.faceNormalize, left.faceNormalize_reaches, ?_, left.faceNormalize_terminal⟩
  rw [same]
  exact right.faceNormalize_reaches

namespace BoundaryNormalizationExample

open Example (discreteFamily)

private abbrev natLabels := discreteFamily Nat

private def fullBox (d : Nat) : Term natLabels d :=
  .compose () (.given 7) (.cons .top (.given 7) .nil)

private def sides : Rows natLabels 1 := .cons .top (fullBox 2) .nil

private def nested : Term natLabels 1 := .compose () (fullBox 1) sides

private def insideFirst : Term natLabels 1 := .compose () (.given 7) sides

theorem inner_step : nested.FaceStep insideFirst :=
  Term.FaceStep.cap (family := natLabels) ()
    (Term.FaceStep.full (family := natLabels) (d := 1) () (.given 7)
      (.cons .top (.given 7) .nil) 7 rfl rfl) sides

theorem root_step : nested.FaceStep (.given 7) :=
  Term.FaceStep.full (family := natLabels) () (fullBox 1) sides 7 rfl rfl

theorem joined_literal : insideFirst.FaceStep (.given 7) :=
  Term.FaceStep.full (family := natLabels) () (.given 7) sides 7 rfl rfl

#guard nested.faceWeight == 3
#guard nested.faceNormalize.faceWeight == 0
#guard nested.faceNormalize.inferCode == some 7

end BoundaryNormalizationExample
end NatCubical.Glue.Sections.ComposedKanInference
