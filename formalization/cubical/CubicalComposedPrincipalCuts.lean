import CubicalComposedBoundaryNormalization

namespace NatCubical.Glue.Sections.ComposedKanInference

open BoundSides (CubeSub Dimension)
open SimpleFunctions (ReductionPath)

variable {family : Family} {d : Nat}

def Term.isCutAtom : Term family d → Bool
  | .given _ => true
  | _ => false

def Rows.cutAtoms : Rows family d → Bool
  | .nil => true
  | .cons _ line tail => line.isCutAtom && tail.cutAtoms

/-- In addition to cuts whose operands have already been evaluated,
a composition may discharge a checked full face immediately. -/
def Term.cutReady : Term family d → Bool
  | .given _ => false
  | .known _ => true
  | .unary _ term => term.isCutAtom
  | .binary _ left right => left.isCutAtom && right.isCutAtom
  | .compose _ cap rows => rows.hasFull || (cap.isCutAtom && rows.cutAtoms)

mutual

inductive Term.CutStep : {family : Family} → {d : Nat} → Term family d → Term family d → Prop
  | principal {family : Family} {d : Nat} {source : Term family d} {code : family.Code d} :
      source.cutReady = true → source.inferCode = some code → Term.CutStep source (.given code)
  | unary {first family : Family} {d : Nat} (rule : Unary first family)
      {source target : Term first d} (step : Term.CutStep source target) :
      Term.CutStep (.unary rule source) (.unary rule target)
  | binaryLeft {first second family : Family} {d : Nat} (rule : Binary first second family)
      {source target : Term first d} (step : Term.CutStep source target) (right : Term second d) :
      Term.CutStep (.binary rule source right) (.binary rule target right)
  | binaryRight {first second family : Family} {d : Nat} (rule : Binary first second family)
      (left : Term first d) {source target : Term second d} (step : Term.CutStep source target) :
      Term.CutStep (.binary rule left source) (.binary rule left target)
  | cap {family : Family} {d : Nat} (base : family.context.Code (d+1))
      {source target : Term family d} (step : Term.CutStep source target) (sides : Rows family d) :
      Term.CutStep (.compose base source sides) (.compose base target sides)
  | sides {family : Family} {d : Nat} (base : family.context.Code (d+1))
      (cap : Term family d) {source target : Rows family d} (step : Rows.CutStep source target) :
      Term.CutStep (.compose base cap source) (.compose base cap target)

inductive Rows.CutStep : {family : Family} → {d : Nat} → Rows family d → Rows family d → Prop
  | line {family : Family} {d : Nat} (guard : Dimension d) {source target : Term family (d+1)}
      (step : Term.CutStep source target) (tail : Rows family d) :
      Rows.CutStep (.cons guard source tail) (.cons guard target tail)
  | tail {family : Family} {d : Nat} (guard : Dimension d) (line : Term family (d+1))
      {source target : Rows family d} (step : Rows.CutStep source target) :
      Rows.CutStep (.cons guard line source) (.cons guard line target)

end

mutual

theorem Term.FaceStep.toCutStep {family : Family} {d : Nat} {source target : Term family d}
    (step : source.FaceStep target) : source.CutStep target :=
  match step with
  | .full _ _ _ _ active check => .principal (by simp [Term.cutReady, active]) check
  | .unary rule step => .unary rule step.toCutStep
  | .binaryLeft rule step right => .binaryLeft rule step.toCutStep right
  | .binaryRight rule left step => .binaryRight rule left step.toCutStep
  | .cap base step sides => .cap base step.toCutStep sides
  | .sides base cap step => .sides base cap step.toCutStep

theorem Rows.FaceStep.toCutStep {family : Family} {d : Nat} {source target : Rows family d}
    (step : source.FaceStep target) : source.CutStep target :=
  match step with
  | .line guard step tail => .line guard step.toCutStep tail
  | .tail guard line step => .tail guard line step.toCutStep

end

mutual

def Term.cutRank : {family : Family} → {d : Nat} → Term family d → Nat
  | _, _, .given _ => 0
  | _, _, .known _ => 1
  | _, _, .unary _ inside => inside.cutRank + 1
  | _, _, .binary _ left right => left.cutRank + right.cutRank + 1
  | _, _, .compose _ cap sides => cap.cutRank + sides.cutRank + 1

def Rows.cutRank : {family : Family} → {d : Nat} → Rows family d → Nat
  | _, _, .nil => 0
  | _, _, .cons _ line tail => line.cutRank + tail.cutRank

end

private theorem Term.ready_positive {source : Term family d} (ready : source.cutReady = true) :
    0 < source.cutRank := by
  cases source <;> simp [cutRank, cutReady] at ready ⊢

mutual

theorem Term.CutStep.decreases {family : Family} {d : Nat} {source target : Term family d}
    (step : source.CutStep target) : target.cutRank < source.cutRank :=
  match step with
  | .principal ready _ => Term.ready_positive ready
  | .unary _ step => Nat.succ_lt_succ step.decreases
  | .binaryLeft _ step _ => Nat.succ_lt_succ (Nat.add_lt_add_right step.decreases _)
  | .binaryRight _ _ step => Nat.succ_lt_succ (Nat.add_lt_add_left step.decreases _)
  | .cap _ step _ => Nat.succ_lt_succ (Nat.add_lt_add_right step.decreases _)
  | .sides _ _ step => Nat.succ_lt_succ (Nat.add_lt_add_left step.decreases _)

theorem Rows.CutStep.decreases {family : Family} {d : Nat} {source target : Rows family d}
    (step : source.CutStep target) : target.cutRank < source.cutRank :=
  match step with
  | .line _ step _ => Nat.add_lt_add_right step.decreases _
  | .tail _ _ step => Nat.add_lt_add_left step.decreases _

end

theorem Term.cutStrongNormalization (family : Family) (d : Nat) :
    WellFounded (fun next before : Term family d => before.CutStep next) :=
  Subrelation.wf (fun step => step.decreases) (measure Term.cutRank).wf

mutual

theorem Term.CutStep.inferCode_eq {family : Family} {d : Nat} {source target : Term family d}
    (step : source.CutStep target) : source.inferCode = target.inferCode :=
  match step with
  | .principal _ checked => checked
  | .unary _ step => by simp only [Term.inferCode, step.inferCode_eq]
  | .binaryLeft _ step _ => by simp only [Term.inferCode, step.inferCode_eq]
  | .binaryRight _ _ step => by simp only [Term.inferCode, step.inferCode_eq]
  | .cap _ step _ => by simp only [Term.inferCode, step.inferCode_eq]
  | .sides _ _ step => by simp only [Term.inferCode, step.inferCode_eq]

theorem Rows.CutStep.inferCode_eq {family : Family} {d : Nat} {source target : Rows family d}
    (step : source.CutStep target) : source.inferCode = target.inferCode :=
  match step with
  | .line _ step _ => by simp only [Rows.inferCode, step.inferCode_eq]
  | .tail _ _ step => by simp only [Rows.inferCode, step.inferCode_eq]

end

abbrev Term.CutSteps {family : Family} {d : Nat} :=
  ReductionPath (Term.CutStep (family := family) (d := d))

abbrev Rows.CutSteps {family : Family} {d : Nat} :=
  ReductionPath (Rows.CutStep (family := family) (d := d))

theorem Term.CutSteps.inferCode_eq {source target : Term family d} (steps : source.CutSteps target) :
    source.inferCode = target.inferCode := by
  induction steps with
  | refl => rfl
  | more step _ ih => exact step.inferCode_eq.trans ih

def Term.cutNormal (term : Term family d) : Option (Term family d) :=
  term.inferCode.map Term.given

private theorem Term.after_children {source rebuilt : Term family d} {code : family.Code d}
    (steps : source.CutSteps rebuilt) (ready : rebuilt.cutReady = true)
    (checked : source.inferCode = some code) : source.CutSteps (.given code) :=
  steps.trans (.single (.principal ready (steps.inferCode_eq.symm.trans checked)))

mutual

/-- Compile a bottom-up sequence of principal contractions.
Each result is produced by its actual checked inference procedure. -/
theorem Term.cutNormal_reaches : {family : Family} → {d : Nat} → (term : Term family d) →
    {code : family.Code d} → term.inferCode = some code → term.CutSteps (.given code)
  | _, _, .known _, _, checked => .single (.principal rfl checked)
  | _, _, .given _, _, checked => by
    cases Option.some.inj checked
    exact .refl _
  | _, _, .unary rule inside, code, checked => by
    cases ready : inside.inferCode with
    | none => simp [Term.inferCode, ready] at checked
    | some value =>
      have path := (inside.cutNormal_reaches ready).lift (Term.unary rule)
        (fun step => ReductionPath.single (Term.CutStep.unary rule step))
      exact Term.after_children path rfl checked
  | _, _, .binary rule left right, code, checked => by
    cases l : left.inferCode with
    | none => simp [Term.inferCode, l] at checked
    | some a =>
      cases r : right.inferCode with
      | none => simp [Term.inferCode, l, r] at checked
      | some b =>
        have path := (left.cutNormal_reaches l).lift (fun arg => Term.binary rule arg right)
          (fun step => ReductionPath.single (Term.CutStep.binaryLeft rule step right))
        have next := (right.cutNormal_reaches r).lift (Term.binary rule (Term.given a))
          (fun step => ReductionPath.single (Term.CutStep.binaryRight rule (Term.given a) step))
        exact Term.after_children (path.trans next)
          (by simp [Term.cutReady, Term.isCutAtom]) checked
  | _, _, .compose base cap sides, code, checked => by
    cases c : cap.inferCode with
    | none => simp [Term.inferCode, c] at checked
    | some value =>
      cases s : sides.inferCode with
      | none => simp [Term.inferCode, c, s] at checked
      | some wall =>
        obtain ⟨newWall, walls, atoms⟩ := sides.cutNormalize_rows s
        have path := (cap.cutNormal_reaches c).lift (fun child => Term.compose base child sides)
          (fun step => ReductionPath.single (Term.CutStep.cap base step sides))
        have next := walls.lift (Term.compose base (Term.given value))
          (fun step => ReductionPath.single (Term.CutStep.sides base (Term.given value) step))
        exact Term.after_children (path.trans next)
          (by simp [Term.cutReady, Term.isCutAtom, atoms]) checked

theorem Rows.cutNormalize_rows : {family : Family} → {d : Nat} → (rows : Rows family d) →
    {codes : List (AnnotatedJudgementCheck.Row family.codes.language d)} → rows.inferCode = some codes →
    ∃ reduced, rows.CutSteps reduced ∧ reduced.cutAtoms = true
  | _, _, .nil, _, _ => ⟨_, .refl _, rfl⟩
  | _, _, .cons guard line tail, _, accepted => by
    cases written : line.inferCode with
    | none => simp [Rows.inferCode, written] at accepted
    | some value =>
      cases remaining : tail.inferCode with
      | none => simp [Rows.inferCode, written, remaining] at accepted
      | some codes =>
        obtain ⟨reduced, rests, atoms⟩ := tail.cutNormalize_rows remaining
        have path := (line.cutNormal_reaches written).lift (fun child => Rows.cons guard child tail)
          (fun step => ReductionPath.single (Rows.CutStep.line guard step tail))
        have next := rests.lift (Rows.cons guard (Term.given value))
          (fun step => ReductionPath.single (Rows.CutStep.tail guard (Term.given value) step))
        exact ⟨_, path.trans next, by simp [Rows.cutAtoms, Term.isCutAtom, atoms]⟩

end

def Term.CutTerminal (term : Term family d) : Prop := ∀ next, ¬ term.CutStep next

theorem Term.cutAtom_terminal {term : Term family d} (atomic : term.isCutAtom = true) :
    term.CutTerminal := by
  intro next move
  cases move with
  | principal ready checked =>
    cases term <;> simp_all [Term.isCutAtom, Term.cutReady]
  | unary _ _ => cases atomic
  | binaryLeft _ _ _ => cases atomic
  | binaryRight _ _ _ => cases atomic
  | cap _ _ _ => cases atomic
  | sides _ _ _ => cases atomic

theorem Term.cutLiteralConfluence {source left right : Term family d} {code : family.Code d}
    (checked : source.inferCode = some code) (first : source.CutSteps left) (second : source.CutSteps right) :
    ∃ join, left.CutSteps join ∧ right.CutSteps join ∧ join.CutTerminal := by
  exact ⟨.given code, left.cutNormal_reaches (first.inferCode_eq.symm.trans checked),
    right.cutNormal_reaches (second.inferCode_eq.symm.trans checked), Term.cutAtom_terminal rfl⟩

private theorem Term.CutTerminal.path_eq {source target : Term family d}
    (stopped : source.CutTerminal) (path : source.CutSteps target) : source = target := by
  cases path with
  | refl => rfl
  | more step _ => exact (stopped _ step).elim

/-- Every terminal schedule of the combined directed system ends at
the same executable atom and retains the original exact value code. -/
theorem Term.cut_terminal_output {source target : Term family d} {code : family.Code d}
    (checked : source.inferCode = some code) (path : source.CutSteps target) (stopped : target.CutTerminal) :
    source.cutNormal = some target ∧ target.isCutAtom = true := by
  have normal := target.cutNormal_reaches (path.inferCode_eq.symm.trans checked)
  have exactResult := stopped.path_eq normal
  refine ⟨?_, ?_⟩
  · simp [Term.cutNormal, checked, exactResult]
  · exact exactResult.symm ▸ (show (Term.given code).isCutAtom = true from rfl)

/-- Signed rechecking may change a code. For any finite cut reduction,
both independently normalized pulls give the same actual member. -/
theorem Term.CutSteps.reindex_join {source target : Term family d} {code : family.Code d}
    (path : source.CutSteps target) (checked : source.inferCode = some code)
    (sub : CubeSub d e) :
    ∃ first next : family.Code e,
      (source.reindex sub).CutSteps (.given first) ∧
      (target.reindex sub).CutSteps (.given next) ∧
      family.codes.denote first = family.codes.denote next := by
  obtain ⟨first, firstChecked, firstValue⟩ := source.inferCode_reindex sub checked
  obtain ⟨next, nextChecked, nextValue⟩ :=
    target.inferCode_reindex sub (path.inferCode_eq.symm.trans checked)
  exact ⟨first, next, (source.reindex sub).cutNormal_reaches firstChecked,
    (target.reindex sub).cutNormal_reaches nextChecked, firstValue.trans nextValue.symm⟩

namespace PrincipalCutExample

open Example (discreteFamily)

private abbrev questions := discreteFamily Bool
private abbrev numbers := discreteFamily Nat

private def toNumber : Unary questions numbers where
  value := ⟨fun flag => ⟨(), if flag.2 then 7 else 0⟩, fun _ _ => rfl⟩
  code flag := if flag then 7 else 0
  sound _ := rfl

private def checkedSuccessor : Binary questions numbers numbers where
  valid flag value := flag.2 = decide (0 < (value.2 : Nat))
  check flag value := flag == decide (0 < (value : Nat))
  check_iff _ _ := beq_iff_eq
  evaluate _ value _ := ⟨(), value.2 + 1⟩
  code _ value _ := value + 1
  sound _ _ _ := rfl
  valid_restrict checked _ := checked
  natural _ _ := rfl

private def flag : Term questions 1 :=
  .compose () (.given true) (.cons .top (.given true) .nil)

private def computation (invalid : Bool) : Term numbers 1 :=
  let input : Term numbers 1 := if invalid then .given 0 else .unary toNumber flag
  .compose () (.binary checkedSuccessor flag input) .nil

#guard (computation false).faceNormalize.faceWeight == 1
#guard (computation false).cutNormal.map Term.isCutAtom == some true
#guard ((computation false).cutNormal.bind Term.inferCode : Option Nat) == some 8
#guard (computation true).cutNormal.isNone

theorem empty_wall_cut_eliminates : (computation false).CutSteps (.given 8) :=
  (computation false).cutNormal_reaches rfl

end PrincipalCutExample

end NatCubical.Glue.Sections.ComposedKanInference
