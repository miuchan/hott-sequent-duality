import CubicalAnnotatedJudgementCheck

namespace NatCubical.Glue.Sections.RecursiveAnnotatedNat

open BoundSides (CubeSub Dimension)
open JudgementCompiler (Value)
open AnnotatedJudgementCheck (Language CodedMap Row RawBox natFamily terminalLanguage)
open PresheafNat (fibrantNat)

abbrev Environment (variables : Nat) := Fin variables → Nat

mutual

/-- Terms are intrinsically scoped in both ordinary variables and cube
dimensions. A side binds exactly one additional dimension. -/
inductive Term (variables : Nat) : Nat → Type
  | var : Fin variables → Term variables d
  | numeral : Nat → Term variables d
  | next : Term variables d → Term variables d
  | comp : Term variables d → Rows variables d → Term variables d

inductive Rows (variables : Nat) : Nat → Type
  | nil : Rows variables d
  | cons : Dimension d → Term variables (d+1) → Rows variables d → Rows variables d

end

mutual

def Term.reindex (sub : CubeSub d e) : Term variables d → Term variables e
  | .var index => .var index
  | .numeral value => .numeral value
  | .next term => .next (term.reindex sub)
  | .comp cap sides => .comp (cap.reindex sub) (sides.reindex sub)

def Rows.reindex (sub : CubeSub d e) : Rows variables d → Rows variables e
  | .nil => .nil
  | .cons guard line rest => .cons (guard.subst sub) (line.reindex sub.lift) (rest.reindex sub)

end

/-- The candidate numeral obtained by following caps. The checker
separately verifies every written recursive line and boundary. -/
def Term.read (env : Environment variables) : Term variables d → Nat
  | .var index => env index
  | .numeral value => value
  | .next term => term.read env + 1
  | .comp cap _ => cap.read env

theorem Term.read_reindex (env : Environment variables) (sub : CubeSub d e) (term : Term variables d) :
    (term.reindex sub).read env = term.read env := by
  cases term with
  | var _ => rfl
  | numeral _ => rfl
  | next previous =>
    exact congrArg Nat.succ (Term.read_reindex env sub previous)
  | comp cap _ => exact Term.read_reindex env sub cap
termination_by sizeOf term

abbrev CheckedValue (d value : Nat) := Value natFamily (d := d) ⟨(), value⟩

private def successorMap : Map natFamily natFamily :=
  ⟨fun value => ⟨value.1, value.2+1⟩, fun _ _ => rfl⟩

private structure CheckedLine (d : Nat) where
  guard : Dimension d
  number : Nat
  line : CheckedValue (d+1) number

/-- Codes for the recursive fields are finite typed addresses. The
higher-universe derivations live in the enclosed field table. -/
private inductive Field (d count : Nat) : Nat → Type
  | literal : Nat → Field d count stage
  | cap : Field d count d
  | side : Fin count → Field d count (d+1)

private def fieldValue (cap : Nat) (sides : List (CheckedLine d)) : Field d sides.length stage → Nat
  | .literal n => n
  | .cap => cap
  | .side i => (sides.get i).number

private def fieldLanguage {d n : Nat} (cap : CheckedValue d n) (sides : List (CheckedLine d)) : Language where
  family := natFamily
  Code stage := Field d sides.length stage
  denote field := ⟨(), fieldValue n sides field⟩
  rename field _ := .literal (fieldValue n sides field)
  rename_denote _ _ := rfl
  equal left right := fieldValue n sides left == fieldValue n sides right
  equal_iff _ _ := by
    rw [beq_iff_eq]
    exact ⟨fun h => congrArg (fun number : Nat => (⟨(), number⟩ : natFamily.At _)) h,
      fun h => congrArg (fun value : natFamily.At _ => value.2) h⟩
  derivation
    | .literal number => .given (family := natFamily) ⟨(), number⟩
    | .cap => cap
    | .side i => (sides.get i).line

private abbrev fieldOver {d n : Nat} (cap : CheckedValue d n) (sides : List (CheckedLine d)) :
    CodedMap (fieldLanguage cap sides) terminalLanguage :=
  ⟨fibrantNat.family.projection, fun _ => (), fun _ => rfl⟩

private def writtenBox {d n : Nat} (cap : CheckedValue d n) (sides : List (CheckedLine d)) :
    RawBox (fieldLanguage cap sides) terminalLanguage d where
  parameter := ()
  cap := .cap
  rows := (List.finRange sides.length).map fun i => ⟨(sides.get i).guard, .side i⟩

private def compose {d n : Nat} (cap : CheckedValue d n) (sides : List (CheckedLine d)) :
    Option (CheckedValue d n) :=
  let raw := writtenBox cap sides
  let over := fieldOver cap sides
  (raw.checkBox over).map fun (checked : RawBox.Checked over raw) =>
    let selected : Value natFamily (fibrantNat.kan.compose checked.box checked.allowed) :=
      checked.compose fibrantNat.kan
    let known : fibrantNat.kan.compose checked.box checked.allowed = ⟨(), n⟩ :=
      Sigma.ext (Unit.ext _ _) (heq_of_eq (congrArg (fun v : natFamily.At d => v.2) checked.cap_exact))
    cast (congrArg (fun value : natFamily.At d => Value natFamily value) known) selected

/-- A side of the discrete Nat presheaf agrees with the cap on every
generalized cube that activates its guard. -/
abbrev ActiveAgreement (guard : Dimension d) (side cap : Nat) :=
  ∀ {e} (sub : CubeSub d e), (Extent.formula guard).holds sub → side = cap

private theorem compose_accepted {d n : Nat} (cap : CheckedValue d n) (sides : List (CheckedLine d)) :
    (compose cap sides).isSome = true ↔
      ∀ line ∈ sides, ActiveAgreement line.guard line.number n := by
  rw [compose, Option.isSome_map, RawBox.checkBox_accepted, RawBox.check_iff]
  constructor
  · intro checked line member e sub active
    obtain ⟨i, bound, rfl⟩ := List.mem_iff_getElem.mp member
    let index : Fin sides.length := ⟨i, bound⟩
    let row : Row (fieldLanguage cap sides) d := ⟨(sides.get index).guard, .side index⟩
    have written : row ∈ (writtenBox cap sides).rows :=
      List.mem_map.mpr ⟨index, List.mem_finRange index, rfl⟩
    exact congrArg (fun value : natFamily.At e => value.2) (checked.lower row written sub active)
  · intro live
    constructor
    · rfl
    · intro row member e sub active
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp member
      exact congrArg (fun value : Nat => (⟨(), value⟩ : natFamily.At e))
        (live (sides.get i) (List.getElem_mem i.isLt) sub active)
    · intro row member e sub active
      rfl
    · change ((List.finRange sides.length).map _).Pairwise _
      rw [List.pairwise_map, List.pairwise_iff_getElem]
      intro p q pBound qBound _ e sub leftActive rightActive
      let i := (List.finRange sides.length)[p]
      let j := (List.finRange sides.length)[q]
      exact congrArg (fun value : Nat => (⟨(), value⟩ : natFamily.At (e+1)))
        ((live (sides.get i) (List.getElem_mem i.isLt) sub leftActive).trans
          (live (sides.get j) (List.getElem_mem j.isLt) sub rightActive).symm)

mutual

/-- Read every written constructor before certifying its enclosing box.
The ready graph receives the recursive cap and all recursive whole lines. -/
def Term.check (env : Environment variables) (term : Term variables d) :
    Option (CheckedValue d (term.read env)) :=
  match term with
  | .var index => some (.given (family := natFamily) ⟨(), env index⟩)
  | .numeral value => some (.given (family := natFamily) ⟨(), value⟩)
  | .next term => (term.check env).map fun child => child.mapped successorMap
  | .comp cap rows => do
    let lower ← cap.check env
    let sides ← rows.check env
    compose lower sides

private def Rows.check (env : Environment variables) (rows : Rows variables d) :
    Option (List (CheckedLine d)) :=
  match rows with
  | .nil => some []
  | .cons guard line rest => do
    let whole ← line.check env
    let sides ← rest.check env
    pure (⟨guard, line.read env, whole⟩ :: sides)

end

def Rows.boundaries (env : Environment variables) (cap : Nat) : Rows variables d → Prop
  | .nil => True
  | .cons guard line rest => ActiveAgreement guard (line.read env) cap ∧ rest.boundaries env cap

mutual

/-- Validity is hereditary, with each active Nat side equal to its cap.
Pairwise whole-line agreement then follows from the common cap. -/
def Term.Valid (env : Environment variables) : Term variables d → Prop
  | .var _ | .numeral _ => True
  | .next previous => previous.Valid env
  | .comp cap sides =>
    cap.Valid env ∧ sides.Valid env ∧ sides.boundaries env (cap.read env)

def Rows.Valid (env : Environment variables) : Rows variables d → Prop
  | .nil => True
  | .cons _ line rest => line.Valid env ∧ rest.Valid env

end

private theorem Rows.checked_boundaries (env : Environment variables) (cap : Nat)
    (rows : Rows variables d) (checked : List (CheckedLine d)) (success : rows.check env = some checked) :
    (∀ line ∈ checked, ActiveAgreement line.guard line.number cap) ↔ rows.boundaries env cap := by
  cases rows with
  | nil =>
    have : [] = checked := by simpa [Rows.check] using success
    subst checked
    simp [Rows.boundaries]
  | cons guard line rest =>
    cases lineChecked : line.check env with
    | none => simp [Rows.check, lineChecked] at success
    | some value =>
      cases restChecked : rest.check env with
      | none => simp [Rows.check, lineChecked, restChecked] at success
      | some fields =>
        have : (⟨guard, line.read env, value⟩ :: fields) = checked := by
          simpa [Rows.check, lineChecked, restChecked] using success
        subst checked
        rw [Rows.boundaries, List.forall_mem_cons, Rows.checked_boundaries env cap rest fields restChecked]
termination_by sizeOf rows

mutual

theorem Term.check_accepted (env : Environment variables) : ∀ {d} (term : Term variables d),
    (term.check env).isSome = true ↔ term.Valid env
  | _, .var _ => by simp [Term.check, Term.Valid, Option.isSome]
  | _, .numeral _ => by simp [Term.check, Term.Valid, Option.isSome]
  | _, .next previous => by
    have valid := previous.check_accepted env
    cases h : previous.check env <;> simp [Term.check, Term.Valid, h, ← valid, Option.isSome] <;> rfl
  | _, .comp cap sides => by
    have lower := cap.check_accepted env
    have whole := sides.check_accepted env
    cases capChecked : cap.check env with
    | none => simp [Term.check, Term.Valid, capChecked, ← lower]
    | some value =>
      cases sidesChecked : sides.check env with
      | none => simp [Term.check, Term.Valid, capChecked, sidesChecked, ← whole]
      | some fields =>
        simp [Term.check, Term.Valid, capChecked, sidesChecked, ← lower, ← whole]
        exact (compose_accepted value fields).trans
          (sides.checked_boundaries env (cap.read env) fields sidesChecked)
termination_by _ term => sizeOf term

private theorem Rows.check_accepted (env : Environment variables) : ∀ {d} (rows : Rows variables d),
    (rows.check env).isSome = true ↔ rows.Valid env
  | _, .nil => by simp [Rows.check, Rows.Valid]
  | _, .cons _ line rest => by
    have lineValid := line.check_accepted env
    have restValid := rest.check_accepted env
    cases lineChecked : line.check env <;> cases restChecked : rest.check env <;>
      simp [Rows.check, Rows.Valid, lineChecked, restChecked, ← lineValid, ← restValid]
termination_by _ rows => sizeOf rows

end

theorem Rows.boundaries_reindex (env : Environment variables) (cap : Nat) :
    ∀ {d e} (rows : Rows variables d) (sub : CubeSub d e),
      rows.boundaries env cap → (rows.reindex sub).boundaries env cap
  | _, _, .nil, _, _ => trivial
  | _, _, .cons guard line rest, sub, known => by
    rw [Rows.reindex, Rows.boundaries]
    refine ⟨?_, Rows.boundaries_reindex env cap rest sub known.2⟩
    intro f probe active
    rw [Term.read_reindex]
    rw [← Extent.formula_pull] at active
    exact known.1 (sub.thenDo probe) active
termination_by _ _ rows _ _ => sizeOf rows

mutual

theorem Term.Valid.reindex (env : Environment variables) :
    ∀ {d e} (term : Term variables d) (sub : CubeSub d e), term.Valid env → (term.reindex sub).Valid env
  | _, _, .var _, _, _ => trivial
  | _, _, .numeral _, _, _ => trivial
  | _, _, .next previous, sub, known => Term.Valid.reindex env previous sub known
  | _, _, .comp cap sides, sub, known => by
    rw [Term.reindex, Term.Valid, Term.read_reindex]
    exact ⟨Term.Valid.reindex env cap sub known.1, Rows.Valid.reindex env sides sub known.2.1,
      Rows.boundaries_reindex env (cap.read env) sides sub known.2.2⟩
termination_by _ _ term _ _ => sizeOf term

theorem Rows.Valid.reindex (env : Environment variables) :
    ∀ {d e} (rows : Rows variables d) (sub : CubeSub d e), rows.Valid env → (rows.reindex sub).Valid env
  | _, _, .nil, _, _ => trivial
  | _, _, .cons _ line rest, sub, known =>
    ⟨Term.Valid.reindex env line sub.lift known.1, Rows.Valid.reindex env rest sub known.2⟩
termination_by _ _ rows _ _ => sizeOf rows

end

theorem Term.check_reindex (env : Environment variables) (term : Term variables d) (sub : CubeSub d e)
    (accepted : (term.check env).isSome = true) : ((term.reindex sub).check env).isSome = true :=
  ((term.reindex sub).check_accepted env).mpr
    (Term.Valid.reindex env term sub ((term.check_accepted env).mp accepted))

def Term.run (env : Environment variables) (term : Term variables d) : Option Nat :=
  (term.check env).map fun checked => checked.compile.canonical.val.2

theorem Term.run_exact (env : Environment variables) (term : Term variables d)
    (checked : CheckedValue d (term.read env)) (success : term.check env = some checked) :
    term.run env = some (term.read env) := by
  rw [Term.run, success]
  exact congrArg some (congrArg (fun value : natFamily.At d => value.2) checked.compile.canonical.property)

theorem Term.run_reindex (env : Environment variables) (term : Term variables d) (sub : CubeSub d e)
    (accepted : (term.check env).isSome = true) : (term.reindex sub).run env = term.run env := by
  have after := term.check_reindex env sub accepted
  cases original : term.check env with
  | none => simp [original] at accepted
  | some value =>
    cases pulled : (term.reindex sub).check env with
    | none => simp [pulled] at after
    | some result =>
      rw [Term.run_exact env term value original, Term.run_exact env (term.reindex sub) result pulled,
        Term.read_reindex]

theorem Term.terminal (env : Environment variables) (term : Term variables d)
    (checked : CheckedValue d (term.read env))
    {state : ReadyCuts.State checked.compile.program}
    (reached : ReadyCuts.Reaches (ReadyCuts.initial checked.compile.program) state)
    (terminalState : ReadyCuts.Terminal state) :
    ((state.values checked.compile.root).map (cast checked.compile.resultType)).map (fun v => v.val.2) =
      some (term.read env) := by
  rw [checked.compile.terminal_value reached terminalState]
  exact congrArg some (congrArg (fun value : natFamily.At d => value.2) checked.compile.canonical.property)

namespace Examples

private def env (first second : Nat) : Environment 2 :=
  fun index => Fin.cases first (fun _ => second) index

private def cap : Term 2 1 :=
  .comp (.next (.var 0)) (.cons (.literal 0 true) (.next (.var 0)) .nil)

private def wholeLine : Term 2 2 :=
  .comp (.next (.var 1)) (.cons (.literal 0 true) (.next (.var 1)) .nil)

private def accepted : Term 2 1 :=
  .comp cap (.cons (.literal 0 false) wholeLine
    (.cons (.literal 0 true) (.next (.var 0)) .nil))

private def malformedLine : Term 2 2 :=
  .comp (.next (.var 1)) (.cons .top (.numeral 19) .nil)

private def rejected : Term 2 1 :=
  .comp cap (.cons .bottom malformedLine .nil)

private def reversal : CubeSub 1 1 := fun _ => .literal 0 false

private def graphSize (env : Environment variables) (term : Term variables d) : Option Nat :=
  (term.check env).map fun value => value.compile.program.count

#guard accepted.run (env 3 3) == some 4
#guard accepted.run (env 4 4) == some 5
#guard accepted.run (env 3 4) == none
#guard (accepted.reindex reversal).run (env 3 3) == some 4
#guard rejected.read (env 3 3) == 4
#guard rejected.run (env 3 3) == none
#guard graphSize (env 3 3) accepted |>.any (· > 20)

end Examples

end NatCubical.Glue.Sections.RecursiveAnnotatedNat
