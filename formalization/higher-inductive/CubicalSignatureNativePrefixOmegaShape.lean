import CubicalPrincipalMatchingTransfinite

namespace NatCubical.Glue.Sections.SignatureNativePrefixOmegaShape

open PrincipalMatching (OrdinalShape DirectedStages)

/-- Strict order on the finite stages and one new limit stage. -/
def before : Option Nat → Option Nat → Prop
  | some a, some b => a < b
  | some _, none => True
  | none, _ => False

private theorem finite_accessible (n : Nat) : Acc before (some n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    refine Acc.intro (some n) ?_
    intro a below
    cases a with
    | none => exact False.elim below
    | some a => exact ih a below

private theorem before_wellFounded : WellFounded before := by
  refine ⟨?_⟩
  intro n
  cases n with
  | some n => exact finite_accessible n
  | none =>
    refine Acc.intro none ?_
    intro a below
    cases a with
    | none => exact False.elim below
    | some a => exact finite_accessible a

/-- The well-founded ordinal shape of order type ω + 1. -/
def omegaPlusOne : OrdinalShape where
  Index := Option Nat
  before := before
  wellFounded := before_wellFounded
  trans := by
    intro a b c first next
    cases a <;> cases b <;> cases c <;>
      first | exact False.elim first | exact False.elim next | exact True.intro | exact Nat.lt_trans first next
  trichotomy := by
    intro a b
    cases a with
    | none =>
      cases b with
      | none => exact Or.inr (Or.inl rfl)
      | some b => exact Or.inr (Or.inr True.intro)
    | some a =>
      cases b with
      | none => exact Or.inl True.intro
      | some b =>
        rcases Nat.lt_trichotomy a b with first | same | next
        · exact Or.inl first
        · exact Or.inr (Or.inl (congrArg some same))
        · exact Or.inr (Or.inr next)

abbrev finite (n : Nat) : omegaPlusOne.Index := some n

abbrev limit : omegaPlusOne.Index := none

theorem finite_before (a b : Nat) : omegaPlusOne.before (finite a) (finite b) ↔ a < b := Iff.rfl

theorem finite_before_limit (n : Nat) : omegaPlusOne.before (finite n) limit := True.intro

theorem not_limit_before (a : omegaPlusOne.Index) : ¬ omegaPlusOne.before limit a :=
  fun impossible => impossible

theorem before_limit_iff (a : omegaPlusOne.Index) :
    omegaPlusOne.before a limit ↔ ∃ n, a = finite n := by
  cases a with
  | none =>
    refine ⟨False.elim, ?_⟩
    rintro ⟨_, different⟩
    cases different
  | some n => exact ⟨fun _ => ⟨n, rfl⟩, fun _ => True.intro⟩

theorem finite_reaches (a b : Nat) : omegaPlusOne.atOrBefore (finite a) (finite b) ↔ a ≤ b := by
  constructor
  · rintro (same | lower)
    · exact Nat.le_of_eq (Option.some.inj same)
    · exact Nat.le_of_lt lower
  · intro reaches
    by_cases same : a = b
    · exact Or.inl (congrArg some same)
    · exact Or.inr (Nat.lt_of_le_of_ne reaches same)

abbrev zeroBelow : {a : omegaPlusOne.Index // omegaPlusOne.before a limit} :=
  ⟨finite 0, finite_before_limit 0⟩

abbrev lower : DirectedStages := omegaPlusOne.predecessors limit zeroBelow

def stageOf (n : Nat) : lower.Stage := ⟨finite n, finite_before_limit n⟩

def stageNumber : lower.Stage → Nat
  | ⟨some n, _⟩ => n
  | ⟨none, impossible⟩ => False.elim impossible

@[simp]
theorem stageNumber_stageOf (n : Nat) : stageNumber (stageOf n) = n := rfl

@[simp]
theorem stageOf_stageNumber (a : lower.Stage) : stageOf (stageNumber a) = a := by
  rcases a with ⟨a, below⟩
  cases a with
  | none => exact False.elim below
  | some a => rfl

theorem stage_reaches (a b : Nat) : lower.reaches (stageOf a) (stageOf b) ↔ a ≤ b :=
  finite_reaches a b

theorem stageNumber_reaches (a b : lower.Stage) : lower.reaches a b ↔ stageNumber a ≤ stageNumber b := by
  calc
    lower.reaches a b ↔ lower.reaches (stageOf (stageNumber a)) (stageOf (stageNumber b)) := by simp
    _ ↔ stageNumber a ≤ stageNumber b := stage_reaches (stageNumber a) (stageNumber b)

/-- Each actual predecessor of the top lies strictly below another
    predecessor. The top is a limit stage, not a finite successor. -/
theorem no_last_predecessor (a : omegaPlusOne.Index) (below : omegaPlusOne.before a limit) :
    ∃ b, omegaPlusOne.before a b ∧ omegaPlusOne.before b limit := by
  obtain ⟨n, rfl⟩ := (before_limit_iff a).mp below
  exact ⟨finite (n + 1), Nat.lt_succ_self n, finite_before_limit (n + 1)⟩

/-- The predecessor system at ω has every finite bound but has no bound
    for the table indexing all finite stages. -/
theorem not_countably_bounded : ¬ lower.HasCommonBound Nat := by
  intro bounded
  obtain ⟨a, above⟩ := bounded stageOf
  have canReach := (stageNumber_reaches _ _).mp (above (stageNumber a + 1))
  exact (Nat.not_succ_le_self (stageNumber a)) canReach

end NatCubical.Glue.Sections.SignatureNativePrefixOmegaShape
