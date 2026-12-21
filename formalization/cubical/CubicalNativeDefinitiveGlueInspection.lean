import CubicalNativeSourceRegisteredExecution

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.DefinitiveGlueInspection

open ScheduledRussellProducts (Small)
open NativeCutProof (ComputedPathBeta OrdinaryBeta DeclaredPathRoot GlueBeta KanFullBeta glueRedex)
open NativeCutProof.NatNormalization
open NativeJudgement.StepSearch (Inspection)
open GeneratedFormation.SourceRegistration (Compare Table buildProof exposeGlue expose_glue_available)
open ScopedGlueElimination (Head readIntroduction)
open Integrated.Partial (LocalChecks)

set_option maxHeartbeats 1100000

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {A : Small c} {a : Section A}

set_option allowUnsafeReducibility true in
attribute [local reducible] pack

private def topRule : NativeJudgement.RuleTree → NativeJudgement.Rule
  | .node head _ => head

private theorem no_other_root {first next : NativeCutProof scope}
    (head : topRule first.proof.tree = .unglue)
    (move : ComputedPathBeta first next ∨ OrdinaryBeta first next ∨ DeclaredPathRoot first next ∨
      KanFullBeta first next ∨ LeafRoot first next) : False := by
  rcases move with path | ordinary | declared | kan | nat
  · cases path <;> cases head
  · cases ordinary <;> cases head
  · cases declared <;> cases head
  · cases kan <;> cases head
  · cases nat <;> cases head

private theorem of_glue_root {first next : NativeCutProof scope} (move : GlueBeta first next) : Nonempty (Head first) := by
  cases move with
  | checked formed base part valid selected =>
    exact ⟨.checked formed base part valid selected⟩
  | identity formed base part valid selected =>
    exact ⟨.checked formed (.convert formed.base (FibrantIso.identity _) base) part valid rfl⟩

/-- A root of the ordinary strategy at the original unglue comes from
    its literal checked Glue introduction. The special identity-base
    root has the same admitted introduction as the ordinary Glue root. -/
theorem required (formed : DependentGlue.Formation c) {member : Section formed.type}
    (operand : NativeJudgement true scope member) {after}
    (move : strategyRoots.moves (.unglue formed operand) after) :
    Nonempty (Head (pack (.unglue formed operand))) := by
  change (((ComputedPathBeta _ _ ∨ OrdinaryBeta _ _) ∨ DeclaredPathRoot _ _) ∨
    (GlueBeta _ _ ∨ KanFullBeta _ _)) ∨ LeafRoot (pack (.unglue formed operand)) (pack after) at move
  rcases move with ((((path | ordinary) | declared) | (glue | kan)) | nat)
  · exact (no_other_root rfl (.inl path)).elim
  · exact (no_other_root rfl (.inr (.inl ordinary))).elim
  · exact (no_other_root rfl (.inr (.inr (.inl declared)))).elim
  · exact of_glue_root glue
  · exact (no_other_root rfl (.inr (.inr (.inr (.inl kan))))).elim
  · exact (no_other_root rfl (.inr (.inr (.inr (.inr nat))))).elim

/-- The exact ordinary rule demands the literal cut-free introduction,
    the independently checked Glue annotation and the base formation. -/
def Literal : NativeCutProof scope → Prop
  | ⟨_, _, .unglue formed operand⟩ =>
    ∃ read, readIntroduction operand = some read ∧
      read.val.formed = formed ∧ read.val.base.formation = read.val.formed.base
  | _ => False

theorem head_literal {proof : NativeCutProof scope} (head : Head proof) : Literal proof := by
  cases head with
  | checked formed base part fits same =>
    let intro : ScopedGlueElimination.Introduction scope := ⟨formed, _, _, base, part, fits⟩
    refine ⟨⟨intro, rfl⟩, ?_, rfl, same⟩
    simp only [readIntroduction, AutomaticOrdinary.cutFree_replays, Option.bind_eq_bind, Option.bind_some,
      intro]
    rfl

theorem requiredLiteral (formed : DependentGlue.Formation c) {member : Section formed.type}
    (operand : NativeJudgement true scope member) {after}
    (move : strategyRoots.moves (.unglue formed operand) after) :
    Literal (pack (.unglue formed operand)) := by
  obtain ⟨head⟩ := required formed operand move
  exact head_literal head

theorem excludes_without_introduction (formed : DependentGlue.Formation c) {member : Section formed.type}
    (operand : NativeJudgement true scope member) (missing : readIntroduction operand = none) :
    ∀ next, ¬ strategyRoots.moves (.unglue formed operand) next := by
  intro next move
  obtain ⟨read, reads, _, _⟩ := requiredLiteral formed operand move
  rw [missing] at reads
  contradiction

theorem excludes_disagreeing (formed : DependentGlue.Formation c) {member : Section formed.type}
    (operand : NativeJudgement true scope member) {read}
    (found : readIntroduction operand = some read)
    (wrong : read.val.formed ≠ formed ∨ read.val.base.formation ≠ read.val.formed.base) :
    ∀ next, ¬ strategyRoots.moves (.unglue formed operand) next := by
  intro next move
  obtain ⟨literal, reads, form, base⟩ := requiredLiteral formed operand move
  have same := Option.some.inj (reads.symm.trans found)
  subst read
  exact wrong.elim (fun refused => refused form) (fun refused => refused base)

variable (probe : Compare) (initial : Table)

private theorem expose_required {first : NativeCutProof scope} (head : Head first)
    (available : (buildProof probe initial first).isSome = true) :
    (exposeGlue probe initial first).isSome = true := by
  cases head with
  | checked formed base part fits same => exact expose_glue_available probe initial formed base part fits same available

private def answer {proof : NativeJudgement true scope a} (head : Head (pack proof)) :
    {next // strategyRoots.moves proof next} :=
  (RegisteredRootResponses.align (.inl (.inr (.inl head.beta)))).val

private abbrev QueryAnswer (proof : NativeJudgement true scope a) := Inspection strategyRoots.moves proof

/-- When the actual finite source inventory can be named, decide the
    entire ordinary strategy family at the original unglue. A negative
    has checked every original rule at this proof, including the
    special identity-base Glue root. -/
def atUnglue (formed : DependentGlue.Formation c) {member : Section formed.type}
    (operand : NativeJudgement true scope member)
    (available : (buildProof probe initial (pack (.unglue formed operand))).isSome = true) :
    QueryAnswer (.unglue formed operand) :=
  match read : exposeGlue probe initial (pack (.unglue formed operand)) with
  | some head => .found (answer head)
  | none => .absent fun next move => by
    obtain ⟨head⟩ := required formed operand move
    have selected := expose_required probe initial head available
    rw [read] at selected
    contradiction

theorem atUnglue_found_iff (formed : DependentGlue.Formation c) {member : Section formed.type}
    (operand : NativeJudgement true scope member)
    (available : (buildProof probe initial (pack (.unglue formed operand))).isSome = true) :
    (∃ chosen, atUnglue probe initial formed operand available = .found chosen) ↔
      ∃ next, strategyRoots.moves (.unglue formed operand) next := by
  constructor
  · rintro ⟨picked, _⟩
    exact ⟨picked.val, picked.property⟩
  · rintro ⟨_, move⟩
    obtain ⟨head⟩ := required formed operand move
    obtain ⟨ready, reads⟩ := Option.isSome_iff_exists.mp (expose_required probe initial head available)
    refine ⟨answer ready, ?_⟩
    unfold atUnglue
    split
    · rename_i chosen read
      have same := Option.some.inj (read.symm.trans reads)
      subst chosen
      rfl
    · rename_i notFound
      rw [reads] at notFound
      contradiction

theorem atUnglue_absent_iff (formed : DependentGlue.Formation c) {member : Section formed.type}
    (operand : NativeJudgement true scope member)
    (available : (buildProof probe initial (pack (.unglue formed operand))).isSome = true) :
    (∃ excludes, atUnglue probe initial formed operand available = .absent excludes) ↔
      (∀ next, ¬ strategyRoots.moves (.unglue formed operand) next) := by
  constructor
  · rintro ⟨excludes, _⟩
    exact excludes
  · intro excludes
    generalize read : atUnglue probe initial formed operand available = decision
    cases decision with
    | found witness => exact (excludes witness.val witness.property).elim
    | absent reason => exact ⟨reason, rfl⟩

/-- A failed finite comparison leaves the query open. Other heads
    continue to use their own family readers. -/
def fresh : {A : Small c} → {a : Section A} →
    (proof : NativeJudgement true scope a) → Option (QueryAnswer proof)
  | _, _, .unglue formed operand =>
    if available : (buildProof probe initial (pack (.unglue formed operand))).isSome = true then
      some (atUnglue probe initial formed operand available)
    else if missing : readIntroduction operand = none then
      some (.absent (excludes_without_introduction formed operand missing))
    else none
  | _, _, _ => none

theorem fresh_available (formed : DependentGlue.Formation c) {member : Section formed.type}
    (operand : NativeJudgement true scope member)
    (available : (buildProof probe initial (pack (.unglue formed operand))).isSome = true) :
    fresh probe initial (.unglue formed operand) = some (atUnglue probe initial formed operand available) := by
  simp only [fresh, dite_eq_left available]

theorem fresh_unavailable (formed : DependentGlue.Formation c) {member : Section formed.type}
    (operand : NativeJudgement true scope member)
    (available : buildProof probe initial (pack (.unglue formed operand)) = none)
    {read} (found : readIntroduction operand = some read) :
    fresh probe initial (.unglue formed operand) = none := by
  simp only [fresh, available, Option.isSome_none, Bool.false_eq_true, dite_false, found, reduceCtorEq]

theorem fresh_noLiteral (formed : DependentGlue.Formation c) {member : Section formed.type}
    (operand : NativeJudgement true scope member) (missing : readIntroduction operand = none) :
    fresh probe initial (.unglue formed operand) =
      some (.absent (excludes_without_introduction formed operand missing)) := by
  by_cases available : (buildProof probe initial (pack (.unglue formed operand))).isSome = true
  · obtain ⟨refuted, exactRead⟩ := (atUnglue_absent_iff probe initial formed operand available).mpr
      (excludes_without_introduction formed operand missing)
    rw [fresh_available probe initial formed operand available, exactRead]
  · simp only [fresh, dite_eq_right available, dite_eq_left missing]

/-- Fill just the original ordinary-family gaps at Glue eliminations. -/
def withGlue (checks : LocalChecks) : LocalChecks :=
  {checks with ordinary := fun proof eligible => (checks.ordinary proof eligible).orElse fun _ => fresh probe initial proof}

theorem withGlue_available (checks : LocalChecks) (formed : DependentGlue.Formation c) {member : Section formed.type}
    (operand : NativeJudgement true scope member) (eligible : principalHead (.unglue formed operand) = true)
    (missing : checks.ordinary (.unglue formed operand) eligible = none)
    (available : (buildProof probe initial (pack (.unglue formed operand))).isSome = true) :
    (withGlue probe initial checks).ordinary (.unglue formed operand) eligible =
      some (atUnglue probe initial formed operand available) := by
  simp only [withGlue, missing, Option.orElse_none, fresh_available probe initial formed operand available]

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.DefinitiveGlueInspection
