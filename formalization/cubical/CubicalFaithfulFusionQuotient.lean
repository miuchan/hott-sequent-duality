import CubicalOpenFusionConfluence

namespace NatCubical.Glue.Sections.FaithfulCodeQuotient

open BoundSides (CubeSub)
open ComposedKanInference (Family Unary)
open ComposedKanInference.NestedSystems.OpenPrograms
open SimpleFunctions (ReductionJoin ReductionPath)

variable {Γ Δ : List Family} {original : Family} {d e : Nat}

mutual

theorem quote_reflect_fusion : {Γ : List Family} → {original : Family} → {d : Nat} →
    (term : OpenExpr Γ original d) → {next : OpenExpr (Γ.map family) (family original) d} →
    UnaryFusion (quoteOpen term) next →
      ∃ before, UnaryFusion term before ∧ quoteOpen before = next
  | _, _, _, .closed _, _, move => by cases move
  | _, _, _, .var _, _, move => by cases move
  | _, _, _, .unary rule child, _, move => by
    have inside := fun {after} (step : UnaryFusion (quoteOpen child) after) => quote_reflect_fusion child step
    cases child <;> cases move
    case principal => exact ⟨_, .principal _ _ _, by simp only [quoteOpen, Unary.quote_thenRule]⟩
    all_goals
      rename_i step
      obtain ⟨_, prior, quoted⟩ := inside step
      exact ⟨_, .unary rule prior, by simp only [quoteOpen, quoted]⟩
  | _, _, _, .binary rule left right, _, move => by
    cases move with
    | binaryLeft _ _ nested =>
      obtain ⟨_, before, quoted⟩ := quote_reflect_fusion left nested
      exact ⟨_, .binaryLeft rule right before, by simp only [quoteOpen, quoted]⟩
    | binaryRight _ _ nested =>
      obtain ⟨_, before, quoted⟩ := quote_reflect_fusion right nested
      exact ⟨_, .binaryRight rule left before, by simp only [quoteOpen, quoted]⟩
  | _, _, _, .compose base cap sides, _, move => by
    cases move with
    | cap _ _ nested =>
      obtain ⟨_, before, quoted⟩ := quote_reflect_fusion cap nested
      exact ⟨_, .cap base sides before, by simp only [quoteOpen, quoted]⟩
    | sides _ _ nested =>
      obtain ⟨_, before, quoted⟩ := quote_reflect_line_fusion sides nested
      exact ⟨_, .sides base cap before, by simp only [quoteOpen, quoted]⟩
  | _, _, _, .system base points, _, move => by
    cases move with
    | points _ nested =>
      obtain ⟨_, before, quoted⟩ := quote_reflect_point_fusion points nested
      exact ⟨_, .points base before, by simp only [quoteOpen, quoted]⟩
  | _, _, _, .cut arg body, _, move => by
    cases move with
    | cutArgument _ nested =>
      obtain ⟨_, before, quoted⟩ := quote_reflect_fusion arg nested
      exact ⟨_, .cutArgument body before, by simp only [quoteOpen, quoted]⟩
    | cutBody _ nested =>
      obtain ⟨_, before, quoted⟩ := quote_reflect_fusion body nested
      exact ⟨_, .cutBody arg before, by simp only [quoteOpen, quoted]⟩

theorem quote_reflect_line_fusion : {Γ : List Family} → {original : Family} → {d : Nat} →
    (terms : OpenLines Γ original d) → {next : OpenLines (Γ.map family) (family original) d} →
    LineFusion (quoteOpenLines terms) next → ∃ before, LineFusion terms before ∧ quoteOpenLines before = next
  | _, _, _, .nil, _, move => by cases move
  | _, _, _, .cons guard line tail, _, move => by
    cases move with
    | head _ _ nested =>
      obtain ⟨_, before, quoted⟩ := quote_reflect_fusion line nested
      exact ⟨_, .head guard tail before, by simp only [quoteOpenLines, quoted]⟩
    | tail _ _ nested =>
      obtain ⟨_, before, quoted⟩ := quote_reflect_line_fusion tail nested
      exact ⟨_, .tail guard line before, by simp only [quoteOpenLines, quoted]⟩

theorem quote_reflect_point_fusion : {Γ : List Family} → {original : Family} → {d : Nat} →
    (terms : OpenPoints Γ original d) → {next : OpenPoints (Γ.map family) (family original) d} →
    PointFusion (quoteOpenPoints terms) next → ∃ before, PointFusion terms before ∧ quoteOpenPoints before = next
  | _, _, _, .nil, _, move => by cases move
  | _, _, _, .cons guard point tail, _, move => by
    cases move with
    | head _ _ nested =>
      obtain ⟨_, before, quoted⟩ := quote_reflect_fusion point nested
      exact ⟨_, .head guard tail before, by simp only [quoteOpenPoints, quoted]⟩
    | tail _ _ nested =>
      obtain ⟨_, before, quoted⟩ := quote_reflect_point_fusion tail nested
      exact ⟨_, .tail guard point before, by simp only [quoteOpenPoints, quoted]⟩

end

theorem quote_computationsWithFusion {first next : OpenExpr Γ original d}
    (path : ComputationsWithFusion first next) : ComputationsWithFusion (quoteOpen first) (quoteOpen next) :=
  path.lift quoteOpen (fun move =>
    move.elim (fun old => (quote_computation_paths (.single old)).lift id (fun step => .single (.inl step)))
      (fun fusion => .single (.inr (quoteFusion fusion))))

theorem quote_reflect_computationWithFusion {first : OpenExpr Γ original d}
    {next : OpenExpr (Γ.map family) (family original) d}
    (move : ComputationWithFusion (quoteOpen first) next) :
    ∃ after, ComputationWithFusion first after ∧ quoteOpen after = next := by
  rcases move with old | fuse
  · obtain ⟨after, moved, quoted⟩ := quote_reflect_step old
    exact ⟨after, .inl moved, quoted⟩
  · obtain ⟨after, moved, quoted⟩ := quote_reflect_fusion first fuse
    exact ⟨after, .inr moved, quoted⟩

private theorem lift_computationsWithFusion
    {start finish : OpenExpr (Γ.map family) (family original) d}
    (path : ComputationsWithFusion start finish) (original : OpenExpr Γ original d)
    (same : quoteOpen original = start) :
    ∃ after, ComputationsWithFusion original after ∧ quoteOpen after = finish := by
  induction path generalizing original with
  | refl => exact ⟨original, .refl _, same⟩
  | more move _ tail =>
    rw [← same] at move
    obtain ⟨middle, moved, quoted⟩ := quote_reflect_computationWithFusion move
    obtain ⟨result, steps, endQuote⟩ := tail middle quoted
    exact ⟨result, .more moved steps, endQuote⟩

theorem quote_reflect_computationsWithFusion {first : OpenExpr Γ original d}
    {next : OpenExpr (Γ.map family) (family original) d}
    (path : ComputationsWithFusion (quoteOpen first) next) :
    ∃ after, ComputationsWithFusion first after ∧ quoteOpen after = next :=
  lift_computationsWithFusion path first rfl

theorem quote_fusionTerminal {term : OpenExpr Γ original d} (terminal : term.fusionTerminal) :
    (quoteOpen term).fusionTerminal := by
  intro next move
  obtain ⟨after, moved, _⟩ := quote_reflect_computationWithFusion move
  exact terminal after moved

theorem quote_normalizeWithFusion (term : OpenExpr Γ original d) :
    (quoteOpen term).normalizeWithFusion.normal = quoteOpen term.normalizeWithFusion.normal :=
  OpenExpr.normalizeWithFusion_unique (quoteOpen_strict term) (quoteOpen_faithful term)
    (quote_computationsWithFusion term.normalizeWithFusion.path)
    (quote_fusionTerminal term.normalizeWithFusion.terminal)

namespace SourceQuotient

abbrev StepsWithFusion {Γ : List Family} {original : Family} {d : Nat} :=
  ReductionPath (StepWithFusion (Γ := Γ) (original := original) (d := d))

theorem present_pathsWithFusion {first next : OpenExpr Γ original d} (path : ComputationsWithFusion first next) :
    StepsWithFusion (present first) (present next) :=
  path.lift present (fun step =>
    step.elim (fun old => (paths_present (.single old)).lift id (fun move => .single (.inl move)))
      (fun fuse => .single (fusion_presents fuse)))

theorem stepsWithFusion_iff_written {first next : SourceQuotient Γ original d} :
    StepsWithFusion first next ↔ ComputationsWithFusion first.written next.written := by
  constructor
  · intro path
    exact path.lift written (fun move => .single move)
  · revert first next
    intro first next
    refine Quotient.inductionOn₂ first next ?_
    intro first next path
    obtain ⟨after, actual, quoted⟩ := quote_reflect_computationsWithFusion path
    have equal : present after = present next := written_injective quoted
    change StepsWithFusion (present first) (present next)
    rw [← equal]
    exact present_pathsWithFusion actual

theorem confluenceWithFusion {first left right : SourceQuotient Γ original d}
    (l : StepsWithFusion first left) (r : StepsWithFusion first right) : ReductionJoin StepWithFusion left right := by
  revert l r
  refine Quotient.inductionOn first ?_
  intro term l r
  obtain ⟨join, fromLeft, fromRight⟩ := computationsWithFusion_confluent
    (quoteOpen_strict term) (quoteOpen_faithful term)
    (stepsWithFusion_iff_written.mp l) (stepsWithFusion_iff_written.mp r)
  obtain ⟨after, _, quoted⟩ := quote_reflect_computationsWithFusion
    ((stepsWithFusion_iff_written.mp l).trans fromLeft)
  refine ⟨present after, stepsWithFusion_iff_written.mpr ?_, stepsWithFusion_iff_written.mpr ?_⟩
  · change ComputationsWithFusion left.written (quoteOpen after)
    rwa [quoted]
  · change ComputationsWithFusion right.written (quoteOpen after)
    rwa [quoted]

def normalizeWithFusion (term : SourceQuotient Γ original d) : SourceQuotient Γ original d :=
  Quotient.lift (fun representative => present representative.normalizeWithFusion.normal)
    (fun first next same => written_injective (by
      rw [written_present, written_present, ← quote_normalizeWithFusion first, ← quote_normalizeWithFusion next]
      exact congrArg (fun expr : OpenExpr (Γ.map family) (family original) d =>
        expr.normalizeWithFusion.normal) same)) term

theorem normalizeWithFusion_path (term : SourceQuotient Γ original d) :
    StepsWithFusion term term.normalizeWithFusion := by
  refine Quotient.inductionOn term ?_
  intro representative
  exact present_pathsWithFusion representative.normalizeWithFusion.path

theorem normalizeWithFusion_terminal (term : SourceQuotient Γ original d) :
    ∀ next, ¬ StepWithFusion term.normalizeWithFusion next := by
  refine Quotient.inductionOn term ?_
  intro representative next move
  exact quote_fusionTerminal representative.normalizeWithFusion.terminal _ move

theorem normalizeWithFusion_unique (term : SourceQuotient Γ original d) {result : SourceQuotient Γ original d}
    (path : StepsWithFusion term result) (terminal : ∀ after, ¬ StepWithFusion result after) :
    term.normalizeWithFusion = result := by
  obtain ⟨_, left, right⟩ := confluenceWithFusion term.normalizeWithFusion_path path
  exact (left.eq_of_normal term.normalizeWithFusion_terminal).trans (right.eq_of_normal terminal).symm

theorem normal_formsWithFusion_eq {first next : SourceQuotient Γ original d}
    (path : StepsWithFusion first next) : first.normalizeWithFusion = next.normalizeWithFusion :=
  first.normalizeWithFusion_unique (path.trans next.normalizeWithFusion_path)
    next.normalizeWithFusion_terminal

theorem normalizeWithFusion_cutFree (term : SourceQuotient Γ original d)
    (representative : OpenExpr Γ original d) (same : present representative = term.normalizeWithFusion) :
    representative.cutFree = true := by
  apply terminal_representative_cutFree
  intro next move
  exact term.normalizeWithFusion_terminal next (same ▸ (Or.inl move : StepWithFusion (present representative) next))

theorem StepsWithFusion.inferAt_eq {first next : SourceQuotient Γ original d}
    (path : StepsWithFusion first next) (env : Environment Γ d) (probe : CubeSub d e) :
    first.inferAt env probe = next.inferAt env probe := by
  induction path with
  | refl => rfl
  | more move _ tail => exact (StepWithFusion.inferAt_eq move env probe).trans tail

theorem normalizeWithFusion_inferAt (term : SourceQuotient Γ original d) (env : Environment Γ d)
    (probe : CubeSub d e) :
    term.normalizeWithFusion.inferAt env probe = term.inferAt env probe :=
  (StepsWithFusion.inferAt_eq term.normalizeWithFusion_path env probe).symm

theorem stepWithFusion_mixed (substitution : MixedSubstitution Γ Δ d e)
    {first next : SourceQuotient Γ original d} (move : StepWithFusion first next) :
    StepsWithFusion (act substitution first) (act substitution next) := by
  rcases move with old | fuse
  · exact (mixed_paths substitution (.single old)).lift id (fun step => .single (.inl step))
  · revert fuse
    refine Quotient.inductionOn₂ first next ?_
    intro first next fuse
    obtain ⟨after, reduced, quoted⟩ := quote_reflect_fusion first fuse
    have same : present after = present next := written_injective quoted
    have moved := fusion_presents (reduced.mixed substitution)
    exact .single ((congrArg (act substitution) same) ▸ moved)

theorem mixed_pathsWithFusion (substitution : MixedSubstitution Γ Δ d e)
    {first next : SourceQuotient Γ original d} (path : StepsWithFusion first next) :
    StepsWithFusion (act substitution first) (act substitution next) :=
  path.lift (act substitution) (stepWithFusion_mixed substitution)

theorem normalizeWithFusion_act (substitution : MixedSubstitution Γ Δ d e) (term : SourceQuotient Γ original d) :
    (act substitution term.normalizeWithFusion).normalizeWithFusion = (act substitution term).normalizeWithFusion := by
  let acted := act substitution term.normalizeWithFusion
  exact ((act substitution term).normalizeWithFusion_unique
    ((mixed_pathsWithFusion substitution term.normalizeWithFusion_path).trans acted.normalizeWithFusion_path)
    acted.normalizeWithFusion_terminal).symm

end SourceQuotient

namespace MixedFusionExample

open ComposedKanInference.Example (discreteFamily)

private abbrev numbers := discreteFamily Nat

private def increment : Unary numbers numbers :=
  ⟨⟨fun value => ⟨(), value.2 + 1⟩, fun _ _ => rfl⟩,
    fun value => value + 1, fun _ => rfl⟩

private def double : Unary numbers numbers :=
  ⟨⟨fun value => ⟨(), 2 * value.2⟩, fun _ _ => rfl⟩,
    fun value => 2 * value, fun _ => rfl⟩

private def arg : OpenExpr [numbers] numbers 1 :=
  .unary double (.unary increment (.var .here))

private def body : OpenExpr [numbers, numbers] numbers 1 :=
  .compose () (.var .here) (.cons (.literal 0 true) (.var .here) .nil)

private def readOperand : OpenExpr [numbers] numbers 1 :=
  .unary increment (.closed (.ordinary (.given 8)))

private def program : OpenExpr [numbers] numbers 1 :=
  .binary (checkedBody numbers numbers) readOperand (.cut arg body)

private def environment : Environment [numbers] 1 :=
  Environment.extend emptyEnvironment (.ordinary (.given 4) : ComposedKanInference.NestedSystems.Expr numbers 1)

private def fusedFirst : OpenExpr [numbers] numbers 1 :=
  .binary (checkedBody numbers numbers) readOperand
    (.cut (.unary (increment.thenRule double) (.var .here)) body)

theorem first_fusion :
    (SourceQuotient.present program).normalizeWithFusion =
      (SourceQuotient.present fusedFirst).normalizeWithFusion :=
  SourceQuotient.normal_formsWithFusion_eq (.single (SourceQuotient.fusion_presents
    (.binaryRight _ _ (.cutArgument _ (.principal increment double (.var .here))))))

#guard program.normalizeWithFusion.normal.cutFree
#guard program.normalizeWithFusion.normal.nextFusion.isNone
#guard program.normalizeWithFusion.normal.inferAt environment CubeSub.identity == some 10

end MixedFusionExample

end NatCubical.Glue.Sections.FaithfulCodeQuotient

namespace NatCubical.Glue.Sections.ComposedKanInference.NativeNat.Methods

open NestedSystems.OpenPrograms (OpenExpr)
open FaithfulCodeQuotient (SourceQuotient)
open SimpleFunctions (ReductionPath)

theorem normalized_open_successor {context : AnnotatedJudgementCheck.Language}
    {motive : OpenDependentResult.Motive (family context)} (methods : Methods motive)
    (input : OpenExpr Γ (family context) d) :
    (SourceQuotient.present (methods.eliminate (.unary (successor context) input))).normalizeWithFusion =
      (SourceQuotient.present (.unary methods.step (methods.eliminate input))).normalizeWithFusion := by
  obtain ⟨_, left, right⟩ := methods.quotient_open_successor_peak input
  exact (SourceQuotient.normal_formsWithFusion_eq (.single left)).trans
    (SourceQuotient.normal_formsWithFusion_eq (.single right)).symm

end NatCubical.Glue.Sections.ComposedKanInference.NativeNat.Methods
