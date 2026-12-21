import CubicalNativeWrittenReflectionBoundary

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open SimpleFunctions (ReductionJoin ReductionPath)

variable {c : Presheaf.{0}} {s : Telescope c n} {decls : VariableDeclarations s} {host : Host}

/-- Retain proof of a literal accepted written representative. -/
def HasWrittenReading (host : Host) (state : WrittenCompletedState host s decls) : Prop :=
  ∃ (source : CutSource s decls) (reading : SurfaceReading s),
    state = completeWritten host (scriptClass source) ∧ Derives host source reading

theorem hasWrittenReading_iff (state : WrittenCompletedState host s decls) :
    HasWrittenReading host state ↔ (observeCompletedWritten host state).isSome = true := by
  constructor
  · rintro ⟨source, read, same, checked⟩
    rw [same, observeCompletedWritten_exact, observeScriptClass_written, ← observe_exact, checked.accepts]
    rfl
  · intro valid
    obtain ⟨script, rfl⟩ := Quotient.exists_rep state
    obtain ⟨source, rfl⟩ := Quotient.exists_rep script
    change (observeCompletedWritten host (completeWritten host (scriptClass source))).isSome = true at valid
    rw [observeCompletedWritten_exact, observeScriptClass_written, ← observe_exact] at valid
    obtain ⟨read, exact⟩ : ∃ read, eliminate host source = some read :=
      Option.isSome_iff_exists.mp (Option.isSome_map.symm.trans valid)
    exact ⟨source, read, rfl, eliminate_reflects host source read exact⟩

abbrev CheckedWrittenState (host : Host) (s : Telescope c n) (decls : VariableDeclarations s) :=
  {state : WrittenCompletedState host s decls // HasWrittenReading host state}

namespace CheckedWrittenState

def ofInput {written : CutSource s decls} {read : SurfaceReading s} (checked : Derives host written read) :
    CheckedWrittenState host s decls :=
  ⟨completeWritten host (scriptClass written), ⟨written, read, rfl, checked⟩⟩

/-- Choose one literal accepted representative of the labelled class.
This choice only anchors the native fibre over that class. -/
noncomputable def representative (state : CheckedWrittenState host s decls) : CutSource s decls :=
  Classical.choose state.property

noncomputable def reading (state : CheckedWrittenState host s decls) : SurfaceReading s :=
  Classical.choose (Classical.choose_spec state.property)

theorem accepted (state : CheckedWrittenState host s decls) : Derives host state.representative state.reading :=
  (Classical.choose_spec (Classical.choose_spec state.property)).2

theorem atRepresentative (state : CheckedWrittenState host s decls) :
    state.val = completeWritten host (scriptClass state.representative) :=
  (Classical.choose_spec (Classical.choose_spec state.property)).1

theorem observation (state : CheckedWrittenState host s decls) :
    observeCompletedWritten host state.val = some state.reading.inferredMember := by
  rw [state.atRepresentative, observeCompletedWritten_exact, observeScriptClass_written, ← observe_exact,
    state.accepted.accepts]
  rfl

noncomputable def nativeAnchor (state : CheckedWrittenState host s decls) : NativeCutProof.CompletedProof s :=
  NativeCutProof.completed (NativeCutProof.ofReading state.reading)

def afterStep (first : CheckedWrittenState host s decls) {next : WrittenCompletedState host s decls}
    (step : WrittenCompletedStep host first.val next) : CheckedWrittenState host s decls :=
  ⟨next, (hasWrittenReading_iff next).mpr (by
    rw [← writtenCompletedPath_preserves_reading (.single step)]
    exact (hasWrittenReading_iff first.val).mp first.property)⟩

end CheckedWrittenState

/-- A cut-free readback calculus keeps the checked written class
alongside its native proof. The proof belongs to the native
conversion fibre of the class's chosen exact compiler emission. -/
structure AnnotatedWrittenState (host : Host) (s : Telescope c n) (decls : VariableDeclarations s) where
  written : CheckedWrittenState host s decls
  native : NativeCutProof.CompletedProof s
  attached : ReductionJoin NativeCutProof.CompletedStep native written.nativeAnchor

namespace AnnotatedWrittenState

variable {first next : AnnotatedWrittenState host s decls}

theorem ext (written : first.written = next.written) (native : first.native = next.native) : first = next := by
  cases first
  cases next
  cases written
  cases native
  rfl

noncomputable def atAnchor (written : CheckedWrittenState host s decls) : AnnotatedWrittenState host s decls :=
  ⟨written, written.nativeAnchor, ⟨_, .refl _, .refl _⟩⟩

noncomputable def ofInput {input : CutSource s decls} {read : SurfaceReading s} (checked : Derives host input read) :
    AnnotatedWrittenState host s decls :=
  atAnchor (CheckedWrittenState.ofInput checked)

/-- A written step re-emits its actual checked target. A native step
stays in the same written fibre. In particular, a coincident
annotated proof cannot change the written tag. -/
inductive Step : AnnotatedWrittenState host s decls → AnnotatedWrittenState host s decls → Prop where
  | written (state : AnnotatedWrittenState host s decls) {target : WrittenCompletedState host s decls}
      (step : WrittenCompletedStep host state.written.val target) :
      Step state (atAnchor (state.written.afterStep step))
  | native {first next : AnnotatedWrittenState host s decls}
      (retained : first.written = next.written)
      (step : NativeCutProof.CompletedStep first.native next.native) : Step first next

noncomputable def afterNative (state : AnnotatedWrittenState host s decls) {next : NativeCutProof.CompletedProof s}
    (step : NativeCutProof.CompletedStep state.native next) : AnnotatedWrittenState host s decls where
  written := state.written
  native := next
  attached := by
    obtain ⟨old, start, fromAnchor⟩ := state.attached
    obtain ⟨joined, after, fromOld⟩ := NativeCutProof.completed_confluent (.single step) start
    exact ⟨joined, after, fromAnchor.trans fromOld⟩

theorem Step.projects_written (step : Step first next) :
    ReductionPath (WrittenCompletedStep host) first.written.val next.written.val := by
  cases step with
  | written actual => exact .single actual
  | native same _ => rw [same]; exact .refl _

theorem path_projects_written (path : ReductionPath Step first next) :
    ReductionPath (WrittenCompletedStep host) first.written.val next.written.val :=
  path.lift (fun state => state.written.val) Step.projects_written

theorem lifts_written (state : AnnotatedWrittenState host s decls)
    {target : WrittenCompletedState host s decls}
    (path : ReductionPath (WrittenCompletedStep host) state.written.val target) :
    ∃ final : AnnotatedWrittenState host s decls,
      final.written.val = target ∧ ReductionPath Step state final := by
  have lift {start target : WrittenCompletedState host s decls}
      (path : ReductionPath (WrittenCompletedStep host) start target)
      (input : AnnotatedWrittenState host s decls) (actual : input.written.val = start) :
      ∃ final : AnnotatedWrittenState host s decls,
        final.written.val = target ∧ ReductionPath Step input final := by
    induction path generalizing input with
    | refl => exact ⟨input, actual, .refl _⟩
    | more move _ ih =>
      have typed := actual.symm ▸ move
      let after := atAnchor (input.written.afterStep typed)
      obtain ⟨final, correct, tail⟩ := ih after rfl
      exact ⟨final, correct, .more (.written input typed) tail⟩
  exact lift path state rfl

theorem lifts_native (state : AnnotatedWrittenState host s decls)
    {target : NativeCutProof.CompletedProof s} (path : ReductionPath NativeCutProof.CompletedStep state.native target) :
    ∃ final : AnnotatedWrittenState host s decls,
      final.written = state.written ∧ final.native = target ∧ ReductionPath Step state final := by
  have lift {start target : NativeCutProof.CompletedProof s}
      (path : ReductionPath NativeCutProof.CompletedStep start target)
      (input : AnnotatedWrittenState host s decls) (actual : input.native = start) :
      ∃ final : AnnotatedWrittenState host s decls,
        final.written = input.written ∧ final.native = target ∧ ReductionPath Step input final := by
    induction path generalizing input with
    | refl => exact ⟨input, rfl, actual, .refl _⟩
    | more move _ ih =>
      have typed := actual.symm ▸ move
      let after := input.afterNative typed
      obtain ⟨final, retained, correct, tail⟩ := ih after rfl
      exact ⟨final, retained, correct, .more (.native (next := after) rfl typed) tail⟩
  exact lift path state rfl

theorem stronglyNormalizing : WellFounded (fun next first : AnnotatedWrittenState host s decls => Step first next) := by
  let rank := fun (state : AnnotatedWrittenState host s decls) => (state.written.val, state.native)
  refine Subrelation.wf ?_ (InvImage.wf rank (Prod.lex
    ⟨_, writtenCompleted_stronglyNormalizing (host := host)⟩ ⟨_, NativeCutProof.completed_stronglyNormalizing⟩).wf)
  intro next first step
  cases step with
  | written actual => exact .left _ _ actual
  | native retained actual =>
    change Prod.Lex (fun next first => WrittenCompletedStep host first next)
      (fun next first => NativeCutProof.CompletedStep first next)
      (next.written.val, next.native) (first.written.val, first.native)
    rw [retained]
    exact .right _ actual

private theorem joins_at_same_written (retained : first.written = next.written) : ReductionJoin Step first next := by
  obtain ⟨a, left, anchorLeft⟩ := first.attached
  obtain ⟨b, right, anchorRight⟩ := next.attached
  rw [retained] at anchorLeft
  obtain ⟨common, afterLeft, afterRight⟩ := NativeCutProof.completed_confluent anchorLeft anchorRight
  obtain ⟨leftState, leftWritten, leftNative, fromLeft⟩ := first.lifts_native (left.trans afterLeft)
  obtain ⟨rightState, rightWritten, rightNative, fromRight⟩ := next.lifts_native (right.trans afterRight)
  have same := ext (leftWritten.trans (retained.trans rightWritten.symm)) (leftNative.trans rightNative.symm)
  exact ⟨leftState, fromLeft, same.symm ▸ fromRight⟩

/-- Joinability on the annotated representation is exactly
joinability of the retained written classes. -/
theorem join_iff_written :
    ReductionJoin Step first next ↔ ReductionJoin (WrittenCompletedStep host) first.written.val next.written.val := by
  constructor
  · rintro ⟨common, left, right⟩
    exact ⟨common.written.val, path_projects_written left, path_projects_written right⟩
  · rintro ⟨common, left, right⟩
    obtain ⟨leftState, leftWritten, fromLeft⟩ := first.lifts_written left
    obtain ⟨rightState, rightWritten, fromRight⟩ := next.lifts_written right
    have same : leftState.written = rightState.written := Subtype.ext (leftWritten.trans rightWritten.symm)
    obtain ⟨joined, followLeft, followRight⟩ := joins_at_same_written same
    exact ⟨joined, fromLeft.trans followLeft, fromRight.trans followRight⟩

theorem confluent {source : AnnotatedWrittenState host s decls}
    (left : ReductionPath Step source first) (right : ReductionPath Step source next) :
    ReductionJoin Step first next :=
  join_iff_written.mpr (writtenCompleted_confluent (path_projects_written left) (path_projects_written right))

theorem input_join_iff_writtenConversion {left right : CutSource s decls}
    {leftRead rightRead : SurfaceReading s} (leftAt : Derives host left leftRead) (rightAt : Derives host right rightRead) :
    ReductionJoin Step (ofInput leftAt) (ofInput rightAt) ↔
      ScriptClassConversion (checkedScriptComputations host) (scriptClass left) (scriptClass right) :=
  join_iff_written.trans writtenCompleted_join_iff_writtenConversion

theorem reaches_terminal (source : AnnotatedWrittenState host s decls) :
    ∃ last, ReductionPath Step source last ∧ ∀ reduct, ¬ Step last reduct := by
  classical
  induction source using stronglyNormalizing.induction with
  | h current earlier =>
    by_cases continues : ∃ next, Step current next
    · obtain ⟨next, step⟩ := continues
      obtain ⟨last, path, terminal⟩ := earlier next step
      exact ⟨last, .more step path, terminal⟩
    · exact ⟨current, .refl _, fun next step => continues ⟨next, step⟩⟩

theorem terminal_unique {source : AnnotatedWrittenState host s decls}
    (left : ReductionPath Step source first) (right : ReductionPath Step source next)
    (leftTerminal : ∀ reduct, ¬ Step first reduct) (rightTerminal : ∀ reduct, ¬ Step next reduct) : first = next := by
  obtain ⟨_, fromLeft, fromRight⟩ := confluent left right
  exact (fromLeft.eq_of_normal leftTerminal).trans (fromRight.eq_of_normal rightTerminal).symm

theorem terminal_emits_cutFree (state : AnnotatedWrittenState host s decls) (terminal : ∀ reduct, ¬ Step state reduct) :
    ∃ rendered : ParameterSurface s, rendered.CutFreeSyntax ∧
      ∀ receiver, rendered.infer receiver = observeCompletedWritten host state.written.val := by
  obtain ⟨proof, exactNative⟩ := Quotient.exists_rep state.native
  have atProof : NativeCutProof.completed proof = state.native := exactNative
  have nativeTerminal : ∀ target, ¬ NativeCutProof.CompletedStep (NativeCutProof.completed proof) target := by
    intro target step
    have actual : NativeCutProof.CompletedStep state.native target := atProof ▸ step
    exact terminal (state.afterNative actual) (.native (next := state.afterNative actual) rfl actual)
  have quoted := NativeCutProof.completedTerminal_is_quoted proof nativeTerminal
  have attached : ReductionJoin NativeCutProof.CompletedStep
      (NativeCutProof.completed proof) (NativeCutProof.completed (NativeCutProof.ofReading state.written.reading)) := by
    rw [atProof]
    exact state.attached
  have reading := NativeCutProof.completedJoin_preserves_inferredMember attached
  rw [← quoted, NativeCutProof.ofReading_inferred_exact, NativeCutProof.ofReading_inferred_exact] at reading
  refine ⟨.decorated proof.normalReading.term, True.intro, fun receiver => ?_⟩
  exact (congrArg some reading).trans state.written.observation.symm

/-- Normalization emits an actual annotated cut-free proof and
retains the exact written conversion class of the input. -/
theorem normalizes_input {written : CutSource s decls} {read : SurfaceReading s} (checked : Derives host written read) :
    ∃ (last : AnnotatedWrittenState host s decls) (rendered : ParameterSurface s),
      ReductionPath Step (ofInput checked) last ∧ (∀ reduct, ¬ Step last reduct) ∧
      rendered.CutFreeSyntax ∧ ∀ receiver, rendered.infer receiver = some read.inferredMember := by
  obtain ⟨last, path, terminal⟩ := reaches_terminal (ofInput checked)
  obtain ⟨rendered, cutFree, observation⟩ := last.terminal_emits_cutFree terminal
  have same := writtenCompletedPath_preserves_reading (path_projects_written path)
  have initial : observeCompletedWritten host (ofInput checked).written.val = some read.inferredMember := by
    change observeCompletedWritten host (completeWritten host (scriptClass written)) = _
    rw [observeCompletedWritten_exact, observeScriptClass_written, ← observe_exact, checked.accepts]
    rfl
  exact ⟨last, rendered, path, terminal, cutFree, fun receiver =>
    (observation receiver).trans (same.symm.trans initial)⟩

end AnnotatedWrittenState

namespace NamedReflection

private theorem nameAnchor_read_exact {label : Nat} {read : SurfaceReading s}
    (declines : DoesNotOfferConversions host) (checked : Derives host (.name label : CutSource s decls) read) :
    (CheckedWrittenState.ofInput checked).reading = read := by
  let state := CheckedWrittenState.ofInput checked
  have labelPreserved : bareName state.representative = some label := by
    have same : completeWritten host (scriptClass state.representative) = completeWritten host (scriptClass (.name label)) :=
      state.atRepresentative.symm
    have joined : ReductionJoin (WrittenCompletedStep host)
        (completeWritten host (scriptClass state.representative)) (completeWritten host (scriptClass (.name label))) :=
      ⟨_, by rw [same]; exact .refl _, .refl _⟩
    exact writtenCompletedJoin_bareName_eq declines joined
  have representative : state.representative = .name label := by
    generalize rename : state.representative = actual at labelPreserved ⊢
    cases actual <;> simp_all [bareName]
  have acceptedName : Derives host (.name label : CutSource s decls) state.reading := by
    rw [← representative]
    exact state.accepted
  exact sameReading acceptedName checked

/-- The earlier native-collision example survives in the new
representation as two states with the same actual native proof class
and distinct written tags. Both states can be reached by native steps
alone from their respective labelled inputs. -/
theorem identityPayload_native_join_keeps_written_labels (scope : Telescope c n)
    (declarations : VariableDeclarations scope) :
    let zero := AnnotatedWrittenState.ofInput (identityPayload_zero (s := scope) (decls := declarations))
    let one := AnnotatedWrittenState.ofInput (identityPayload_one (s := scope) (decls := declarations))
    ∃ (left right : AnnotatedWrittenState identityPayloadHost scope declarations),
      ReductionPath AnnotatedWrittenState.Step zero left ∧ ReductionPath AnnotatedWrittenState.Step one right ∧
      left.native = right.native ∧ ¬ ReductionJoin AnnotatedWrittenState.Step left right := by
  intro zero one
  obtain ⟨_, nativeJoin, noWritten⟩ := completedNameJoin_not_writtenCompletedJoin scope declarations
  have fromZero := nameAnchor_read_exact (fun _ _ => rfl)
    (identityPayload_zero (s := scope) (decls := declarations))
  have fromOne := nameAnchor_read_exact (fun _ _ => rfl)
    (identityPayload_one (s := scope) (decls := declarations))
  have anchors : ReductionJoin NativeCutProof.CompletedStep zero.native one.native := by
    change ReductionJoin NativeCutProof.CompletedStep (NativeCutProof.completed (NativeCutProof.ofReading
      (CheckedWrittenState.ofInput identityPayload_zero).reading)) (NativeCutProof.completed (NativeCutProof.ofReading
      (CheckedWrittenState.ofInput identityPayload_one).reading))
    rw [fromZero, fromOne]
    exact nativeJoin
  obtain ⟨common, leftPath, rightPath⟩ := anchors
  obtain ⟨left, leftWritten, leftNative, goesLeft⟩ := zero.lifts_native leftPath
  obtain ⟨right, rightWritten, rightNative, goesRight⟩ := one.lifts_native rightPath
  refine ⟨left, right, goesLeft, goesRight, leftNative.trans rightNative.symm, ?_⟩
  intro augmentedJoin
  have writtenJoin := AnnotatedWrittenState.join_iff_written.mp augmentedJoin
  rw [leftWritten, rightWritten] at writtenJoin
  exact noWritten writtenJoin

end NamedReflection

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
