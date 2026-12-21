import CubicalLexicalDirectResidualCompletion
import CubicalLexicalDirectSourceCutObstruction

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open SimpleFunctions (ReductionJoin ReductionPath)
open CertifiedPeakCompletion (CompiledTrace RankOrder Trace)

variable {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}

abbrev WrittenCompletedState (host : Host) (scope : Telescope context count)
    (decls : VariableDeclarations scope) :=
  CertifiedPeakCompletion.Level (quotientComputationRank (scope := scope) (decls := decls))
    (QuotientScriptStep (checkedScriptWithCutRepair host))

def completeWritten (host : Host) (term : ScriptClass scope decls) : WrittenCompletedState host scope decls :=
  CertifiedPeakCompletion.atLevel quotientComputationRank (QuotientScriptStep (checkedScriptWithCutRepair host)) term

abbrev WrittenCompletedStep (host : Host) (first next : WrittenCompletedState host scope decls) : Prop :=
  CertifiedPeakCompletion.Step quotientComputationRank (QuotientScriptStep (checkedScriptWithCutRepair host)) first next

variable {host : Host}

/-- All the actual checked directed steps embed as strict steps. The
completion introduces extra directions through witnessed conversion
rather than changing which written terms are accepted. -/
theorem writtenCompletedStep_of_checked {first next : ScriptClass scope decls}
    (step : QuotientScriptStep (checkedScriptWithCutRepair host) first next) :
    WrittenCompletedStep host (completeWritten host first) (completeWritten host next) := by
  have smaller := checkedScriptWithCutRepair_rank_decreases step
  exact ⟨first, next, rfl, rfl, .basis (.inl step) (RankOrder.leOfLt smaller), smaller⟩

theorem writtenCompletedPath_of_checked {first next : ScriptClass scope decls}
    (path : ReductionPath (QuotientScriptStep (checkedScriptWithCutRepair host)) first next) :
    ReductionPath (WrittenCompletedStep host) (completeWritten host first) (completeWritten host next) :=
  path.lift (completeWritten host) (fun step => .single (writtenCompletedStep_of_checked step))

def compileWrittenTrace {first next : ScriptClass scope decls}
    (trace : Trace (QuotientScriptStep (checkedScriptWithCutRepair host)) first next) :
    CompiledTrace quotientComputationRank trace :=
  trace.compile quotientComputationRank

theorem writtenCompleted_stronglyNormalizing :
    WellFounded (fun next first : WrittenCompletedState host scope decls => WrittenCompletedStep host first next) :=
  CertifiedPeakCompletion.stronglyNormalizing quotientComputationRank
    (QuotientScriptStep (checkedScriptWithCutRepair host))

theorem writtenCompleted_confluent {source first next : WrittenCompletedState host scope decls}
    (left : ReductionPath (WrittenCompletedStep host) source first)
    (right : ReductionPath (WrittenCompletedStep host) source next) :
    ReductionJoin (WrittenCompletedStep host) first next :=
  CertifiedPeakCompletion.confluent quotientComputationRank
    (QuotientScriptStep (checkedScriptWithCutRepair host)) left right

theorem writtenCompleted_terminal_unique {source first next : WrittenCompletedState host scope decls}
    (left : ReductionPath (WrittenCompletedStep host) source first)
    (right : ReductionPath (WrittenCompletedStep host) source next)
    (firstNormal : ∀ target, ¬ WrittenCompletedStep host first target)
    (nextNormal : ∀ target, ¬ WrittenCompletedStep host next target) : first = next := by
  obtain ⟨_, fromLeft, fromRight⟩ := writtenCompleted_confluent left right
  exact (fromLeft.eq_of_normal firstNormal).trans (fromRight.eq_of_normal nextNormal).symm

theorem writtenCompleted_join_iff_checked {first next : ScriptClass scope decls} :
    ReductionJoin (WrittenCompletedStep host) (completeWritten host first) (completeWritten host next) ↔
      ScriptClassConversion (checkedScriptWithCutRepair host) first next :=
  CertifiedPeakCompletion.join_iff_conversion quotientComputationRank
    (QuotientScriptStep (checkedScriptWithCutRepair host)) first next

theorem writtenCompleted_join_iff_writtenConversion {first next : ScriptClass scope decls} :
    ReductionJoin (WrittenCompletedStep host) (completeWritten host first) (completeWritten host next) ↔
      ScriptClassConversion (checkedScriptComputations host) first next :=
  writtenCompleted_join_iff_checked.trans (checkedScriptWithCutRepair_conversion_iff host first next)

/-- The same equality comparison reflects the original admitted
script equations on accepted classes whenever the actual host
satisfies the stated annotation-stability property. -/
theorem writtenCompleted_join_iff_originalAccepted (preserves : AnnotationPreservesAcceptedReading host)
    (first next : AcceptedScriptClass host scope decls) :
    ReductionJoin (WrittenCompletedStep host) (completeWritten host first.val) (completeWritten host next.val) ↔
      AcceptedScriptClassConversion host (scriptComputationWithEndpointAndFrameRepairs host) first next :=
  writtenCompleted_join_iff_writtenConversion.trans
    ((acceptedScript_conversion_iff_of_sound (checkedScriptComputations_sound host) first next).symm.trans
      (checkedScript_conversion_iff_between_accepted preserves first next).symm)

def observeCompletedWritten (host : Host) :
    WrittenCompletedState host scope decls → Option (InferredMember context) :=
  Quotient.lift (observeScriptClass host) (fun _ _ equal =>
    ScriptClassConversion.observe_eq equal.2.replay (checkedScriptWithCutRepair_sound host))

theorem observeCompletedWritten_exact (term : ScriptClass scope decls) :
    observeCompletedWritten host (completeWritten host term) = observeScriptClass host term := rfl

theorem writtenCompletedPath_preserves_reading {first next : WrittenCompletedState host scope decls}
    (path : ReductionPath (WrittenCompletedStep host) first next) :
    observeCompletedWritten host first = observeCompletedWritten host next := by
  induction path with
  | refl => rfl
  | more step _ rest =>
    obtain ⟨before, after, rfl, rfl, proof, _⟩ := step
    exact (ScriptClassConversion.observe_eq proof.replay (checkedScriptWithCutRepair_sound host)).trans rest

/-- Every terminal class reached from checked input has a checked
written representative and a genuine cut-free annotated emission
at the original scope and exact inferred member. -/
theorem Derives.writtenCompleted_reaches_cutFree {input : CutSource scope decls} {reading : SurfaceReading scope}
    (accepted : Derives host input reading) :
    ∃ (written : CutSource scope decls) (output : ParameterSurface scope),
      ReductionPath (WrittenCompletedStep host) (completeWritten host (scriptClass input))
        (completeWritten host (scriptClass written)) ∧
      (∀ next, ¬ WrittenCompletedStep host (completeWritten host (scriptClass written)) next) ∧
      compile host written = some output ∧ output.CutFreeSyntax ∧
      ∀ receiver, output.infer receiver = some reading.inferredMember := by
  obtain ⟨last, path, terminal⟩ := CertifiedPeakCompletion.reaches_normal quotientComputationRank
    (QuotientScriptStep (checkedScriptWithCutRepair host)) (completeWritten host (scriptClass input))
  obtain ⟨term, rfl⟩ := Quotient.exists_rep last
  obtain ⟨written, rfl⟩ := Quotient.exists_rep term
  have exactPath : ReductionPath (WrittenCompletedStep host) (completeWritten host (scriptClass input))
      (completeWritten host (scriptClass written)) := path
  have keeps : observe host input = observe host written := by
    simpa only [observeCompletedWritten_exact, observeScriptClass_written] using
      writtenCompletedPath_preserves_reading exactPath
  rw [← observe_exact, ← observe_exact, accepted.accepts] at keeps
  obtain ⟨after, checked, exactRead⟩ := Option.map_eq_some_iff.mp keeps.symm
  obtain ⟨output, compiled, cutFree, reads, _⟩ := compile_exact (eliminate_reflects host written after checked)
  exact ⟨written, output, path, terminal, compiled, cutFree,
    fun receiver => (reads receiver).trans (congrArg some exactRead)⟩

open PresheafNat (terminal)
open Russell.UATransport (intervalProduct)

/-- The obstruction to literal written cut elimination survives
every reading-preserving completion of the original written grammar.
It is stronger than failure of any particular orientation. -/
theorem exists_no_sound_literal_written_cutElimination :
    ∃ (chosenHost : Host) (site : Telescope (intervalProduct terminal) 0)
      (declarations : VariableDeclarations site) (source : CutSource site declarations) (read : SurfaceReading site),
      Derives chosenHost source read ∧
      ∀ target : CutSource site declarations, observe chosenHost source = observe chosenHost target →
        ¬ target.SourceCutFree := by
  obtain ⟨chosenHost, declarations, source, output, compiled, _, _, impossible⟩ :=
    SourceCutObstruction.exists_no_cutFreeSourceReading
  obtain ⟨read, check, _⟩ := Option.map_eq_some_iff.mp compiled
  exact ⟨chosenHost, _, declarations, source, read, eliminate_reflects chosenHost source read check,
    fun target same free => impossible target free chosenHost.lexical.conversions
      ((observe_compiled chosenHost target chosenHost.lexical.conversions).trans
        (same.symm.trans ((observe_compiled chosenHost source chosenHost.lexical.conversions).symm.trans
          (by rw [compiled]; rfl))))⟩

/-- The completed terminal class can require an explicit written
cut. Its annotated emission still contains no explicit cuts and
keeps the literal substitution formation. -/
theorem exists_writtenCompleted_terminal_with_required_cut :
    ∃ (chosenHost : Host) (site : Telescope (intervalProduct terminal) 0)
      (declarations : VariableDeclarations site) (source written : CutSource site declarations)
      (read : SurfaceReading site) (output : ParameterSurface site),
      Derives chosenHost source read ∧
      ReductionPath (WrittenCompletedStep chosenHost) (completeWritten chosenHost (scriptClass source))
        (completeWritten chosenHost (scriptClass written)) ∧
      (∀ reduct, ¬ WrittenCompletedStep chosenHost (completeWritten chosenHost (scriptClass written)) reduct) ∧
      ¬ written.SourceCutFree ∧ compile chosenHost written = some output ∧ output.CutFreeSyntax ∧
      ∀ receiver, output.infer receiver = some read.inferredMember := by
  obtain ⟨chosenHost, site, declarations, source, read, accepted, requiresCut⟩ :=
    exists_no_sound_literal_written_cutElimination
  obtain ⟨written, output, path, terminal, compiled, cutFree, readExact⟩ := accepted.writtenCompleted_reaches_cutFree
  have keeps : observe chosenHost source = observe chosenHost written := by
    simpa only [observeCompletedWritten_exact, observeScriptClass_written] using
      writtenCompletedPath_preserves_reading path
  exact ⟨chosenHost, site, declarations, source, written, read, output, accepted,
    path, terminal, requiresCut written keeps, compiled, cutFree, readExact⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
