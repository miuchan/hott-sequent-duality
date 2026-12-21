import CubicalOriginalCheckedObservation
import CubicalCodeExposurePrincipalOrigin

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open SimpleFunctions (ReductionPath ReductionJoin)
open OriginCompletion (State compileState)

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {decls : VariableDeclarations s} {host : Host}

private theorem canonicalExposure_unital_fixed {script : ScriptClass s decls} {read : SurfaceReading s}
    (accepted : eliminateCanonicalExposure host script = some read) : read.inferredMember.unital = read.inferredMember := by
  obtain ⟨written, rfl⟩ := Quotient.exists_rep script
  change eliminateCanonicalExposure host (scriptClass written) = some read at accepted
  have observed := eliminateCanonicalExposure_exact host written
  rw [accepted] at observed
  change some read.inferredMember = observeUnital host (CodeExposurePrincipalOrigin.presented written) at observed
  have fixed := observeUnital_fixed host (CodeExposurePrincipalOrigin.presented written)
  rw [← observed] at fixed
  exact Option.some.inj fixed

/-- Use the ordinary canonical preparation when it has the same full
unital observation as the original check. Otherwise normalize the
formation of the actual original emitted proof. -/
noncomputable def checkedPreparationCompiler (host : Host) (script : ScriptClass s decls) : Option (SurfaceReading s) := by
  classical
  exact match readScriptClass host script with
  | none => none
  | some original =>
      match eliminateCanonicalExposure host script with
      | none => some (unitalReading original)
      | some prepared =>
          if original.inferredMember.unital = prepared.inferredMember.unital then some prepared
          else some (unitalReading original)

theorem checkedPreparation_inferred (host : Host) (script : ScriptClass s decls) :
    (checkedPreparationCompiler host script).map SurfaceReading.inferredMember =
      (readScriptClass host script).map (fun read => read.inferredMember.unital) := by
  classical
  cases originalAt : readScriptClass host script with
  | none => simp only [checkedPreparationCompiler, originalAt, Option.map_none]
  | some original =>
    cases preparedAt : eliminateCanonicalExposure host script with
    | none =>
      simp only [checkedPreparationCompiler, originalAt, preparedAt, Option.map_some, unitalReading_inferred]
    | some prepared =>
      by_cases same : original.inferredMember.unital = prepared.inferredMember.unital
      · simp only [checkedPreparationCompiler, originalAt, preparedAt, ite_eq_left same, Option.map_some]
        exact congrArg some ((canonicalExposure_unital_fixed preparedAt).symm.trans same.symm)
      · simp only [checkedPreparationCompiler, originalAt, preparedAt, ite_eq_right same, Option.map_some, unitalReading_inferred]

theorem checkedPreparation_observation (host : Host) (script : ScriptClass s decls) :
    (checkedPreparationCompiler host script).map (fun read => read.inferredMember.unital) =
      (readScriptClass host script).map (fun read => read.inferredMember.unital) := by
  simpa only [Option.map_map, Function.comp_def, InferredMember.unital_idempotent] using
    congrArg (Option.map InferredMember.unital) (checkedPreparation_inferred host script)

theorem checkedPreparation_uses_prepared {script : ScriptClass s decls} {original prepared : SurfaceReading s}
    (old : readScriptClass host script = some original) (canonical : eliminateCanonicalExposure host script = some prepared) :
    checkedPreparationCompiler host script = some prepared ↔ original.inferredMember.unital = prepared.inferredMember.unital := by
  constructor
  · intro selected
    have same := checkedPreparation_observation host script
    rw [selected, old] at same
    exact (Option.some.inj same).symm
  · intro same
    classical
    simp only [checkedPreparationCompiler, old, canonical, ite_eq_left same]

theorem checkedPreparation_uses_original {script : ScriptClass s decls} {original prepared : SurfaceReading s}
    (old : readScriptClass host script = some original) (canonical : eliminateCanonicalExposure host script = some prepared)
    (different : original.inferredMember.unital ≠ prepared.inferredMember.unital) :
    checkedPreparationCompiler host script = some (unitalReading original) := by
  classical
  simp only [checkedPreparationCompiler, old, canonical, ite_eq_right different]

theorem checkedPreparation_uses_original_if_rejected {script : ScriptClass s decls} {original : SurfaceReading s}
    (old : readScriptClass host script = some original) (rejected : eliminateCanonicalExposure host script = none) :
    checkedPreparationCompiler host script = some (unitalReading original) := by
  simp only [checkedPreparationCompiler, old, rejected]

theorem checkedPreparation_acceptance (host : Host) (script : ScriptClass s decls) :
    (checkedPreparationCompiler host script).isSome = (readScriptClass host script).isSome := by
  simpa only [Option.isSome_map] using congrArg Option.isSome (checkedPreparation_inferred host script)

theorem checkedPreparation_of_original {script : ScriptClass s decls} {original : SurfaceReading s}
    (accepted : readScriptClass host script = some original) :
    ∃ read, checkedPreparationCompiler host script = some read ∧ read.inferredMember = original.inferredMember.unital := by
  have same := checkedPreparation_inferred host script
  rw [accepted] at same
  exact Option.map_eq_some_iff.mp same

namespace RankedOriginCompletion

theorem fullChecked_preparation_signedReplay (host : Host) :
    SignedReplay (fullCheckedSystem (s := s) (decls := decls) host) (checkedPreparationCompiler host) := by
  apply signedReplay_of_unital_observation
  intro first next step
  rw [checkedPreparation_observation, checkedPreparation_observation]
  simpa only [Option.map_map, Function.comp_def] using congrArg (Option.map InferredMember.unital)
    (QuotientScriptStep.checked_original_observation step)

theorem fullChecked_preparation_join_iff_original {first next : CutSource s decls} {before after : SurfaceReading s}
    (left : checkedPreparationCompiler host (scriptClass first) = some before)
    (right : checkedPreparationCompiler host (scriptClass next) = some after) :
    ReductionJoin Step
      (complete (fullCheckedSystem host) (compileState (check := checkedPreparationCompiler host) (origin := scriptClass first) left))
      (complete (fullCheckedSystem host) (compileState (check := checkedPreparationCompiler host) (origin := scriptClass next) right)) ↔
    ScriptClassConversion (checkedScriptComputations host) (scriptClass first) (scriptClass next) :=
  (join_iff_written (fullChecked_preparation_signedReplay host)).trans (checkedScriptWithCutRepair_conversion_iff host _ _)

theorem fullChecked_preparation_reaches_cutFree {written : CutSource s decls} {original : SurfaceReading s}
    (accepted : Derives host written original) :
    ∃ (read : SurfaceReading s) (checked : checkedPreparationCompiler host (scriptClass written) = some read)
      (normal : State (checkedPreparationCompiler host)) (output : ParameterSurface s),
      ReductionPath Step (complete (fullCheckedSystem host) (compileState (origin := scriptClass written) checked))
        (complete (fullCheckedSystem host) normal) ∧
      (∀ after, ¬ Step (complete (fullCheckedSystem host) normal) after) ∧
      (∀ after, ¬ QuotientScriptStep (checkedScriptWithCutRepair host) normal.written after) ∧
      output.CutFreeSyntax ∧ ∀ receiver : Conversions, output.infer receiver = some original.inferredMember.unital := by
  obtain ⟨read, checked, observes⟩ := checkedPreparation_of_original (script := scriptClass written) accepted.accepts
  obtain ⟨normal, output, path, normalJoint, normalWritten, free, exactRead⟩ :=
    compile_reaches_cutFree (fullChecked_preparation_signedReplay host) (origin := scriptClass written) checked
  have normalized := (congrArg InferredMember.unital observes).trans (InferredMember.unital_idempotent original.inferredMember)
  exact ⟨read, checked, normal, output, path, normalJoint, normalWritten, free, fun receiver =>
    (exactRead receiver).trans (congrArg some normalized)⟩

end RankedOriginCompletion

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
