import CubicalCheckedPrincipalOriginCompletion
import CubicalNativeCanonicalObservation

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open SimpleFunctions (ReductionPath ReductionJoin)
open NativeCutProof (CompletedMixedStep completedMixed completedMixed_join_iff_original
  ofReading ofReading_inferred_exact symmetricCutSpecialization_iff_unital)

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {decls : VariableDeclarations s} {host : Host}

/-- A checked written edge retains the exact original observation in
every context and on every representative of the script class. -/
theorem QuotientScriptStep.checked_original_observation {first next : ScriptClass s decls}
    (step : QuotientScriptStep (checkedScriptWithCutRepair host) first next) :
    (readScriptClass host first).map SurfaceReading.inferredMember =
      (readScriptClass host next).map SurfaceReading.inferredMember := by
  obtain ⟨first, next, actual, rfl, rfl⟩ := step
  change (eliminate host first).map SurfaceReading.inferredMember = (eliminate host next).map SurfaceReading.inferredMember
  rw [observe_exact, observe_exact]
  exact (actual.toEquality (checkedScriptWithCutRepair_sound host)).observe_eq

theorem original_checked_conversion_replays_traces {first next : CutSource s decls}
    (conversion : ScriptClassConversion (checkedScriptComputations host) (scriptClass first) (scriptClass next))
    {read : SurfaceReading s} (accepted : Derives host first read) :
    ∃ result, Derives host next result ∧ read.inferredMember = result.inferredMember ∧
      ∀ (left : ExactNativeTrace read first.explicitCuts) (right : ExactNativeTrace result next.explicitCuts),
        NativeCutProof.SymmetricConversion NativeCutProof.NativeWithCutSpecialization left.atProof right.atProof := by
  have repaired := (checkedScriptWithCutRepair_conversion_iff host _ _).mpr conversion
  have stable {before after : ScriptClass s decls}
      (path : ScriptClassConversion (checkedScriptWithCutRepair host) before after) :
      (readScriptClass host before).map SurfaceReading.inferredMember =
        (readScriptClass host after).map SurfaceReading.inferredMember := by
    induction path with
    | refl => rfl
    | more edge _ ih =>
      exact (edge.elim QuotientScriptStep.checked_original_observation
        (fun backward => backward.checked_original_observation.symm)).trans ih
  have checked := stable repaired
  change (eliminate host first).map SurfaceReading.inferredMember = (eliminate host next).map SurfaceReading.inferredMember at checked
  rw [accepted.accepts] at checked
  obtain ⟨result, acceptedNext, same⟩ := Option.map_eq_some_iff.mp checked.symm
  refine ⟨result, eliminate_reflects host _ _ acceptedNext, same.symm, fun left right => ?_⟩
  have leftReplay := completedMixed_join_iff_original.mp
    (nativeFusionConversion_completedMixedJoin (NativeCutProof.symmetricNativeFusion_of_structural left.reaches_compiled))
  have rightReplay := completedMixed_join_iff_original.mp
    (nativeFusionConversion_completedMixedJoin (NativeCutProof.symmetricNativeFusion_of_structural right.reaches_compiled))
  have middle : NativeCutProof.SymmetricConversion NativeCutProof.NativeWithCutSpecialization (ofReading read) (ofReading result) := by
    apply symmetricCutSpecialization_iff_unital.mpr
    rw [ofReading_inferred_exact, ofReading_inferred_exact, same]
  exact leftReplay.trans (middle.trans rightReplay.reverse)

namespace RankedOriginCompletion

open CertifiedPeakCompletion (RankOrder)
open OriginCompletion (Compiler State compileState)

/-- Compiler readings need only have the same full unital observation
to replay either direction of a ranked written edge in the original
native conversion. -/
theorem signedReplay_of_unital_observation {Weight : Type u} [RankOrder Weight]
    {system : WrittenSystem s decls Weight} {check : Compiler s decls}
    (stable : ∀ {first next}, system.moves first next →
      (check first).map (fun read => read.inferredMember.unital) = (check next).map (fun read => read.inferredMember.unital)) :
    SignedReplay system check := by
  intro first next read edge accepted
  have same := edge.elim stable (fun reverse => (stable reverse).symm)
  rw [accepted] at same
  obtain ⟨result, checked, observation⟩ := Option.map_eq_some_iff.mp same.symm
  refine ⟨result, checked, completedMixed_join_iff_original.mpr (symmetricCutSpecialization_iff_unital.mpr ?_)⟩
  rw [ofReading_inferred_exact, ofReading_inferred_exact]
  exact observation.symm

theorem fullChecked_signedReplay_of_observation (host : Host) :
    SignedReplay (fullCheckedSystem (s := s) (decls := decls) host) (readScriptClass host) := by
  apply signedReplay_of_unital_observation
  intro _ _ edge
  simpa only [Option.map_map, Function.comp_def] using congrArg (Option.map InferredMember.unital)
    (QuotientScriptStep.checked_original_observation edge)

/-- The full original certified written calculus uses its original
compiler on both endpoints. The native witnesses of the annotation
steps follow from the exact checked observations. -/
theorem fullChecked_join_iff_original_conversion
    {first next : CutSource s decls} {before after : SurfaceReading s}
    (left : Derives host first before) (right : Derives host next after) :
    ReductionJoin Step
      (complete (fullCheckedSystem host) (compileState (check := readScriptClass host) (origin := scriptClass first) left.accepts))
      (complete (fullCheckedSystem host) (compileState (check := readScriptClass host) (origin := scriptClass next) right.accepts)) ↔
    ScriptClassConversion (checkedScriptComputations host) (scriptClass first) (scriptClass next) :=
  (join_iff_written (fullChecked_signedReplay_of_observation host)).trans
    (checkedScriptWithCutRepair_conversion_iff host _ _)

theorem fullChecked_original_reaches_cutFree {written : CutSource s decls} {read : SurfaceReading s}
    (accepted : Derives host written read) :
    ∃ (normal : State (readScriptClass host)) (output : ParameterSurface s),
      ReductionPath Step
        (complete (fullCheckedSystem host) (compileState (origin := scriptClass written) accepted.accepts))
        (complete (fullCheckedSystem host) normal) ∧
      (∀ after, ¬ Step (complete (fullCheckedSystem host) normal) after) ∧
      (∀ after, ¬ QuotientScriptStep (checkedScriptWithCutRepair host) normal.written after) ∧
      output.CutFreeSyntax ∧ ∀ receiver : Conversions, output.infer receiver = some read.inferredMember.unital :=
  compile_reaches_cutFree (fullChecked_signedReplay_of_observation host) (origin := scriptClass written) accepted.accepts

end RankedOriginCompletion

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
