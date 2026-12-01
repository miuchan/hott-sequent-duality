import CubicalCheckedPrincipalMixedReplay
import CubicalRankedOriginCompletion

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RankedOriginCompletion

open OriginCompletion (State compileState)
open SimpleFunctions (ReductionJoin ReductionPath)

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {decls : VariableDeclarations s}
  {host : Host}

def checkedPrincipalSystem (host : Host) : WrittenSystem s decls ComputationRank where
  moves := QuotientScriptStep (checkedPrincipalMixedRules host)
  rank := quotientComputationRank
  decreases := checkedPrincipalMixed_rank_lt

theorem checkedPrincipal_signedReplay (host : Host) :
    SignedReplay (checkedPrincipalSystem (s := s) (decls := decls) host) (readScriptClass host) :=
  fun edge accepted => checkedPrincipalMixed_replays_signedStep edge accepted

/-- Reflect the actual checked written principal and repair
conversion on emitted states retaining the written source. -/
theorem checkedPrincipal_emissions_join_iff_written {first next : CutSource s decls}
    {before after : SurfaceReading s} (left : Derives host first before) (right : Derives host next after) :
    ReductionJoin Step
      (complete (checkedPrincipalSystem host)
        (compileState (check := readScriptClass host) (origin := scriptClass first) left.accepts))
      (complete (checkedPrincipalSystem host)
        (compileState (check := readScriptClass host) (origin := scriptClass next) right.accepts)) ↔
    ScriptClassConversion (checkedPrincipalMixedRules host) (scriptClass first) (scriptClass next) :=
  join_iff_written (checkedPrincipal_signedReplay host)

theorem checkedPrincipal_reaches_cutFree {written : CutSource s decls} {read : SurfaceReading s}
    (accepted : Derives host written read) :
    ∃ (normal : State (readScriptClass host)) (output : ParameterSurface s),
      ReductionPath Step
        (complete (checkedPrincipalSystem host) (compileState (origin := scriptClass written) accepted.accepts))
        (complete (checkedPrincipalSystem host) normal) ∧
      (∀ after, ¬ Step (complete (checkedPrincipalSystem host) normal) after) ∧
      (∀ after, ¬ QuotientScriptStep (checkedPrincipalMixedRules host) normal.written after) ∧
      output.CutFreeSyntax ∧ ∀ receiver : Conversions, output.infer receiver = some read.inferredMember.unital :=
  compile_reaches_cutFree (checkedPrincipal_signedReplay host) (origin := scriptClass written) accepted.accepts

def fullCheckedSystem (host : Host) : WrittenSystem s decls ComputationRank where
  moves := QuotientScriptStep (checkedScriptWithCutRepair host)
  rank := quotientComputationRank
  decreases := checkedScriptWithCutRepair_rank_decreases

theorem fullChecked_signedReplay (stable : CertifiedAnnotationsReplayInMixed host) :
    SignedReplay (fullCheckedSystem (s := s) (decls := decls) host) (readScriptClass host) := by
  intro first next read edge accepted
  obtain ⟨result, rechecked, _, joins⟩ := fullCheckedScript_replays_completedMixed stable (.single edge) accepted
  exact ⟨result, rechecked, joins⟩

/-- When the host's checked annotation roots provide native
certificates, the joint completion reflects its full original
checked conversion, including the witnessed cut repairs. -/
theorem fullChecked_emissions_join_iff_written (stable : CertifiedAnnotationsReplayInMixed host)
    {first next : CutSource s decls} {before after : SurfaceReading s}
    (left : Derives host first before) (right : Derives host next after) :
    ReductionJoin Step
      (complete (fullCheckedSystem host)
        (compileState (check := readScriptClass host) (origin := scriptClass first) left.accepts))
      (complete (fullCheckedSystem host)
        (compileState (check := readScriptClass host) (origin := scriptClass next) right.accepts)) ↔
    ScriptClassConversion (checkedScriptComputations host) (scriptClass first) (scriptClass next) :=
  (join_iff_written (fullChecked_signedReplay stable)).trans
    (checkedScriptWithCutRepair_conversion_iff host _ _)

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RankedOriginCompletion
