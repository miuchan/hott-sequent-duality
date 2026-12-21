import CubicalNativeResidualDecisionCatalogue
import CubicalNativeCheckedWrittenExecution

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.ResidualDecisionResume

open ScheduledRussellProducts (Small)
open NativeCutProof.NatNormalization
open NativeCutProof.NatNormalization.PartialPrincipalSearch (Located)
open NativeJudgement (CompatibleStep)
open GeneratedFormation (Names Resolver)
open WrittenNat (Recognizer)
open ResidualReceiptDiscovery (Hints)
open ResidualReceiptCatalogue (ScopedProof View)
open ResidualDecisionCatalogue (Entry overlay)
open SimpleFunctions (ReductionPath)

universe u

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {A : Small c} {a : Section A}
  {names : Names} (forms : Resolver names) (probes : CombinedResidualExecution.Probes)
  (hints : Hints) (checks : Integrated.Partial.Query)
  {Key : Type u} (view : View Key) [DecidableEq Key] (entries : List (Entry view))

private abbrev checksWithCatalogue : Integrated.Partial.Query := overlay view entries checks

/-- Continue at the actual stalled residual, keeping its exact old prefix.
    The new checked decisions are consulted at every later premise. -/
def resume {source : NativeCutProof scope}
    (stalled : CombinedResidualExecution.Stalled forms probes hints checks source) :
    CombinedResidualExecution.Result forms probes hints (checksWithCatalogue checks view entries) source :=
  (CombinedResidualExecution.run forms probes hints (checksWithCatalogue checks view entries) stalled.search.search.last).prepend
    forms probes hints (checksWithCatalogue checks view entries) stalled.search.search.trace

theorem resume_last {source : NativeCutProof scope}
    (stalled : CombinedResidualExecution.Stalled forms probes hints checks source) :
    (resume forms probes hints checks view entries stalled).last =
      (CombinedResidualExecution.run forms probes hints (checksWithCatalogue checks view entries) stalled.search.search.last).last :=
  CombinedResidualExecution.Result.prepend_last forms probes hints (checksWithCatalogue checks view entries)
    stalled.search.search.trace _

private theorem promotes_gap {current : NativeCutProof scope}
    (position : Located (ResidualDecisionCatalogue.gapMarker view entries hints checks) current.proof) :
    ∃ next, CompatibleStep
      (Integrated.Partial.available (CombinedResidualExecution.localChecks (checksWithCatalogue checks view entries)))
      current.proof next := by
  let selected := ResidualDecisionCatalogue.GapReply view entries hints checks position
  have found : ResidualDecisionCatalogue.gapAnswer view entries hints checks position.proof = some selected :=
    Option.eq_some_of_isSome position.marked
  obtain ⟨unchecked, _, offered⟩ := ResidualDecisionCatalogue.gapAnswer_exact view entries hints checks position.proof found
  have installed : checksWithCatalogue checks view entries position.proof = some (.found selected) :=
    (ResidualDecisionCatalogue.overlay_answers view entries checks position.proof unchecked).trans offered
  have supplied :
      CombinedResidualExecution.localChecks (checksWithCatalogue checks view entries) position.proof =
        some (.found selected) := by
    change (checksWithCatalogue checks view entries position.proof).orElse _ = _
    rw [installed]
    rfl
  exact ⟨_, position.applyRoot (.inr ⟨selected.property, supplied⟩)⟩

private theorem last_different_of_enabled {source : NativeCutProof scope} {checks : Integrated.Partial.Query}
    (result : CombinedResidualExecution.Result forms probes hints checks source)
    {next : NativeJudgement true scope source.member}
    (enabled : CompatibleStep (Integrated.Partial.available (CombinedResidualExecution.localChecks checks)) source.proof next) :
    result.last ≠ source := by
  intro same
  cases result with
  | terminal normal =>
    have included : (Integrated.Partial.available (CombinedResidualExecution.localChecks checks)).Subset
        Integrated.searchRoots := fun edge => edge.elim (fun cut => .inl (.inl cut)) (fun chosen => chosen.1)
    have supported := enabled.weakenRoots included
    have same : normal.last = source := same
    have denied : ¬ Integrated.Full source (pack next) :=
      Eq.mp (congrArg (fun proof : NativeCutProof scope => ¬ Integrated.Full proof (pack next)) same)
        (normal.terminal (pack next))
    exact denied (Integrated.exact_in_full (Integrated.exact_iff_compatible.mpr (.atProof supported)))
  | stalled ending =>
    have denied : ∀ next, ¬ CompatibleStep (Integrated.Partial.available (CombinedResidualExecution.localChecks checks))
        source.proof next := same ▸ ending.search.search.exhausted
    exact denied next enabled

/-- If the catalogue supplies a positive answer at an actual old gap,
    the resumed scheduler makes a strict change of native proof. It may
    select an earlier available step in the same compatible search. -/
theorem resume_progress {source : NativeCutProof scope}
    (stalled : CombinedResidualExecution.Stalled forms probes hints checks source)
    (ready : (ResidualDecisionCatalogue.locateGap view entries hints checks stalled.search.search.last).isSome = true) :
    (resume forms probes hints checks view entries stalled).last ≠ stalled.search.search.last := by
  obtain ⟨position, _⟩ := Option.isSome_iff_exists.mp ready
  obtain ⟨next, enabled⟩ := promotes_gap hints checks view entries position
  rw [resume_last]
  exact last_different_of_enabled forms probes hints _ enabled

/-- Cover exactly the original pending locations of reachable actual
    proofs. A row may carry a negative answer at such a location. -/
def Covered (source : NativeCutProof scope) : Prop :=
  ∀ current, ReductionPath Integrated.Exact source current →
    ∀ position : Located (Integrated.Partial.pending checks) current.proof,
      ∃ row ∈ entries, row.site = ScopedProof.ofProof (pack position.proof)

private theorem cannotStall {source : NativeCutProof scope}
    (ending : CombinedResidualExecution.Stalled forms probes hints (checksWithCatalogue checks view entries) source)
    (covered : Covered checks view entries source) : False := by
  have missing := ending.terminalMissing
  unfold FiniteResidualExecution.readTerminal at missing
  cases selected : ending.search.search.stop with
  | terminal certificate =>
    rw [selected] at missing
    contradiction
  | pending position =>
    have untested : CombinedResidualExecution.localChecks (checksWithCatalogue checks view entries) position.proof = none :=
      position.marked
    have unavailable : checksWithCatalogue checks view entries position.proof = none := by
      change (checksWithCatalogue checks view entries position.proof).orElse _ = none at untested
      cases answered : checksWithCatalogue checks view entries position.proof with
      | none => rfl
      | some _ =>
        rw [answered] at untested
        contradiction
    obtain ⟨oldMissing, catalogueMissing⟩ :=
      (ResidualDecisionCatalogue.overlay_none_iff view entries checks position.proof).mp unavailable
    let oldPosition : Located (Integrated.Partial.pending checks) ending.search.search.last.proof :=
      ⟨position.context, position.count, position.scope, position.type, position.member,
        position.proof, oldMissing, position.frame⟩
    have recorded := (ResidualDecisionCatalogue.query_iff view entries oldPosition.proof).mpr
      (covered _ ending.search.search.trace oldPosition)
    change (ResidualDecisionCatalogue.query view entries position.proof).isSome = true at recorded
    rw [catalogueMissing] at recorded
    contradiction

/-- A catalogue that covers the reachable pending positions completes
    the combined scheduler using just its recorded decisions. -/
def runCovered (source : NativeCutProof scope) (covered : Covered checks view entries source) : Integrated.Result source :=
  match CombinedResidualExecution.run forms probes hints (checksWithCatalogue checks view entries) source with
  | .terminal normal => normal
  | .stalled ending => (cannotStall forms probes hints checks view entries ending covered).elim

def resumeCovered {source : NativeCutProof scope}
    (stalled : CombinedResidualExecution.Stalled forms probes hints checks source) (covered : Covered checks view entries source) :
    Integrated.Result source :=
  (runCovered forms probes hints checks view entries stalled.search.search.last
    (fun current later => covered current (stalled.search.search.trace.trans later))).prepend stalled.search.search.trace

variable {host : Host} {recognizer : Recognizer} {decls : VariableDeclarations scope}
  {mode : Judgement} {goal : Goal c mode} {written : Written scope decls goal}

def resumeWritten (previous : CheckedWrittenExecution.TermResult forms probes hints checks host recognizer written) :
    CheckedWrittenExecution.TermResult forms probes hints (checksWithCatalogue checks view entries) host recognizer written :=
  ⟨previous.preparation, match previous.execution with
    | .terminal normal => .terminal normal
    | .stalled ending => resume forms probes hints checks view entries ending⟩

theorem resumeWritten_compiles (previous : CheckedWrittenExecution.TermResult forms probes hints checks host recognizer written) :
    NativeTerms.compile host recognizer written =
      some (resumeWritten forms probes hints checks view entries previous).preparation.source :=
  previous.preparation.compiles

theorem resumeWritten_reads (previous : CheckedWrittenExecution.TermResult forms probes hints checks host recognizer written) :
    (resumeWritten forms probes hints checks view entries previous).execution.last.inferredMember =
      previous.execution.last.inferredMember :=
  (resumeWritten forms probes hints checks view entries previous).reads.trans previous.reads.symm

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.ResidualDecisionResume
