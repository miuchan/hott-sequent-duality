import CubicalNativeContextualFullKanReplay
import CubicalNativeIntegratedPartialNormalization

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.NativeTerms

open NativeCutProof.NatNormalization
open GeneratedFormation (Names Resolver)
open WrittenNat (Recognizer)

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}

private noncomputable def contextualCutReader (host : Host) (recognizer : Recognizer) {names : Names}
    (resolve : Resolver names) (bases : GuardBases) : CutReader host recognizer :=
  fun ctx {mode} {goal} written => match written with
  | .raw term => match mode, goal, term with
    | .synth, .synth, term => ContextualFullKanReplay.readCut host recognizer resolve ⟨bases⟩ ctx term
    | _, _, _ => none
  | _ => none

/-- The source checked contextual scan enters the actual target of every
    enclosing cut, including beneath the lifted substitution of a λ. -/
noncomputable def readContextualFullKan (host : Host) (recognizer : Recognizer) {names : Names} (resolve : Resolver names)
    (bases : GuardBases) {mode : Judgement} {goal : Goal c mode} (written : Written scope decls goal) :
    Option (CompiledPrefix host recognizer written) :=
  readUnderCuts (contextualCutReader host recognizer resolve bases) written

theorem readContextualFullKan_covered (host : Host) (recognizer : Recognizer) {names : Names} (resolve : Resolver names)
    (bases : GuardBases) {ctx : Lexical.SubstitutionContext} {source : Source .synth ctx.n ctx.source.dimensionCount}
    {trail : OrdinaryCompositionalContexts.Trail source} {reading : SurfaceReading ctx.source}
    (covered : ContextualFullKanReplay.Covers host recognizer names ⟨bases⟩ ctx trail reading)
    (complete : resolve.Complete) :
    ∃ start, readContextualFullKan host recognizer resolve bases (OrdinaryRightFibreSpines.written ctx source) = some start ∧
      start.reduct.inferredMember = reading.inferredMember.onPullback ctx.geometry.map := by
  obtain ⟨start, found, exactMember⟩ := ContextualFullKanReplay.readCut_complete host recognizer resolve ⟨bases⟩ covered complete
  refine ⟨start, (readUnderCuts.eq_1 (contextualCutReader host recognizer resolve bases) .synth ctx .synth _).trans ?_, exactMember⟩
  change (ContextualFullKanReplay.readCut host recognizer resolve ⟨bases⟩ ctx source).orElse _ = _
  rw [found]
  rfl

/-- Preserve the existing generated prefix selection and use checked
    contextual full walls when that initial scan obtains no prefix. -/
noncomputable def readGeneratedWithContextualKan (host : Host) (recognizer : Recognizer) {names : Names}
    (resolve : Resolver names) (bases : GuardBases) {mode : Judgement} {goal : Goal c mode}
    (written : Written scope decls goal) : Option (CompiledPrefix host recognizer written) :=
  (readGenerated host recognizer resolve bases written).orElse fun _ => readContextualFullKan host recognizer resolve bases written

theorem readGeneratedWithContextualKan_covered (host : Host) (recognizer : Recognizer) {names : Names}
    (resolve : Resolver names) (bases : GuardBases)
    {ctx : Lexical.SubstitutionContext} {source : Source .synth ctx.n ctx.source.dimensionCount}
    {trail : OrdinaryCompositionalContexts.Trail source} {reading : SurfaceReading ctx.source}
    (covered : ContextualFullKanReplay.Covers host recognizer names ⟨bases⟩ ctx trail reading)
    (complete : resolve.Complete) :
    ∃ start, readGeneratedWithContextualKan host recognizer resolve bases (OrdinaryRightFibreSpines.written ctx source) = some start ∧
      start.reduct.inferredMember = reading.inferredMember.onPullback ctx.geometry.map := by
  obtain ⟨contextual, found, reads⟩ := readContextualFullKan_covered host recognizer resolve bases covered complete
  unfold readGeneratedWithContextualKan
  cases prior : readGenerated host recognizer resolve bases (OrdinaryRightFibreSpines.written ctx source) with
  | none => exact ⟨contextual, found, reads⟩
  | some selected =>
    have source := Option.some.inj (selected.compiles.symm.trans contextual.compiles)
    exact ⟨selected, rfl, (Integrated.trace_reads selected.trace).symm.trans
      ((congrArg NativeCutProof.inferredMember source).trans ((Integrated.trace_reads contextual.trace).trans reads))⟩

/-- Start the contextual prefix at the actual compiler output, then
    continue with the common rank-decreasing exact native search. -/
noncomputable def normalizePartialWithContextualKan (host : Host) (recognizer : Recognizer) {names : Names}
    (resolve : Resolver names) (bases : GuardBases) {mode : Judgement} {goal : Goal c mode}
    (written : Written scope decls goal) (checks : Integrated.Partial.LocalChecks := .generated resolve) :
    Option ((proof : NativeCutProof scope) × Integrated.Partial.Run checks.query proof) :=
  normalizePartialWith host recognizer written checks (readGeneratedWithContextualKan host recognizer resolve bases written)

theorem normalizePartialWithContextualKan_covered (host : Host) (recognizer : Recognizer) {names : Names}
    (resolve : Resolver names) (bases : GuardBases) (checks : Integrated.Partial.LocalChecks)
    {ctx : Lexical.SubstitutionContext} {source : Source .synth ctx.n ctx.source.dimensionCount}
    {trail : OrdinaryCompositionalContexts.Trail source} {reading : SurfaceReading ctx.source}
    (covered : ContextualFullKanReplay.Covers host recognizer names ⟨bases⟩ ctx trail reading)
    (complete : resolve.Complete) :
    ∃ answer, normalizePartialWithContextualKan host recognizer resolve bases
      (OrdinaryRightFibreSpines.written ctx source) checks = some answer ∧
      answer.2.last.inferredMember = reading.inferredMember.onPullback ctx.geometry.map := by
  obtain ⟨start, selected, reads⟩ := readGeneratedWithContextualKan_covered host recognizer resolve bases covered complete
  let result := (Integrated.Partial.run checks.query start.reduct).prepend start.trace
  exact ⟨⟨start.source, result⟩, by simp only [normalizePartialWithContextualKan, selected, normalizePartialWith, result],
    result.reads.trans ((Integrated.trace_reads start.trace).trans reads)⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.NativeTerms
