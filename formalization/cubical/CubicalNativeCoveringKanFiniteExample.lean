import CubicalNativeCoveringKanAutomaticExecution
import CubicalNativeUnifiedCoveringKanExample

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.CoveringKanFiniteExample

open CoveringKanAutomaticExecution (suppliedView target_key target_recognized run_of_checked)
open NativeCutProof.NatNormalization
open ResidualReceiptCatalogue (ScopedProof)
open WrittenNat (Recognizer)

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n}

/-- Capture the accepted source and the actual reader result together,
without duplicating the original proper-cover example. -/
structure Fixture where
  context : Presheaf.{0}
  count : Nat
  scope : Telescope context count
  decls : VariableDeclarations scope
  mode : Judgement
  goal : Goal context mode
  host : Host
  recognizer : Recognizer
  bases : CoveringKan.Bases
  source : Written scope decls goal
  selected : CoveringKan.Candidate host recognizer source
  found : CoveringKan.readWritten host recognizer bases source = some selected
  noVariables : count = 0

private def capture {decls : VariableDeclarations scope} {mode : Judgement} {goal : Goal c mode}
    {host : Host} {recognizer : Recognizer} {bases : CoveringKan.Bases} {source : Written scope decls goal}
    (selected : CoveringKan.Candidate host recognizer source)
    (found : CoveringKan.readWritten host recognizer bases source = some selected) (empty : n = 0) : Fixture :=
  ⟨c, n, scope, decls, mode, goal, host, recognizer, bases, source, selected, found, empty⟩

noncomputable def fixture : Fixture :=
  capture (Classical.choose CoveringKan.Example.readSelects) (Classical.choose_spec CoveringKan.Example.readSelects).1 rfl

noncomputable def fixtureView := suppliedView fixture.selected.target

theorem fixtureKey : (fixtureView.key (ScopedProof.ofProof fixture.selected.target)).isSome = true :=
  target_key fixture.selected

noncomputable def collected : Option (CoveringKanAutomaticExecution.Result fixture.host fixture.recognizer fixture.source) :=
  CoveringKanAutomaticExecution.run fixture.host fixture.recognizer fixture.bases fixture.source

theorem fixtureRecognized : (NativeCutProof.SuppliedTerminal.read fixture.selected.target).isSome = true :=
  target_recognized fixture.selected (.inl fixture.noVariables)

/-- The actual covering Kan program collects exactly one residual
state. Its literal terminal is the supplied assembly selected by that
program, with the original complete inferred reading. -/
theorem collected_exact :
    ∃ result, collected = some result ∧ result.candidate = fixture.selected ∧
      result.tail.states.map FiniteResidualExecution.State.proof = [fixture.selected.target] ∧
      result.tail.normal.last = fixture.selected.target ∧
      (∀ next, ¬ Integrated.Full result.tail.normal.last next) ∧
      NativeTerms.compile fixture.host fixture.recognizer fixture.source = some fixture.selected.initial ∧
      result.tail.normal.last.inferredMember = fixture.selected.initial.inferredMember := by
  obtain ⟨result, finished, chosen, states, literal, terminal, compiled, reads, _⟩ :=
    run_of_checked fixture.found (.inl fixture.noVariables)
  exact ⟨result, finished, chosen, states, literal, terminal, compiled, reads⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.CoveringKanFiniteExample
