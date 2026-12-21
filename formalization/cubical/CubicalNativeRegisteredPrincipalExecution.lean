import CubicalNativeResidualReceiptCatalogue
import CubicalNativeContextualNatReplay
import CubicalNativeUnifiedQuotedGlueBeta

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.RegisteredPrincipalExecution

open NativeCutProof.NatNormalization
open GeneratedFormation (Names Resolver)
open WrittenNat (Recognizer)
open NativeTerms (CompiledPrefix GuardBases)
open SimpleFunctions (ReductionPath)
open ResidualReceiptDiscovery (Hints)
open Lexical (SubstitutionContext)

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}

section Glue

variable {host : Host} {recognizer : Recognizer} {mode : Judgement} {goal : Goal c mode}
  {written : Written scope decls goal} (candidate : QuotedGlueBeta.Candidate host recognizer written)

/-- Replay the original code and rebuild cancellations followed by Glue
    β as directed steps in the existing native relation. -/
def gluePrefix : CompiledPrefix host recognizer written :=
  ⟨candidate.initial, candidate.target, candidate.compiles,
    candidate.legacy.lift id (fun step => .single (Integrated.includes_glue_trace step))⟩

theorem glue_positive : candidate.initial ≠ candidate.target := by
  have compatible := QuotedGlueBeta.roots.compatible candidate.reduction candidate.reduction.reads
  have smaller := compatible.decreases_tree QuotedGlueBeta.decreasesTree
  intro same
  exact (Nat.lt_irrefl _) (same ▸ smaller)

end Glue

/-- The accepted code-converted Glue receipt is registerable by its
    complete original compiled starting proof. -/
noncomputable def registerQuotedGlue (host : Host) (recognizer : Recognizer) {names : Names} (resolve : Resolver names)
    {mode : Judgement} {goal : Goal c mode} (written : Written scope decls goal) :
    Option (ResidualReceiptCatalogue.Entry host recognizer) :=
  (QuotedGlueBeta.readWritten resolve host recognizer written).map fun candidate =>
    ⟨c, n, scope, decls, mode, goal, written, gluePrefix candidate, glue_positive candidate⟩

/-- Bind the checked Glue receipt to an exact proof code. A presentation
    with no key stays outside the finite residual catalogue. -/
noncomputable def bindQuotedGlue {Key : Type u} (view : ResidualReceiptCatalogue.View Key)
    (host : Host) (recognizer : Recognizer) {names : Names} (resolve : Resolver names)
    {mode : Judgement} {goal : Goal c mode} (written : Written scope decls goal) :
    Option (ResidualReceiptCatalogue.Binding (host := host) (recognizer := recognizer) view) :=
  (registerQuotedGlue host recognizer resolve written).bind fun entry =>
    (view.key entry.anchor).attach.map fun key => ⟨entry, key.val, key.property⟩

/-- The initial forward trace uses the explicitly conservative Nat
    extension. The continuing native search uses its original relation. -/
structure Prelude (host : Host) (recognizer : Recognizer) {mode : Judgement} {goal : Goal c mode}
    (written : Written scope decls goal) where
  source : NativeCutProof scope
  target : NativeCutProof scope
  compiles : NativeTerms.compile host recognizer written = some source
  trace : ReductionPath ContextualNatReplay.Exact source target

namespace Prelude

variable {host : Host} {recognizer : Recognizer} {mode : Judgement} {goal : Goal c mode}

def ofOld {written : Written scope decls goal} (compiled : CompiledPrefix host recognizer written) :
    Prelude host recognizer written :=
  ⟨compiled.source, compiled.reduct, compiled.compiles,
    compiled.trace.lift id (fun edge => .single (ContextualNatReplay.includes edge))⟩

def underCut (ctx : SubstitutionContext) {goal : Goal ctx.old mode}
    {written : Written ctx.source ctx.sourceDecls goal} (inner : Prelude host recognizer written) :
    Prelude host recognizer (.cut ctx written) :=
  ⟨inner.source.underSubstitution ctx.target ctx.geometry.code, inner.target.underSubstitution ctx.target ctx.geometry.code,
    by simp only [NativeTerms.compile, inner.compiles, Option.map_some],
    inner.trace.lift (fun proof => proof.underSubstitution ctx.target ctx.geometry.code)
      (fun edge => .single (edge.underSubstitution ctx.target ctx.geometry.code))⟩

end Prelude

private noncomputable def readImmediateNat (host : Host) (recognizer : Recognizer)
    (generators : ContextualNatReplay.Generators) (ctx : SubstitutionContext)
    {mode : Judgement} {goal : Goal ctx.old mode} (written : Written ctx.source ctx.sourceDecls goal) :
    Option (Prelude host recognizer (.cut ctx written)) :=
  match written with
  | .raw term => match mode, goal, term with
    | .synth, .synth, source =>
      (ContextualNatReplay.readCut host recognizer generators ctx source).map fun packet =>
        ⟨packet.source, packet.reduct, packet.compiles, packet.trace⟩
    | _, _, _ => none
  | _ => none

/-- Find the actual contextual Nat head with its written mixed cut,
    retaining any additional enclosing cuts in the same augmented relation. -/
noncomputable def readNat (host : Host) (recognizer : Recognizer) (generators : ContextualNatReplay.Generators) :
    {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} → {decls : VariableDeclarations scope} →
    {mode : Judgement} → {goal : Goal c mode} → (written : Written scope decls goal) → Option (Prelude host recognizer written)
  | _, _, _, _, _, _, @Written.cut _ ctx _ inner =>
    (readImmediateNat host recognizer generators ctx inner).orElse fun _ =>
      (readNat host recognizer generators inner).map (Prelude.underCut ctx)
  | _, _, _, _, _, _, _ => none
termination_by structural _ _ _ _ _ _ written => written

theorem readNat_covered (host : Host) (recognizer : Recognizer) (generators : ContextualNatReplay.Generators)
    {ctx : SubstitutionContext} {body : Source .synth ctx.n ctx.source.dimensionCount}
    {trail : ContextualNatReplay.Trail body} {reading : SurfaceReading ctx.source}
    (covered : ContextualNatReplay.Covers host recognizer generators ctx trail reading) :
    ∃ result, readNat host recognizer generators (OrdinaryRightFibreSpines.written ctx body) = some result ∧
      result.target.inferredMember = reading.inferredMember.onPullback ctx.geometry.map := by
  obtain ⟨_, start, found, exactMember⟩ := ContextualNatReplay.readCut_complete host recognizer generators covered
  refine ⟨⟨start.source, start.reduct, start.compiles, start.trace⟩, ?_, exactMember⟩
  simp only [OrdinaryRightFibreSpines.written, readNat, readImmediateNat, found, Option.map_some, Option.orElse_some]
  rfl

noncomputable def read (host : Host) (recognizer : Recognizer) {names : Names} (resolve : Resolver names)
    (bases : GuardBases) (generators : ContextualNatReplay.Generators) {mode : Judgement} {goal : Goal c mode}
    (written : Written scope decls goal) : Option (Prelude host recognizer written) :=
  ((CertifiedResidualReplay.readInitial host recognizer resolve bases written).map Prelude.ofOld).orElse fun _ =>
    ((QuotedGlueBeta.readWritten resolve host recognizer written).map (fun found => Prelude.ofOld (gluePrefix found))).orElse fun _ =>
      readNat host recognizer generators written

structure Result (hints : Hints) (check : Integrated.Partial.Query) (host : Host) (recognizer : Recognizer)
    {mode : Judgement} {goal : Goal c mode} (written : Written scope decls goal) where
  initial : Prelude host recognizer written
  rest : ResidualReceiptDiscovery.Result hints check initial.target

namespace Result

variable {hints : Hints} {check : Integrated.Partial.Query} {host : Host} {recognizer : Recognizer}
  {mode : Judgement} {goal : Goal c mode} {written : Written scope decls goal}
  (result : Result hints check host recognizer written)

theorem trace : ReductionPath ContextualNatReplay.Exact result.initial.source result.rest.search.last :=
  result.initial.trace.trans (result.rest.search.trace.lift id (fun edge => .single (ContextualNatReplay.includes edge)))

theorem replays : NativeCutProof.SymmetricConversion Integrated.Exact result.initial.source result.rest.search.last :=
  ContextualNatReplay.conversion_iff.mp (NativeCutProof.SymmetricConversion.of_path result.trace)

theorem reads : result.rest.search.last.inferredMember = result.initial.source.inferredMember :=
  (ContextualNatReplay.trace_reads result.trace).symm

end Result

/-- Select the registered source prefix, then resume the original exact
    search and the scoped residual catalogue at the resulting proof. -/
noncomputable def runWritten (hints : Hints) (check : Integrated.Partial.Query) (host : Host) (recognizer : Recognizer)
    {names : Names} (resolve : Resolver names) (bases : GuardBases) (generators : ContextualNatReplay.Generators)
    {mode : Judgement} {goal : Goal c mode} (written : Written scope decls goal) :
    Option (Result hints check host recognizer written) :=
  match read host recognizer resolve bases generators written with
  | some start => some ⟨start, ResidualReceiptDiscovery.run hints check start.target⟩
  | none =>
    match accepted : NativeTerms.compile host recognizer written with
    | none => none
    | some source => some ⟨⟨source, source, accepted, .refl _⟩, ResidualReceiptDiscovery.run hints check source⟩

theorem runWritten_reads (hints : Hints) (check : Integrated.Partial.Query) (host : Host) (recognizer : Recognizer)
    {names : Names} (resolve : Resolver names) (bases : GuardBases) (generators : ContextualNatReplay.Generators)
    {mode : Judgement} {goal : Goal c mode} {written : Written scope decls goal}
    {output : Output scope goal} {term : SurfaceReading scope} (checked : Written.Checks host recognizer written output)
    (selects : NativeTerms.termReading goal output = some term) :
    ∃ result, runWritten hints check host recognizer resolve bases generators written = some result ∧
      result.rest.search.last.inferredMember = term.inferredMember := by
  obtain ⟨source, compiled, observed⟩ := NativeTerms.compile_checked host recognizer checked selects
  unfold runWritten
  split
  · rename_i start found
    let result : Result hints check host recognizer written := ⟨start, ResidualReceiptDiscovery.run hints check start.target⟩
    have same := Option.some.inj (start.compiles.symm.trans compiled)
    exact ⟨result, rfl, result.reads.trans ((congrArg NativeCutProof.inferredMember same).trans observed)⟩
  · split
    · rename_i rejected
      rw [compiled] at rejected
      cases rejected
    · rename_i actual accepted
      have same := Option.some.inj (accepted.symm.trans compiled)
      subst actual
      exact ⟨⟨⟨source, source, compiled, .refl _⟩, ResidualReceiptDiscovery.run hints check source⟩, rfl,
        (ResidualReceiptDiscovery.run hints check source).inferred_member.trans observed⟩

/-- The registered-principal entry can continue using the finite exact
    source catalogue at all subsequent residual positions. -/
noncomputable def runWithCatalogue {Key : Type u} [DecidableEq Key] (view : ResidualReceiptCatalogue.View Key)
    (host : Host) (recognizer : Recognizer) (table : List (ResidualReceiptCatalogue.Binding (host := host) (recognizer := recognizer) view))
    (check : Integrated.Partial.Query) {names : Names} (resolve : Resolver names) (bases : GuardBases)
    (generators : ContextualNatReplay.Generators) {mode : Judgement} {goal : Goal c mode} (written : Written scope decls goal) :
    Option (Result (ResidualReceiptCatalogue.hints view table) check host recognizer written) :=
  runWritten (ResidualReceiptCatalogue.hints view table) check host recognizer resolve bases generators written

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.RegisteredPrincipalExecution
