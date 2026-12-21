import CubicalNativeUnifiedCCHMJudgements
import CubicalNativePartialPrincipalNormalization
import CubicalNativeNatNormalizationDriver

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.NativeTerms

open WrittenNat (Recognizer)
open NativeCutProof (ofReading underSubstitution ofReading_inferred_exact underSubstitution_inferred_exact)
open NativeCutProof.NatNormalization
open NativeCutProof.NatNormalization.PartialPrincipalSearch (Query Stop)

noncomputable section

/-- Both term judgments expose the exact selected member; the formation and code judgments keep their own outputs. -/
def termReading {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} :
    {mode : Judgement} → (goal : Goal c mode) → Output scope goal → Option (SurfaceReading scope)
  | _, .synth, reading => some reading
  | _, .check _, reading => some (.ofDecorated reading.term)
  | _, .russell _, _ => none

private theorem termReading_pull {c new : Presheaf.{0}} {n m : Nat} {source : Telescope c n}
    (target : Telescope new m) (change : Map new c) {mode : Judgement} (goal : Goal c mode) (output : Output source goal) :
    termReading (pullGoal change goal) (pullOutput target change goal output) =
      (termReading goal output).map (fun reading => reading.pull target change) := by
  cases goal <;> rfl

/-- Keep the actual native proof of each written mixed cut before choosing any computational steps. -/
def compile (host : Host) (recognizer : Recognizer) :
    {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} → {decls : VariableDeclarations scope} →
      {mode : Judgement} → {goal : Goal c mode} → Written scope decls goal → Option (NativeCutProof scope)
  | _, _, scope, decls, _, goal, .raw term =>
    ((Unified.run host recognizer scope decls term goal).bind (termReading goal)).map ofReading
  | _, _, _, _, _, _, .original term => (CutSource.eliminate host term).map ofReading
  | _, _, _, _, _, _, @Written.cut _ ctx _ body => (compile host recognizer body).map fun proof =>
    proof.underSubstitution ctx.target ctx.geometry.code
termination_by structural _ _ _ _ _ _ written => written

private theorem cut_reading (host : Host) (recognizer : Recognizer) (ctx : Lexical.SubstitutionContext)
    {mode : Judgement} {goal : Goal ctx.old mode} (body : Written ctx.source ctx.sourceDecls goal) :
    (Written.read host recognizer (.cut ctx body)).bind (termReading (pullGoal ctx.geometry.map goal)) =
      ((Written.read host recognizer body).bind (termReading goal)).map (fun reading => reading.pull ctx.target ctx.geometry.map) := by
  simp only [Written.read]
  cases Written.read host recognizer body with
  | none => rfl
  | some output => exact termReading_pull ctx.target ctx.geometry.map goal output

theorem compile_reads (host : Host) (recognizer : Recognizer)
    {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
    {mode : Judgement} {goal : Goal c mode} (written : Written scope decls goal) :
    (compile host recognizer written).map NativeCutProof.inferredMember =
      ((Written.read host recognizer written).bind (termReading goal)).map SurfaceReading.inferredMember := by
  induction written with
  | raw term => simp only [compile, Written.read, Option.map_map, Function.comp_def, ofReading_inferred_exact]
  | original term =>
    simp only [compile, Written.read, Option.map_map, Function.comp_def, ofReading_inferred_exact]
    cases CutSource.eliminate host term <;> rfl
  | cut ctx body ih =>
    rw [cut_reading host recognizer ctx body]
    simp only [compile, Option.map_map, Function.comp_def, underSubstitution_inferred_exact, SurfaceReading.pull_reading]
    simpa only [Option.map_map, Function.comp_def, InferredMember.onPullback, SurfaceReading.inferredMember] using
      (congrArg (Option.map (fun member => member.onPullback ctx.geometry.map)) ih)

theorem compile_checked (host : Host) (recognizer : Recognizer)
    {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
    {mode : Judgement} {goal : Goal c mode} {written : Written scope decls goal}
    {output : Output scope goal} {term : SurfaceReading scope}
    (checked : Written.Checks host recognizer written output) (selects : termReading goal output = some term) :
    ∃ proof, compile host recognizer written = some proof ∧ proof.inferredMember = term.inferredMember := by
  have reads := compile_reads host recognizer written
  rw [Written.complete host recognizer checked, Option.bind_some, selects, Option.map_some] at reads
  exact Option.map_eq_some_iff.mp reads

/-- Execute the finite structural search on a genuinely unified written term, retaining unresolved semantic tests in its result. -/
def normalize (host : Host) (recognizer : Recognizer) (query : Query)
    {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
    {mode : Judgement} {goal : Goal c mode} (written : Written scope decls goal) :
    Option ((proof : NativeCutProof scope) × PartialPrincipalSearch.Run query proof) :=
  (compile host recognizer written).map fun proof => ⟨proof, PartialPrincipalSearch.run query proof⟩

theorem normalize_reads (host : Host) (recognizer : Recognizer) (query : Query)
    {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
    {mode : Judgement} {goal : Goal c mode} {written : Written scope decls goal}
    {output : Output scope goal} {term : SurfaceReading scope}
    (checked : Written.Checks host recognizer written output) (selects : termReading goal output = some term) :
    ∃ answer, normalize host recognizer query written = some answer ∧ answer.2.last.inferredMember = term.inferredMember := by
  obtain ⟨proof, accepted, same⟩ := compile_checked host recognizer checked selects
  let result := PartialPrincipalSearch.run query proof
  refine ⟨⟨proof, result⟩, ?_, result.reads.trans same⟩
  rw [normalize, accepted]
  rfl

/-- A certified terminal gives a cut-free reading; a pending head remains a separate result of the search. -/
def finish {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {query : Query} {first : NativeCutProof scope}
    (result : PartialPrincipalSearch.Run query first) : Option (ReadingRun first) :=
  match result.stop with
  | .pending _ _ => none
  | .normal terminal =>
    let run : NativeCutProof.NatNormalization.Run first := ⟨result.last, result.trace, terminal, result.reads⟩
    some run.readback

end
end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.NativeTerms
