import CubicalNativeWrittenNatJudgements
import CubicalNativeNatNormalizationDriver

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.WrittenNat

open NativeCutProof (ofReading underSubstitution ofReading_inferred_exact underSubstitution_inferred_exact)
open NativeCutProof.NatNormalization (Choice ReadingRun run reaches_full_cutFree_reading Strategy)
open SimpleFunctions (ReductionPath)

noncomputable section

/-- Preserve every written outer mixed cut as a native proof constructor before normalization. -/
def compile (host : Host) (recognizer : Recognizer) :
    {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} → {decls : VariableDeclarations scope} →
      Written scope decls → Option (NativeCutProof scope)
  | _, _, _, _, .ordinary term => (CutSource.eliminate host term).map ofReading
  | _, _, scope, decls, .natural term => (check host recognizer scope decls term).map ofReading
  | _, _, _, _, .cut ctx body => (compile host recognizer body).map (fun proof =>
      proof.underSubstitution ctx.target ctx.geometry.code)
termination_by structural _ _ _ _ written => written

theorem compile_reads (host : Host) (recognizer : Recognizer)
    {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope} (written : Written scope decls) :
    (compile host recognizer written).map NativeCutProof.inferredMember =
      (Written.synthesize host recognizer written).map SurfaceReading.inferredMember := by
  induction written with
  | ordinary term => simp only [compile, Written.synthesize, Option.map_map, Function.comp_def, ofReading_inferred_exact]
  | natural term => simp only [compile, Written.synthesize, Option.map_map, Function.comp_def, ofReading_inferred_exact]
  | cut ctx body ih =>
    simp only [compile, Written.synthesize, Option.map_map, Function.comp_def, underSubstitution_inferred_exact,
      SurfaceReading.pull_reading]
    simpa only [Option.map_map, Function.comp_def, InferredMember.onPullback, SurfaceReading.inferredMember] using
      (congrArg (Option.map (fun member => member.onPullback ctx.geometry.map)) ih)

theorem compile_checked (host : Host) (recognizer : Recognizer)
    {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope} {written : Written scope decls}
    {reading : SurfaceReading scope} (checked : Written.Checks host recognizer written reading) :
    ∃ proof, compile host recognizer written = some proof ∧ proof.inferredMember = reading.inferredMember := by
  have reads := compile_reads host recognizer written
  rw [(Written.synthesize_iff host recognizer written reading).mpr checked, Option.map_some] at reads
  exact Option.map_eq_some_iff.mp reads

theorem compile_available_iff (host : Host) (recognizer : Recognizer)
    {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope} (written : Written scope decls) :
    (compile host recognizer written).isSome ↔ ∃ reading, Written.Checks host recognizer written reading := by
  constructor
  · intro ready
    obtain ⟨proof, read⟩ := Option.isSome_iff_exists.mp ready
    have same := compile_reads host recognizer written
    rw [read, Option.map_some] at same
    obtain ⟨reading, accepted, _⟩ := Option.map_eq_some_iff.mp same.symm
    exact ⟨reading, (Written.synthesize_iff host recognizer _ _).mp accepted⟩
  · rintro ⟨reading, checked⟩
    obtain ⟨proof, accepted, _⟩ := compile_checked host recognizer checked
    exact Option.isSome_iff_exists.mpr ⟨proof, accepted⟩

/-- An independently accepted mixed written judgment reaches a cut-free terminal of the full combined native relation. -/
theorem checked_normalizes (host : Host) (recognizer : Recognizer)
    {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope} {written : Written scope decls}
    {reading : SurfaceReading scope} (checked : Written.Checks host recognizer written reading) :
    ∃ proof normal, compile host recognizer written = some proof ∧
      ReductionPath Strategy proof (ofReading normal) ∧
      (∀ next, ¬ NativeCutProof.ContextualNatBoundaryComputation (ofReading normal) next) ∧
      normal.inferredMember = reading.inferredMember := by
  obtain ⟨proof, accepted, same⟩ := compile_checked host recognizer checked
  obtain ⟨normal, steps, terminal, reads⟩ := reaches_full_cutFree_reading proof
  exact ⟨proof, normal, accepted, steps, terminal, reads.trans same⟩

/-- With a certified selector, execute the terminating loop on the actual compiled written proof. -/
def normalize (host : Host) (recognizer : Recognizer)
    {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
    (select : ∀ proof : NativeCutProof scope, Choice proof) (written : Written scope decls) :
    Option ((proof : NativeCutProof scope) × ReadingRun proof) :=
  (compile host recognizer written).map fun proof => ⟨proof, (run select proof).readback⟩

theorem normalize_reads (host : Host) (recognizer : Recognizer)
    {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
    (select : ∀ proof : NativeCutProof scope, Choice proof) {written : Written scope decls} {reading : SurfaceReading scope}
    (checked : Written.Checks host recognizer written reading) :
    ∃ answer, normalize host recognizer select written = some answer ∧ answer.2.last.inferredMember = reading.inferredMember := by
  obtain ⟨proof, accepted, reads⟩ := compile_checked host recognizer checked
  refine ⟨⟨proof, (run select proof).readback⟩, ?_, (run select proof).readback.reads.trans reads⟩
  rw [normalize, accepted]
  rfl

end
end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.WrittenNat
