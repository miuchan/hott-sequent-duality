import CubicalNativeMixedNatJudgements
import CubicalNativeNatReductionSearch

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.MixedNat

open NativeCutProof (ofReading underSubstitution ofReading_inferred_exact underSubstitution_inferred_exact)
open NativeCutProof.NatNormalization (PrincipalQuery Result runSearch)
open WrittenNat (Recognizer)

noncomputable section

/-- The checked mixed program retains its actual outer substitutions as native cut constructors. -/
def compile (host : Host) (recognizer : Recognizer) :
    {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} → {decls : VariableDeclarations scope} →
      Written scope decls → Option (NativeCutProof scope)
  | _, _, _, _, .original term => (CutSource.eliminate host term).map ofReading
  | _, _, scope, decls, .mixed term => (run host recognizer scope decls term .synth).map ofReading
  | _, _, _, _, .cut ctx body => (compile host recognizer body).map (fun proof =>
      proof.underSubstitution ctx.target ctx.geometry.code)
termination_by structural _ _ _ _ written => written

theorem compile_reads (host : Host) (recognizer : Recognizer)
    {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope} (written : Written scope decls) :
    (compile host recognizer written).map NativeCutProof.inferredMember =
      (Written.synthesize host recognizer written).map SurfaceReading.inferredMember := by
  induction written with
  | original term => simp only [compile, Written.synthesize, Option.map_map, Function.comp_def, ofReading_inferred_exact]
  | mixed term => simp only [compile, Written.synthesize, Option.map_map, Function.comp_def, ofReading_inferred_exact]
  | cut ctx body ih =>
    simp only [compile, Written.synthesize, Option.map_map, Function.comp_def, underSubstitution_inferred_exact,
      SurfaceReading.pull_reading]
    simpa only [Option.map_map, Function.comp_def, InferredMember.onPullback, SurfaceReading.inferredMember] using
      (congrArg (Option.map (fun member => member.onPullback ctx.geometry.map)) ih)

theorem compile_checked (host : Host) (recognizer : Recognizer)
    {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope} {written : Written scope decls}
    {reading : SurfaceReading scope} (accepted : Written.Checks host recognizer written reading) :
    ∃ proof, compile host recognizer written = some proof ∧ proof.inferredMember = reading.inferredMember := by
  have reads := compile_reads host recognizer written
  rw [Written.complete host recognizer accepted, Option.map_some] at reads
  exact Option.map_eq_some_iff.mp reads

/-- Run the real structural search on the native proof of a written mixed term, with the stated local principal decision. -/
def normalize (host : Host) (recognizer : Recognizer) (principal : PrincipalQuery)
    {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope} (written : Written scope decls) :
    Option ((proof : NativeCutProof scope) × Result proof) :=
  (compile host recognizer written).map fun proof => ⟨proof, runSearch principal proof⟩

theorem normalize_iff (host : Host) (recognizer : Recognizer) (principal : PrincipalQuery)
    {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope} (written : Written scope decls) :
    (normalize host recognizer principal written).isSome ↔ ∃ reading, Written.Checks host recognizer written reading := by
  constructor
  · intro available
    obtain ⟨_, result⟩ := Option.isSome_iff_exists.mp available
    obtain ⟨_, compiled, _⟩ := Option.map_eq_some_iff.mp result
    have same := compile_reads host recognizer written
    rw [compiled, Option.map_some] at same
    obtain ⟨read, checked, _⟩ := Option.map_eq_some_iff.mp same.symm
    exact ⟨read, Written.sound host recognizer written checked⟩
  · rintro ⟨reading, accepted⟩
    obtain ⟨proof, compiled, _⟩ := compile_checked host recognizer accepted
    exact Option.isSome_iff_exists.mpr ⟨⟨proof, runSearch principal proof⟩, by rw [normalize, compiled]; rfl⟩

/-- The run is a cut-free terminal with the original complete inferred member, even across nested ordinary and Nat rules. -/
theorem normalize_exact (host : Host) (recognizer : Recognizer) (principal : PrincipalQuery)
    {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope} {written : Written scope decls}
    {reading : SurfaceReading scope} (accepted : Written.Checks host recognizer written reading) :
    ∃ answer, normalize host recognizer principal written = some answer ∧
      answer.2.reading.inferredMember = reading.inferredMember ∧
      ∀ next, ¬ NativeCutProof.ContextualNatBoundaryComputation (ofReading answer.2.reading) next := by
  obtain ⟨proof, compiled, same⟩ := compile_checked host recognizer accepted
  let result := runSearch principal proof
  refine ⟨⟨proof, result⟩, by rw [normalize, compiled]; rfl, ?_, ?_⟩
  · exact (ofReading_inferred_exact result.reading).symm.trans
      ((congrArg NativeCutProof.inferredMember result.reading_exact).trans (result.reads.trans same))
  · rw [result.reading_exact]
    exact result.noMove

end
end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.MixedNat
