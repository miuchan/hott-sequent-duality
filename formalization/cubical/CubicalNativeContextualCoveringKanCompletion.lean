import CubicalNativeContextualCoveringKan
import CubicalNativeResidualGapNormalization

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.ContextualCoveringKanCompletion

open NativeCutProof.NatNormalization
open ResidualReceiptDiscovery (Hints)
open WrittenNat (Recognizer)

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
  {host : Host} {recognizer : Recognizer} {source : Written scope decls .synth}

/-- Retain the originating written compilation, the contextual
covering step and the ordinary integrated residual normalization.
The first two stages have their own exact contextual relation. -/
structure Result (host : Host) (recognizer : Recognizer) (source : Written scope decls .synth) where
  prepared : ContextualCoveringKan.SourceStep host recognizer source
  tail : Integrated.Result prepared.target

noncomputable def normalize (hints : Hints) (checks : Integrated.Partial.Query)
    (prepared : ContextualCoveringKan.SourceStep host recognizer source) : Result host recognizer source :=
  ⟨prepared, ResidualGapNormalization.normalize hints checks prepared.target⟩

theorem Result.compiles (finished : Result host recognizer source) :
    NativeTerms.compile host recognizer source = some finished.prepared.initial := finished.prepared.compiles

theorem Result.terminal (finished : Result host recognizer source) :
    ∀ next, ¬ Integrated.Full finished.tail.last next := finished.tail.terminal

theorem Result.reads (finished : Result host recognizer source) :
    finished.tail.last.inferredMember = finished.prepared.initial.inferredMember :=
  finished.tail.reads.trans finished.prepared.reads.symm

/-- The whole execution expands in the old symmetric CCHM
conversion, with an Integrated exact directed trace on the tail. -/
theorem Result.originalConversion (finished : Result host recognizer source) :
    NativeCutProof.SymmetricConversion NativeCutProof.NativeWithCutSpecialization finished.prepared.initial finished.tail.last :=
  finished.prepared.originalConversion.trans
    (NativeCutProof.symmetricCutSpecialization_iff_unital.mpr (congrArg InferredMember.unital finished.tail.reads.symm))

variable {initial : NativeCutProof scope} {reader : ContextualCoveringKan.Reader}

/-- The same continuation for a native contextual reader run, even
when its supplied positives are exhausted before a full terminal. -/
noncomputable def normalizeRun (hints : Hints) (checks : Integrated.Partial.Query)
    (prepared : ContextualCoveringKan.Run reader initial) : Integrated.Result prepared.last :=
  ResidualGapNormalization.normalize hints checks prepared.last

theorem normalizeRun_reads (hints : Hints) (checks : Integrated.Partial.Query)
    (prepared : ContextualCoveringKan.Run reader initial) :
    (normalizeRun hints checks prepared).last.inferredMember = initial.inferredMember :=
  (normalizeRun hints checks prepared).reads.trans prepared.reads.symm

theorem normalizeRun_originalConversion (hints : Hints) (checks : Integrated.Partial.Query)
    (prepared : ContextualCoveringKan.Run reader initial) : NativeCutProof.SymmetricConversion NativeCutProof.NativeWithCutSpecialization
      initial (normalizeRun hints checks prepared).last :=
  prepared.originalConversion.trans (NativeCutProof.symmetricCutSpecialization_iff_unital.mpr
    (congrArg InferredMember.unital (normalizeRun hints checks prepared).reads.symm))

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.ContextualCoveringKanCompletion
