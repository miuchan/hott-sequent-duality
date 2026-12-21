import CubicalNativeAutomaticSigmaExposure
import CubicalNativeUnifiedPathGlueExposure

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.PrincipalScheduler

open ExtendedHeadDecision (GuardBasis KanHead RecursorHead)
open GeneratedFormation (Names Resolver)
open NativeCutProof (ofReading ofReading_inferred_exact)
open NativeCutProof.NatNormalization
open NativeCutProof.NatNormalization.PartialPrincipalSearch (Query)
open NativeJudgement.StepSearch (Inspection)
open RecursiveSystemTerms (pack)
open SimpleFunctions (ReductionPath)
open WrittenNat (Recognizer)

noncomputable section

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
  {host : Host} {recognizer : Recognizer}

/-- An exact principal test for the proof actually compiled from this source. -/
structure Root (host : Host) (recognizer : Recognizer) (decls : VariableDeclarations scope)
    (written : Source .synth n scope.dimensionCount) where
  proof : NativeCutProof scope
  compiled : NativeTerms.compile host recognizer (.raw written : Written scope decls .synth) = some proof
  test : Inspection strategyRoots.moves proof.proof

private def rootOfReading {written : Source .synth n scope.dimensionCount} {reading : SurfaceReading scope}
    (accepted : Derives host recognizer (_decls := decls) written .synth reading)
    (test : Inspection strategyRoots.moves (ofReading reading).proof) : Root host recognizer decls written :=
  ⟨ofReading reading, by simp only [NativeTerms.compile, (run_iff _ _ _ _ _).mpr accepted, NativeTerms.termReading,
    Option.bind_some, Option.map_some], test⟩

private def readRecKan (host : Host) (recognizer : Recognizer) (decls : VariableDeclarations scope)
    (guardsKnown : Option (GuardBasis scope)) : (written : Source .synth n scope.dimensionCount) →
      Option (Root host recognizer decls written)
  | .recursor motive base step input =>
    (RecursorHead.check host recognizer decls motive base step input).map fun head =>
      rootOfReading (written := .recursor motive base step input) head.accepts head.answer
  | .compose family cap guards walls => do
    let basis ← guardsKnown
    let head ← KanHead.check host recognizer decls family cap guards walls
    return rootOfReading (written := .compose family cap guards walls) head.accepts (head.answerGenerated basis)
  | _ => none

/-- Recover an exact local decision from the original source before its provenance is erased by a native cut. -/
def readRoot (host : Host) (recognizer : Recognizer) (decls : VariableDeclarations scope)
    (guardsKnown : Option (GuardBasis scope)) (written : Source .synth n scope.dimensionCount) :
    Option (Root host recognizer decls written) :=
  (readRecKan host recognizer decls guardsKnown written).orElse fun _ =>
    (PathGlueExposure.expose host recognizer decls written).map fun packet =>
      ⟨ofReading packet.reading, packet.compiled, packet.answer⟩

theorem readRoot_recursor {motive : Source (.russell .formation) (n + 1) scope.dimensionCount}
    {base : Source .check n scope.dimensionCount} {step : Source .check (n + 2) scope.dimensionCount}
    {input : Source .synth n scope.dimensionCount}
    (head : RecursorHead host recognizer decls motive base step input) (basis : Option (GuardBasis scope)) :
    readRoot host recognizer decls basis (.recursor motive base step input) = some (rootOfReading head.accepts head.answer) := by
  simp only [readRoot, readRecKan, RecursorHead.check_complete head, Option.map_some, Option.orElse_some]

theorem readRoot_kan {width : Nat} {family : Source (.russell .formation) n (scope.dimensionCount + 1)}
    {cap : Source .synth n scope.dimensionCount} {guards : Fin width → BoundSides.Dimension scope.dimensionCount}
    {walls : Fin width → Source .synth n (scope.dimensionCount + 1)}
    (head : KanHead host recognizer decls family cap guards walls) (basis : GuardBasis scope) :
    readRoot host recognizer decls (some basis) (.compose family cap guards walls) =
      some (rootOfReading head.accepts (head.answerGenerated basis)) := by
  simp only [readRoot, readRecKan, Option.bind_eq_bind, Option.bind_some, KanHead.check_complete head, Option.pure_def,
    Option.orElse_some]

/-- A source-directed contraction prefixes the exact native step, then continues the ordinary partial strategy. -/
def Root.schedule {written : Source .synth n scope.dimensionCount} (root : Root host recognizer decls written) (query : Query) :
    PartialPrincipalSearch.Run query root.proof :=
  match root.test with
  | .absent _ => PartialPrincipalSearch.run query root.proof
  | .found hit =>
    let next := pack hit.val
    have move : Strategy root.proof next := .inr (.atProof (.root hit.property))
    let rest := PartialPrincipalSearch.run query next
    ⟨rest.last, .more move rest.trace, rest.stop,
      rest.reads.trans (NativeCutProof.natBoundary_trace_reads (ReductionPath.single (strategy_includes move))).symm⟩

/-- Use the direct checked Nat, Kan, Path or Glue root when available, and the ordinary generated λ/Σ query throughout the proof. -/
def normalize (host : Host) (recognizer : Recognizer) (decls : VariableDeclarations scope)
    {names : GeneratedFormation.Names} (resolve : GeneratedFormation.Resolver names) (basis : Option (GuardBasis scope))
    (written : Source .synth n scope.dimensionCount) :
    Option ((proof : NativeCutProof scope) × PartialPrincipalSearch.Run (AutomaticSigma.ordinaryQuery resolve) proof) :=
  match readRoot host recognizer decls basis written with
  | some root => some ⟨root.proof, root.schedule (AutomaticSigma.ordinaryQuery resolve)⟩
  | none => NativeTerms.normalize host recognizer (AutomaticSigma.ordinaryQuery resolve) (.raw written : Written scope decls .synth)

theorem normalize_reads (host : Host) (recognizer : Recognizer) (decls : VariableDeclarations scope)
    {names : GeneratedFormation.Names} (resolve : GeneratedFormation.Resolver names) (basis : Option (GuardBasis scope))
    (written : Source .synth n scope.dimensionCount) {reading : SurfaceReading scope}
    (accepted : Derives host recognizer (_decls := decls) written .synth reading) :
    ∃ result, normalize host recognizer decls resolve basis written = some result ∧ result.2.last.inferredMember = reading.inferredMember := by
  cases chosen : readRoot host recognizer decls basis written with
  | none =>
    rw [normalize, chosen]
    exact NativeTerms.normalize_reads host recognizer _ (.raw accepted) rfl
  | some root =>
    have compiled : NativeTerms.compile host recognizer (.raw written : Written scope decls .synth) = some (ofReading reading) := by
      simp only [NativeTerms.compile, (run_iff _ _ _ _ _).mpr accepted, NativeTerms.termReading, Option.bind_some, Option.map_some]
    have same := Option.some.inj (root.compiled.symm.trans compiled)
    let result := root.schedule (AutomaticSigma.ordinaryQuery resolve)
    exact ⟨⟨root.proof, result⟩, by rw [normalize, chosen], result.reads.trans
      ((congrArg NativeCutProof.inferredMember same).trans (NativeCutProof.ofReading_inferred_exact reading))⟩

end
end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.PrincipalScheduler
