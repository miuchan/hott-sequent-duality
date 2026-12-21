import CubicalNativeSourceRegisteredKanExecution
import CubicalNativeDefinitivePathInspection
import CubicalNativeDefinitiveGlueInspection
import CubicalNativeDefinitiveKanInspection
import CubicalNativeDefinitiveSourceConversions
import CubicalNativeRegisteredSigmaProjections

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.DefinitiveWrittenExecution

open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)
open GeneratedFormation.SourceRegistration (Compare Registry Table buildProof)
open NativeCutProof.NatNormalization
open Integrated.Partial (LocalChecks)
open Integrated.Partial.RuleFamilyDecisions (Gap Family)
open ResidualSigmaKeys (AtomReader Atoms)
open NativeTerms (GuardBases)
open ResidualReceiptDiscovery (Hints)
open WrittenNat (Recognizer)
open DependentPaths (Interval)
open DependentKan (Exterior)
open RegisteredSigmaProjections (firstProof secondProof)

noncomputable section

set_option maxHeartbeats 1100000

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {A : Small c} {a : Section A}

private theorem orElse_left {D : Type u} (first next : Option D) (ready : first.isSome = true) :
    (first.orElse fun _ => next).isSome = true := by
  cases first
  · cases ready
  · rfl

private theorem orElse_right {D : Type u} (first next : Option D) (ready : next.isSome = true) :
    (first.orElse fun _ => next).isSome = true := by
  cases first
  · exact ready
  · rfl

private def boundaryChecks (probe : Compare) (initial : Table) (bases : CoveringKan.Bases) (original : LocalChecks) : LocalChecks :=
  DefinitiveKanInspection.withNativeKan bases
    (DefinitiveGlueInspection.withGlue probe initial (DefinitivePathInspection.withPath probe initial original))

/-- Install the exact local eliminator and conversion inspections
    underneath the original solver's positive replies. -/
def localChecks (probe : Compare) (initial : Table) (bases : CoveringKan.Bases) (original : LocalChecks) : LocalChecks :=
  DefinitiveSourceConversions.withConversions probe initial
    (RegisteredSigmaProjections.withSigma probe initial (boundaryChecks probe initial bases original))

variable (probe : Compare) (initial : Table) (bases : CoveringKan.Bases) (original : LocalChecks)

theorem path_available {old : Presheaf.{0}} {family : Small old} (form : Derivation old family)
    (line : PathLine c family.family.projection) {value : Section (line.fibrant family.kan)}
    (operand : NativeJudgement true scope value) (position : Map c Interval)
    (eligible : principalHead (.pathApply form line operand position) = true)
    (ready : (buildProof probe initial (pack (.pathApply form line operand position))).isSome = true ∨
      ScopedPathApplication.readIntroduction operand = none) :
    ((localChecks probe initial bases original).ordinary (.pathApply form line operand position) eligible).isSome = true := by
  have path : (DefinitivePathInspection.fresh probe initial form line operand position).isSome = true := by
    rcases ready with named | literal
    · exact DefinitivePathInspection.fresh_available probe initial form line operand position named
    · rw [DefinitivePathInspection.fresh_noLiteral probe initial form line operand position literal]
      rfl
  unfold localChecks boundaryChecks DefinitiveSourceConversions.withConversions RegisteredSigmaProjections.withSigma
    DefinitiveKanInspection.withNativeKan
    DefinitiveGlueInspection.withGlue DefinitivePathInspection.withPath
  exact orElse_left _ _ (orElse_left _ _ (orElse_left _ _ (orElse_right _ _ path)))

theorem glue_available (formed : DependentGlue.Formation c) {value : Section formed.type}
    (operand : NativeJudgement true scope value)
    (eligible : principalHead (.unglue formed operand) = true)
    (ready : (buildProof probe initial (pack (.unglue formed operand))).isSome = true ∨
      ScopedGlueElimination.readIntroduction operand = none) :
    ((localChecks probe initial bases original).ordinary (.unglue formed operand) eligible).isSome = true := by
  have glue : (DefinitiveGlueInspection.fresh probe initial (.unglue formed operand)).isSome = true := by
    rcases ready with named | literal
    · rw [DefinitiveGlueInspection.fresh_available probe initial formed operand named]
      rfl
    · rw [DefinitiveGlueInspection.fresh_noLiteral probe initial formed operand literal]
      rfl
  unfold localChecks boundaryChecks DefinitiveSourceConversions.withConversions RegisteredSigmaProjections.withSigma
    DefinitiveKanInspection.withNativeKan
    DefinitiveGlueInspection.withGlue
  exact orElse_left _ _ (orElse_left _ _ (orElse_right _ _ glue))

theorem kan_available (proof : NativeJudgement true scope a) (eligible : principalHead proof = true)
    {basis : FiniteGenerators c} (provided : bases scope = some basis)
    {faces : List (Exterior c)} (observed : DefinitiveKanInspection.literalFaces proof = some faces)
    (noneFull : DefinitiveKanInspection.testsFull basis faces = false) :
    ((localChecks probe initial bases original).ordinary proof eligible).isSome = true := by
  have denied : ¬ ∃ wall ∈ faces, DefinitiveKanInspection.Full wall := by
    intro existsFull
    have tested := (DefinitiveKanInspection.testsFull_exact basis faces).mpr existsFull
    rw [noneFull] at tested
    contradiction
  have kan := (DefinitiveKanInspection.inspect_available_iff basis proof observed).mpr denied
  unfold localChecks boundaryChecks DefinitiveSourceConversions.withConversions RegisteredSigmaProjections.withSigma
    DefinitiveKanInspection.withNativeKan
  apply orElse_left
  apply orElse_right
  change (match bases scope with
    | none => none
    | some basis => DefinitiveKanInspection.inspect basis proof).isSome = true
  rw [provided]
  exact kan


section Pair

variable {D : Small c} {E : Small D.family.total}
  {left : Section D} {right : Section (E.reindex left.member)}
  (lhs : NativeJudgement false scope left) (rhs : NativeJudgement false scope right)

theorem first_available (selected : Derivation c D) (tail : Derivation D.family.total E)
    (ready : (buildProof probe initial (firstProof lhs rhs selected tail)).isSome = true) :
    ((localChecks probe initial bases original).ordinary (firstProof lhs rhs selected tail).proof rfl).isSome = true :=
  RegisteredSigmaProjections.withSigma_first lhs rhs probe initial (boundaryChecks probe initial bases original) selected tail ready

theorem second_available (selected supplied : Derivation D.family.total E)
    (ready : (buildProof probe initial (secondProof lhs rhs selected supplied)).isSome = true) :
    ((localChecks probe initial bases original).ordinary (secondProof lhs rhs selected supplied).proof rfl).isSome = true :=
  RegisteredSigmaProjections.withSigma_second lhs rhs probe initial (boundaryChecks probe initial bases original) selected supplied ready

end Pair

section Entry

variable {seedProbe : Compare} (seed : Registry seedProbe)
  {kanAtoms : ScopedKanSelection.Atoms} (readKan : ScopedKanSelection.AtomReader kanAtoms)
  (registry : ScopedKanSelection.Registry seed.resolve readKan)
  {atoms : Atoms} (resolve : AtomReader atoms) (methods : ScopedNatElimination.Registry atoms)

private abbrev selectedChecks (covers : CoveringKan.Bases) (checks : LocalChecks) :=
  localChecks seedProbe seed.table covers checks

variable {entryContext : Presheaf.{0}} {entryCount : Nat} {entryScope : Telescope entryContext entryCount}
  {decls : VariableDeclarations entryScope} {mode : Judgement} {goal : Goal entryContext mode}

/-- Use the same checked source preparation and evaluator while
    resolving these additional certified ordinary and conversion cases. -/
def runWritten (hints : Hints) (checks : LocalChecks) (host : Host) (recognizer : Recognizer)
    (guards : GuardBases) (covers : CoveringKan.Bases) (generators : ContextualNatReplay.Generators)
    (written : Written entryScope decls goal) :=
  SourceRegisteredKanExecution.runWritten seed readKan registry resolve methods hints (selectedChecks seed covers checks)
    host recognizer guards covers generators written

theorem runWritten_iff (hints : Hints) (checks : LocalChecks) (host : Host) (recognizer : Recognizer)
    (guards : GuardBases) (covers : CoveringKan.Bases) (generators : ContextualNatReplay.Generators)
    (written : Written entryScope decls goal) :
    (runWritten seed readKan registry resolve methods hints checks host recognizer guards covers generators written).isSome = true ↔
      (NativeTerms.compile host recognizer written).isSome = true :=
  SourceRegisteredKanExecution.runWritten_iff seed readKan registry resolve methods hints
    (selectedChecks seed covers checks) host recognizer guards covers generators written

theorem runWritten_reads (hints : Hints) (checks : LocalChecks) (host : Host) (recognizer : Recognizer)
    (guards : GuardBases) (covers : CoveringKan.Bases) (generators : ContextualNatReplay.Generators)
    {written : Written entryScope decls goal} {output : Output entryScope goal} {term : SurfaceReading entryScope}
    (accepted : Written.Checks host recognizer written output)
    (reading : NativeTerms.termReading goal output = some term) :
    ∃ result, runWritten seed readKan registry resolve methods hints checks host recognizer guards covers generators written = some result ∧
      result.search.search.last.inferredMember = term.inferredMember :=
  SourceRegisteredKanExecution.runWritten_reads seed readKan registry resolve methods hints
    (selectedChecks seed covers checks) host recognizer guards covers generators accepted reading

abbrev effective (checks : LocalChecks) (host : Host) (recognizer : Recognizer) (covers : CoveringKan.Bases)
    (written : Written entryScope decls goal) :=
  let earlier := SourceRegisteredKanExecution.withKan seed readKan registry
    (SourceRegisteredKanExecution.writtenOrigin host recognizer written) (selectedChecks seed covers checks)
  SourceRegisteredExecution.preferRegistered resolve methods seedProbe seed.table earlier

/-- At any actual local proof of the written run, an ordinary reply
    supplied by these finite decisions removes the ordinary family
    from its exact outstanding requests. -/
theorem noOrdinaryGap (checks : LocalChecks) (host : Host) (recognizer : Recognizer) (covers : CoveringKan.Bases)
    (written : Written entryScope decls goal) (proof : NativeJudgement true scope a)
    (answered : ∀ eligible, ((selectedChecks seed covers checks).ordinary proof eligible).isSome = true)
    (gap : Gap (effective seed readKan registry resolve methods checks host recognizer covers written) proof) :
    gap.family ≠ .ordinary := by
  intro kind
  obtain ⟨tag, eligible, missing⟩ := gap
  change tag = .ordinary at kind
  subst tag
  change principalHead proof = true at eligible
  obtain ⟨reply, named⟩ := Option.isSome_iff_exists.mp (answered eligible)
  have kept := SourceRegisteredKanExecution.withKan_preserves seed readKan registry
    (SourceRegisteredKanExecution.writtenOrigin host recognizer written) (selectedChecks seed covers checks) proof eligible named
  have present : ((effective seed readKan registry resolve methods checks host recognizer covers written).ordinary proof eligible).isSome =
      true := by
    unfold effective SourceRegisteredExecution.preferRegistered
    apply orElse_right
    rw [kept]
    rfl
  change ((effective seed readKan registry resolve methods checks host recognizer covers written).ordinary proof eligible) = none at missing
  rw [missing] at present
  contradiction


/-- Fresh finite conversion names remove both conversion consultations
    from every reached proof with a successful inventory. -/
theorem noConversionGap (checks : LocalChecks) (host : Host) (recognizer : Recognizer) (covers : CoveringKan.Bases)
    (written : Written entryScope decls goal) (proof : NativeJudgement true scope a)
    (named : (buildProof seedProbe seed.table (pack proof)).isSome = true)
    (gap : Gap (effective seed readKan registry resolve methods checks host recognizer covers written) proof) :
    gap.family ≠ .identity ∧ gap.family ≠ .inverse := by
  let prior := RegisteredSigmaProjections.withSigma seedProbe seed.table (boundaryChecks seedProbe seed.table covers checks)
  constructor
  · intro kind
    obtain ⟨tag, eligible, missing⟩ := gap
    change tag = .identity at kind
    subst tag
    change Rebuilt.identityHead proof = true at eligible
    change ((DefinitiveSourceConversions.withConversions seedProbe seed.table prior).identity proof eligible) = none at missing
    have found := DefinitiveSourceConversions.withConversions_identity_available seedProbe seed.table prior proof eligible named
    rw [missing] at found
    contradiction
  · intro kind
    obtain ⟨tag, eligible, missing⟩ := gap
    change tag = .inverse at kind
    subst tag
    change Integrated.inversePairHead proof = true at eligible
    change ((DefinitiveSourceConversions.withConversions seedProbe seed.table prior).inverse proof eligible) = none at missing
    have found := DefinitiveSourceConversions.withConversions_inverse_available seedProbe seed.table prior proof eligible named
    rw [missing] at found
    contradiction

end Entry
end

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.DefinitiveWrittenExecution
