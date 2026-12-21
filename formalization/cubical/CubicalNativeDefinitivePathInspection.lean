import CubicalNativeSourceFormationRegistration
import CubicalNativeSourceRegisteredExecution

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.DefinitivePathInspection

open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)
open GeneratedFormation (Certificate Names Resolver certify certify_complete)
open NativeCutProof.NatNormalization
open NativeJudgement.StepSearch (Inspection)
open Integrated.Partial (LocalChecks)
open DependentPaths (Ambient BoundaryMatches Endpoints Interval computedEndpoints line)
open ScopedPathApplication (Introduction readIntroduction)
open NativeCutProof (ComputedPathBeta OrdinaryBeta DeclaredPathRoot GlueBeta KanFullBeta)

set_option maxHeartbeats 1250000

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {A : Small c} {a : Section A}

private abbrev Read (operand : NativeJudgement true scope a) :=
  {intro : Introduction scope // intro.operand = pack operand}

private theorem allowCuts_formation (body : NativeJudgement false scope a) :
    body.allowCuts.formation = body.formation := by
  rw [← body.allowCuts.eliminate_formation, NativeJudgement.allowCuts_eliminate]

private theorem read_computed {ambient : Ambient c} {value : Section ambient}
    (body : NativeJudgement false scope.dimension value) :
    readIntroduction (.path body.allowCuts) = some ⟨.computed body, rfl⟩ := by
  simp only [readIntroduction, AutomaticOrdinary.cutFree_replays, Option.bind_eq_bind, Option.bind_some]
  rfl

private theorem read_declared {ambient : Ambient c} {value : Section ambient} {ends : Endpoints ambient}
    (boundary : ∀ side, NativeJudgement false scope (ends side))
    (body : NativeJudgement false scope.dimension value) (checked : BoundaryMatches value ends) :
    readIntroduction (.pathAt (fun side => (boundary side).allowCuts) body.allowCuts checked) =
      some ⟨.declared boundary body checked, rfl⟩ := by
  simp only [readIntroduction, AutomaticOrdinary.cutFree_replays, Option.bind_eq_bind, Option.bind_some]
  apply congrArg some
  apply Subtype.ext
  congr
  funext side
  cases side <;> rfl

private def pathObservation :
    {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} → {A : Small c} → {a : Section A} →
    NativeJudgement true scope a → Prop
  | _, _, _, _, _, .pathApply form chosen operand _ =>
    ∃ found : Read operand, readIntroduction operand = some found ∧
      GeneratedFormation.pack (.path form chosen) = GeneratedFormation.pack found.val.operand.proof.formation
  | _, _, _, _, _, _ => True

private theorem packed_pathObservation {first next : NativeCutProof scope}
    (step : (((ComputedPathBeta first next ∨ OrdinaryBeta first next) ∨ DeclaredPathRoot first next) ∨
      (GlueBeta first next ∨ KanFullBeta first next)) ∨ LeafRoot first next) : pathObservation first.proof := by
  rcases step with (((computed | ordinary) | declared) | (glue | kan)) | nat
  · cases computed with
    | contract body position code =>
      refine ⟨⟨.computed body, rfl⟩, read_computed body, ?_⟩
      change GeneratedFormation.pack (Derivation.path body.formation _) =
        GeneratedFormation.pack (Derivation.path body.allowCuts.formation _)
      rw [allowCuts_formation]
  · cases ordinary <;> exact True.intro
  · cases declared with
    | beta boundary body checked position code | endpoint boundary body checked position code =>
      refine ⟨⟨.declared boundary body checked, rfl⟩, read_declared boundary body checked, ?_⟩
      change GeneratedFormation.pack (Derivation.path body.formation _) =
        GeneratedFormation.pack (Derivation.path body.allowCuts.formation _)
      rw [allowCuts_formation]
  · cases glue <;> exact True.intro
  · cases kan
    exact True.intro
  · cases nat <;> exact True.intro

section Application

variable {old : Presheaf.{0}} {family : Small old} (form : Derivation old family)
  (chosen : PathLine c family.family.projection) {value : Section (chosen.fibrant family.kan)}
  (operand : NativeJudgement true scope value) (position : Map c Interval)

/-- An ordinary strategy root at this exact application has a literal
cut-free introduction and the selected dependent line with its full
formation. Other integrated families have their own requirements. -/
theorem required {after : NativeJudgement true scope (DependentPaths.applyHead chosen value position)}
    (move : strategyRoots.moves (.pathApply form chosen operand position) after) :
    ∃ found : Read operand, readIntroduction operand = some found ∧
      GeneratedFormation.pack (.path form chosen) = GeneratedFormation.pack found.val.operand.proof.formation :=
  packed_pathObservation (first := pack (.pathApply form chosen operand position)) (next := pack after) move

def noLiteral (missing : readIntroduction operand = none) :
    Inspection strategyRoots.moves (.pathApply form chosen operand position) :=
  .absent fun _ move => by
    obtain ⟨found, read, _⟩ := required form chosen operand position move
    rw [missing] at read
    contradiction

def wrongLine (found : Read operand) (read : readIntroduction operand = some found)
    (different : GeneratedFormation.pack (.path form chosen) ≠ GeneratedFormation.pack found.val.operand.proof.formation) :
    Inspection strategyRoots.moves (.pathApply form chosen operand position) :=
  .absent fun _ move => by
    obtain ⟨wanted, present, same⟩ := required form chosen operand position move
    have isThis := Option.some.inj (read.symm.trans present)
    subst wanted
    exact different same

variable {names : Names} (forms : Resolver names)

private def atIntroduction (found : Read operand) (read : readIntroduction operand = some found) :
    Option (Inspection strategyRoots.moves (.pathApply form chosen operand position)) := do
  let requested ← certify forms (.path form chosen)
  let actual ← certify forms found.val.operand.proof.formation
  if same : requested.compare actual = true then
    (RegisteredRootResponses.readPath forms (.pathApply form chosen operand position)).map fun chosen => .found chosen
  else some (wrongLine form chosen operand position found read (fun equal => same ((requested.compare_iff actual).mpr equal)))

/-- A cut or conversion in place of the literal introduction is a
certified local negative. With a literal introduction, missing
descriptors leave the ordinary Path test unanswered. -/
def inspect : Option (Inspection strategyRoots.moves (.pathApply form chosen operand position)) :=
  match read : readIntroduction operand with
  | none => some (noLiteral form chosen operand position read)
  | some found => atIntroduction form chosen operand position forms found read

theorem inspect_noLiteral (disagrees : readIntroduction operand = none) :
    inspect form chosen operand position forms =
      some (noLiteral form chosen operand position disagrees) := by
  unfold inspect
  split
  · rfl
  · rename_i found read
    rw [disagrees] at read
    contradiction

theorem inspect_available (complete : forms.Complete) {found : Read operand}
    (read : readIntroduction operand = some found)
    (requested : Certificate names (.path form chosen)) (actual : Certificate names found.val.operand.proof.formation) :
    (inspect form chosen operand position forms).isSome = true := by
  obtain ⟨wanted, wantedRead⟩ := Option.isSome_iff_exists.mp (certify_complete forms complete requested)
  obtain ⟨stored, storedRead⟩ := Option.isSome_iff_exists.mp (certify_complete forms complete actual)
  unfold inspect
  split
  · rename_i missing
    rw [read] at missing
    contradiction
  · rename_i other observed
    have same := Option.some.inj (read.symm.trans observed)
    subst other
    simp only [atIntroduction, wantedRead, storedRead, Option.bind_eq_bind, Option.bind_some]
    split
    · rename_i agrees
      have exposed : (ScopedPathApplication.expose forms (.pathApply form chosen operand position)).isSome = true := by
        simp only [ScopedPathApplication.expose, read, Option.bind_eq_bind, Option.bind_some, wantedRead, storedRead,
          dite_eq_left agrees, Option.isSome_some]
      simpa only [RegisteredRootResponses.readPath, Option.isSome_map] using exposed
    · rfl

end Application
section Fresh

open GeneratedFormation.SourceRegistration (Compare Table Registered buildProof proofFields siteFields_listed headFields_listed)
open ResidualReceiptCatalogue (ScopedProof)
open Integrated.Partial (LocalChecks)

variable (probe : Compare) (initial : Table)
  {old : Presheaf.{0}} {family : Small old} (form : Derivation old family)
  (chosen : PathLine c family.family.projection) {value : Section (chosen.fibrant family.kan)}
  (operand : NativeJudgement true scope value) (position : Map c Interval)

private abbrev application : NativeCutProof scope := pack (.pathApply form chosen operand position)

/-- The complete finite comparison uses the literal source payloads.
No formation names are needed to rule out a nonliteral introduction. -/
def fresh : Option (Inspection strategyRoots.moves (.pathApply form chosen operand position)) :=
  match read : readIntroduction operand with
  | none => some (noLiteral form chosen operand position read)
  | some found =>
    (buildProof probe initial (application form chosen operand position)).bind fun registered =>
      atIntroduction form chosen operand position registered.registry.resolve found read

theorem fresh_noLiteral (missing : readIntroduction operand = none) :
    fresh probe initial form chosen operand position = some (noLiteral form chosen operand position missing) := by
  unfold fresh
  split
  · rfl
  · rename_i found read
    rw [missing] at read
    contradiction

private theorem operand_listed :
    ScopedProof.ofProof (pack operand) ∈
      AdaptiveResidualDecisions.premises (.pathApply form chosen operand position) := by
  rw [AdaptiveResidualDecisions.premises.eq_def]
  apply List.mem_cons_of_mem
  change _ ∈ AdaptiveResidualDecisions.premises operand
  rw [AdaptiveResidualDecisions.premises.eq_def]
  exact List.mem_cons_self

/-- A single successful build on the actual reached proof provides
both descriptors and settles this entire ordinary Path root. -/
theorem fresh_available
    (ready : (buildProof probe initial (application form chosen operand position)).isSome = true) :
    (fresh probe initial form chosen operand position).isSome = true := by
  obtain ⟨registered, namesRead⟩ := Option.isSome_iff_exists.mp ready
  unfold fresh
  split
  · rfl
  · rename_i found read
    obtain ⟨requested⟩ := registered.certificate (.path form chosen) fun item named =>
      headFields_listed (application form chosen operand position) named
    have listed : ScopedProof.ofProof found.val.operand ∈
        AdaptiveResidualDecisions.premises (application form chosen operand position).proof := by
      rw [found.property]
      exact operand_listed form chosen operand position
    obtain ⟨actual⟩ := registered.certificate found.val.operand.proof.formation fun item needed =>
      siteFields_listed (application form chosen operand position) listed (List.mem_append_left _ needed)
    rw [namesRead, Option.bind_some]
    have answered := inspect_available form chosen operand position registered.registry.resolve
      registered.registry.complete read requested actual
    unfold inspect at answered
    split at answered
    · rename_i impossible
      rw [read] at impossible
      contradiction
    · rename_i other observed
      have same := Option.some.inj (read.symm.trans observed)
      subst other
      exact answered

theorem fresh_unavailable {found : Read operand} (read : readIntroduction operand = some found)
    (missing : buildProof probe initial (application form chosen operand position) = none) :
    fresh probe initial form chosen operand position = none := by
  unfold fresh
  split
  · rename_i absent
    rw [read] at absent
    contradiction
  · rw [missing]
    rfl

/-- Under available finite comparisons every existing ordinary root is
detected, including when the requested line was selected independently. -/
theorem fresh_found_iff
    (ready : (buildProof probe initial (application form chosen operand position)).isSome = true) :
    (∃ hit, fresh probe initial form chosen operand position = some (.found hit)) ↔
      ∃ after, strategyRoots.moves (.pathApply form chosen operand position) after := by
  constructor
  · rintro ⟨hit, _⟩
    exact ⟨hit.val, hit.property⟩
  · rintro ⟨after, step⟩
    obtain ⟨reply, chosenReply⟩ := Option.isSome_iff_exists.mp
      (fresh_available probe initial form chosen operand position ready)
    cases reply with
    | found hit => exact ⟨hit, chosenReply⟩
    | absent denied => exact (denied after step).elim

theorem fresh_absent_iff
    (ready : (buildProof probe initial (application form chosen operand position)).isSome = true) :
    (∃ denied, fresh probe initial form chosen operand position = some (.absent denied)) ↔
      ∀ after, ¬ strategyRoots.moves (.pathApply form chosen operand position) after := by
  constructor
  · rintro ⟨denied, _⟩
    exact denied
  · intro denied
    obtain ⟨reply, chosenReply⟩ := Option.isSome_iff_exists.mp
      (fresh_available probe initial form chosen operand position ready)
    cases reply with
    | found hit => exact (denied hit.val hit.property).elim
    | absent proof => exact ⟨proof, chosenReply⟩


/-- A successful inventory can certify an actually different requested
line even when the two chosen families interpret to the same type. -/
theorem fresh_wrongLine {found : Read operand} (seen : readIntroduction operand = some found)
    (different : GeneratedFormation.pack (.path form chosen) ≠ GeneratedFormation.pack found.val.operand.proof.formation)
    (ready : (buildProof probe initial (application form chosen operand position)).isSome = true) :
    ∃ denied, fresh probe initial form chosen operand position = some (.absent denied) := by
  apply (fresh_absent_iff probe initial form chosen operand position ready).mpr
  intro other step
  obtain ⟨actual, read, aligns⟩ := required form chosen operand position step
  have isActual := Option.some.inj (seen.symm.trans read)
  subst actual
  exact different aligns

end Fresh

section Query

open GeneratedFormation.SourceRegistration (Compare Table)
open Integrated.Partial (LocalChecks)

def query (probe : Compare) (initial : Table) : PartialPrincipalSearch.Query
  | _, _, _, _, _, .pathApply form chosen operand position, _ => fresh probe initial form chosen operand position
  | _, _, _, _, _, _, _ => none

/-- Fill only pending ordinary Path consultations; all other local
families and their priority remain those of the existing checks. -/
def withPath (probe : Compare) (initial : Table) (checks : LocalChecks) : LocalChecks :=
  { checks with ordinary := fun proof eligible =>
      (checks.ordinary proof eligible).orElse fun _ => query probe initial proof eligible }

theorem withPath_preserves (probe : Compare) (initial : Table) (checks : LocalChecks)
    (proof : NativeJudgement true scope a) (eligible : principalHead proof = true)
    {answer : Inspection strategyRoots.moves proof} (known : checks.ordinary proof eligible = some answer) :
    (withPath probe initial checks).ordinary proof eligible = some answer := by
  simp only [withPath, known, Option.orElse_some]

end Query


section Written

open GeneratedFormation.SourceRegistration (Compare Table)
open ResidualSigmaKeys (Atoms AtomReader)
open Integrated.Partial (LocalChecks)
open ResidualReceiptDiscovery (Hints)
open NativeTerms (GuardBases)
open WrittenNat (Recognizer)

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
  {mode : Judgement} {goal : Goal c mode}

/-- A supplied Path is a legal written operand. Its application has
an exact ordinary negative at the original compiled judgment. -/
theorem compiled_supplied_path (host : Host) (recognizer : Recognizer)
    {old : Presheaf.{0}} {family : Small old} (form : Derivation old family)
    (chosen : PathLine c family.family.projection) (value : Section (chosen.fibrant family.kan))
    (proof : Source .synth n scope.dimensionCount) (position : BoundSides.Dimension scope.dimensionCount)
    (checked : Derives host recognizer (_decls := decls) proof .synth (.ofDecorated (.given (.path form chosen) value)))
    :
    ∃ native, NativeTerms.compile host recognizer
        (Written.raw (.pathApply proof position) : Written scope decls .synth) = some native ∧
      principalHead native.proof = false := by
  let original := SurfaceReading.ofDecorated (.given (scope := scope) (.path form chosen) value)
  let pos := WrittenPosition.ofScoped scope position
  let result := SurfaceReading.ofDecorated (.pathApply form chosen original.term pos pos.interpret rfl)
  have checkedResult := Derives.pathApply checked
    (show original.pathApplyScoped position = some result from rfl)
  have compiles : NativeTerms.compile host recognizer
      (Written.raw (.pathApply proof position) : Written scope decls .synth) = some (NativeCutProof.ofReading result) := by
    simp only [NativeTerms.compile, (run_iff host recognizer _ _ _).mpr checkedResult,
      Option.bind_some, NativeTerms.termReading, Option.map_some]
  exact ⟨_, compiles, rfl⟩

noncomputable def runWritten {names : Names} (baseline : Resolver names)
    {atoms : Atoms} (resolve : AtomReader atoms) (methods : ScopedNatElimination.Registry atoms)
    (probe : Compare) (initial : Table) (hints : Hints) (checks : LocalChecks)
    (host : Host) (recognizer : Recognizer) (guards : GuardBases) (covers : CoveringKan.Bases)
    (generators : ContextualNatReplay.Generators) (written : Written scope decls goal) :=
  SourceRegisteredExecution.runWritten resolve methods probe initial baseline hints (withPath probe initial checks)
    host recognizer guards covers generators written

theorem runWritten_reads {names : Names} (baseline : Resolver names)
    {atoms : Atoms} (resolve : AtomReader atoms) (methods : ScopedNatElimination.Registry atoms)
    (probe : Compare) (initial : Table) (hints : Hints) (checks : LocalChecks)
    (host : Host) (recognizer : Recognizer) (guards : GuardBases) (covers : CoveringKan.Bases)
    (generators : ContextualNatReplay.Generators)
    {written : Written scope decls goal} {output : Output scope goal} {term : SurfaceReading scope}
    (checked : Written.Checks host recognizer written output)
    (selects : NativeTerms.termReading goal output = some term) :
    ∃ result, runWritten baseline resolve methods probe initial hints checks host recognizer guards covers generators written =
      some result ∧ result.search.search.last.inferredMember = term.inferredMember :=
  SourceRegisteredExecution.runWritten_reads resolve methods probe initial baseline hints (withPath probe initial checks)
    host recognizer guards covers generators checked selects

end Written


end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.DefinitivePathInspection
