import CubicalNativeEndpointForksFromSource
import CubicalNativeDeclaredEndpointFactory
import CubicalNativeDefinitiveRebuiltPiInspection
import CubicalNativeDefinitiveRebuiltSigmaInspection
import CubicalNativeDefinitiveRebuiltGlueInspection
import CubicalNativeConvertedResidualView

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.RegisteredEndpointReplay

open ScheduledRussellProducts (Small)
open GeneratedFormation.SourceRegistration (Compare Table Registry)
open NativeCutProof (DeclaredEndpointFork)
open NativeCutProof.NatNormalization
open NativeJudgement.StepSearch (Inspection)
open Integrated.Partial (LocalChecks boundaryHead)
open Integrated.Partial.RuleFamilyDecisions (Entry lookup lookup_of_named)
open Integrated.Partial.DeclaredEndpointFactory (Reached Decision decide)
open ResidualReceiptCatalogue (ScopedProof View)
open EndpointForksFromSource (ForkAt)
open CertifiedResidualReplay (PrefixReceipt)
open ResidualReceiptDiscovery (Hints Found)
open NativeTerms (GuardBases)
open WrittenNat (Recognizer)
open ResidualSigmaKeys (Atoms AtomReader)
open SimpleFunctions (ReductionPath)

universe u

noncomputable section

set_option maxHeartbeats 1300000

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {A : Small c} {a : Section A}

variable {Key : Type u} (view : View Key)

private def branchRow (fork : DeclaredEndpointFork scope) (fromBeta : Bool) {code : Key}
    (seen : view.key (ScopedProof.ofProof (fork.branch fromBeta)) = some code)
    (answer : Inspection Integrated.boundaryRepairs.moves (fork.branch fromBeta).proof) : Entry view :=
  ⟨.boundary, ScopedProof.ofProof (fork.branch fromBeta), code, seen, answer⟩

/-- Store the positively oriented arm at its literal branch, only
    when the chosen proof view returns a name for that exact proof. -/
def register (fork : DeclaredEndpointFork scope) (fromBeta : Bool) : Option (Entry view) :=
  let reached : Reached (fork.branch fromBeta).proof := ⟨fork, fromBeta, by cases fork.branch fromBeta; rfl⟩
  match reached.select with
  | none => none
  | some answer => (view.key (ScopedProof.ofProof (fork.branch fromBeta))).attach.map fun found =>
      branchRow view fork fromBeta found.property answer

theorem register_available (fork : DeclaredEndpointFork scope) (fromBeta : Bool) {code : Key}
    (seen : view.key (ScopedProof.ofProof (fork.branch fromBeta)) = some code)
    {next : Integrated.Partial.DeclaredEndpointFactory.Target (fork.branch fromBeta)}
    (oriented : (decide fork).select fromBeta = some next) :
    ∃ row, register view fork fromBeta = some row ∧ row.family = .boundary ∧ row.code = code ∧
      row.site = ScopedProof.ofProof (fork.branch fromBeta) := by
  let reached : Reached (fork.branch fromBeta).proof := ⟨fork, fromBeta, by cases fork.branch fromBeta; rfl⟩
  have issued : (decide reached.fork).select reached.fromBeta = some next := oriented
  obtain ⟨reply, selected, _⟩ := reached.select_read issued
  have attached {D : Type u} {option : Option D} {value : D} (same : option = some value) :
      option.attach = some ⟨value, same⟩ := by
    cases same
    rfl
  refine ⟨branchRow view fork fromBeta seen (.found reply), ?_, rfl, rfl, rfl⟩
  unfold register
  change (match reached.select with
    | none => none
    | some answer => (view.key (ScopedProof.ofProof (fork.branch fromBeta))).attach.map
        (fun found : {key // view.key (ScopedProof.ofProof (fork.branch fromBeta)) = some key} =>
          branchRow view fork fromBeta found.property answer)) = _
  rw [selected]
  exact congrArg (Option.map (fun found => branchRow view fork fromBeta found.property (.found reply))) (attached seen)

private def branchRows (fork : DeclaredEndpointFork scope) : List (Entry view) :=
  ([false, true].filterMap (register view fork))

private theorem branchRows_includes (fork : DeclaredEndpointFork scope) (fromBeta : Bool) {row : Entry view}
    (built : register view fork fromBeta = some row) : row ∈ branchRows view fork := by
  apply List.mem_filterMap.mpr
  refine ⟨fromBeta, ?_, built⟩
  cases fromBeta <;> simp

private def fromSite (probe : Compare) (initial : Table) (bases : CoveringKan.Bases) (site : ScopedProof) :
    List (Entry view) :=
  match bases site.scope with
  | none => []
  | some basis =>
    ([false, true].filterMap (fun side => EndpointForksFromSource.readAt probe initial basis side site.proof)).flatMap
      fun source => branchRows view source.fork

/-- Read both possible signed forks at each of the actual original
    typed premises, then register any positively oriented arm. -/
def collect (probe : Compare) (initial : Table) (bases : CoveringKan.Bases) (original : NativeCutProof scope) :
    List (Entry view) :=
  (AdaptiveResidualDecisions.premises original.proof).flatMap (fromSite view probe initial bases)

theorem collected (probe : Compare) (initial : Table) (bases : CoveringKan.Bases) (original : NativeCutProof scope)
    {site : ScopedProof} (listed : site ∈ AdaptiveResidualDecisions.premises original.proof)
    {basis : FiniteGenerators site.context} (available : bases site.scope = some basis)
    {side : Bool} {source : ForkAt site.proof}
    (read : EndpointForksFromSource.readAt probe initial basis side site.proof = some source)
    {fromBeta : Bool} {row : Entry view} (stored : register view source.fork fromBeta = some row) :
    row ∈ collect view probe initial bases original := by
  apply List.mem_flatMap.mpr
  refine ⟨site, listed, ?_⟩
  change row ∈ (match bases site.scope with
    | none => []
    | some current =>
      ([false, true].filterMap (fun sign => EndpointForksFromSource.readAt probe initial current sign site.proof)).flatMap
        (fun checked : ForkAt site.proof => branchRows view checked.fork))
  rw [available]
  apply List.mem_flatMap.mpr
  refine ⟨source, ?_, branchRows_includes view source.fork fromBeta stored⟩
  apply List.mem_filterMap.mpr
  exact ⟨side, by cases side <;> simp, read⟩

variable [DecidableEq Key]

/-- Consult the registered source forks at the actual reached proof,
    after preserving any earlier exact boundary answer. -/
def withBoundary (entries : List (Entry view)) (checks : LocalChecks) : LocalChecks :=
  {checks with boundary := fun proof eligible =>
    (checks.boundary proof eligible).orElse fun _ => lookup view entries .boundary (ScopedProof.ofProof (pack proof))}

theorem withBoundary_preserves (entries : List (Entry view)) (checks : LocalChecks)
    (proof : NativeJudgement true scope a) (eligible : boundaryHead proof = true)
    {answer : Inspection Integrated.boundaryRepairs.moves proof}
    (known : checks.boundary proof eligible = some answer) :
    (withBoundary view entries checks).boundary proof eligible = some answer := by
  simp only [withBoundary, known]
  rfl

theorem boundary_available (entries : List (Entry view)) (checks : LocalChecks)
    (proof : NativeJudgement true scope a) (eligible : boundaryHead proof = true)
    (row : Entry view) (listed : row ∈ entries) (family : row.family = .boundary)
    (seen : view.key (ScopedProof.ofProof (pack proof)) = some row.code) :
    ((withBoundary view entries checks).boundary proof eligible).isSome = true := by
  have available := lookup_of_named view entries row listed (ScopedProof.ofProof (pack proof)) seen
  rw [family] at available
  unfold withBoundary
  dsimp only
  cases checks.boundary proof eligible with
  | none => exact available
  | some _ => rfl


/-- Rebuilt Π, Σ and Glue replies are tried in their own already established
    family slots before the shape exclusions in the residual solver. -/
def withRebuiltWitnesses (probe : Compare) (initial : Table) (checks : LocalChecks) : LocalChecks :=
  let withSigma := DefinitiveRebuiltSigmaInspection.withNativeRebuiltSigma probe initial checks
  let withGlue := DefinitiveRebuiltGlueInspection.withNativeRebuiltGlue probe initial withSigma
  { withGlue with
    rebuiltPi := fun proof eligible =>
      (checks.rebuiltPi proof eligible).orElse (fun _ => DefinitiveRebuiltPiInspection.inspect probe initial proof) }

variable {probe : Compare} (seed : Registry probe)
  {kanAtoms : ScopedKanSelection.Atoms} (readKan : ScopedKanSelection.AtomReader kanAtoms)
  (registry : ScopedKanSelection.Registry seed.resolve readKan)
  {atoms : Atoms} (resolve : AtomReader atoms) (methods : ScopedNatElimination.Registry atoms)
  {decls : VariableDeclarations scope} {mode : Judgement} {goal : Goal c mode}
  {host : Host} {recognizer : Recognizer} {written : Written scope decls goal}

abbrev activeChecks (covers : CoveringKan.Bases) (checks : LocalChecks)
    (prepared : CheckedWrittenExecution.Prepared host recognizer written) :=
  withBoundary view
    (collect view probe seed.table covers prepared.source ++ collect view probe seed.table covers prepared.ready)
    (ExactReachableExecution.effective seed readKan registry resolve methods
      (SourceRegisteredKanExecution.writtenOrigin host recognizer written) covers
      (withRebuiltWitnesses probe seed.table checks))

private abbrev activeHints (hints : Hints) : Hints :=
  SourceRegisteredKanExecution.withHints seed readKan registry
    (SourceRegisteredKanExecution.writtenOrigin host recognizer written) hints

structure Result (hints : Hints) (checks : LocalChecks) (covers : CoveringKan.Bases)
    (host : Host) (recognizer : Recognizer) (written : Written scope decls goal) where
  prepared : CheckedWrittenExecution.Prepared host recognizer written
  search : ResidualReceiptDiscovery.Result (activeHints seed readKan registry (written := written)
    (host := host) (recognizer := recognizer) hints)
    (activeChecks view seed readKan registry resolve methods covers checks prepared).query prepared.ready

theorem Result.reads (hints : Hints) (checks : LocalChecks) (covers : CoveringKan.Bases)
    (result : Result view seed readKan registry resolve methods hints checks covers host recognizer written) :
    result.search.search.last.inferredMember = result.prepared.source.inferredMember :=
  result.search.search.reads.trans result.prepared.reads

/-- Gather the exact source fork arms from the original and prepared
    typed proof, then use their names at the current native residual.
    The original preparation and residual scheduler are unchanged. -/
def runWritten (hints : Hints) (checks : LocalChecks) (host : Host) (recognizer : Recognizer)
    (guards : GuardBases) (covers : CoveringKan.Bases) (generators : ContextualNatReplay.Generators)
    (written : Written scope decls goal) : Option (Result view seed readKan registry resolve methods hints checks covers host recognizer written) :=
  (CheckedWrittenExecution.readPrepared host recognizer seed.resolve guards covers generators written).map fun prepared =>
    ⟨prepared, ResidualReceiptDiscovery.run
      (activeHints seed readKan registry (written := written) (host := host) (recognizer := recognizer) hints)
      (activeChecks view seed readKan registry resolve methods covers checks prepared).query prepared.ready⟩

theorem runWritten_iff (hints : Hints) (checks : LocalChecks) (host : Host) (recognizer : Recognizer)
    (guards : GuardBases) (covers : CoveringKan.Bases) (generators : ContextualNatReplay.Generators)
    (written : Written scope decls goal) :
    (runWritten view seed readKan registry resolve methods hints checks host recognizer guards covers generators written).isSome = true ↔
      (NativeTerms.compile host recognizer written).isSome = true := by
  rw [runWritten, Option.isSome_map, CheckedWrittenExecution.readPrepared_iff]

theorem runWritten_reads (hints : Hints) (checks : LocalChecks) (host : Host) (recognizer : Recognizer)
    (guards : GuardBases) (covers : CoveringKan.Bases) (generators : ContextualNatReplay.Generators)
    {written : Written scope decls goal} {output : Output scope goal} {term : SurfaceReading scope}
    (accepted : Written.Checks host recognizer written output)
    (selected : NativeTerms.termReading goal output = some term) :
    ∃ result, runWritten view seed readKan registry resolve methods hints checks host recognizer guards covers generators written = some result ∧
      result.search.search.last.inferredMember = term.inferredMember := by
  obtain ⟨source, compiled, reads⟩ := NativeTerms.compile_checked host recognizer accepted selected
  have ready := (runWritten_iff view seed readKan registry resolve methods hints checks host recognizer guards covers generators written).mpr
    (Option.isSome_iff_exists.mpr ⟨source, compiled⟩)
  obtain ⟨result, found⟩ := Option.isSome_iff_exists.mp ready
  have same := Option.some.inj (result.prepared.compiles.symm.trans compiled)
  exact ⟨result, found, (Result.reads view seed readKan registry resolve methods hints checks covers result).trans
    ((congrArg NativeCutProof.inferredMember same).trans reads)⟩

/-- A registered original or prepared fork, matched at the actual
    native premise, removes the boundary request from this run. -/
theorem noBoundaryGap_of_registered (checks : LocalChecks) (covers : CoveringKan.Bases)
    (prepared : CheckedWrittenExecution.Prepared host recognizer written)
    (proof : NativeJudgement true scope a) (row : Entry view)
    (listed : row ∈ collect view probe seed.table covers prepared.source ∨
      row ∈ collect view probe seed.table covers prepared.ready)
    (family : row.family = .boundary)
    (seen : view.key (ScopedProof.ofProof (pack proof)) = some row.code)
    (gap : Integrated.Partial.RuleFamilyDecisions.Gap
      (activeChecks view seed readKan registry resolve methods covers checks prepared) proof) :
    gap.family ≠ .boundary := by
  intro kind
  obtain ⟨tag, eligible, missing⟩ := gap
  change tag = .boundary at kind
  subst tag
  change boundaryHead proof = true at eligible
  change (activeChecks view seed readKan registry resolve methods covers checks prepared).boundary proof eligible = none at missing
  have ready := boundary_available view
    (collect view probe seed.table covers prepared.source ++ collect view probe seed.table covers prepared.ready)
    (ExactReachableExecution.effective seed readKan registry resolve methods
      (SourceRegisteredKanExecution.writtenOrigin host recognizer written) covers
      (withRebuiltWitnesses probe seed.table checks))
    proof eligible row (List.mem_append.mpr listed) family seen
  change ((activeChecks view seed readKan registry resolve methods covers checks prepared).boundary proof eligible).isSome = true at ready
  rw [missing] at ready
  contradiction


/-- A fork read from either actual starting proof closes the
    boundary consultation when its oriented branch is reached. Both
    names certify literal identity at the same actual typed scope. -/
theorem noBoundaryGap_of_read (checks : LocalChecks) (covers : CoveringKan.Bases)
    (prepared : CheckedWrittenExecution.Prepared host recognizer written)
    {site : ScopedProof}
    (listed : site ∈ AdaptiveResidualDecisions.premises prepared.source.proof ∨
      site ∈ AdaptiveResidualDecisions.premises prepared.ready.proof)
    {basis : FiniteGenerators site.context} (available : covers site.scope = some basis)
    {side : Bool} {source : ForkAt site.proof}
    (found : EndpointForksFromSource.readAt probe seed.table basis side site.proof = some source)
    {fromBeta : Bool} {target : Integrated.Partial.DeclaredEndpointFactory.Target (source.fork.branch fromBeta)}
    (oriented : (decide source.fork).select fromBeta = some target)
    {code : Key} (recorded : view.key (ScopedProof.ofProof (source.fork.branch fromBeta)) = some code)
    (proof : NativeJudgement true scope a) (named : view.key (ScopedProof.ofProof (pack proof)) = some code)
    (gap : Integrated.Partial.RuleFamilyDecisions.Gap
      (activeChecks view seed readKan registry resolve methods covers checks prepared) proof) :
    gap.family ≠ .boundary := by
  obtain ⟨row, stored, family, key, _⟩ := register_available view source.fork fromBeta recorded oriented
  have attained : row ∈ collect view probe seed.table covers prepared.source ∨
      row ∈ collect view probe seed.table covers prepared.ready :=
    listed.imp (fun member => collected view probe seed.table covers prepared.source member available found stored)
      (fun member => collected view probe seed.table covers prepared.ready member available found stored)
  exact noBoundaryGap_of_registered view seed readKan registry resolve methods checks covers prepared proof row
    attained family (key.symm ▸ named) gap

/-- The ordinary named proof view extends through the actual
    conversion wrappers on an endpoint arm. Nameless components
    simply leave that arm outside the catalogue. -/
def namedView : View (ConvertedResidualView.Key ResidualSigmaKeys.Key) :=
  ConvertedResidualView.view (ResidualSigmaKeys.view seed.resolve resolve) seed.resolve readKan

/-- The named written entry uses the existing formation and atom
    readers, including the Kan reader's exact isomorphism names. -/
def runNamedWritten (hints : Hints) (checks : LocalChecks) (host : Host) (recognizer : Recognizer)
    (guards : GuardBases) (covers : CoveringKan.Bases) (generators : ContextualNatReplay.Generators)
    (written : Written scope decls goal) :=
  runWritten (namedView seed readKan resolve) seed readKan registry resolve methods hints checks host recognizer guards covers generators written

theorem runNamedWritten_reads (hints : Hints) (checks : LocalChecks) (host : Host) (recognizer : Recognizer)
    (guards : GuardBases) (covers : CoveringKan.Bases) (generators : ContextualNatReplay.Generators)
    {written : Written scope decls goal} {output : Output scope goal} {term : SurfaceReading scope}
    (accepted : Written.Checks host recognizer written output) (selected : NativeTerms.termReading goal output = some term) :
    ∃ result, runNamedWritten seed readKan registry resolve methods hints checks host recognizer guards covers generators written =
      some result ∧ result.search.search.last.inferredMember = term.inferredMember :=
  runWritten_reads (namedView seed readKan resolve) seed readKan registry resolve methods hints checks
    host recognizer guards covers generators accepted selected

end
end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.RegisteredEndpointReplay
