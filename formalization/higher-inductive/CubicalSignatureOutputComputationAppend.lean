import CubicalSignatureOutputComputationReadings
import CubicalSignatureAppendedComputationSemantics
import CubicalSignatureOutputInferredSites

namespace NatCubical.Glue.Sections.SignatureOutputComputationAppend

open SignatureGeneratedComputations
open SignatureIdentityCompiler (Context)
open SignatureBasedJReplay (CheckedBetaWithOutput)
open SignatureComputedBatches (Batch)
open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open DeclarativeRaw.Named (Names)
open LedgerIteration ScheduledTarget
open BoundSides (CubeSub)

universe m u

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {signature : InterleavedSignature J} {registry : HeadResolution.Registry signature}
  {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  (environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains rows)
  (external : SignatureExternalProducts.Host.{u}) (full : FullTarget rows (domains.templates C))
  {Value : Context.{u} → Type (u+2)} (supplier : SignatureCompleteTerms.Supplier registry environment Value)
  (adapter : SignatureCompleteTerms.Adapter Value) (output : SignatureCompleteTerms.OutputReader environment Value)
  {Index : Type m} (sites : Index → Site.{m,u} (VarLabel := VarLabel) sorts registry)
  (X : Diagram.{m,m,m} J)

set_option hygiene false in
local notation "ReadingAt" => ReadingWithOutput environment external full supplier adapter output

/-- Supply the actual lexical valuations and typed sort projections
for a family of generated computation sites. The assignments themselves
are obtained from the configured checker. -/
structure Runtime where
  locals : ∀ position, List (Value (sites position).context)
  Parameter : Index → Type m
  point : ∀ position, Parameter position → (sites position).context.At (sites position).parameter.1
  inputs : ∀ position, Parameter position → (sites position).parameters.inputs.scope.Env X
  interpretation : ∀ position (reading : ReadingAt (locals position) (sites position).source),
    Map reading.target (X.carrier (sites position).resultSort)

namespace Runtime

variable {environment external full supplier adapter output sites X}
    (runtime : Runtime environment external full supplier adapter output sites X)

abbrev Readings :=
  ∀ position, ReadingAt (runtime.locals position) (sites position).source

noncomputable abbrev readAt (position : Index) :=
  readWithOutput environment external full supplier adapter output (runtime.locals position) (sites position).source

noncomputable def check : Option runtime.Readings := by
  classical
  exact if accepted : ∀ position, (runtime.readAt position).isSome then
    some (fun position => (runtime.readAt position).get (accepted position)) else none

theorem check_replay (selected : runtime.Readings) : runtime.check = some selected := by
  classical
  unfold check
  have found (position : Index) : runtime.readAt position = some (selected position) :=
    readWithOutput_replay environment external full supplier adapter output _ (selected position)
  rw [dite_eq_left (fun position => Option.isSome_of_eq_some (found position))]
  exact congrArg some (funext fun position => Option.get_of_eq_some _ (found position))

theorem check_iff :
    runtime.check.isSome ↔ ∀ position,
      (SignatureCompleteTerms.elaborateWithOutput registry environment external full supplier adapter output
        (sites position).context (runtime.locals position) (sites position).source.raw).isSome := by
  have each (position : Index) := congrArg Option.isSome
    (readWithOutput_exact environment external full supplier adapter output (runtime.locals position) (sites position).source)
  simp only [Option.isSome_map] at each
  have gate : runtime.check.isSome ↔ ∀ position, (runtime.readAt position).isSome := by
    classical
    unfold check
    split <;> simp_all
  exact gate.trans (forall_congr' fun position => (congrArg (· = true) (each position)).to_iff)

variable {Root Label : Type m} {table : Table SortLabel VarLabel Token Root Label}
    {body : Independent.Body (J := J) table}
    (accepted : AdaptiveSequential.Compiled C sorts sortEq body) (placement : Placement sites accepted.headers)

/-- Install the whole computed cube at the actual emitted operation
address, transporting only along the checked header profile. -/
def toBatch (selected : runtime.Readings) : Batch accepted X where
  Site := Index
  Parameter := runtime.Parameter
  operation := fun position => (placement.reference position).val
  inputs position point :=
    (congrArg Head.inputs (placement.profile position).symm) ▸ runtime.inputs position point
  value position point :=
    let reading := selected position
    cast (congrArg (fun head : Head J => (X.carrier head.sort).At head.cube) (placement.profile position).symm)
      (reading.evaluate (runtime.interpretation position reading) (runtime.point position point))

end Runtime

section CompanionRuntime

variable {environment external full supplier adapter output sites X}

private theorem companionTarget {Γ : Context.{u}} {locals : List (Value Γ)} {occurrence : Occurrence registry}
    (original : ReadingAt locals occurrence) (beta : occurrence.IsBeta)
    (companion : ReadingAt locals (occurrence.reflexiveCompanion beta)) :
    original.target = companion.target := by
  cases original with
  | elimination _ => exact False.elim beta
  | computation original =>
    cases companion with
    | elimination companion =>
      exact congrArg (fun inputs => inputs.motiveJudgement.family.family.total)
        (SignatureBasedJReplay.InputsWithOutput.unique registry environment external full supplier adapter output
          original.inputs companion.inputs)

variable (runtime : Runtime environment external full supplier adapter output sites X)
  (selected : runtime.Readings)

/-- The generated companion keeps the lexical state, inputs and
interpretation of the same checked beta site. -/
def companionRuntime :
    Runtime environment external full supplier adapter output (withCompanions sites) X where
  locals := companionLocals sites runtime.locals
  Parameter
    | .inl position => runtime.Parameter position
    | .inr position => runtime.Parameter position.val
  point
    | .inl position, point => runtime.point position point
    | .inr position, point => runtime.point position.val point
  inputs
    | .inl position, point => runtime.inputs position point
    | .inr position, point => runtime.inputs position.val point
  interpretation
    | .inl position, reading => runtime.interpretation position reading
    | .inr position, reading =>
      cast (congrArg (fun scope => Map scope (X.carrier (sites position.val).resultSort))
        (companionTarget (selected position.val) position.property reading))
        (runtime.interpretation position.val (selected position.val))

theorem companionRuntime_replay
    (reflexive : ∀ position code,
      environment.localCompiler.identity.converts (Γ := (sites position).context) code code)
    (reflects : ∀ position (core : SignatureSurface.Synthesized (sites position).context),
      adapter.eraseCore (adapter.reflect core) = some core) :
    (companionRuntime runtime selected).check =
      some (withCompanionOutputReadings sites runtime.locals selected reflexive reflects) :=
  (companionRuntime runtime selected).check_replay _

end CompanionRuntime

section Based

variable {environment external full supplier adapter output}
  {Γ : Context.{u}} {locals : List (Value Γ)}
  {center motive method : SignatureCompleteTerms.Raw registry} {value : Value Γ}

set_option hygiene false in
local notation "Read" => ReadingWithOutput environment external full supplier adapter output locals

variable (beta : CheckedBetaWithOutput registry environment external full supplier adapter output locals center motive method value)

abbrev ComputationPair : (occurrence : Occurrence registry) × Read occurrence :=
  ⟨.jBeta center motive method, .computation beta⟩

variable (stored : (occurrence : Occurrence registry) × Read occurrence)
  (same : stored = ComputationPair beta)
  {A B : Presheaf.{m}}

def betaObservation (cube : B.At (stored.1.degree d)) : B.At (d+1) :=
  cast (congrArg (fun sample : (occurrence : Occurrence registry) × Read occurrence =>
    B.At (sample.1.degree d)) same) cube

def betaInterpretation (meaning : Map stored.2.target A) : Map (ComputationPair beta).2.target A :=
  cast (congrArg (fun sample : (occurrence : Occurrence registry) × Read occurrence =>
    Map sample.2.target A) same) meaning

/-- Natural maps preserve the two faces of the same complete checked
    beta cube, even when it was stored at a dependent occurrence. -/
theorem map_beta_faces (companion : CompanionWithOutput beta) (mapping : Map A B)
    (meaning : Map stored.2.target A) (parameter : Γ.At d) (cube : B.At (stored.1.degree d))
    (computed : cube = mapping.apply (stored.2.evaluate meaning parameter)) :
    let selected := betaInterpretation beta stored same meaning
    B.restrict (betaObservation beta stored same cube) (CubeSub.close false) =
      mapping.apply (companion.reading.evaluate (companion.companionInterpretation selected) parameter) ∧
    B.restrict (betaObservation beta stored same cube) (CubeSub.close true) =
      mapping.apply (selected.apply (beta.inputs.motiveJudgement.method.apply parameter)) := by
  cases same
  cases computed
  have faces := companion.evaluated_faces meaning parameter
  exact ⟨(mapping.natural _ (CubeSub.close false)).trans (congrArg mapping.apply faces.1),
    (mapping.natural _ (CubeSub.close true)).trans (congrArg mapping.apply faces.2)⟩

end Based

section Append

variable {environment external full supplier adapter output sites X}
  (runtime : Runtime environment external full supplier adapter output sites X)
  {earlier : AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq}
  (additions : Additions (J := J) earlier.table (Allocated.table sites))

set_option hygiene false in
local notation "Request" => Allocated.request sites earlier additions

/-- Both the native guard check and every output-aware lexical check
contribute evidence to the same accepted append. -/
structure Installed where
  evidence : (Request).Evidence
  selected : runtime.Readings

namespace Installed

variable {runtime additions} (installed : Installed runtime additions)

def step : AdaptiveSequential.Step earlier := ⟨Request, installed.evidence⟩

noncomputable def placement : Placement sites installed.step.next.compiled.headers :=
  Placement.appended sites earlier.compiled.headers installed.step.next.compiled.headers
    (Allocated.admitted_header sites earlier additions installed.evidence)

noncomputable def batch : Batch installed.step.next.compiled X :=
  runtime.toBatch installed.step.next.compiled installed.placement installed.selected

theorem fresh : SignatureAppendedComputationSemantics.FreshOnly installed.step installed.batch := by
  intro position
  exact ⟨position, rfl⟩

theorem guard_replays :
    AdaptiveSequential.check (Request).written C sorts sortEq = some installed.step.next.compiled :=
  (Request).whole_replay installed.evidence

theorem lexical_exact (position : Index) :
    SignatureCompleteTerms.elaborateWithOutput registry environment external full supplier adapter output
      (sites position).context (runtime.locals position) (sites position).source.raw =
        some (installed.selected position).lexicalValue :=
  (installed.selected position).lexical_exact

variable (old : earlier.Rows X)

noncomputable abbrev seed :=
  SignatureAppendedComputationSemantics.seed installed.step old installed.batch

noncomputable abbrev freeRows := installed.step.next.compiled.freeRows (installed.seed old)

noncomputable abbrev unit := installed.step.next.compiled.unit (installed.seed old)

noncomputable def generatedRow (site : installed.batch.Site) (point : installed.batch.Parameter site) :
    (installed.freeRows old).Row (installed.batch.operation site) :=
  installed.batch.generatedRow (installed.step.seedRows old) site point

theorem generated_exact (site : installed.batch.Site) (point : installed.batch.Parameter site) :
    installed.batch.Realizes (installed.freeRows old) (installed.unit old)
      site point (installed.generatedRow old site point) :=
  installed.batch.generated_exact (installed.step.seedRows old) site point

private theorem transport_output {Z : Diagram.{m,m,m} J} (unit : DiagramMap X Z)
    {actual declared : Head J} (profile : actual = declared)
    (value : (X.carrier declared.sort).At declared.cube) :
    cast (congrArg (fun head : Head J => (Z.carrier head.sort).At head.cube) profile)
      ((unit.component actual.sort).apply
        (cast (congrArg (fun head : Head J => (X.carrier head.sort).At head.cube) profile.symm) value)) =
        (unit.component declared.sort).apply value := by
  cases profile
  rfl

/-- Observe the assigned row through the checked header, in the sort and
degree of the actual lexical occurrence. -/
noncomputable def observedOutput (position : Index) (point : runtime.Parameter position) :
    ((installed.step.next.compiled.Free (installed.seed old)).carrier (sites position).resultSort).At
      (sites position).degree :=
  cast (congrArg (fun head : Head J =>
    ((installed.step.next.compiled.Free (installed.seed old)).carrier head.sort).At head.cube)
    (installed.placement.profile position))
    ((installed.freeRows old).output (installed.generatedRow old position point))

theorem observedOutput_exact (position : Index) (point : runtime.Parameter position) :
    installed.observedOutput old position point =
      ((installed.unit old).component (sites position).resultSort).apply
        ((installed.selected position).evaluate (runtime.interpretation position (installed.selected position))
          (runtime.point position point)) := by
  let transport := cast (congrArg (fun head : Head J =>
    ((installed.step.next.compiled.Free (installed.seed old)).carrier head.sort).At head.cube)
    (installed.placement.profile position))
  change transport ((installed.freeRows old).output (installed.generatedRow old position point)) = _
  exact (congrArg transport (installed.generated_exact old position point).2).trans
    (transport_output (installed.unit old) (installed.placement.profile position) _)

theorem observedOutput_restrict (position : Index) (point : runtime.Parameter position)
    {e : Nat} (sub : CubeSub (sites position).parameter.1 e) :
    let site := sites position
    let carrier := (installed.step.next.compiled.Free (installed.seed old)).carrier site.resultSort
    carrier.restrict (installed.observedOutput old position point) (ReadingWithOutput.occurrenceSub site.source sub) =
      ((installed.unit old).component site.resultSort).apply
        ((installed.selected position).evaluate (runtime.interpretation position (installed.selected position))
          (site.context.restrict (runtime.point position point) sub)) := by
  dsimp only
  rw [installed.observedOutput_exact]
  let reading := installed.selected position
  let meaning := runtime.interpretation position reading
  let parameter := runtime.point position point
  let map := (installed.unit old).component (sites position).resultSort
  exact (map.natural (reading.evaluate meaning parameter) (ReadingWithOutput.occurrenceSub (sites position).source sub)).trans
    (congrArg (fun value => map.apply value) (reading.evaluate_restrict meaning parameter sub))

/-- The choice records the occurrence and its stored dependent kernel
    reading as a single piece of data. -/
def selectedPair (position : Index) : (occurrence : Occurrence registry) ×
    ReadingWithOutput environment external full supplier adapter output (runtime.locals position) occurrence :=
  ⟨(sites position).source, installed.selected position⟩

section BetaFaces

variable (position : Index) (point : runtime.Parameter position)
  {center motive method : SignatureCompleteTerms.Raw registry} {result : Value (sites position).context}
  (beta : CheckedBetaWithOutput registry environment external full supplier adapter output
    (runtime.locals position) center motive method result)
  (same : installed.selectedPair position = ComputationPair beta)
  (companion : CompanionWithOutput beta)

/-- At an actual stored beta occurrence of the accepted append, the
    lower face of its canonical free output is the image of the checked
    reflexive companion and the upper face is the image of its method. -/
theorem observedOutput_beta_faces :
    let carrier := (installed.step.next.compiled.Free (installed.seed old)).carrier (sites position).resultSort
    let mapping := (installed.unit old).component (sites position).resultSort
    let meaning := betaInterpretation beta (installed.selectedPair position) same
      (runtime.interpretation position (installed.selected position))
    let cube := betaObservation beta (installed.selectedPair position) same (installed.observedOutput old position point)
    let entry := runtime.point position point
    carrier.restrict cube (CubeSub.close false) =
      mapping.apply (companion.reading.evaluate (companion.companionInterpretation meaning) entry) ∧
    carrier.restrict cube (CubeSub.close true) =
      mapping.apply (meaning.apply (beta.inputs.motiveJudgement.method.apply entry)) :=
  map_beta_faces beta (installed.selectedPair position) same companion
    ((installed.unit old).component (sites position).resultSort)
    (runtime.interpretation position (installed.selected position)) (runtime.point position point)
    (installed.observedOutput old position point) (installed.observedOutput_exact old position point)

end BetaFaces

variable {Z : Diagram.{m,m,m} J} (target : installed.step.next.Rows Z) (map : DiagramMap X Z)

theorem factor_iff (fullTarget : installed.step.next.Full target) (separated : RowImage.Separated target) :
    (∃ extension : RowImage.Strict (installed.freeRows old) target,
      composeMap (installed.unit old) extension.1 = map) ↔
      Nonempty (DemandInterpretation.Map old (installed.step.reduct target) map) ∧
        ∀ site point, ∃ row, installed.batch.Realizes target map site point row :=
  SignatureAppendedComputationSemantics.factor_iff installed.step old installed.batch target map fullTarget separated

/-- The strict initiality is on the seed consisting of precisely the
old rows and the generated assignments of this checked append. -/
noncomputable abbrev free_strict_initial
    (fullTarget : installed.step.next.Full target) (separated : RowImage.Separated target)
    (meaning : Σ map : DiagramMap X Z, DemandInterpretation.Map (installed.seed old) target map) :=
  installed.step.next.compiled.free_strict_initial (installed.seed old) target fullTarget separated meaning

end Installed

noncomputable def compile : Option (Installed runtime additions) :=
  match (Request).admit with
  | none => none
  | some evidence =>
    match runtime.check with
    | none => none
    | some selected => some ⟨evidence, selected⟩

theorem compile_replay (installed : Installed runtime additions) : compile runtime additions = some installed := by
  rcases installed with ⟨guarded, selected⟩
  simp only [compile, (Request).admit_replay guarded, runtime.check_replay selected]

theorem compile_iff :
    (compile runtime additions).isSome ↔ (Request).admit.isSome ∧ (runtime.check).isSome := by
  unfold compile
  cases (Request).admit <;> cases runtime.check <;> simp

theorem compile_source_iff :
    (compile runtime additions).isSome ↔ (Request).admit.isSome ∧ ∀ position,
      (SignatureCompleteTerms.elaborateWithOutput registry environment external full supplier adapter output
        (sites position).context (runtime.locals position) (sites position).source.raw).isSome :=
  (compile_iff runtime additions).trans (and_congr Iff.rfl runtime.check_iff)

end Append

section Inferred

variable {environment external full} {Index : Type m}
  {nativeSupplier : SignatureCompleteTerms.Supplier registry environment SignatureLexicalTypeClosure.Value}
  {nativeOutput : SignatureCompleteTerms.OutputReader environment SignatureLexicalTypeClosure.Value}
  (scope : Index → SignatureComputationScopes.State.{u} SignatureLexicalTypeClosure.Value)
  {source : Index → Occurrence registry}

set_option hygiene false in
local notation "NativeAdapter" => SignatureCompleteSignature.termAdapter environment.localCompiler.identity external
set_option hygiene false in
local notation "NativeReading" => ReadingWithOutput environment external full nativeSupplier NativeAdapter nativeOutput

variable (readings : ∀ position, NativeReading (scope position).locals (source position))
  (requests : ∀ position,
    SignatureOutputInferredSites.Request sorts Y VarLabel (scope position) (readings position))
  (checked : ∀ position, (requests position).Checked)
  (provided : ∀ position, (requests position).ProvidesInputs)

/-- Install the actual inferred tuple and result interpretation. Any
fresh read is of the same checked occurrence with the same result policy. -/
noncomputable def runtimeOfInferred :
    Runtime environment external full nativeSupplier NativeAdapter nativeOutput (fun position => (checked position).site) Y where
  locals position := (scope position).locals
  Parameter _ := PUnit
  point position _ := (requests position).parameter.2
  inputs position _ := (checked position).operandTuple (provided position)
  interpretation position reread :=
    cast (congrArg (fun found : NativeReading (scope position).locals (source position) =>
      Map found.target (Y.carrier (checked position).site.resultSort))
      ((readings position).unique reread)) (checked position).interpretation

theorem runtimeOfInferred_replay :
    (runtimeOfInferred scope readings requests checked provided).check = some readings :=
  (runtimeOfInferred scope readings requests checked provided).check_replay readings

variable {earlier : AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq}
  (additions : Additions (J := J) earlier.table (Allocated.table fun position => (checked position).site))

/-- With actual successful source inference at every selected site, the
remaining acceptance test is the ordinary guard checker of the new table. -/
theorem compileInferred_iff :
    (compile (runtimeOfInferred scope readings requests checked provided) additions).isSome ↔
      (Allocated.request (fun position => (checked position).site) earlier additions).admit.isSome := by
  rw [compile_iff, runtimeOfInferred_replay]
  exact ⟨And.left, fun found => ⟨found, rfl⟩⟩

end Inferred

end NatCubical.Glue.Sections.SignatureOutputComputationAppend
