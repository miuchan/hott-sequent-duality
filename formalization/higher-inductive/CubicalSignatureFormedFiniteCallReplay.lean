import CubicalSignatureFiniteIndexedResults
import CubicalSignatureNativeCallReplay
import CubicalSignatureFormedNativeCallReplay
import CubicalSignatureFormedValueReplay
import CubicalSignatureKaposiKovacsDisplayedPathOverChange
import CubicalSignatureMemberConversionReplay

namespace NatCubical.Glue.Sections.SignatureFormedFiniteCallReplay

open PrincipalMatching PrincipalMatching.DecodedConstructors
open LedgerIteration
open ConstructorOperands (Kernel)
open SignatureIdentityCompiler (Context)
open SignatureSurface (Host MemberAt Synthesized Term)
open SignatureLexicalRecheckAssembly (ReadAgrees)
open SignatureFormedValueReplay (CoreChart)
open SignatureNativeCallReplay (OperandNaturality)
open SignatureFiniteIndexedResults (Accepted Layouts ResultArrow constructorKernel emit withFiniteResults constructor_eq_some_iff)
open SignatureLexicalChartReindex (MemberChart observeMember)
open SignatureKaposiKovacsDisplayedPathOverChange (ambient_universal classify_decoded)
open SignatureUnifiedSurface (ResultName)
open ConstructorIdentityIntegration
open SignatureMemberConversionReplay (ConversionReplay member_replays)
open SignatureConstructorObservation (Chart Configuration environment)

universe m v

noncomputable section

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {signature : InterleavedSignature J} (registry : HeadResolution.Registry signature)
  {domains : Signature.Domains signature.lower} {X : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) X}
  (source target : SignatureUnifiedSurface.InfinitaryEnvironment.{m,m} domains rows)
  (full : FullTarget rows (domains.templates C)) (layouts : Layouts domains)

/-- Operand observations only need to agree at the context map used
by the actual call. -/
def OperandReplayAt {Γ Δ : Context.{m}} (change : Map Δ Γ) : Prop :=
  ∀ {first : Synthesized Γ} {next : Synthesized Δ}
    {sort : J.Obj} {degree : Nat} {value : (X.carrier sort).At degree},
    CoreChart change first next → (source.host Γ).operand first value → (target.host Δ).operand next value

section Kernel

variable {Γ Δ : Context.{m}} (change : Map Δ Γ)
  (head : Nat) (labels : List Nat) {count : Nat}
  (first : Fin count → Synthesized Γ) (shifted : Fin count → Synthesized Δ)

set_option hygiene false in
local notation "Old" => (⟨head, labels, count, first⟩ : Kernel.Call (Synthesized Γ))
set_option hygiene false in
local notation "Next" => (⟨head, labels, count, shifted⟩ : Kernel.Call (Synthesized Δ))
set_option hygiene false in
local notation "OldKernel" => constructorKernel source layouts Γ
set_option hygiene false in
local notation "NextKernel" => constructorKernel target layouts Δ

private theorem same_operation (before after : signature.lower.Operation)
    (old : registry.resolves head labels (signature.decode before))
    (next : registry.resolves head labels (signature.decode after)) : before = after := by
  have firstRead := (registry.lookup_iff head labels _).mpr old
  have nextRead := (registry.lookup_iff head labels _).mpr next
  simpa only [signature.encode_decode] using congrArg signature.encode (Option.some.inj (firstRead.symm.trans nextRead))

variable (old : Accepted registry source layouts Γ (Old))

/-- Keep the finite operand numbering of the actual kernel. The
    target checks the same tuple and its original dependent guards.
    The same model then forces equality of the complete output cube. -/
theorem kernel_recheck_at (operands : OperandReplayAt source target change)
    (charts : ∀ ordinal, CoreChart change (first ordinal) (shifted ordinal)) :
    ∃ next : Accepted registry target layouts Δ (Next),
      Kernel.check registry domains rows (NextKernel) full (Next) = some next ∧
      next.operation = old.operation ∧ HEq next.inputs old.inputs ∧
      HEq (rows.output next.row) (rows.output old.row) := by
  have typed : Kernel.OperandJudgements domains rows (NextKernel) old.operation count shifted old.countMatches old.inputs := by
    intro position
    exact operands (charts (Fin.cast old.countMatches.symm position)) (old.operandsRead position)
  have admitted : Kernel.Admitted registry domains rows (NextKernel) (Next) :=
    ⟨old.operation, old.headReads, old.countMatches, old.inputs, typed, old.domain⟩
  obtain ⟨next, found⟩ := (Kernel.check_succeeds registry domains rows (NextKernel) full (Next)).mpr admitted
  have operation := same_operation registry head labels next.operation old.operation next.headReads old.headReads
  rcases next with ⟨position, printed, sized, inputs, observes, guard, actual, rowInputs⟩
  change position = old.operation at operation
  subst position
  have inputRead := (Kernel.convert_iff domains rows (NextKernel) old.operation count shifted sized inputs).mpr observes
  have originalInput := (Kernel.convert_iff domains rows (NextKernel) old.operation count shifted sized old.inputs).mpr typed
  have sameInputs := Option.some.inj (inputRead.symm.trans originalInput)
  have output := full.functional actual old.row (fun slot =>
    (rowInputs slot).trans ((congrFun sameInputs slot).trans (old.rowInputs slot).symm))
  exact ⟨_, found, rfl, heq_of_eq sameInputs, heq_of_eq output⟩

theorem kernel_recheck (operands : OperandNaturality source target CoreChart)
    (charts : ∀ ordinal, CoreChart change (first ordinal) (shifted ordinal)) :
    ∃ next : Accepted registry target layouts Δ (Next),
      Kernel.check registry domains rows (NextKernel) full (Next) = some next ∧
      next.operation = old.operation ∧ HEq next.inputs old.inputs ∧
      HEq (rows.output next.row) (rows.output old.row) :=
  kernel_recheck_at registry source target full layouts change head labels first shifted old
    (fun related observed => operands related observed) charts


end Kernel

section Naming

variable {Γ Δ : Context.{m}}

private theorem classifier_value {B : Presheaf.{v}} (ambient : Fibrant.{v,m} B)
    (parameters : Map Γ B) (member : MemberAt (ambient.reindex parameters).classify)
    (name : Map Γ ambient.family.total)
    (seen : member.term.name.thenMap
      (ambient.family.realizedMap parameters (congrArg Fibrant.family
        (Russell.decodeFibrant_classify (ambient.reindex parameters)).symm)).value = name) :
    observeMember member = name.thenMap (Russell.classifyTotal ambient).value := by
  let pulled := ambient.reindex parameters
  let realized := ambient.family.realizedMap parameters
    (congrArg Fibrant.family (Russell.decodeFibrant_classify pulled).symm)
  have projection := ambient_universal ambient (Russell.decodeFibrant pulled.classify)
    parameters (Russell.decodeFibrant_classify pulled).symm
  unfold observeMember
  rw [← classify_decoded, ← projection]
  change member.term.name.thenMap (realized.value.thenMap (Russell.classifyTotal ambient).value) =
    name.thenMap (Russell.classifyTotal ambient).value
  exact (Map.equal_of_apply_eq fun _ => rfl).trans
    (congrArg (fun named => named.thenMap (Russell.classifyTotal ambient).value) seen)

private theorem terminal_code_along (change : Map Δ Γ) (ambient : Fibrant.{0,m} Russell.terminalContext) :
    MemberInput.typeCode ambient Δ = change.thenMap (MemberInput.typeCode ambient Γ) := by
  let prior := ambient.reindex (MemberInput.terminalMap Γ)
  have changed : prior.reindex change = ambient.reindex (MemberInput.terminalMap Δ) :=
    (ambient.reindex_compose (MemberInput.terminalMap Γ) change).trans
      (congrArg ambient.reindex (Map.equal_of_apply_eq fun _ => rfl))
  exact (congrArg Fibrant.classify changed).symm.trans (StrictSmallDisplayedPaths.classify_change prior change)

/-- The ordinary result name keeps its interpretation and transports
    the actual dimension name. The new member uses the same chosen
    small fibre presentation. -/
inductive ResultNameChart (change : Map Δ Γ) {carrier : Presheaf.{m}} {cube : Nat} :
    ResultName Γ carrier cube → ResultName Δ carrier cube → Prop where
  | code {first : Map Γ (representable cube)} {next : Map Δ (representable cube)}
      (interpret : Map carrier russellUniverse.{m}) (name : next = change.thenMap first) :
      ResultNameChart change (.code first interpret) (.code next interpret)
  | member {first : Map Γ (representable cube)} {next : Map Δ (representable cube)}
      (ambient : Fibrant.{0,m} Russell.terminalContext) (interpret : Map carrier ambient.family.total)
      (name : next = change.thenMap first) :
      ResultNameChart change (.member first ambient interpret) (.member next ambient interpret)

/-- The actual ordinary result reader gives its exact core chart at
    a common constructor output cube. -/
theorem ResultNameChart.read (change : Map Δ Γ) {carrier : Presheaf.{m}} {cube : Nat}
    {old : ResultName Γ carrier cube} {next : ResultName Δ carrier cube}
    (replay : ResultNameChart change old next) (value : carrier.At cube) :
    CoreChart change (old.read value) (next.read value) := by
  cases replay with
  | @code first next interpret name =>
    exact .code (congrArg (fun parameter => parameter.thenMap ((nameMap value).thenMap interpret)) name)
  | @member first next ambient interpret named =>
    let oldName := first.thenMap ((nameMap value).thenMap interpret)
    let nextName := next.thenMap ((nameMap value).thenMap interpret)
    let before : MemberAt (MemberInput.typeCode ambient Γ) :=
      ⟨Term.named (MemberInput.memberTerm ambient oldName), MemberInput.memberTerm_at ambient oldName⟩
    let after : MemberAt (MemberInput.typeCode ambient Δ) :=
      ⟨Term.named (MemberInput.memberTerm ambient nextName), MemberInput.memberTerm_at ambient nextName⟩
    have oldRead := classifier_value ambient (MemberInput.terminalMap Γ) before oldName
      (Map.equal_of_apply_eq (MemberInput.memberTerm_reads ambient oldName))
    have nextRead := classifier_value ambient (MemberInput.terminalMap Δ) after nextName
      (Map.equal_of_apply_eq (MemberInput.memberTerm_reads ambient nextName))
    refine .member ⟨terminal_code_along change ambient, ?_⟩
    change observeMember after = change.thenMap (observeMember before)
    exact nextRead.trans ((congrArg (fun parameter => parameter.thenMap (((nameMap value).thenMap interpret).thenMap
      (Russell.classifyTotal ambient).value)) named).trans (congrArg change.thenMap oldRead).symm)

section Indexed

open SignatureDependentResultRealization (ambient code code_base_change name pack pack_unpack read_name unpack)

variable {A B : Presheaf.{m}} {over : Map A B} (kan : Kan Cofibrations.original over)

private theorem indexed_observed (index : Map Γ B) (chosen : Map Γ A) (atIndex : chosen.thenMap over = index) :
    observeMember (name kan index chosen atIndex) =
      (chosen.thenMap (pack over)).thenMap (Russell.classifyTotal (ambient over kan)).value := by
  apply classifier_value (ambient over kan) index
  apply Map.equal_of_apply_eq
  intro degree point
  let family := ambient over kan
  let selected := (name kan index chosen atIndex).term.name.apply point
  let realized := (family.family.realizedMap index
    (congrArg Fibrant.family (Russell.decodeFibrant_classify (family.reindex index)).symm)).value
  have observed := congrArg (fun map : Map Γ A => map.apply point) (read_name kan index chosen atIndex)
  change (unpack over).apply (realized.apply selected) = chosen.apply point at observed
  exact (pack_unpack over (realized.apply selected)).symm.trans (congrArg (pack over).apply observed)

/-- A fixed indexed result chart names a changed actual value in the
    same structural family. This preserves the exact result code and
    complete universal member observation. -/
theorem indexedName_chart (change : Map Δ Γ) (first : Map Γ A) (next : Map Δ A)
    (named : next = change.thenMap first) :
    MemberChart change (name kan (first.thenMap over) first rfl) (name kan (next.thenMap over) next rfl) := by
  constructor
  · exact (congrArg (fun map => code kan (map.thenMap over)) named).trans
      (code_base_change kan (first.thenMap over) change).symm
  · exact (indexed_observed kan (next.thenMap over) next rfl).trans
      ((congrArg (fun map => (map.thenMap (pack over)).thenMap (Russell.classifyTotal (ambient over kan)).value) named).trans
        (congrArg change.thenMap (indexed_observed kan (first.thenMap over) first rfl)).symm)

end Indexed

section OperandObservation

open SignatureInferredResultRealization (ambient projection)

private theorem member_projection_along (change : Map Δ Γ) {A : Presheaf.{m}}
    (kan : Kan Cofibrations.original (SignatureInferredResultRealization.terminal A))
    (old : MemberAt (MemberInput.typeCode (ambient A kan) Γ))
    (next : MemberAt (MemberInput.typeCode (ambient A kan) Δ))
    (related : MemberChart change old next) {degree : Nat} (sample : Δ.At degree) :
    (projection kan Δ).apply (next.term.name.apply sample) =
      (projection kan Γ).apply (old.term.name.apply (change.apply sample)) := by
  let display := ambient A kan
  let first := old.term.name.thenMap (MemberInput.realized display).value
  let shifted := next.term.name.thenMap (MemberInput.realized display).value
  have before := classifier_value display (MemberInput.terminalMap Γ) old first rfl
  have after := classifier_value display (MemberInput.terminalMap Δ) next shifted rfl
  have uniform := after.symm.trans (related.observed.trans (congrArg change.thenMap before))
  have selected : shifted.apply sample = first.apply (change.apply sample) :=
    (Russell.classifyLift display).ext (Unit.ext _ _)
      (congrArg (fun map => map.apply sample) uniform)
  exact congrArg (SignatureInferredResultRealization.unpack A).apply selected

/-- A fixed native sort observer reads the original cube at the
    corresponding sample. Member conversion runs at both actual
    names before either projection is compared. -/
theorem chart_observes_along (source target : Host.{m}) (converts : ConversionReplay source target)
    (change : Map Δ Γ) {A : Presheaf.{m}} (chart : Chart A)
    {first : Synthesized Γ} {next : Synthesized Δ} (related : CoreChart change first next)
    {degree : Nat} (sample : Δ.At degree) (cube : A.At degree)
    (observed : chart.Observes source (change.apply sample) first cube) :
    chart.Observes target sample next cube := by
  cases chart with
  | code encode faithful =>
    cases related with
    | code named =>
      exact observed.trans (congrArg (fun map => map.apply sample) named).symm
    | member | line => cases observed
  | member kan =>
    cases related with
    | @member oldCode newCode first next compared =>
      obtain ⟨admitted, oldObservation⟩ := observed
      let converted : MemberAt (SignatureInferredResultRealization.code kan Γ) := source.sound admitted ▸ first
      have native : source.member first = some converted :=
        (source.member_eq_some first converted).mpr ⟨admitted, rfl⟩
      obtain ⟨shifted, nextRead, moved⟩ := member_replays source target converts change compared
        (terminal_code_along change (ambient A kan)) native
      obtain ⟨nextAdmitted, exactMember⟩ := (target.member_eq_some next shifted).mp nextRead
      refine ⟨nextAdmitted, ?_⟩
      let acceptedTarget : MemberAt (MemberInput.typeCode (ambient A kan) Δ) := target.sound nextAdmitted ▸ next
      change (projection kan Δ).apply (acceptedTarget.term.name.apply sample) = cube
      have sampling := congrArg (fun named => (projection kan Δ).apply (named.term.name.apply sample)) exactMember
      exact sampling.symm.trans ((member_projection_along change kan converted shifted moved sample).trans oldObservation)
    | code | line => cases observed

end OperandObservation
end Naming

section Callback

variable
  (indices : ∀ operation : signature.lower.Operation, Option (ResultArrow X (signature.lower.head operation).sort))

set_option hygiene false in
local notation "OldEnvironment" => withFiniteResults registry source full layouts indices
set_option hygiene false in
local notation "NextEnvironment" => withFiniteResults registry target full layouts indices

/-- A result chart compares each selected pair of ordinary or
    indexed emissions at the one checked operation and output cube. -/
def OutputReplayAt {Γ Δ : Context.{m}} (change : Map Δ Γ) : Prop :=
  ∀ {oldCall : Kernel.Call (Synthesized Γ)} {nextCall : Kernel.Call (Synthesized Δ)}
    (old : Accepted registry source layouts Γ oldCall) (next : Accepted registry target layouts Δ nextCall),
    next.operation = old.operation → HEq (rows.output next.row) (rows.output old.row) →
    CoreChart change (emit registry source layouts indices old) (emit registry target layouts indices next)

def OutputReplay : Prop :=
  ∀ {Γ Δ : Context.{m}} (change : Map Δ Γ), OutputReplayAt registry source target layouts indices change

/-- The ordinary or indexed naming law is required only at the
selected map used by the actual finite call. -/
theorem OutputReplayAt.of_result_names {Γ Δ : Context.{m}} (change : Map Δ Γ)
    (ordinary : ∀ op : signature.lower.Operation,
      indices op = none → ResultNameChart change (source.result Γ op) (target.result Δ op))
    (indexed : ∀ op : signature.lower.Operation, (indices op).isSome →
      (target.result Δ op).parameterMap = change.thenMap (source.result Γ op).parameterMap) :
    OutputReplayAt registry source target layouts indices change := by
  intro oldCall nextCall old next operation output
  rcases next with ⟨op, address, size, tuple, typed, guards, row, rowMatches⟩
  change op = old.operation at operation
  subst op
  let accepted : Accepted registry target layouts Δ nextCall := ⟨old.operation, address, size, tuple, typed, guards, row, rowMatches⟩
  have sameCube : rows.output row = rows.output old.row := eq_of_heq output
  cases mode : indices old.operation with
  | none =>
    rw [SignatureFiniteIndexedResults.emit_ordinary registry source layouts indices old mode,
      SignatureFiniteIndexedResults.emit_ordinary registry target layouts indices accepted mode]
    change CoreChart change ((source.result Γ old.operation).read (rows.output old.row))
      ((target.result Δ old.operation).read (rows.output row))
    rw [sameCube]
    exact (ordinary old.operation mode).read change _
  | some chosen =>
    rw [SignatureFiniteIndexedResults.emit_indexed registry source layouts indices old mode,
      SignatureFiniteIndexedResults.emit_indexed registry target layouts indices accepted mode]
    let oldName := (source.result Γ old.operation).parameterMap
    let nextName := (target.result Δ old.operation).parameterMap
    let oldValue := oldName.thenMap (nameMap (rows.output old.row))
    let nextValue := nextName.thenMap (nameMap (rows.output row))
    have nameEq : nextValue = change.thenMap oldValue :=
      (congrArg (fun map => nextName.thenMap (nameMap map)) sameCube).trans
        (congrArg (fun map => map.thenMap (nameMap (rows.output old.row)))
          (indexed old.operation (Option.isSome_of_eq_some mode)))
    exact .member (indexedName_chart chosen.kan change oldValue nextValue nameEq)

theorem OutputReplay.of_result_names
    (ordinary : ∀ {Γ Δ : Context.{m}} (change : Map Δ Γ) (op : signature.lower.Operation),
      indices op = none → ResultNameChart change (source.result Γ op) (target.result Δ op))
    (indexed : ∀ {Γ Δ : Context.{m}} (change : Map Δ Γ) (op : signature.lower.Operation),
      (indices op).isSome →
      (target.result Δ op).parameterMap = change.thenMap (source.result Γ op).parameterMap) :
    OutputReplay registry source target layouts indices :=
  fun change => OutputReplayAt.of_result_names registry source target layouts indices change (ordinary change) (indexed change)

/-- Replay the actual finite constructor callback at one context map,
with the same resolved tape and finite layout. -/
theorem constructor_replay_at {Γ Δ : Context.{m}} (change : Map Δ Γ)
    (inputs : OperandReplayAt source target change)
    (outputs : OutputReplayAt registry source target layouts indices change)
    (head : Nat) (labels : List Nat) {count : Nat}
    (first : Fin count → Synthesized Γ) (shifted : Fin count → Synthesized Δ)
    (charts : ∀ ordinal, CoreChart change (first ordinal) (shifted ordinal)) :
    ReadAgrees (CoreChart change)
      ((OldEnvironment).localCompiler.constructor Γ ⟨head, labels, count, first⟩)
      ((NextEnvironment).localCompiler.constructor Δ ⟨head, labels, count, shifted⟩) := by
  intro result found
  obtain ⟨old, _, rfl⟩ := (constructor_eq_some_iff registry source full layouts indices _ _).mp found
  obtain ⟨next, checked, operation, _, output⟩ :=
    kernel_recheck_at registry source target full layouts change head labels first shifted old inputs charts
  refine ⟨_, (constructor_eq_some_iff registry target full layouts indices _ _).mpr ⟨next, checked, rfl⟩, ?_⟩
  exact outputs old next operation output

/-- A global replay family provides the local premises at any
selected context map. -/
theorem constructor_replay (inputs : OperandNaturality source target CoreChart)
    (outputs : OutputReplay registry source target layouts indices)
    {Γ Δ : Context.{m}} (change : Map Δ Γ)
    (head : Nat) (labels : List Nat) {count : Nat}
    (first : Fin count → Synthesized Γ) (shifted : Fin count → Synthesized Δ)
    (charts : ∀ ordinal, CoreChart change (first ordinal) (shifted ordinal)) :
    ReadAgrees (CoreChart change)
      ((OldEnvironment).localCompiler.constructor Γ ⟨head, labels, count, first⟩)
      ((NextEnvironment).localCompiler.constructor Δ ⟨head, labels, count, shifted⟩) :=
  constructor_replay_at registry source target full layouts indices change
    (fun related observed => inputs related observed) (outputs change) head labels first shifted charts


end Callback

section Represented

open SignatureUnifiedSurface (LocalCompiler)

variable (oldConfig newConfig : Configuration signature X) (oldCompiler newCompiler : LocalCompiler.{m})
  (conversions : ConversionReplay oldCompiler.identity newCompiler.identity)
  (sortCharts : ∀ sort, oldConfig.chart sort = newConfig.chart sort)
  (samples : ∀ {Γ Δ : Context.{m}} (change : Map Δ Γ) (sort : J.Obj) {degree : Nat}
    {old : Γ.At degree}, oldConfig.point Γ sort degree = some old →
      ∃ next, newConfig.point Δ sort degree = some next ∧ change.apply next = old)

set_option hygiene false in
local notation "OldModel" => environment rows oldConfig oldCompiler full
set_option hygiene false in
local notation "NextModel" => environment rows newConfig newCompiler full

include conversions sortCharts samples in
/-- The actual represented operand host gives the naturality needed
    by the finite kernel from its selected point and sort chart. -/
theorem operandReplay_of_configuration : OperandNaturality (OldModel) (NextModel) CoreChart := by
  intro Γ Δ change first next sort degree cube related observed
  obtain ⟨oldPoint, pointRead, value⟩ := observed
  obtain ⟨nextPoint, newRead, pointEq⟩ := samples change sort pointRead
  refine ⟨nextPoint, newRead, ?_⟩
  change (newConfig.chart sort).Observes newCompiler.identity nextPoint next cube
  rw [← sortCharts sort]
  exact chart_observes_along oldCompiler.identity newCompiler.identity conversions change (oldConfig.chart sort)
    related nextPoint cube (pointEq.symm ▸ value)

include sortCharts in
theorem resultNames_of_configuration_at {Γ Δ : Context.{m}} (change : Map Δ Γ)
    (parameterNames : ∀ op : signature.lower.Operation,
      newConfig.parameters Δ op = change.thenMap (oldConfig.parameters Γ op))
    (op : signature.lower.Operation) :
    ResultNameChart change ((OldModel).result Γ op) ((NextModel).result Δ op) := by
  change ResultNameChart change ((oldConfig.chart _).resultName (oldConfig.parameters Γ op))
    ((newConfig.chart _).resultName (newConfig.parameters Δ op))
  rw [← sortCharts]
  cases oldConfig.chart (signature.lower.head op).sort with
  | code encode faithful => exact .code encode (parameterNames op)
  | member kan => exact .member _ _ (parameterNames op)

variable (parameterNames : ∀ {Γ Δ : Context.{m}} (change : Map Δ Γ) (op : signature.lower.Operation),
  newConfig.parameters Δ op = change.thenMap (oldConfig.parameters Γ op))

include sortCharts parameterNames in
theorem resultNames_of_configuration {Γ Δ : Context.{m}} (change : Map Δ Γ)
    (op : signature.lower.Operation) :
    ResultNameChart change ((OldModel).result Γ op) ((NextModel).result Δ op) :=
  resultNames_of_configuration_at full oldConfig newConfig oldCompiler newCompiler sortCharts change (parameterNames change) op

variable (indices : ∀ operation : signature.lower.Operation, Option (ResultArrow X (signature.lower.head operation).sort))

include conversions sortCharts samples parameterNames in
/-- The real finite callback of two represented native hosts
    preserves its output chart at every checked Fin table. -/
theorem constructor_replay_of_configuration {Γ Δ : Context.{m}} (change : Map Δ Γ)
    (head : Nat) (labels : List Nat) {count : Nat}
    (first : Fin count → Synthesized Γ) (shifted : Fin count → Synthesized Δ)
    (charts : ∀ ordinal, CoreChart change (first ordinal) (shifted ordinal)) :
    ReadAgrees (CoreChart change)
      ((withFiniteResults registry (OldModel) full layouts indices).localCompiler.constructor Γ ⟨head, labels, count, first⟩)
      ((withFiniteResults registry (NextModel) full layouts indices).localCompiler.constructor Δ ⟨head, labels, count, shifted⟩) := by
  apply constructor_replay registry (OldModel) (NextModel) full layouts indices
  · exact operandReplay_of_configuration full oldConfig newConfig oldCompiler newCompiler conversions sortCharts samples
  · apply OutputReplay.of_result_names
    · intro Γ Δ change op _
      exact resultNames_of_configuration full oldConfig newConfig oldCompiler newCompiler sortCharts parameterNames change op
    · intro Γ Δ change op _
      have sourceName : ((OldModel).result Γ op).parameterMap = oldConfig.parameters Γ op := by
        change ((oldConfig.chart _).resultName (oldConfig.parameters Γ op)).parameterMap = _
        cases oldConfig.chart (signature.lower.head op).sort <;> rfl
      have newName : ((NextModel).result Δ op).parameterMap = newConfig.parameters Δ op := by
        change ((newConfig.chart _).resultName (newConfig.parameters Δ op)).parameterMap = _
        cases newConfig.chart (signature.lower.head op).sort <;> rfl
      exact newName.trans ((parameterNames change op).trans (congrArg change.thenMap sourceName).symm)
  · exact charts

end Represented

section SharedConfiguration

open SignatureUnifiedSurface (LocalCompiler)
open SignatureFormedNativeCallReplay (SamplesAlong ResultParametersAlong configured_operands_at configured_parameters_at)

variable (config : Configuration signature X) (compiler : LocalCompiler.{m})
  (indices : ∀ operation : signature.lower.Operation, Option (ResultArrow X (signature.lower.head operation).sort))

set_option hygiene false in
local notation "Model" => environment rows config compiler full
set_option hygiene false in
local notation "Finite" => withFiniteResults registry (Model) full layouts indices

/-- A represented configuration replays its actual finite callback
using precisely the samples and result parameters at this map. -/
theorem constructor_replay_of_shared_configuration_at
    (converts : ConversionReplay compiler.identity compiler.identity)
    {Γ Δ : Context.{m}} (change : Map Δ Γ) (samples : SamplesAlong config change)
    (parameters : ResultParametersAlong config change)
    (head : Nat) (labels : List Nat) {count : Nat}
    (first : Fin count → Synthesized Γ) (shifted : Fin count → Synthesized Δ)
    (charts : ∀ ordinal, CoreChart change (first ordinal) (shifted ordinal)) :
    ReadAgrees (CoreChart change)
      ((Finite).localCompiler.constructor Γ ⟨head, labels, count, first⟩)
      ((Finite).localCompiler.constructor Δ ⟨head, labels, count, shifted⟩) := by
  have operands : OperandReplayAt (Model) (Model) change :=
    configured_operands_at rows config compiler full converts samples
  have outputs : OutputReplayAt registry (Model) (Model) layouts indices change :=
    OutputReplayAt.of_result_names registry (Model) (Model) layouts indices change
      (fun op _ => resultNames_of_configuration_at full config config compiler compiler (fun _ => rfl) change parameters op)
      (fun op _ => configured_parameters_at rows config compiler full parameters op)
  exact constructor_replay_at registry (Model) (Model) full layouts indices change operands outputs head labels first shifted charts

end SharedConfiguration

end

end NatCubical.Glue.Sections.SignatureFormedFiniteCallReplay
