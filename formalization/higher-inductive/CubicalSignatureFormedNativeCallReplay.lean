import CubicalSignatureNativeCallReplay
import CubicalSignatureFormedValueReplay
import CubicalSignatureMemberConversionReplay
import CubicalSignatureRecursiveIndexedResults
import CubicalSignatureKaposiKovacsDisplayedPathOverChange

namespace NatCubical.Glue.Sections.SignatureFormedNativeCallReplay

open PrincipalMatching PrincipalMatching.DecodedConstructors
open LedgerIteration
open InfinitaryOperands (Slot)
open SignatureIdentityCompiler (Context)
open SignatureSurface (Host MemberAt Term Synthesized)
open SignatureComputationScopes (State)
open SignatureComputationScopeReindex (ScopeMap)
open SignatureCompleteTerms (Raw OutputReader Supplier ordinaryOutput)
open SignatureConstructorObservation (Chart Configuration)
open SignatureFormedValueReplay (CoreChart ValueChart)
open SignatureLexicalChartReindex (MemberChart observeMember)
open SignatureLexicalRecheckAssembly (ReadAgrees)
open SignatureLexicalTypeClosure (Value)
open SignatureMemberConversionReplay (ConversionReplay member_replays)
open SignatureNativeCallReplay (OperandNaturality OutputNaturality call_of_complete)
open SignatureNestedInfinitary (Resolved Attempts NodeCertificate checkedInput)
open SignatureUnifiedSurface (InfinitaryEnvironment LocalCompiler ResultName)
open ConstructorIdentityIntegration
open SignatureKaposiKovacsDisplayedPathOverChange (ambient_universal classify_decoded)

universe m u

noncomputable section

section Terminal

variable {Γ Δ : Context.{u}} (ambient : Fibrant.{0,u} Russell.terminalContext)

private theorem terminal_reindex (change : Map Δ Γ) :
    (ambient.reindex (MemberInput.terminalMap Γ)).reindex change = ambient.reindex (MemberInput.terminalMap Δ) :=
  ambient.reindex_compose (MemberInput.terminalMap Γ) change

theorem terminal_code_along (change : Map Δ Γ) :
    MemberInput.typeCode ambient Δ = change.thenMap (MemberInput.typeCode ambient Γ) :=
  (congrArg Fibrant.classify (terminal_reindex ambient change)).symm.trans
    (StrictSmallDisplayedPaths.classify_change (ambient.reindex (MemberInput.terminalMap Γ)) change)

private theorem terminal_observe (Γ : Context.{u}) :
    (MemberInput.realized (Γ := Γ) ambient).value.thenMap (Russell.classifyTotal ambient).value =
      (Russell.decoded.reindexFamilyMap (MemberInput.typeCode ambient Γ)).value :=
  (ambient_universal ambient (Russell.decodeFibrant (MemberInput.typeCode ambient Γ))
    (MemberInput.terminalMap Γ) (Russell.decodeFibrant_classify (ambient.reindex (MemberInput.terminalMap Γ))).symm).trans
    (classify_decoded (MemberInput.typeCode ambient Γ))

private def terminalMember (name : Map Γ ambient.family.total) : MemberAt (MemberInput.typeCode ambient Γ) :=
  ⟨Term.named (MemberInput.memberTerm ambient name), MemberInput.memberTerm_at ambient name⟩

theorem observe_terminalMember (name : Map Γ ambient.family.total) :
    observeMember (terminalMember ambient name) = name.thenMap (Russell.classifyTotal ambient).value := by
  apply Map.equal_of_apply_eq
  intro d point
  let entry := (MemberInput.memberTerm ambient name).apply point
  exact (congrArg (fun map => map.apply entry) (terminal_observe ambient Γ)).symm.trans
    (congrArg (Russell.classifyTotal ambient).value.apply (MemberInput.memberTerm_reads ambient name point))

/-- A transported pair of actual, converted terminal members has the
same observed carrier value at a corresponding sample. -/
theorem terminal_member_at (change : Map Δ Γ) {first : MemberAt (MemberInput.typeCode ambient Γ)}
    {next : MemberAt (MemberInput.typeCode ambient Δ)} (chart : MemberChart change first next)
    {d : Nat} (point : Δ.At d) :
    (MemberInput.realized ambient).value.apply (next.term.name.apply point) =
      (MemberInput.realized ambient).value.apply (first.term.name.apply (change.apply point)) := by
  let oldValue := first.term.name.apply (change.apply point)
  let newValue := next.term.name.apply point
  apply (Russell.classifyLift ambient).ext (Unit.ext _ _)
  exact (congrArg (fun map => map.apply newValue) (terminal_observe ambient Δ)).trans
    ((congrArg (fun map => map.apply point) chart.observed).trans
      (congrArg (fun map => map.apply oldValue) (terminal_observe ambient Γ)).symm)

end Terminal

section Result

variable {Γ Δ : Context.{u}} {A : Presheaf.{m}} {d : Nat} (change : Map Δ Γ)
  {first : Map Γ (representable d)} {next : Map Δ (representable d)}
  (parameters : next = change.thenMap first)

include parameters in
theorem code_result_along (interpret : Map A russellUniverse.{u}) (value : A.At d) :
    CoreChart change ((ResultName.code first interpret).read value) ((ResultName.code next interpret).read value) :=
  .code (congrArg (fun map => map.thenMap ((nameMap value).thenMap interpret)) parameters)

include parameters in
theorem member_result_along (ambient : Fibrant.{0,u} Russell.terminalContext)
    (interpret : Map A ambient.family.total) (value : A.At d) :
    CoreChart change ((ResultName.member first ambient interpret).read value) ((ResultName.member next ambient interpret).read value) := by
  refine .member ⟨terminal_code_along ambient change, ?_⟩
  change observeMember (terminalMember ambient (next.thenMap ((nameMap value).thenMap interpret))) =
    change.thenMap (observeMember (terminalMember ambient (first.thenMap ((nameMap value).thenMap interpret))))
  rw [observe_terminalMember, observe_terminalMember]
  exact congrArg (fun map => (map.thenMap ((nameMap value).thenMap interpret)).thenMap (Russell.classifyTotal ambient).value) parameters

end Result

section Observations

open SignatureInferredResultRealization (ambient code unpack)

variable {Γ Δ : Context.{m}} {A : Presheaf.{m}} (source target : Host.{m})
  (converts : ConversionReplay source target) (chart : Chart A) (change : Map Δ Γ)
  {first : Synthesized Γ} {next : Synthesized Δ} {d : Nat}
  {oldPoint : Γ.At d} {newPoint : Δ.At d} {value : A.At d}

include converts in
/-- A strict native chart observes the same requested carrier cube
at two aligned samples. Member conversion is rerun on the target. -/
theorem chart_observes_along (points : change.apply newPoint = oldPoint)
    (related : CoreChart change first next) (observed : chart.Observes source oldPoint first value) :
    chart.Observes target newPoint next value := by
  cases chart with
  | code encode _ =>
    cases related with
    | @code first next name =>
      change encode.apply value = first.name.apply oldPoint at observed
      exact observed.trans
        ((congrArg first.name.apply points).symm.trans (congrArg (fun map => map.apply newPoint) name).symm)
    | member | line => cases observed
  | member kan =>
    cases related with
    | @member firstCode nextCode first next members =>
      obtain ⟨permitted, valueAt⟩ := observed
      let before : MemberAt (code kan Γ) := source.sound permitted ▸ first
      have beforeRead : source.member first = some before := (source.member_eq_some first before).mpr ⟨permitted, rfl⟩
      obtain ⟨after, afterRead, converted⟩ := member_replays source target converts change members
        (terminal_code_along (ambient A kan) change) beforeRead
      obtain ⟨admitted, rfl⟩ := (target.member_eq_some next after).mp afterRead
      refine ⟨admitted, ?_⟩
      exact (congrArg (unpack A).apply (terminal_member_at (ambient A kan) change converted newPoint)).trans
        ((congrArg (fun point =>
          (SignatureInferredResultRealization.projection kan Γ).apply (before.term.name.apply point)) points).trans valueAt)
    | code | line => cases observed

end Observations

section AtScope

variable {J : SortCategory.{m,m}} {signature : InterleavedSignature J}
  {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  (environment : InfinitaryEnvironment.{m,u} domains rows) (full : FullTarget rows (domains.templates C))
  {Γ Δ : Context.{u}} (change : Map Δ Γ)

def OperandsAt : Prop :=
  ∀ {first : Synthesized Γ} {next : Synthesized Δ} {sort : J.Obj} {degree : Nat} {value : (Y.carrier sort).At degree},
    CoreChart change first next → (environment.host Γ).operand first value → (environment.host Δ).operand next value

def OutputsAt (reader : OutputReader environment Value) : Prop :=
  ∀ {operation : signature.lower.Operation} {first : Attempts Γ operation} {next : Attempts Δ operation}
    (checked : NodeCertificate environment first) (shifted : NodeCertificate environment next),
    rows.output (shifted.row full).val = rows.output (checked.row full).val →
    ReadAgrees (ValueChart change) (reader checked) (reader shifted)

variable (external : SignatureExternalProducts.Host.{u})

set_option hygiene false in
local notation "Ordinary" =>
  ordinaryOutput environment full (SignatureCompleteSignature.termAdapter environment.localCompiler.identity external)

theorem ordinaryOutput_at
    (named : ∀ (op : signature.lower.Operation) (cube : (Y.carrier (signature.lower.head op).sort).At (signature.lower.head op).cube),
      CoreChart change ((environment.result Γ op).read cube) ((environment.result Δ op).read cube)) :
    OutputsAt environment full change (Ordinary) := by
  intro op first next checked shifted equal value found
  have exactValue : value = .core (checked.result full) := (Option.some.inj found).symm
  subst value
  refine ⟨.core (shifted.result full), rfl, .core ?_⟩
  unfold NodeCertificate.result
  rw [equal]
  exact named op (rows.output (checked.row full).val)

end AtScope

section Indexed

open SignatureDependentResultRealization (ambient code code_base_change name pack pack_unpack projection pullback read_name)

variable {A B : Presheaf.{m}} {over : Map A B} (kan : Kan Cofibrations.original over)
  {Γ Δ : Context.{m}}

private theorem observe_indexed_name (member : Map Γ A) :
    observeMember (name kan (member.thenMap over) member rfl) =
      (member.thenMap (pack over)).thenMap (Russell.classifyTotal (ambient over kan)).value := by
  let index := member.thenMap over
  let family := ambient over kan
  let decoded := Russell.decodeFibrant (code kan index)
  let equal : family.reindex index = decoded := (Russell.decodeFibrant_classify (pullback kan index)).symm
  let realize := family.family.realizedMap index (congrArg Fibrant.family equal)
  have universal := (ambient_universal family decoded index equal).trans (classify_decoded (code kan index))
  apply Map.equal_of_apply_eq
  intro d sample
  let named := (name kan index member rfl).term.name.apply sample
  have packed : (pack over).apply ((projection kan index).value.apply named) = realize.value.apply named :=
    pack_unpack over (realize.value.apply named)
  have selected : (projection kan index).value.apply named = member.apply sample :=
    congrArg (fun read => read.apply sample) (read_name kan index member rfl)
  exact (congrArg (fun map => map.apply named) universal).symm.trans
    (congrArg (Russell.classifyTotal family).value.apply (packed.symm.trans (congrArg (pack over).apply selected)))

/-- Selecting the same structural result arrow transports the full
indexed member and the index determined by its observed carrier value. -/
theorem indexed_member_along (change : Map Δ Γ) (first : Map Γ A) (next : Map Δ A)
    (named : next = change.thenMap first) :
    MemberChart change (name kan (first.thenMap over) first rfl) (name kan (next.thenMap over) next rfl) := by
  constructor
  · exact (congrArg (fun member => code kan (member.thenMap over)) named).trans
      (code_base_change kan (first.thenMap over) change).symm
  · rw [observe_indexed_name, observe_indexed_name]
    exact congrArg (fun member => (member.thenMap (pack over)).thenMap (Russell.classifyTotal (ambient over kan)).value) named

end Indexed

section Catalogue

open SignatureFiniteIndexedResults (ResultArrow)
open SignatureInfinitaryIndexedResults (indexedName)
open SignatureRecursiveIndexedResults (indexedOrOrdinary output_ordinary output_indexed)

variable {J : SortCategory.{m,m}} {signature : InterleavedSignature J}
  {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  (environment : InfinitaryEnvironment.{m,m} domains rows) (full : FullTarget rows (domains.templates C))
  {Γ Δ : Context.{m}} (change : Map Δ Γ)

theorem indexedName_along (op : signature.lower.Operation)
    (first next : rows.Row op) (selection : ResultArrow Y (signature.lower.head op).sort)
    (parameter : (environment.result Δ op).parameterMap = change.thenMap (environment.result Γ op).parameterMap)
    (cube : rows.output next = rows.output first) :
    CoreChart change (indexedName environment Γ op first selection) (indexedName environment Δ op next selection) := by
  let old := (environment.result Γ op).parameterMap.thenMap (nameMap (rows.output first))
  let shifted := (environment.result Δ op).parameterMap.thenMap (nameMap (rows.output next))
  have names : shifted = change.thenMap old := by
    unfold shifted
    rw [cube]
    exact congrArg (fun map => map.thenMap (nameMap (rows.output first))) parameter
  exact .member (indexed_member_along selection.kan change old shifted names)

variable (external : SignatureExternalProducts.Host.{m})
  (indices : ∀ op : signature.lower.Operation, Option (ResultArrow Y (signature.lower.head op).sort))

set_option hygiene false in
local notation "Adapter" => SignatureCompleteSignature.termAdapter environment.localCompiler.identity external

/-- Replay the actual recursive naming policy. At a registered result
arrow it uses that very indexed chart. A declined catalogue entry
keeps the ordinary result policy. -/
theorem indexedOrOrdinary_at
    (ordinary : OutputsAt environment full change (ordinaryOutput environment full Adapter))
    (parameters : ∀ op : signature.lower.Operation,
      (environment.result Δ op).parameterMap = change.thenMap (environment.result Γ op).parameterMap) :
    OutputsAt environment full change (indexedOrOrdinary environment indices full Adapter) := by
  intro op first next checked shifted cube value found
  change indexedOrOrdinary environment indices full Adapter checked = some value at found
  change ∃ moved, indexedOrOrdinary environment indices full Adapter shifted = some moved ∧ ValueChart change value moved
  cases chosen : indices op with
  | none =>
    rw [output_ordinary environment indices full Adapter checked chosen] at found
    obtain ⟨result, replayed, related⟩ := ordinary checked shifted cube value found
    exact ⟨result, (output_ordinary environment indices full Adapter shifted chosen).trans replayed, related⟩
  | some selection =>
    rw [output_indexed environment indices full Adapter checked chosen] at found
    cases (Option.some.inj found).symm
    exact ⟨_, output_indexed environment indices full Adapter shifted chosen,
      .core (indexedName_along environment change op (checked.row full).val (shifted.row full).val
        selection (parameters op) cube)⟩

theorem indexedOrOrdinary_natural
    (ordinary : OutputNaturality environment environment full ValueChart
      (ordinaryOutput environment full Adapter) (ordinaryOutput environment full Adapter))
    (parameters : ∀ {Γ Δ : Context.{m}} (change : Map Δ Γ) (op : signature.lower.Operation),
      (environment.result Δ op).parameterMap = change.thenMap (environment.result Γ op).parameterMap) :
    OutputNaturality environment environment full ValueChart
      (indexedOrOrdinary environment indices full Adapter) (indexedOrOrdinary environment indices full Adapter) :=
  fun change => indexedOrOrdinary_at environment full change external indices (ordinary change) (parameters change)

end Catalogue

section Configured

variable {J : SortCategory.{m,m}} {signature : InterleavedSignature J}
  {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  (rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y)
  (config : Configuration signature Y) (compiler : LocalCompiler.{m})
  (full : FullTarget rows (domains.templates C))

set_option hygiene false in
local notation "Environment" => SignatureConstructorObservation.environment rows config compiler full

/-- Only samples actually admitted by the old host have to move
along the particular contextual map being replayed. -/
def SamplesAlong {Γ Δ : Context.{m}} (change : Map Δ Γ) : Prop :=
  ∀ i d {point : Γ.At d}, config.point Γ i d = some point →
    ∃ moved, config.point Δ i d = some moved ∧ change.apply moved = point

def ResultParametersAlong {Γ Δ : Context.{m}} (change : Map Δ Γ) : Prop :=
  ∀ (op : signature.lower.Operation), config.parameters Δ op = change.thenMap (config.parameters Γ op)

theorem configured_operands_at (converts : ConversionReplay compiler.identity compiler.identity)
    {Γ Δ : Context.{m}} {change : Map Δ Γ} (samples : SamplesAlong config change) :
    OperandsAt (Environment) change := by
  intro first next i d value related observed
  obtain ⟨point, known, reading⟩ := observed
  obtain ⟨moved, selected, names⟩ := samples i d known
  exact ⟨moved, selected, chart_observes_along compiler.identity compiler.identity converts (config.chart i) change names related reading⟩

theorem configured_operands (converts : ConversionReplay compiler.identity compiler.identity)
    (samples : ∀ {Γ Δ : Context.{m}} (change : Map Δ Γ), SamplesAlong config change) :
    OperandNaturality (Environment) (Environment) CoreChart :=
  fun {_ _ change} => configured_operands_at rows config compiler full converts (samples change)

variable (external : SignatureExternalProducts.Host.{m})

set_option hygiene false in
local notation "Ordinary" =>
  ordinaryOutput (Environment) full (SignatureCompleteSignature.termAdapter compiler.identity external)

theorem configured_ordinaryOutput_at {Γ Δ : Context.{m}} {change : Map Δ Γ}
    (parameters : ResultParametersAlong config change) :
    OutputsAt (Environment) full change (Ordinary) := by
  apply ordinaryOutput_at (Environment) full change external
  intro op value
  let first := config.parameters Γ op
  let next := config.parameters Δ op
  have equal : next = change.thenMap first := parameters op
  change CoreChart change (((config.chart _).resultName first).read value) (((config.chart _).resultName next).read value)
  cases config.chart (signature.lower.head op).sort with
  | code interpret _ => exact code_result_along change equal interpret value
  | member kan =>
    exact member_result_along change equal (SignatureInferredResultRealization.ambient _ kan)
      (SignatureInferredResultRealization.pack _) value

theorem configured_ordinaryOutput
    (parameters : ∀ {Γ Δ : Context.{m}} (change : Map Δ Γ), ResultParametersAlong config change) :
    OutputNaturality (Environment) (Environment) full ValueChart (Ordinary) (Ordinary) :=
  fun change => configured_ordinaryOutput_at rows config compiler full external (parameters change)

theorem configured_parameters_at {Γ Δ : Context.{m}} {change : Map Δ Γ}
    (parameters : ResultParametersAlong config change) (op : signature.lower.Operation) :
    ((Environment).result Δ op).parameterMap = change.thenMap ((Environment).result Γ op).parameterMap := by
  change ((config.chart _).resultName (config.parameters Δ op)).parameterMap =
    change.thenMap (((config.chart _).resultName (config.parameters Γ op)).parameterMap)
  cases config.chart (signature.lower.head op).sort <;> exact parameters op

end Configured

section Call

variable {J : SortCategory.{m,m}} {signature : InterleavedSignature J}
  {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  (environment : InfinitaryEnvironment.{m,u} domains rows) (full : FullTarget rows (domains.templates C))
  (registry : HeadResolution.Registry signature) (supplier : Supplier registry environment Value)
  (output : OutputReader environment Value)

/-- The actual arbitrary-slot host clause, with real supplier
completeness and the two native observation laws. -/
theorem call (complete : supplier.Complete)
    (operands : OperandNaturality environment environment CoreChart)
    (outputs : OutputNaturality environment environment full ValueChart output output)
    {before after : State.{u} Value} (scope : ScopeMap ValueChart before after)
    {head labels} (resolved : Resolved registry head labels) (written : Slot resolved.val → Raw registry)
    (first : Attempts before.context resolved.val) (next : Attempts after.context resolved.val)
    (children : ∀ slot, ReadAgrees (CoreChart scope.change) (first slot) (next slot)) :
    ReadAgrees (ValueChart scope.change)
      ((supplier.node before.context before.locals head labels resolved written first).bind output)
      ((supplier.node after.context after.locals head labels resolved written next).bind output) :=
  call_of_complete environment environment full CoreChart registry supplier ValueChart output output
    supplier complete operands outputs scope resolved written first next children

/-- The same actual call also replays with observations restricted
to its reached scope map. Its inferred operand tuple and guards are
those checked by the original supplier. -/
theorem call_at (complete : supplier.Complete)
    {before after : State.{u} Value} (scope : ScopeMap ValueChart before after)
    (operands : OperandsAt environment scope.change)
    (outputs : OutputsAt environment full scope.change output)
    {head labels} (resolved : Resolved registry head labels) (written : Slot resolved.val → Raw registry)
    (first : Attempts before.context resolved.val) (next : Attempts after.context resolved.val)
    (children : ∀ slot, ReadAgrees (CoreChart scope.change) (first slot) (next slot)) :
    ReadAgrees (ValueChart scope.change)
      ((supplier.node before.context before.locals head labels resolved written first).bind output)
      ((supplier.node after.context after.locals head labels resolved written next).bind output) := by
  intro value found
  obtain ⟨accepted, _, prior⟩ := Option.bind_eq_some_iff.mp found
  have reads (slot : Slot resolved.val) : checkedInput environment next slot = some (accepted.inputs slot) := by
    obtain ⟨source, checked, observed⟩ := accepted.typed slot
    obtain ⟨target, selected, related⟩ := children slot source checked
    exact Option.bind_eq_some_iff.mpr ⟨target, selected, ((environment.host after.context).read_exact _ _).mpr
      (operands related observed)⟩
  let each := fun slot => Option.isSome_of_eq_some (reads slot)
  have same := (InfinitaryOperands.Pointwise.collect_iff _ each accepted.inputs).mpr reads
  let witness : NodeCertificate environment next := ⟨each, same.symm ▸ accepted.guards⟩
  obtain ⟨checked, selected⟩ := Option.isSome_iff_exists.mp
    (complete after.context after.locals head labels resolved written next ⟨witness⟩)
  have cube := (SignatureNativeCallReplay.certificate_observes environment environment full first next accepted checked reads).2
  obtain ⟨shifted, replayed, related⟩ := outputs accepted checked cube value prior
  exact ⟨shifted, Option.bind_eq_some_iff.mpr ⟨checked, selected, replayed⟩, related⟩

end Call

section CatalogueCall

open SignatureFiniteIndexedResults (ResultArrow)
open SignatureRecursiveIndexedResults (indexedOrOrdinary)

variable {J : SortCategory.{m,m}} {signature : InterleavedSignature J}
  {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  (rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y)
  (config : Configuration signature Y) (compiler : LocalCompiler.{m})
  (full : FullTarget rows (domains.templates C)) (registry : HeadResolution.Registry signature)
  (external : SignatureExternalProducts.Host.{m})
  (indices : ∀ op : signature.lower.Operation, Option (ResultArrow Y (signature.lower.head op).sort))

set_option hygiene false in
local notation "Configured" => SignatureConstructorObservation.environment rows config compiler full
set_option hygiene false in
local notation "CompleteSupplier" => Supplier.classical (Value := Value) registry (Configured)
set_option hygiene false in
local notation "SelectedReader" => indexedOrOrdinary (Configured) indices full
  (SignatureCompleteSignature.termAdapter compiler.identity external)

/-- Recheck a call in the configured carrier model with its complete
supplier and actual indexed-result catalogue. The conditions concern
the selected native samples and parameters of this reached scope. -/
theorem configured_catalogue_call_at (converts : ConversionReplay compiler.identity compiler.identity)
    {before after : State.{m} Value} (scope : ScopeMap ValueChart before after)
    (samples : SamplesAlong config scope.change) (parameters : ResultParametersAlong config scope.change)
    {head labels} (resolved : Resolved registry head labels) (written : Slot resolved.val → Raw registry)
    (first : Attempts before.context resolved.val) (next : Attempts after.context resolved.val)
    (children : ∀ slot, ReadAgrees (CoreChart scope.change) (first slot) (next slot)) :
    ReadAgrees (ValueChart scope.change)
      (((CompleteSupplier).node before.context before.locals head labels resolved written first).bind (SelectedReader))
      (((CompleteSupplier).node after.context after.locals head labels resolved written next).bind (SelectedReader)) :=
  call_at (Configured) full registry (CompleteSupplier) (SelectedReader)
    (Supplier.classical_complete (Value := Value) registry (Configured)) scope
    (configured_operands_at rows config compiler full converts samples)
    (indexedOrOrdinary_at (Configured) full scope.change external indices
      (configured_ordinaryOutput_at rows config compiler full external parameters)
      (configured_parameters_at rows config compiler full parameters))
    resolved written first next children

end CatalogueCall

end
end NatCubical.Glue.Sections.SignatureFormedNativeCallReplay
