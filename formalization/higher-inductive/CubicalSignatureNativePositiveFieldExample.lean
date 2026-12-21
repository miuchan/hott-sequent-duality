import CubicalSignatureNativeAlgebraExample
import CubicalSignatureNativeRootSections
import CubicalSignatureNativeAlgebraFieldMaps
import CubicalSignatureNativePositiveFieldTraces

namespace NatCubical.Glue.Sections.SignatureNativePositiveFieldExample

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term MemberAt)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsSyntax (Scope RawTerm RawType RawSignature checkSignature)
open SignatureKaposiKovacsBinding (Fields readback)
open SignatureKaposiKovacsDisplayedTelescope (basePrefix)
open SignatureKaposiKovacsLargeGuardedFields (Graph)
open SignatureKaposiKovacsDecodedFields (Decoded)
open SignatureKaposiKovacsTerminalSpines (Section Cursor PositiveInput)
open SignatureNativeBoundaryApplications (Section.abstractPositive)
open SignatureNativeAlgebraFieldMaps (CodeEntry)
open SignatureNativeAlgebraExample (host parameter start afterFirst firstGraph natCode)
open SignatureMixedDependentChoices (OverMap join)
open SignatureLexicalChartReindex (observeMember observe_lift decodedMap_observe member_name_of_observe)

noncomputable section

def domain : Term afterFirst.total russellUniverse.{0} := (CodeEntry.fresh start).code

theorem domainRead : RawTerm.code host afterFirst (.variable 0) = some domain :=
  (CodeEntry.fresh start).read host

def openedScope : Scope.{0} := afterFirst.decoded domain

private def universeValue : Section afterFirst.total (TypeForm.universeType (Γ := start.total)) :=
  Section.fresh (original := start) .universeType

private def forgetCode : Map (TypeForm.universeType (Γ := start.total)).formed.total russellUniverse.{0} :=
  ⟨fun value => value.2, fun _ _ => rfl⟩

def bodyCode : Term openedScope.total russellUniverse.{0} :=
  (universeValue.weaken (Decoded domain).projection).term.follow forgetCode

theorem bodyRead : RawTerm.code host openedScope (.variable 1) = some bodyCode := rfl

theorem body_name : bodyCode.name = (Decoded domain).projection.thenMap domain.name := rfl

abbrev productType : TypeForm afterFirst.total := .inductiveProduct domain (.decoded bodyCode)

def writtenProduct : RawType := .positiveProduct (.variable 0) (.decode (.variable 1))

def written : RawSignature := [.typeUniverse, writtenProduct]

def finish : Scope.{0} := afterFirst.bind productType

theorem productDerives : RawType.Derives host afterFirst writtenProduct productType :=
  .positiveProduct domainRead (.decode bodyRead)

theorem productRead : RawType.elaborate host afterFirst writtenProduct = some productType :=
  (RawType.elaborate_iff host).mpr productDerives

def terminalFields : Fields host finish [] := .empty finish

def productFields : Fields host afterFirst [writtenProduct] :=
  .extend productType productDerives terminalFields

/-- The written signature and its actual checked native formations. -/
def fields : Fields host start written :=
  .extend .universeType (.typeUniverse start) productFields

theorem checks : checkSignature host start written = some finish := fields.checks

private theorem fields_readback {scope : Scope.{0}} {source : RawSignature} (checked : Fields host scope source) :
    readback host scope source = some checked := by
  induction checked with
  | empty => rfl
  | extend formation proof tail ih =>
    have found := (RawType.elaborate_iff host).mpr proof
    rw [readback]
    split
    · rename_i missing
      cases missing.symm.trans found
    · rename_i resolved accepted
      have exact := Option.some.inj (accepted.symm.trans found)
      subst resolved
      rw [ih]
      rfl

theorem readsFields : readback host start written = some fields := fields_readback fields

/-- The checked codomain retains precisely the original argument,
which is a member of the pulled code in its actual native binder. -/
def identityBody : SignatureNativeBoundaryApplications.Section (.decoded bodyCode) :=
  let member : MemberAt bodyCode.name :=
    body_name.symm ▸ SignatureLexical.member (Decoded domain).projection domain.name
      (Map.identityMap (Decoded domain).total) (fun _ => rfl)
  ⟨member.term.name, member.atParameter⟩

def abstraction : SignatureNativeBoundaryApplications.Section productType :=
  identityBody.abstractPositive

def productGraph : Graph productType firstGraph.lift :=
  ⟨firstGraph.lift.thenMap abstraction.name, Map.equal_of_apply_eq fun point => abstraction.over (firstGraph.lift.apply point)⟩

def model : Map parameter finish.total := productGraph.lift

theorem model_product_graph : model.thenMap (Graph.generic productType).value = productGraph.value :=
  productGraph.lift_value

theorem product_variable_reads :
    RawTerm.elaborate host finish (.variable 0) = some (Section.fresh (original := afterFirst) productType).value := rfl

private def terminalChart : OverMap (basePrefix terminalFields) productGraph.lift := ⟨model, rfl⟩

def productChart : OverMap (basePrefix productFields) firstGraph.lift :=
  join (basePrefix terminalFields) productGraph terminalChart

def chosenChart : OverMap (basePrefix fields) (Map.identityMap parameter) :=
  join (basePrefix productFields) firstGraph productChart

theorem chosenChart_model : chosenChart.val = model := rfl

theorem chosenDomain : firstGraph.lift.thenMap domain.name = natCode :=
  CodeEntry.fresh_name firstGraph

def numeral : MemberAt (firstGraph.lift.thenMap domain.name) :=
  chosenDomain.symm ▸ SignatureInferredResultRealization.name PresheafNat.natKan
    (⟨fun _ => 7, fun _ _ => rfl⟩ : Map parameter PresheafNat.naturals)

def functionSection : Section parameter productType :=
  ⟨firstGraph.lift, .named productGraph.value,
    fun point => congrArg (fun map => map.apply point) productGraph.over⟩

/-- Use the checked model's actual function and an independently named
member as the locals of the native application. -/
def actualScope : Scope.{0} :=
  ⟨parameter, parameter, Map.identityMap parameter,
    [.core (.member _ numeral), functionSection.value]⟩

def cursor : Cursor host actualScope productType (.variable 1) :=
  ⟨functionSection, rfl⟩

def actualInput : PositiveInput cursor (.variable 0) :=
  ⟨.core (.member _ numeral), rfl, firstGraph.lift.thenMap domain.name, numeral, rfl, numeral,
    (host.identity.member_eq_some numeral numeral).mpr ⟨rfl, rfl⟩⟩

def appliedSource : RawTerm := .positiveApply (.variable 1) (.variable 0)

theorem native_applies :
    RawTerm.elaborate host actualScope appliedSource = some actualInput.result.value :=
  actualInput.next.read

theorem native_applied_opening :
    actualInput.result.term.name = numeral.term.name.thenMap (SignatureNativeCoherentProduct.opening productGraph).value :=
  (SignatureNativeCoherentProduct.positiveCut_exact actualInput).2

private theorem applied_name :
    actualInput.result.term.name = actualInput.argumentAt.name.thenMap identityBody.name :=
  Map.equal_of_apply_eq fun _ => rfl

def resultMember : MemberAt (actualInput.result.parameter.thenMap bodyCode.name) :=
  SignatureLexical.member actualInput.result.parameter bodyCode.name
    actualInput.result.term.name actualInput.result.over

theorem erased_result :
    actualInput.result.value.eraseCore = some (.member _ resultMember) := rfl

private theorem identity_body_reads :
    identityBody.name.thenMap (Russell.decoded.reindexFamilyMap bodyCode.name).value =
      (Russell.decoded.reindexFamilyMap domain.name).value :=
  observe_lift (Decoded domain).projection domain.name (Map.identityMap (Decoded domain).total) (fun _ => rfl)

private theorem result_code : actualInput.result.parameter.thenMap bodyCode.name = firstGraph.lift.thenMap domain.name := by
  apply Map.equal_of_apply_eq
  intro d point
  exact congrArg domain.name.apply (actualInput.argumentAt_over point)

private theorem result_observed : observeMember resultMember = observeMember numeral := by
  have actual := observe_lift actualInput.result.parameter bodyCode.name actualInput.result.term.name actualInput.result.over
  have projection :=
    congrArg (fun evaluated => evaluated.thenMap (Russell.decoded.reindexFamilyMap bodyCode.name).value) applied_name
  have body := congrArg actualInput.argumentAt.name.thenMap identity_body_reads
  have argument := congrArg numeral.term.name.thenMap (decodedMap_observe firstGraph.lift domain.name)
  exact actual.trans (projection.trans (body.trans argument))

private theorem castObserved {Γ : Context.{0}} {first next : Map Γ russellUniverse.{0}} (same : first = next)
    (member : MemberAt first) :
    observeMember (show MemberAt next from same ▸ member) = observeMember member := by
  cases same
  rfl

/-- The original written positive cut returns the already named input
member in the complete canonical Russell decoder. -/
theorem native_result_is_input :
    (show MemberAt (firstGraph.lift.thenMap domain.name) from result_code ▸ resultMember).term.name =
      numeral.term.name :=
  member_name_of_observe _ _
    ((castObserved result_code resultMember).trans result_observed)

section CubicalModel

open SignatureKaposiKovacsLargeGuardedFields (universeName)
open SignatureNativeAlgebraMaps (UniverseField)
open SignatureAlgebraMapCubes (At constant)
open SignatureNativeFieldAnchors (Anchor Environment)
open SignatureNativeFieldCubes (readMap)
open SignatureNativeCoherentProduct (domainAt DependentMap Preserves)
open SignatureNativeCoherentProductComposition (identityArguments preserves_identity)

set_option hygiene false in
local notation "Id" => Map.identityMap parameter

private def identityAtCode (code : Map parameter russellUniverse.{0}) (rank : Nat) :
    At (source := ⟨parameter, code⟩) (target := ⟨parameter, code⟩) (Id) rank :=
  constant (FamilyMap.identityFamily (Russell.decodeFibrant code).family.projection)

def universeCube (rank : Nat) := identityAtCode (universeName firstGraph) rank

def emptyEnvironment (rank : Nat) : Environment (first := start) (next := start) (Id) (Id) (Id) rank :=
  fun _ => none

def universeStep (rank : Nat) : SignatureNativeFieldCubes.Step (sourceHost := host) (targetHost := host)
    (emptyEnvironment rank) .typeUniverse firstGraph firstGraph :=
  .universe (universeCube rank)

def argumentEnvironment (rank : Nat) := (universeStep rank).nextEnvironment

def argumentAnchor (rank : Nat) : Anchor (first := afterFirst) (next := afterFirst) firstGraph.lift firstGraph.lift (Id) rank 0 :=
  Anchor.fresh (first := start) (next := start) firstGraph firstGraph (universeCube rank)

theorem argumentAnchor_found (rank : Nat) : argumentEnvironment rank 0 = some (argumentAnchor rank) := rfl

private theorem identity_retaged {first next : Map parameter russellUniverse.{0}} (same : first = next) (rank : Nat) :
    (show At (source := ⟨parameter, next⟩) (target := ⟨parameter, next⟩) (Id) rank from
      same ▸ identityAtCode first rank) = identityAtCode next rank := by
  cases same
  rfl

theorem read_identityArgument (rank : Nat) :
    readMap (argumentAnchor rank) domainRead domainRead = identityArguments domain firstGraph.lift rank :=
  identity_retaged (CodeEntry.fresh_name firstGraph).symm rank

private def sameBody {rank : Nat}
    {arguments : At (source := domainAt domain firstGraph.lift) (target := domainAt domain firstGraph.lift) (Id) rank}
    (selected : identityArguments domain firstGraph.lift rank = arguments) :
    DependentMap (sourceBody := bodyCode) (targetBody := bodyCode) arguments :=
  selected ▸ SignatureNativeCoherentProductComposition.identityBody domain bodyCode firstGraph.lift rank

private theorem sameBody_preserves {rank : Nat}
    {arguments : At (source := domainAt domain firstGraph.lift) (target := domainAt domain firstGraph.lift) (Id) rank}
    (selected : identityArguments domain firstGraph.lift rank = arguments) :
    Preserves arguments (sameBody selected) productGraph productGraph := by
  cases selected
  exact preserves_identity productGraph

/-- The actual earlier universe anchor supplies the identity argument
cube and the sampled dependent result map at every exterior rank. -/
def positiveStep (rank : Nat) :
    SignatureNativePositiveFieldStep.Step (sourceHost := host) (targetHost := host)
      (argumentEnvironment rank) 0 (.variable 1) productGraph productGraph where
  anchor := argumentAnchor rank
  found := argumentAnchor_found rank
  sourceDomainRead := domainRead
  targetDomainRead := domainRead
  sourceBodyRead := bodyRead
  targetBodyRead := bodyRead
  bodyMap := sameBody (read_identityArgument rank).symm
  preserves := sameBody_preserves (read_identityArgument rank).symm

theorem positiveStep_checks (rank : Nat) :
    RawType.elaborate host afterFirst writtenProduct = some productType :=
  (positiveStep rank).sourceChecks


section RecursiveTrace

open SignatureNativePositiveFieldTraces (positiveRule positiveCubical positiveComposition)
open SignatureNativeFieldTraceExtension (Step Trace Reader)
open SignatureMixedDependentChoices (split split_join)

private def firstComparison (rank : Nat) :
    Step positiveRule (sourceHost := host) (targetHost := host)
      (emptyEnvironment rank) .typeUniverse firstGraph firstGraph :=
  .native (universeStep rank)

private def productComparison (rank : Nat) :
    Step positiveRule (sourceHost := host) (targetHost := host)
      (argumentEnvironment rank) writtenProduct productGraph productGraph :=
  .additional (.product (positiveStep rank))

/-- The fixture reader admits the supplied morphism only at its exact
graph and environment types. -/
private def selectExact {A B : Type 2} (chosen : B) : Option A := by
  classical
  exact if admitted : Nonempty {candidate : A // HEq candidate chosen}
    then some (Classical.choice admitted).val else none

private theorem selectExact_self {A : Type 2} (chosen : A) : selectExact chosen = some chosen := by
  have admitted : Nonempty {candidate : A // HEq candidate chosen} := ⟨⟨chosen, HEq.rfl⟩⟩
  unfold selectExact
  rw [dite_eq_left admitted]
  exact congrArg some (eq_of_heq (Classical.choice admitted).property)

def exampleReader (rank : Nat) : Reader positiveRule host host (Id) rank :=
  fun {_ _ raw _ _} _ _ {_ _} _ _ _ =>
    match raw with
    | .typeUniverse => selectExact (firstComparison rank)
    | .positiveProduct _ _ => selectExact (productComparison rank)
    | _ => none

section JoinedSteps

variable {rank : Nat} {scope : Scope.{0}} {formed : TypeForm scope.total}
  {raw : RawType} {remaining : RawSignature} {p : Map parameter scope.total}
  {native : RawType.Derives host scope raw formed} {fields : Fields host (scope.bind formed) remaining}

private abbrev ModelParts (formed : TypeForm scope.total) (p : Map parameter scope.total)
    (fields : Fields host (scope.bind formed) remaining) :=
  (graph : Graph formed p) × OverMap (basePrefix fields) graph.lift

private abbrev SelectedSteps (parts : ModelParts formed p fields) (environment : Environment p p (Id) rank)
    (raw : RawType) :=
  (head : Step positiveRule (sourceHost := host) (targetHost := host) environment raw parts.1 parts.1) ×
    Trace positiveRule fields fields parts.2 parts.2 head.nextEnvironment

variable {graph : Graph formed p} {suffix : OverMap (basePrefix fields) graph.lift}
  {environment outgoing : Environment p p (Id) rank}

private def joinSteps (native : RawType.Derives host scope raw formed)
    (steps : SelectedSteps ⟨graph, suffix⟩ environment raw) :
    Trace positiveRule (.extend formed native fields) (.extend formed native fields)
      (join (basePrefix fields) graph suffix) (join (basePrefix fields) graph suffix) environment :=
  let actual : SelectedSteps (split (basePrefix fields) (join (basePrefix fields) graph suffix)) environment raw :=
    (split_join (basePrefix fields) graph suffix).symm ▸ steps
  .extend actual.1 actual.2

private def unjoinSteps (native : RawType.Derives host scope raw formed)
    (trace : Trace positiveRule (.extend formed native fields) (.extend formed native fields)
      (join (basePrefix fields) graph suffix) (join (basePrefix fields) graph suffix) environment) :
    SelectedSteps ⟨graph, suffix⟩ environment raw := by
  have actual : SelectedSteps (split (basePrefix fields) (join (basePrefix fields) graph suffix)) environment raw := by
    cases trace with
    | extend head tail => exact ⟨head, tail⟩
  exact (split_join (basePrefix fields) graph suffix) ▸ actual

private theorem unjoinSteps_join (native : RawType.Derives host scope raw formed)
    (steps : SelectedSteps ⟨graph, suffix⟩ environment raw) :
    unjoinSteps native (joinSteps native steps) = steps := by
  have undo {index : Type 1} (family : index → Type 2) {first next : index}
      (same : first = next) (value : family next) : same ▸ (same.symm ▸ value : family first) = value := by
    cases same
    rfl
  exact undo (fun parts => SelectedSteps parts environment raw) (split_join (basePrefix fields) graph suffix) steps

private def composeSteps (parts : ModelParts formed p fields)
    (left : SelectedSteps parts environment raw) (right : SelectedSteps parts outgoing raw) :
    SelectedSteps parts (environment.thenMap outgoing host) raw :=
  ⟨positiveComposition.thenStep left.1 right.1,
    (positiveComposition.nextEnvironment left.1 right.1).symm ▸ left.2.thenMap positiveComposition right.2⟩

private theorem joinSteps_thenMap (native : RawType.Derives host scope raw formed)
    (left : SelectedSteps ⟨graph, suffix⟩ environment raw)
    (right : SelectedSteps ⟨graph, suffix⟩ outgoing raw) :
    (joinSteps native left).thenMap positiveComposition (joinSteps native right) =
      joinSteps native (composeSteps ⟨graph, suffix⟩ left right) := by
  have move {first next : ModelParts formed p fields} (same : first = next)
      (left : SelectedSteps first environment raw) (right : SelectedSteps first outgoing raw) :
      composeSteps next (same ▸ left) (same ▸ right) = same ▸ composeSteps first left right := by
    cases same
    rfl
  let current := split (basePrefix fields) (join (basePrefix fields) graph suffix)
  exact congrArg (fun actual : SelectedSteps current (environment.thenMap outgoing host) raw =>
    (Trace.extend actual.1 actual.2 :
      Trace positiveRule (.extend formed native fields) (.extend formed native fields)
        (join (basePrefix fields) graph suffix) (join (basePrefix fields) graph suffix) (environment.thenMap outgoing host)))
    (move (split_join (basePrefix fields) graph suffix).symm left right)

private def joinTrace {native : RawType.Derives host scope raw formed}
    (step : Step positiveRule (sourceHost := host) (targetHost := host) environment raw graph graph)
    (found : exampleReader rank native native environment graph graph = some step)
    (tail : {tail : Trace positiveRule fields fields suffix suffix step.nextEnvironment //
      tail.follows (exampleReader rank)}) :
    {trace : Trace positiveRule (.extend formed native fields) (.extend formed native fields)
      (join (basePrefix fields) graph suffix) (join (basePrefix fields) graph suffix) environment //
        trace.follows (exampleReader rank)} := by
  let Ready (parts : ModelParts formed p fields) (selected : SelectedSteps parts environment raw) :=
    exampleReader rank native native environment parts.1 parts.1 = some selected.1 ∧
      selected.2.follows (exampleReader rank)
  have move {first next : ModelParts formed p fields} (same : first = next)
      (chosen : SelectedSteps first environment raw) (read : Ready first chosen) :
      Ready next (same ▸ chosen) := by
    cases same
    exact read
  exact ⟨joinSteps native ⟨step, tail.val⟩, move (split_join (basePrefix fields) graph suffix).symm
    ⟨step, tail.val⟩ ⟨found, tail.property⟩⟩

end JoinedSteps

private def recorded (rank : Nat) :
    {trace : Trace positiveRule fields fields chosenChart chosenChart (emptyEnvironment rank) //
      trace.follows (exampleReader rank)} :=
  joinTrace (native := .typeUniverse start) (firstComparison rank) (selectExact_self _)
    (joinTrace (native := productDerives) (productComparison rank) (selectExact_self _)
      ⟨.empty terminalChart terminalChart _, True.intro⟩)

def compiledTrace (rank : Nat) : Trace positiveRule fields fields chosenChart chosenChart (emptyEnvironment rank) :=
  (recorded rank).val

/-- The actual recursive extension compiler visits the original
universe field and its dependent positive product. -/
theorem compiles (rank : Nat) :
    SignatureNativeFieldTraceExtension.compile (exampleReader rank) fields fields chosenChart chosenChart
      (emptyEnvironment rank) = some (compiledTrace rank) :=
  (compiledTrace rank).replays (exampleReader rank) (recorded rank).property

def comparisonSpace : Presheaf.{2} :=
  SignatureNativeFieldTraceExtension.traces positiveCubical chosenChart chosenChart (Id)

def compiledCube (rank : Nat) : comparisonSpace.At rank :=
  ⟨emptyEnvironment rank, compiledTrace rank⟩

/-- Composition on the comparison presheaf of the checked two-field model. -/
def comparisonComposition :
    Map (SignatureNativeFieldCubes.pairPresheaves comparisonSpace comparisonSpace) comparisonSpace :=
  SignatureNativeFieldTraceExtension.composeTraces positiveComposition chosenChart chosenChart chosenChart (Id) (Id)

def recursiveComposite (rank : Nat) : comparisonSpace.At rank :=
  comparisonComposition.apply (compiledCube rank, compiledCube rank)

theorem recursiveComposite_finalEnvironment (rank : Nat) :
    (recursiveComposite rank).2.finalEnvironment =
      (compiledTrace rank).finalEnvironment.thenMap (compiledTrace rank).finalEnvironment host :=
  (compiledTrace rank).finalEnvironment_thenMap positiveComposition (compiledTrace rank)

open SignatureNativeCoherentProduct (Total bodyAt)
open SignatureAlgebraMapCubes (Parameters)
open SignatureNativeCoherentProductComposition (thenBody)

private abbrev BodyValue (rank : Nat) :=
  Map (Parameters (Total (bodyAt domain bodyCode firstGraph.lift)) rank)
    (Total (bodyAt domain bodyCode firstGraph.lift))

private def selectedBody {rank : Nat} {environment : Environment (first := afterFirst) (next := afterFirst) firstGraph.lift firstGraph.lift (Id) rank}
    (step : Step positiveRule (sourceHost := host) (targetHost := host) environment writtenProduct
      productGraph productGraph) : BodyValue rank := by
  cases step with
  | native original => cases original
  | additional extension =>
    cases extension with
    | product selected => exact selected.bodyMap.value

private def productValue {rank : Nat} {environment : Environment (first := afterFirst) (next := afterFirst) firstGraph.lift firstGraph.lift (Id) rank}
    (trace : Trace positiveRule productFields productFields productChart productChart environment) : BodyValue rank :=
  selectedBody (unjoinSteps productDerives trace).1

/-- Read the native dependent map at the written positive-product field. -/
def comparedBodyValue {rank : Nat} (cube : comparisonSpace.At rank) : BodyValue rank :=
  productValue (unjoinSteps (.typeUniverse start) cube.2).2

private theorem productValue_transport {rank : Nat}
    {before after : Environment (first := afterFirst) (next := afterFirst) firstGraph.lift firstGraph.lift (Id) rank} (same : before = after)
    (trace : Trace positiveRule productFields productFields productChart productChart before) :
    productValue (same ▸ trace : Trace positiveRule productFields productFields productChart productChart after) =
      productValue trace := by
  cases same
  rfl

private def productTrace (rank : Nat) :=
  joinSteps productDerives ⟨productComparison rank, .empty terminalChart terminalChart _⟩

private theorem compiledTrace_steps (rank : Nat) :
    compiledTrace rank = joinSteps (.typeUniverse start) ⟨firstComparison rank, productTrace rank⟩ := rfl

theorem compiledCube_body (rank : Nat) :
    comparedBodyValue (compiledCube rank) = (positiveStep rank).bodyMap.value := by
  change productValue (unjoinSteps (.typeUniverse start) (compiledTrace rank)).2 = _
  rw (config := {transparency := .default}) [compiledTrace_steps, unjoinSteps_join]
  unfold productTrace productValue
  rw (config := {transparency := .default}) [unjoinSteps_join]
  rfl

/-- The map read at the dependent field of the recursive composite
is the composition of the two original native body maps. -/
theorem recursiveComposite_body (rank : Nat) :
    comparedBodyValue (recursiveComposite rank) =
      (thenBody (positiveStep rank).arguments (positiveStep rank).arguments
        (positiveStep rank).bodyMap (positiveStep rank).bodyMap).value := by
  change productValue (unjoinSteps (.typeUniverse start)
    ((compiledTrace rank).thenMap positiveComposition (compiledTrace rank))).2 = _
  rw (config := {transparency := .default}) [compiledTrace_steps, joinSteps_thenMap, unjoinSteps_join]
  unfold composeSteps
  rw (config := {transparency := .default}) [productValue_transport]
  unfold productTrace productValue
  rw (config := {transparency := .default}) [joinSteps_thenMap, unjoinSteps_join]
  exact (positiveStep rank).bodyValue_thenMap (positiveStep rank)

end RecursiveTrace
end CubicalModel

end

end NatCubical.Glue.Sections.SignatureNativePositiveFieldExample
