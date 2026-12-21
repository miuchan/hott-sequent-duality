import CubicalSignatureNativeCheckedConstructorRules
import CubicalSignatureNativeCoherentFieldExample
import CubicalSignatureNativePositiveFieldTraces
import CubicalSignatureNativePositiveFieldExample

namespace NatCubical.Glue.Sections.SignatureNativeCheckedConstructorExample

open BoundSides (CubeSub)
open ConstructorIdentityIntegration (NamedLine)
open SignatureIdentityCompiler (Context)
open SignatureSurface (Term MemberAt)
open SignatureLexicalTypeClosure (TypeForm Value)
open SignatureKaposiKovacsSyntax (RawTerm RawType RawSignature Scope checkSignature)
open SignatureKaposiKovacsBinding (Fields)
open SignatureKaposiKovacsDisplayedTelescope (basePrefix baseProjection)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureKaposiKovacsTerminalSpines (Section Spine Applied installedCursor)
open SignatureKaposiKovacsLargeGuardedFields (Graph)
open SignatureKaposiKovacsDecodedFields (Decoded Field FibreLine)
open SignatureNativeAlgebraTelescope (CheckedMemberIdentity)
open SignatureNativeCoherentConstructorCalls
open SignatureNativeTelescopeTransport (Transport)
open SignatureAlgebraMapCubes (Parameters forget)
open SignatureNativeAlgebraExample (host parameter start afterFirst)

noncomputable section

private def readUniverse {Γ : Context.{0}} :
    Map (TypeForm.universeType (Γ := Γ)).formed.total russellUniverse.{0} :=
  ⟨fun cube => cube.2, fun _ _ => rfl⟩

private def sortSection : Section afterFirst.total (TypeForm.universeType (Γ := start.total)) :=
  Section.fresh (original := start) .universeType

def pointCode : Term afterFirst.total russellUniverse.{0} := sortSection.term.follow readUniverse
def pointType : TypeForm afterFirst.total := .decoded pointCode
def afterPoint : Scope.{0} := afterFirst.bind pointType
def otherCode : Term afterPoint.total russellUniverse.{0} :=
  (sortSection.weaken (baseProjection pointType)).term.follow readUniverse
def otherType : TypeForm afterPoint.total := .decoded otherCode
def beforePath : Scope.{0} := afterPoint.bind otherType

def pathDomain : Term beforePath.total russellUniverse.{0} :=
  ((sortSection.weaken (baseProjection pointType)).weaken (baseProjection otherType)).term.follow readUniverse

private def firstSection : Section beforePath.total pointType :=
  (Section.fresh (original := afterFirst) pointType).weaken (baseProjection otherType)

private def secondSection : Section beforePath.total otherType :=
  Section.fresh (original := afterPoint) otherType

def lower : MemberAt pathDomain.name :=
  SignatureLexical.member firstSection.parameter pointCode.name firstSection.term.name firstSection.over

def upper : MemberAt pathDomain.name :=
  SignatureLexical.member secondSection.parameter otherCode.name secondSection.term.name secondSection.over

def meaning := SignatureSurface.Binding.memberMeaning lower upper

def pathCode : Term beforePath.total russellUniverse.{0} := .named meaning.code

def pathType : TypeForm beforePath.total := .decoded pathCode

def finish : Scope.{0} := beforePath.bind pathType

def pathSource : RawTerm := .memberIdentity (.variable 2) (.variable 1) (.variable 0)

def written : RawSignature :=
  [.typeUniverse, .decode (.variable 0), .decode (.variable 1), .decode pathSource]

theorem point_checked : RawTerm.code host afterFirst (.variable 0) = some pointCode := rfl
theorem other_checked : RawTerm.code host afterPoint (.variable 1) = some otherCode := rfl
theorem domain_checked : RawTerm.code host beforePath (.variable 2) = some pathDomain := rfl

private theorem convert_self (member : MemberAt pathDomain.name) :
    host.identity.member member = some member :=
  (SignatureSurface.Host.member_eq_some host.identity member member).mpr
    ⟨rfl, by have same : host.identity.sound (rfl : pathDomain.name = pathDomain.name) = rfl := Subsingleton.elim _ _
             rw [same]⟩

theorem lower_checked :
    (RawTerm.elaborate host beforePath (.variable 1)).bind (host.atMember pathDomain) = some lower :=
  convert_self lower

theorem upper_checked :
    (RawTerm.elaborate host beforePath (.variable 0)).bind (host.atMember pathDomain) = some upper :=
  convert_self upper

theorem path_checked : RawTerm.code host beforePath pathSource = some pathCode := by
  have computed := (RawTerm.member_identity_iff host beforePath (.variable 2) (.variable 1) (.variable 0)
    (.core (.code pathCode))).mpr ⟨pathDomain, domain_checked, lower, upper, lower_checked, upper_checked, rfl⟩
  change (RawTerm.elaborate host beforePath pathSource).bind SignatureKaposiKovacsSyntax.Host.asCode = _
  rw [show RawTerm.elaborate host beforePath pathSource = _ from computed]
  rfl

def boundaryReading : CheckedMemberIdentity host beforePath (.variable 2) (.variable 1) (.variable 0) pathCode :=
  ⟨pathDomain, domain_checked, lower, upper, lower_checked, upper_checked, rfl⟩

private def terminalFields : Fields host finish [] := .empty finish
private def pathFields : Fields host beforePath [.decode pathSource] := .extend pathType (.decode path_checked) terminalFields
private def otherFields : Fields host afterPoint [.decode (.variable 1), .decode pathSource] :=
  .extend otherType (.decode other_checked) pathFields
private def pointFields : Fields host afterFirst [.decode (.variable 0), .decode (.variable 1), .decode pathSource] :=
  .extend pointType (.decode point_checked) otherFields

def fields : Fields host start written := .extend .universeType (.typeUniverse start) pointFields

theorem checks : checkSignature host start written = some finish := fields.checks

private def pointPosition : Fin written.length := ⟨1, by decide⟩
private def pathPosition : Fin written.length := ⟨3, by decide⟩

def pointRecipe : Recipe host afterFirst (.decode (.variable 0)) pointType := .decoded point_checked
def pathRecipe : Recipe host beforePath (.decode pathSource) pathType := .decoded path_checked

def pointCall : CheckedCall (current := finish) pointRecipe :=
  installedCall fields pointPosition (.member (read := point_checked)) (.member (installedCursor fields pointPosition))

def pathCall : CheckedCall (current := finish) pathRecipe :=
  installedCall fields pathPosition (.member (read := path_checked)) (.member (installedCursor fields pathPosition))

theorem named_point_checked :
    RawTerm.elaborate host finish (.variable 2) = some pointCall.accepted.finish.sectionValue.value := pointCall.reads

theorem named_path_checked :
    RawTerm.elaborate host finish (.variable 0) = some pathCall.accepted.finish.sectionValue.value := pathCall.reads

theorem checked_signed {X : Context.{0}} (sample : Map X finish.total) {degree : Nat}
    (point : X.At degree) (side : Bool) :
    (Decoded pathDomain).total.restrict
        ((pathCall.memberLineAt rfl sample boundaryReading).line.value point) (CubeSub.close side) =
      ((pathCall.resultAt sample).parameter.thenMap (if side then upper.term.name else lower.term.name)).apply point :=
  pathCall.memberLineAt_signed rfl sample boundaryReading point side

section BooleanModel

open ConstructorIdentityIntegration
open SignatureKaposiKovacsLargeGuardedFields (universeName)
open SignatureNativeAlgebraFieldMaps (CodeEntry)
open SignatureNativeCoherentFieldExample (firstGraph vertexCode)
open SignatureLexicalChartReindex (observeMember observe_weaken member_name_of_observe)
open VertexLabelKernel (Vertex pre)
open SignatureIdentityCompiler.MemberIdentity (substitute_code substitute_endpoint eq_of_endpoints)

private abbrev ambient := VertexLabelKernel.family Bool

private def bit (value : Bool) : Map parameter ambient.family.total :=
  ⟨fun _ => ⟨(), fun _ => value⟩, fun _ _ => rfl⟩

/-- The newest coordinate genuinely changes the observed Boolean vertex. -/
def booleanLine : NamedLine parameter ambient.family.total where
  value _ := ⟨(), fun vertex => vertex 0⟩
  natural _ _ := rfl
  endpoint := bit
  end_at _ side := by cases side <;> rfl

private def bitMember (value : Bool) : MemberAt vertexCode :=
  ⟨.named (MemberInput.memberTerm ambient (bit value)), MemberInput.memberTerm_at ambient (bit value)⟩

theorem distinctVertices : (bitMember false).term.name ≠ (bitMember true).term.name := by
  intro same
  have reads : (bit false).apply (d := 0) PUnit.unit = (bit true).apply PUnit.unit :=
    (MemberInput.memberTerm_reads ambient (bit false) (d := 0) PUnit.unit).symm.trans
      ((congrArg (fun name => (MemberInput.realized ambient).value.apply (name.apply PUnit.unit)) same).trans
        (MemberInput.memberTerm_reads ambient (bit true) PUnit.unit))
  cases congrArg (fun value : ambient.family.total.At 0 => value.2 Fin.elim0) reads

private def introduce {A : Context.{0}} (chart : Map parameter A) (code : Term A russellUniverse.{0})
    (named : chart.thenMap code.name = vertexCode) (value : Bool) : Field code chart :=
  Field.ofMember (named.symm ▸ bitMember value)

private theorem observe_cast {A : Context.{0}} {first next : Map A russellUniverse.{0}} (same : first = next)
    (member : MemberAt first) : observeMember (same ▸ member : MemberAt next) = observeMember member := by
  cases same
  rfl

private theorem introduce_observes {A : Context.{0}} (chart : Map parameter A) (code : Term A russellUniverse.{0})
    (named : chart.thenMap code.name = vertexCode) (value : Bool) :
    observeMember (introduce chart code named value).member = observeMember (bitMember value) :=
  (congrArg (fun map => map.thenMap (Russell.decoded.reindexFamilyMap (chart.thenMap code.name)).value)
    (Field.member_ofMember_name (named.symm ▸ bitMember value))).trans (observe_cast named.symm (bitMember value))

theorem point_named : firstGraph.lift.thenMap pointCode.name = vertexCode :=
  CodeEntry.fresh_name firstGraph

def pointGraph : Field pointCode firstGraph.lift := introduce firstGraph.lift pointCode point_named false

theorem other_named : pointGraph.lift.thenMap otherCode.name = vertexCode :=
  (congrArg (fun chart => chart.thenMap pointCode.name) pointGraph.lift_over).trans point_named

def otherGraph : Field otherCode pointGraph.lift := introduce pointGraph.lift otherCode other_named true

def beforeModel : Map parameter beforePath.total := otherGraph.lift

theorem path_named : beforeModel.thenMap pathDomain.name = vertexCode :=
  (congrArg (fun chart => chart.thenMap otherCode.name) otherGraph.lift_over).trans other_named

private theorem firstSection_reads :
    beforeModel.thenMap firstSection.term.name = pointGraph.value :=
  (congrArg (fun chart : Map parameter afterPoint.total =>
    chart.thenMap (Section.fresh (original := afterFirst) pointType).term.name) otherGraph.lift_over).trans
      pointGraph.lift_value

private theorem secondSection_reads :
    beforeModel.thenMap secondSection.term.name = otherGraph.value := otherGraph.lift_value

private theorem lower_observed :
    beforeModel.thenMap (observeMember lower) = observeMember (bitMember false) :=
  (congrArg beforeModel.thenMap (SignatureLexicalChartReindex.observe_lift firstSection.parameter pointCode.name
    firstSection.term.name firstSection.over)).trans
    ((congrArg (fun name => name.thenMap (Russell.decoded.reindexFamilyMap pointCode.name).value) firstSection_reads).trans
      (pointGraph.member_chart.symm.trans (introduce_observes firstGraph.lift pointCode point_named false)))

private theorem upper_observed :
    beforeModel.thenMap (observeMember upper) = observeMember (bitMember true) :=
  (congrArg beforeModel.thenMap (SignatureLexicalChartReindex.observe_lift secondSection.parameter otherCode.name
    secondSection.term.name secondSection.over)).trans
    ((congrArg (fun name => name.thenMap (Russell.decoded.reindexFamilyMap otherCode.name).value) secondSection_reads).trans
      (otherGraph.member_chart.symm.trans (introduce_observes pointGraph.lift otherCode other_named true)))

private theorem pathMeaning_exact : meaning.substitute beforeModel = MemberInput.identity ambient booleanLine := by
  apply eq_of_endpoints
  · exact path_named
  · exact (substitute_endpoint meaning beforeModel false).trans lower_observed
  · exact (substitute_endpoint meaning beforeModel true).trans upper_observed

private def booleanProof : MemberAt (MemberInput.identity ambient booleanLine).code :=
  cast (congrArg SignatureSurface.SectionAt (MemberInput.identity ambient booleanLine).code_decodes.symm)
    ⟨.named (MemberInput.proofTerm ambient booleanLine), fun _ => rfl⟩

private def pathValue : MemberAt (beforeModel.thenMap pathCode.name) :=
  (substitute_code meaning beforeModel) ▸ (pathMeaning_exact.symm ▸ booleanProof)

def pathGraph : Field pathCode beforeModel := Field.ofMember pathValue

/-- The actual chosen model of all four native fields. -/
def model : Map parameter finish.total := pathGraph.lift

theorem model_path : model.thenMap (Graph.generic pathType).value = pathGraph.value := pathGraph.lift_value

theorem model_point_result : (pointCall.resultAt model).term.name = pointGraph.value :=
  (congrArg (fun chart => chart.thenMap firstSection.term.name) pathGraph.lift_over).trans firstSection_reads

theorem model_path_result : (pathCall.resultAt model).term.name = pathGraph.value :=
  pathGraph.lift_value

private theorem terminal_parameter : (pathCall.resultAt model).parameter = beforeModel := pathGraph.lift_over

theorem model_signed (side : Bool) :
    ((pathCall.memberLineAt rfl model boundaryReading).endpoint side).value =
      beforeModel.thenMap (if side then upper.term.name else lower.term.name) :=
  (pathCall.memberLineAt_endpoint rfl model boundaryReading side).trans
    (congrArg (fun chart => chart.thenMap (if side then upper.term.name else lower.term.name)) terminal_parameter)

/-- The two actual signed restrictions differ in the checked model,
so its higher constructor is not a degenerate point. -/
theorem model_signed_distinct :
    ((pathCall.memberLineAt rfl model boundaryReading).endpoint false).value ≠
      ((pathCall.memberLineAt rfl model boundaryReading).endpoint true).value := by
  intro same
  have endpoints : beforeModel.thenMap lower.term.name = beforeModel.thenMap upper.term.name :=
    (model_signed false).symm.trans (same.trans (model_signed true))
  have universal : observeMember (bitMember false) = observeMember (bitMember true) :=
    lower_observed.symm.trans ((congrArg
      (fun name => name.thenMap (Russell.decoded.reindexFamilyMap pathDomain.name).value) endpoints).trans upper_observed)
  exact distinctVertices (member_name_of_observe (bitMember false) (bitMember true) universal)

end BooleanModel

section SampledResults

def pointTransport : Transport pointType pointType (Map.identityMap afterFirst.total) := .leaf .decoded .decoded
def pathTransport : Transport pathType pathType (Map.identityMap beforePath.total) := .leaf .decoded .decoded

def pointResult (rank : Nat) : ResultCube pointCall pointCall pointTransport rank :=
  ⟨forget _ rank, fun _ => rfl⟩

def pathResult (rank : Nat) : ResultCube pathCall pathCall pathTransport rank :=
  ⟨forget _ rank, fun _ => rfl⟩

/-- The actual lexical point result is preserved on every exterior probe. -/
def pointComparison (rank : Nat) : SampledComparison pointCall pointCall pointTransport model model rank :=
  ⟨.leaf rfl, pointResult rank, fun _ => rfl⟩

/-- The comparison preserves the entire chosen native higher result,
whose two restrictions are independently distinct. -/
def pathComparison (rank : Nat) : SampledComparison pathCall pathCall pathTransport model model rank :=
  ⟨.leaf rfl, pathResult rank, fun _ => rfl⟩

theorem point_argument_replay : ReplaysArguments pointCall pointCall pointTransport model model := by
  intro position degree point
  cases position
  rfl

theorem path_argument_replay : ReplaysArguments pathCall pathCall pathTransport model model := by
  intro position degree point
  cases position
  rfl

theorem point_cut_law (rank : Nat) : CheckedCutLaw (p := model) (q := model) (pointResult rank) :=
  .leaf (fun _ => rfl)

theorem path_cut_law (rank : Nat) : CheckedCutLaw (p := model) (q := model) (pathResult rank) :=
  .leaf (fun _ => rfl)

/-- Recover the point and path observations from the actual argument
replays and local rules. -/
def pointComparisonFromRules (rank : Nat) : SampledComparison pointCall pointCall pointTransport model model rank :=
  SampledComparison.ofCheckedRules (pointResult rank) point_argument_replay (point_cut_law rank)

def pathComparisonFromRules (rank : Nat) : SampledComparison pathCall pathCall pathTransport model model rank :=
  SampledComparison.ofCheckedRules (pathResult rank) path_argument_replay (path_cut_law rank)

theorem point_comparison_exact (rank : Nat) : pointComparisonFromRules rank = pointComparison rank :=
  SampledComparison.ext rfl

theorem path_comparison_exact (rank : Nat) : pathComparisonFromRules rank = pathComparison rank :=
  SampledComparison.ext rfl

theorem point_result_preserved (rank : Nat) :
    ResultPreserves pointCall pointCall pointTransport ((forget parameter rank).thenMap model)
      ((forget parameter rank).thenMap model) (pointResult rank) :=
  fun probe => (pointComparison rank).whole probe

theorem path_result_preserved (rank : Nat) :
    ResultPreserves pathCall pathCall pathTransport ((forget parameter rank).thenMap model)
      ((forget parameter rank).thenMap model) (pathResult rank) :=
  fun probe => (pathComparison rank).whole probe

open SignatureKaposiKovacsLargeGuardedFields (Boundary choose)
open SignatureAlgebraMapCubes (Parameters)

private abbrev pathSample (rank : Nat) : Map (Parameters parameter rank) finish.total :=
  (forget parameter rank).thenMap model

private theorem sampled_parameter (rank : Nat) :
    (pathCall.resultAt (pathSample rank)).parameter = (forget parameter rank).thenMap beforeModel :=
  congrArg (forget parameter rank).thenMap terminal_parameter

private theorem retag_graph_value {A X : Context.{0}} {formed : TypeForm A} {a b : Map X A}
    (same : a = b) (graph : Graph formed a) : (same ▸ graph : Graph formed b).value = graph.value := by
  cases same
  rfl

private def expectedPath (rank : Nat) :
    Graph pathType (pathCall.resultAt (pathSample rank)).parameter :=
  (sampled_parameter rank).symm ▸ pathGraph.pull (forget parameter rank)

private theorem expected_path_name (rank : Nat) :
    (expectedPath rank).value = (forget parameter rank).thenMap pathGraph.value :=
  retag_graph_value (sampled_parameter rank).symm (pathGraph.pull (forget parameter rank))

private def pathBoundaries (rank : Nat) :
    PUnit → Boundary pathType (pathCall.resultAt (pathSample rank)).parameter :=
  fun _ => ⟨_, Map.identityMap _, expectedPath rank⟩

private def sourcePathGuard (rank : Nat) : pathCall.GuardedProbe (pathSample rank) PUnit where
  boundaries := pathBoundaries rank
  satisfied _ := (congrArg (forget parameter rank).thenMap model_path_result).trans (expected_path_name rank).symm

private def pathGuardComparison (rank : Nat) (site : PUnit) :
    GuardCoherence pathCall pathCall pathTransport (pathSample rank) (pathSample rank) (pathResult rank)
      ((sourcePathGuard rank).boundaries site) (pathBoundaries rank site) :=
  ⟨Map.identityMap _, rfl, fun _ => rfl⟩

/-- The native selector replays an independently named model-path guard using the checked rules. -/
theorem path_guard_replays (rank : Nat) :
    ∃ accepted, choose (pathCall.graphAt (pathSample rank)) (pathBoundaries rank) =
      some ⟨pathCall.graphAt (pathSample rank), rfl, accepted⟩ :=
  ⟨(sourcePathGuard rank).satisfied, replayGuards_ofCheckedRules (pathResult rank) path_argument_replay (path_cut_law rank)
    (sourcePathGuard rank) (pathBoundaries rank) id (pathGuardComparison rank)⟩

end SampledResults

section Observed

open SignatureNativeCoherentFieldExample (firstGraph)
open SignatureNativeFieldCubes (Trace Step readMap readMap_sourceIdentity)
open SignatureAlgebraMapCubes (constant)
open SignatureNativeFieldAnchors (Anchor Environment)
open SignatureNativePositiveFieldTraces (positiveComposition positiveCubical positiveRule)
open SignatureMixedDependentChoices (OverMap join split split_join)

set_option hygiene false in
local notation "Id" => Map.identityMap parameter

private def terminalChart : OverMap (basePrefix terminalFields) model := ⟨model, rfl⟩
private def pathChart : OverMap (basePrefix pathFields) beforeModel := join (basePrefix terminalFields) pathGraph terminalChart
private def otherChart : OverMap (basePrefix otherFields) pointGraph.lift := join (basePrefix pathFields) otherGraph pathChart
private def pointChart : OverMap (basePrefix pointFields) firstGraph.lift := join (basePrefix otherFields) pointGraph otherChart

def chosenChart : OverMap (basePrefix fields) (Id) := join (basePrefix pointFields) firstGraph pointChart

theorem chart_model : chosenChart.val = model := rfl

private def emptyEnvironment (rank : Nat) : Environment (first := start) (next := start) (Id) (Id) (Id) rank :=
  fun _ => none

private def universeComparison (rank : Nat) : Step (sourceHost := host) (targetHost := host) (emptyEnvironment rank)
    .typeUniverse firstGraph firstGraph :=
  .universe (constant (FamilyMap.identityFamily _))

private def firstAnchor (rank : Nat) : Anchor (first := afterFirst) (next := afterFirst) firstGraph.lift firstGraph.lift (Id) rank 0 :=
  Anchor.fresh firstGraph firstGraph (constant (FamilyMap.identityFamily _))

private theorem firstAnchor_identity (rank : Nat) : (firstAnchor rank).sourceIdentity = firstAnchor rank := rfl

private def firstComparison (rank : Nat) :
    Step (sourceHost := host) (targetHost := host) (universeComparison rank).nextEnvironment
      (.decode (.variable 0)) pointGraph pointGraph :=
  .point (firstAnchor rank) rfl point_checked point_checked (by
    rw (config := {transparency := .default}) [← firstAnchor_identity rank, readMap_sourceIdentity (firstAnchor rank) point_checked]
    intro degree point
    rfl)

private def nextAnchor (rank : Nat) := (firstAnchor rank).weaken pointGraph pointGraph
private theorem nextAnchor_identity (rank : Nat) : (nextAnchor rank).sourceIdentity = nextAnchor rank := rfl

private def otherComparison (rank : Nat) :
    Step (sourceHost := host) (targetHost := host) (firstComparison rank).nextEnvironment
      (.decode (.variable 1)) otherGraph otherGraph :=
  .point (nextAnchor rank) rfl other_checked other_checked (by
    rw (config := {transparency := .default}) [← nextAnchor_identity rank, readMap_sourceIdentity (nextAnchor rank) other_checked]
    intro degree point
    rfl)

private def pathAnchor (rank : Nat) := (nextAnchor rank).weaken otherGraph otherGraph
private theorem pathAnchor_identity (rank : Nat) : (pathAnchor rank).sourceIdentity = pathAnchor rank := rfl

private def pathComparisonStep (rank : Nat) :
    Step (sourceHost := host) (targetHost := host) (otherComparison rank).nextEnvironment
      (.decode pathSource) pathGraph pathGraph :=
  .identity (pathAnchor rank) rfl path_checked path_checked (by
    have mapped := readMap_sourceIdentity (pathAnchor rank) ((pathAnchor rank).names.first.read host)
    have constantMap : (pathAnchor rank).atCodes rfl rfl = _ :=
      (congrArg (fun anchor : Anchor (first := beforePath) (next := beforePath) beforeModel beforeModel (Id) rank 2 =>
        readMap anchor ((pathAnchor rank).names.first.read host) ((pathAnchor rank).names.first.read host))
        (pathAnchor_identity rank).symm).trans mapped
    rw (config := {transparency := .default}) [constantMap]
    intro degree point
    rfl)

private def joinTrace {rank : Nat} {scope : Scope.{0}} {form : TypeForm scope.total} {raw : RawType}
    {tail : RawSignature} {p : Map parameter scope.total} {graph : Graph form p}
    (native : RawType.Derives host scope raw form) {later : Fields host (scope.bind form) tail}
    {chart : OverMap (basePrefix later) graph.lift} {env : Environment p p (Id) rank}
    (step : Step (sourceHost := host) (targetHost := host) env raw graph graph)
    (next : Trace later later chart chart step.nextEnvironment) :
    Trace (.extend form native later) (.extend form native later)
      (join (basePrefix later) graph chart) (join (basePrefix later) graph chart) env :=
  let Read (parts : (found : Graph form p) × OverMap (basePrefix later) found.lift) :=
    (head : Step (sourceHost := host) (targetHost := host) env raw parts.1 parts.1) ×
      Trace later later parts.2 parts.2 head.nextEnvironment
  let both : Read (split (basePrefix later) (join (basePrefix later) graph chart)) :=
    (split_join (basePrefix later) graph chart).symm ▸ (⟨step, next⟩ : Read ⟨graph, chart⟩)
  .extend both.1 both.2

/-- All native fields are visited on the actual Boolean model,
including the ordinary path of its two distinct points. -/
def nativeTrace (rank : Nat) : Trace fields fields chosenChart chosenChart (emptyEnvironment rank) :=
  joinTrace (.typeUniverse start) (universeComparison rank)
    (joinTrace (.decode point_checked) (firstComparison rank)
      (joinTrace (.decode other_checked) (otherComparison rank)
        (joinTrace (.decode path_checked) (pathComparisonStep rank)
          (.empty terminalChart terminalChart _))))

private def traceCube (rank : Nat) :
    (SignatureNativeFieldTraceExtension.traces positiveCubical chosenChart chosenChart (Id)).At rank :=
  ⟨emptyEnvironment rank, SignatureNativeFieldTraceExtension.Trace.ofNative positiveRule (nativeTrace rank)⟩

def observedPoints : Presheaf.{2} :=
  observedTraces positiveCubical chosenChart chosenChart (Id) (Id) (Id) pointCall pointCall pointTransport

def checkedPointObservations (rank : Nat) : observedPoints.At rank :=
  (traceCube rank, pointComparison rank)

def observedPaths : Presheaf.{2} :=
  observedTraces positiveCubical chosenChart chosenChart (Id) (Id) (Id) pathCall pathCall pathTransport

def checkedObservations (rank : Nat) : observedPaths.At rank :=
  (traceCube rank, pathComparison rank)

/-- Attach the derived higher comparison directly to the actual
recursive native trace. -/
def checkedObservationsFromRules (rank : Nat) : observedPaths.At rank :=
  traceWithCheckedCall positiveCubical chosenChart chosenChart (Id) (Id) (Id) pathCall pathCall pathTransport
    (traceCube rank) (pathResult rank) path_argument_replay (path_cut_law rank)

theorem checked_observations_exact (rank : Nat) : checkedObservationsFromRules rank = checkedObservations rank :=
  Prod.ext rfl (path_comparison_exact rank)

def composedObservations : Presheaf.{2} :=
  observedTraces positiveCubical chosenChart chosenChart (Id) (Id) (Id) pathCall pathCall
    (pathTransport.thenTransport pathTransport)

/-- The actual recursive comparison and the higher constructor
observation compose through the same checked Boolean model. -/
def composedPaths (rank : Nat) : composedObservations.At rank :=
  (composeObservedTraces positiveComposition chosenChart chosenChart chosenChart (Id) (Id) (Id) (Id) (Id)
    pathCall pathCall pathCall pathTransport pathTransport).apply (checkedObservations rank, checkedObservations rank)

theorem composed_path_result (rank : Nat) :
    (composedPaths rank).2.cube.value = forget _ rank := rfl

theorem composed_path_preserved (rank : Nat) :
    ResultPreserves pathCall pathCall (pathTransport.thenTransport pathTransport)
      ((forget parameter rank).thenMap model) ((forget parameter rank).thenMap model) (composedPaths rank).2.cube :=
  fun point => (composedPaths rank).2.whole point

end Observed

section PositiveCall

open SignatureNativeTelescopeTransport (cut nativeArguments)
open SignatureNativePositiveFieldExample (productType writtenProduct domainRead bodyRead actualScope cursor actualInput)
open SignatureNativePositiveFieldExample (bodyCode)

/-- A concrete nonempty native spine which consumes the checked local Nat member. -/
def positiveRecipe : Recipe host afterFirst writtenProduct productType :=
  .positive domainRead (.decoded bodyRead)

private def positiveSpine : Spine host positiveRecipe := .positive (.variable 0) .member

def positiveCall : CheckedCall (current := actualScope) positiveRecipe :=
  ⟨.variable 1, cursor, positiveSpine, .positive actualInput (.member actualInput.next)⟩

theorem positive_call_checked :
    RawTerm.elaborate host actualScope (.positiveApply (.variable 1) (.variable 0)) = some actualInput.result.value :=
  positiveCall.reads

private def positiveTransport := Transport.id productType
private def positiveSample : Map parameter actualScope.total := Map.identityMap parameter

theorem positive_argument_replay : ReplaysArguments positiveCall positiveCall positiveTransport positiveSample positiveSample := by
  intro position degree point
  cases position with
  | here => rfl
  | positive rest =>
    cases rest
    rfl

theorem positive_operand_exact :
    argumentName (nativeArguments positiveCall.accepted) (.positive .here) = actualInput.argumentAt.name :=
  selected_positive_name actualInput (.member actualInput.next)

def positiveResult (rank : Nat) : ResultCube positiveCall positiveCall positiveTransport rank :=
  ⟨forget _ rank, fun _ => rfl⟩

theorem positive_cut_law (rank : Nat) : CheckedCutLaw (p := positiveSample) (q := positiveSample) (positiveResult rank) := by
  refine .positive (fun first next same => .leaf ?_)
  intro degree point
  let function := positiveCall.functionAt ((forget parameter rank).thenMap positiveSample)
  change (cut (TypeForm.decoded bodyCode).formed function first).term.name.apply point =
    (cut (TypeForm.decoded bodyCode).formed function next).term.name.apply point
  have names : first.term.name.apply point = next.term.name.apply point :=
    congrArg (fun name => name.apply point) same
  exact DependentProduct.evaluate_eq rfl names
    ((first.over point).trans (function.over point).symm) ((next.over point).trans (function.over point).symm)

def positiveComparisonFromRules (rank : Nat) :
    SampledComparison positiveCall positiveCall positiveTransport positiveSample positiveSample rank :=
  SampledComparison.ofCheckedRules (positiveResult rank) positive_argument_replay (positive_cut_law rank)

theorem positive_result_exact (rank : Nat) :
    (positiveCall.resultAt ((forget parameter rank).thenMap positiveSample)).term.name =
      (forget parameter rank).thenMap actualInput.result.term.name := rfl

end PositiveCall

end
end NatCubical.Glue.Sections.SignatureNativeCheckedConstructorExample
