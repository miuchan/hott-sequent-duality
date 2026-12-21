import CubicalSignatureNativeCornerPrimitiveReplay
import CubicalSignatureNativeTorusCompositeSource
import CubicalSignatureNativeIdentityTranslation

namespace NatCubical.Glue.Sections.SignatureNativeTorusCornerReplay

open SignatureIdentityCompiler (Context Binder)
open SignatureSurface (Term MemberAt Synthesized)
open SignatureLexicalTypeClosure (Value)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsScopedVariableReplay (code_iff_erase)
open SignatureNativeTorusCompositeSource (PrefixRead Reflexive loopIndex motive composite)
open SignatureNativePrefixMemberJSource (Elimination)
open SignatureNativePrefixSignedCornerCharts (restrictScope lexicalMap)
open SignatureNativeCornerPrimitiveReplay (Codes Members codeVariable memberVariable identity_names)
open SignatureLexicalChartReindex (MemberChart observeMember observe_lift eraseCore_weaken_member)
open SignatureFormedIdentityReplay (memberMeaning_along memberMeaning_code_along)
open SignatureFormedMemberArgumentsReplay (pointMap based_eq_pointMap ambient_projection)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureFormedValueReplay (CoreChart)
open SignatureNativeLexicalCechDescent (Checked)
open SignatureBasedSourceReindex (memberCoordinates)
open BoundSides (CubeSub)

universe u

noncomputable section

variable {host : Host.{u}} {old next : Scope.{u}}

/-- The same four retained raw slots name a transported torus prefix.
    The loop types are the actual identity of the transported point. -/
structure PrefixTransport (change : Map next.total old.total) (before : PrefixRead host old) where
  after : PrefixRead host next
  code : after.domain.name = change.thenMap before.domain.name
  point : MemberChart change before.point after.point
  loops : ∀ side, MemberChart change (before.loop side) (after.loop side)

private theorem retag_observes {A : Context.{u}} {first next : Map A russellUniverse.{u}}
    (same : first = next) (member : MemberAt first) :
    observeMember (show MemberAt next from same ▸ member) = observeMember member := by cases same; rfl

private theorem retag_core {A : Context.{u}} {first next : Map A russellUniverse.{u}}
    (same : first = next) (member : MemberAt first) :
    Synthesized.member first member = .member next (same ▸ member) := by cases same; rfl

variable (before : PrefixRead host old)

/-- Recheck all retained torus slots on the original lexical face. -/
def restrictPrefix (face : CofibrantParameterFace Cofibrations.original old.base) :
    PrefixTransport (next := restrictScope old face) (lexicalMap old face) before := by
  let along := lexicalMap old face
  let domain := codeVariable host old face 3 before.domainAt
  let pointed := memberVariable host old face 2 before.pointAt
  have code : pointed.nextCode = domain.second.name := pointed.chart.code_exact.trans domain.chart.symm
  let endpoint : MemberAt domain.second.name := code ▸ pointed.second
  have pointChart : MemberChart along before.point endpoint :=
    ⟨domain.chart, (retag_observes code pointed.second).trans pointed.chart.observed⟩
  let loops := fun side => memberVariable host old face (loopIndex side) (before.loopAt side)
  let nextLoopCode := (SignatureSurface.Binding.memberMeaning endpoint endpoint).code
  have loopCode (side : Bool) : (loops side).nextCode = nextLoopCode :=
    (loops side).chart.code_exact.trans (memberMeaning_code_along pointChart pointChart).symm
  let loop := fun side => (loopCode side) ▸ (loops side).second
  let reconstructed : PrefixRead host (restrictScope old face) := {
    domain := domain.second
    domainAt := domain.reread
    point := endpoint
    pointAt := pointed.reread.trans (congrArg some (retag_core code pointed.second))
    loop := loop
    loopAt := fun side => (loops side).reread.trans (congrArg some (retag_core (loopCode side) (loops side).second)) }
  exact ⟨reconstructed, domain.chart, pointChart, fun side =>
    ⟨memberMeaning_code_along pointChart pointChart, (retag_observes (loopCode side) (loops side).second).trans
      (loops side).chart.observed⟩⟩

section Opening

variable (change : Map next.total old.total) (transport : PrefixTransport change before)
  (converts : Reflexive host)

private abbrev oldCenter := before.center converts
private abbrev nextCenter := transport.after.center converts
private abbrev basedChange := (pointMap change transport.point).basedMap

private theorem based_forget : (basedChange before change transport).thenMap before.binder.forget =
    transport.after.binder.forget.thenMap change := Map.equal_of_apply_eq fun _ => rfl

private theorem olderValue {context : Scope.{u}} (binder : Binder context.total) (slot : Nat) {value : Value context.total}
    (accepted : RawTerm.elaborate host context (.variable slot) = some value) :
    RawTerm.elaborate host (context.underMotive binder) (.variable (slot+2)) = some (value.weaken binder.forget) := by
  change context.locals[slot]? = some value at accepted
  change (context.underMotive binder).locals[slot+2]? = _
  rw [context.underMotive_local, accepted]
  rfl

private theorem olderCode {context : Scope.{u}} (binder : Binder context.total) (slot : Nat)
    {code : Term context.total russellUniverse.{u}} (read : RawTerm.code host context (.variable slot) = some code) :
    ∃ nextCode : Term binder.scope russellUniverse.{u},
      RawTerm.code host (context.underMotive binder) (.variable (slot+2)) = some nextCode ∧
        nextCode.name = binder.forget.thenMap code.name := by
  obtain ⟨value, actual, erased⟩ := Option.bind_eq_some_iff.mp (code_iff_erase.mp read)
  obtain ⟨shifted, shiftedAt, names⟩ := Value.eraseCore_weaken_code binder.forget erased
  exact ⟨shifted, code_iff_erase.mpr (Option.bind_eq_some_iff.mpr ⟨_, olderValue binder slot actual, shiftedAt⟩), names⟩

private theorem olderMember {context : Scope.{u}} (binder : Binder context.total) (slot : Nat)
    {code : Map context.total russellUniverse.{u}} {member : MemberAt code}
    (read : (RawTerm.elaborate host context (.variable slot)).bind Value.eraseCore = some (.member code member)) :
    ∃ shiftedCode : Map binder.scope russellUniverse.{u}, ∃ shifted : MemberAt shiftedCode,
      (RawTerm.elaborate host (context.underMotive binder) (.variable (slot+2))).bind Value.eraseCore =
        some (.member shiftedCode shifted) ∧ MemberChart binder.forget member shifted := by
  obtain ⟨value, actual, erased⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨shiftedCode, shifted, shiftedAt, names⟩ := eraseCore_weaken_member binder.forget erased
  exact ⟨shiftedCode, shifted, Option.bind_eq_some_iff.mpr ⟨_, olderValue binder slot actual, shiftedAt⟩, names⟩

private theorem opened_codes : Nonempty (Codes (old := before.opened) (next := transport.after.opened)
    host (basedChange before change transport) (.variable 5)) := by
  obtain ⟨oldCode, oldRead, oldName⟩ := olderCode before.binder 3 before.domainAt
  obtain ⟨newCode, newRead, newName⟩ := olderCode transport.after.binder 3 transport.after.domainAt
  refine ⟨⟨oldCode, newCode, oldRead, newRead, ?_⟩⟩
  exact newName.trans ((congrArg transport.after.binder.forget.thenMap transport.code).trans
    ((congrArg (fun site => site.thenMap before.domain.name) (based_forget before change transport).symm).trans
      (congrArg (basedChange before change transport).thenMap oldName.symm)))

private theorem retained_points : Nonempty (Members (old := before.opened) (next := transport.after.opened)
    host (basedChange before change transport) (.variable 4)) := by
  obtain ⟨oldCode, oldMember, oldRead, oldChart⟩ := olderMember before.binder 2 before.pointAt
  obtain ⟨newCode, newMember, newRead, newChart⟩ := olderMember transport.after.binder 2 transport.after.pointAt
  refine ⟨⟨oldCode, newCode, oldMember, newMember, oldRead, newRead, ⟨?_, ?_⟩⟩⟩
  · exact newChart.code_exact.trans ((congrArg transport.after.binder.forget.thenMap transport.code).trans
      ((congrArg (fun site => site.thenMap before.domain.name) (based_forget before change transport).symm).trans
        (congrArg (basedChange before change transport).thenMap oldChart.code_exact.symm)))
  · exact newChart.observed.trans ((congrArg transport.after.binder.forget.thenMap transport.point.observed).trans
      ((congrArg (fun site => site.thenMap (observeMember before.point)) (based_forget before change transport).symm).trans
        (congrArg (basedChange before change transport).thenMap oldChart.observed.symm)))

private theorem values_read : (pointMap change transport.point).values.value.thenMap
    (Russell.decoded.reindexFamilyMap before.domain.name).value =
      (Russell.decoded.reindexFamilyMap transport.after.domain.name).value := by
  let first := SignatureSurface.Binding.memberMeaning before.point before.point
  let next := SignatureSurface.Binding.memberMeaning transport.after.point transport.after.point
  have same : first.substitute change = next := memberMeaning_along transport.point transport.point
  rw [← based_eq_pointMap change transport.point transport.point, ambient_projection change first next same]
  exact first.named_ambient_projection_read change next same

private theorem endpoint_change : transport.after.binder.endpoint.thenMap (pointMap change transport.point).values.value =
    (basedChange before change transport).thenMap before.binder.endpoint :=
  Map.equal_of_apply_eq fun point => ((pointMap change transport.point).values.value.natural point.path (CubeSub.close true)).symm

private def opened_endpoints : Members (old := before.opened) (next := transport.after.opened)
    host (basedChange before change transport) (.variable 1) where
  oldCode := before.binder.forget.thenMap before.domain.name
  nextCode := transport.after.binder.forget.thenMap transport.after.domain.name
  first := (oldCenter before converts).openEndpoint
  second := (nextCenter before change transport converts).openEndpoint
  read := (oldCenter before converts).endpoint_slot
  reread := (nextCenter before change transport converts).endpoint_slot
  chart := by
    constructor
    · exact (congrArg transport.after.binder.forget.thenMap transport.code).trans
        (congrArg (fun site => site.thenMap before.domain.name) (based_forget before change transport).symm)
    · exact (observe_lift transport.after.binder.forget transport.after.domain.name transport.after.binder.endpoint
        transport.after.binder.endpoint_over).trans
        ((congrArg transport.after.binder.endpoint.thenMap (values_read before change transport).symm).trans
          ((congrArg (fun map => map.thenMap (Russell.decoded.reindexFamilyMap before.domain.name).value)
            (endpoint_change before change transport)).trans
              (congrArg (basedChange before change transport).thenMap
                (observe_lift before.binder.forget before.domain.name before.binder.endpoint before.binder.endpoint_over).symm)))

include converts in
/-- The actual opened identity motive of the written torus composite
    has the literal reindexed code before entering the native J kernel. -/
theorem motive_names {first : Term before.binder.scope russellUniverse.{u}}
    {nextCode : Term transport.after.binder.scope russellUniverse.{u}}
    (oldRead : RawTerm.code host before.opened motive = some first)
    (nextRead : RawTerm.code host transport.after.opened motive = some nextCode) :
    (basedChange before change transport).thenMap first.name = nextCode.name := by
  obtain ⟨domain⟩ := opened_codes before change transport
  obtain ⟨lower⟩ := retained_points before change transport
  exact (identity_names _ (ConversionReplay.of_reflexive (fun _ code => converts code)) domain lower
    (opened_endpoints before change transport converts) oldRead nextRead).symm


private theorem chart_of_views {A B : Context.{u}} {change : Map B A}
    {firstCode chosenCode : Map A russellUniverse.{u}} {nextCode shiftedCode : Map B russellUniverse.{u}}
    {first : MemberAt firstCode} {second : MemberAt nextCode} {chosen : MemberAt chosenCode} {shifted : MemberAt shiftedCode}
    (old : Synthesized.member firstCode first = .member chosenCode chosen)
    (next : Synthesized.member nextCode second = .member shiftedCode shifted)
    (chart : MemberChart change first second) : MemberChart change chosen shifted := by
  cases old
  cases next
  exact chart

private theorem exactCoreChart {A B : Context.{u}} {change : Map B A}
    {firstCode : Map A russellUniverse.{u}} {nextCode : Map B russellUniverse.{u}}
    {first : MemberAt firstCode} {next : MemberAt nextCode}
    (chart : CoreChart change (.member firstCode first) (.member nextCode next)) : MemberChart change first next := by
  cases chart with
  | member names => exact names

/-- The retained torus composite is a genuine checked term on both
    original profiles. Its entire native output is carried by a strict
    contextual member chart. -/
structure CompositeReplay (before : PrefixRead host old) (change : Map next.total old.total) (side : Bool) where
  original : Checked host old (composite side) before.loopCode
  shifted : Checked host next (composite side) (change.thenMap before.loopCode)
  chart : MemberChart change original.member shifted.member

/-- Replay both actual native J kernels from the retained lexical slots
    and literal opened motive. The equality compares emitted proof names,
    including their whole native cube. -/
def replay (side : Bool) : CompositeReplay before change side := by
  have existsRead : Nonempty (CompositeReplay before change side) := by
    obtain ⟨⟨oldCenter, oldCall⟩, oldMember, _, oldOutput, oldCentre⟩ := before.composite_reads converts side
    obtain ⟨⟨newCenter, newCall⟩, nextMember, _, nextOutput, nextCentre⟩ := transport.after.composite_reads converts side
    change oldCenter = before.center converts at oldCentre
    change newCenter = transport.after.center converts at nextCentre
    subst oldCenter newCenter
    let first : Elimination host old (.variable 3) (.variable 2) motive (.variable (loopIndex side))
        (.variable 2) (.variable (loopIndex (!side))) := ⟨before.center converts, oldCall⟩
    let next : Elimination host _ (.variable 3) (.variable 2) motive (.variable (loopIndex side))
        (.variable 2) (.variable (loopIndex (!side))) := ⟨transport.after.center converts, newCall⟩
    have oldEnd := Option.some.inj (first.call.endpointAt.symm.trans before.pointAt)
    have nextEnd := Option.some.inj (next.call.endpointAt.symm.trans transport.after.pointAt)
    have oldProof := Option.some.inj (first.call.proofAt.symm.trans (before.loopAt (!side)))
    have nextProof := Option.some.inj (next.call.proofAt.symm.trans (transport.after.loopAt (!side)))
    have ends := chart_of_views (oldEnd.symm.trans first.selected.endpointView)
      (nextEnd.symm.trans next.selected.endpointView) transport.point
    have proofs := chart_of_views (oldProof.symm.trans first.selected.proofView)
      (nextProof.symm.trans next.selected.proofView) (transport.loops (!side))
    have oldMethod := Option.some.inj (first.fixed.premises.methodAt.symm.trans (before.loopAt side))
    have newMethod := Option.some.inj (next.fixed.premises.methodAt.symm.trans (transport.after.loopAt side))
    have methods : memberCoordinates next.fixed.premises.method =
        (memberCoordinates first.fixed.premises.method).map change.thenMap := by
      rw [oldMethod, newMethod]
      exact congrArg some (transport.loops side).observed
    have body := motive_names before change transport converts first.fixed.premises.codeAt next.fixed.premises.codeAt
    have emitted := Elimination.result_along change first next transport.point ends proofs body methods
    have oldExact : first.call.result.output = .member before.loopCode oldMember := Value.core.inj oldOutput
    have nextExact : next.call.result.output = .member transport.after.loopCode nextMember := Value.core.inj nextOutput
    rw [oldExact, nextExact] at emitted
    let names := exactCoreChart emitted
    let shifted := names.code_exact ▸ nextMember
    refine ⟨⟨⟨first.output, first.checks, oldMember, ?_⟩, ⟨next.output, next.checks, shifted, ?_⟩,
      ⟨rfl, (retag_observes names.code_exact nextMember).trans names.observed⟩⟩⟩
    · rw [show first.output = .core (.member before.loopCode oldMember) from oldOutput]
      rfl
    · rw [show next.output = .core (.member transport.after.loopCode nextMember) from nextOutput]
      exact congrArg some (retag_core names.code_exact nextMember)
  exact Classical.choice existsRead

end Opening

section ActualCorners

open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixCheckedEndpointBoundaries (Target Clause)
open SignatureNativePrefixCheckedBoundaryCech (FaceCheck cornerFace RefinedRead refinementLeft refinementRight
  patches refinedCornerCover)
open SignatureNativeLexicalCechDescent (CornerCover)
open SignatureNativePrefixResolutionDescent (Guard Cover)
open SignatureNativeIdentityTranslation (erase_member)

variable {B : Context.{u}} {P : Prefix B} {D : Shape P.paths} {entry : Endpoint D} {motion : Motions entry}
  {site : Site P.paths old} {declared : RawTerm} {target : Target entry host site declared}
  (converts : Reflexive host) (side : Bool)

private def retype {A E : Scope.{u}} {source : RawTerm} {first next : Map A.total russellUniverse.{u}}
    (change : Map E.total A.total) (before : MemberAt first) (after : MemberAt next)
    (same : Synthesized.member first before = .member next after)
    (shifted : Checked host E source (change.thenMap first)) (chart : MemberChart change before shifted.member) :
    {read : Checked host E source (change.thenMap next) // MemberChart change after read.member} := by
  cases same
  exact ⟨shifted, chart⟩

/-- Use the actual accepted composite as a lexical source on any
    original guard, with the declared output type read from the clause's
    existing native conversion. -/
def clauseOn (clause : Clause target motion) (written : clause.written = composite side) (face : Guard old.base) :
    {read : Checked host (restrictScope old face) (composite side) ((lexicalMap old face).thenMap target.code.name) //
      MemberChart (lexicalMap old face) clause.selected read.member} := by
  let transported : CompositeReplay (next := restrictScope old face) before (lexicalMap old face) side :=
    replay (next := restrictScope old face) before (lexicalMap old face) (restrictPrefix before face) converts side
  have writtenRead := (congrArg (RawTerm.elaborate host old) written).symm.trans clause.read.checked
  have same := Option.some.inj (transported.original.checked.symm.trans writtenRead)
  have erasure := Option.some.inj (transported.original.erased.symm.trans
    ((congrArg Value.eraseCore same).trans (erase_member host clause.checked)))
  exact retype (A := old) (E := restrictScope old face) (source := composite side) (lexicalMap old face)
    transported.original.member clause.selected erasure transported.shifted transported.chart

/-- The actual written torus composite supplies a face check directly;
    the host receives the same syntax in the narrowed lexical scope. -/
def faceCheck (clause : Clause target motion) (written : clause.written = composite side) : FaceCheck clause :=
  let found := clauseOn before converts side clause written clause.face
  ⟨composite side, found.val, found.property⟩

private theorem same_selected (first next : Clause target motion)
    (firstWritten : first.written = composite side) (nextWritten : next.written = composite side) :
    first.selected = next.selected := by
  have same := Option.some.inj (first.read.checked.symm.trans
    ((congrArg (RawTerm.elaborate host old) (firstWritten.trans nextWritten.symm)).trans next.read.checked))
  have values := Option.some.inj ((erase_member host first.checked).symm.trans
    ((congrArg Value.eraseCore same).trans (erase_member host next.checked)))
  exact eq_of_heq (Synthesized.member.inj values).2

variable {I : Type v} (clauses : I → Clause target motion)
  (written : ∀ i, (clauses i).written = composite side)
  (i j : I) {J : Type u} (refinements : J → Guard old.base)
  (split : Cover (cornerFace clauses i j) refinements)

/-- Construct the common checked replay on each original refined
    mixed corner. The two face readings are compared to the actual
    native J output on that corner, without reselecting a slot. -/
def refinedRead (k : J) : RefinedRead clauses (fun i => faceCheck before converts side (clauses i) (written i))
    i j refinements split k := by
  let actual := clauseOn before converts side (clauses i) (written i) (refinements k)
  let first := faceCheck before converts side (clauses i) (written i)
  let next := faceCheck before converts side (clauses j) (written j)
  have common := same_selected side (clauses i) (clauses j) (written i) (written j)
  refine ⟨composite side, _, actual.val, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩⟩
  · exact actual.property.observed.trans
      (congrArg (refinementLeft clauses i j refinements split k).thenMap first.original.observed.symm)
  · exact actual.property.observed.trans
      ((congrArg (fun member => (lexicalMap old (refinements k)).thenMap (observeMember member)) common).trans
        (congrArg (refinementRight clauses i j refinements split k).thenMap next.original.observed.symm))


variable (full : Guard old.base) (cover : Cover full (fun i => (clauses i).face))

/-- The literal intersection is itself an available checked corner.
    No separate corner choice or lexical chart is required for these clauses. -/
def originalCorner : CornerCover
    (patches clauses full cover (fun i => faceCheck before converts side (clauses i) (written i)) i)
    (patches clauses full cover (fun i => faceCheck before converts side (clauses i) (written i)) j) :=
  let pieces : PUnit.{u+1} → Guard old.base := fun _ => cornerFace clauses i j
  let covering : Cover (cornerFace clauses i j) pieces := ⟨fun _ =>
    ⟨fun onFace => ⟨PUnit.unit, onFace⟩, fun ⟨_, onFace⟩ => onFace⟩⟩
  refinedCornerCover clauses full cover (fun i => faceCheck before converts side (clauses i) (written i))
    i j pieces covering (refinedRead before converts side clauses written i j pieces covering)

/-- Compile the original guarded union of the checked torus composite
    without a supplied face rechecker or supplied common-corner replay. -/
def compile := SignatureNativePrefixCheckedBoundaryCech.rule clauses full cover
  (fun i => faceCheck before converts side (clauses i) (written i))
  (fun i j => originalCorner before converts side clauses written i j full cover)

end ActualCorners

end
end NatCubical.Glue.Sections.SignatureNativeTorusCornerReplay
