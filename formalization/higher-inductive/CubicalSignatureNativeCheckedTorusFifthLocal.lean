import CubicalSignatureNativeCheckedTorusReachedSite
import CubicalSignatureNativeTorusCornerReplay

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusFifthLocal

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType)
open SignatureSurface (Term MemberAt Synthesized)
open SignatureLexicalTypeClosure (Value TypeForm TypeAt)
open SignatureKaposiKovacsDisplayedLocalCodes (ScopeWeakening)
open SignatureLexicalChartReindex (MemberChart eraseCore_weaken_member observeMember observe_lift)
open SignatureFormedIdentityReplay (memberMeaning_code_along)
open SignatureNativeCornerPrimitiveReplay (Codes Members identity_names)
open SignatureNativeTorusCompositeSource (PrefixRead Reflexive loopIndex loopAnnotation composite squareCode squareType)
open SignatureNativeTorusCornerReplay (PrefixTransport CompositeReplay replay)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureNativeCheckedTorusProofNames (RawSectionAt reconstructAt)
open SignatureKaposiKovacsLargeGuardedFields (Graph)
open SignatureKaposiKovacsDisplayedTelescope (baseProjection)
open SignatureDeclaredVariableReplay (hereMap)

universe u

noncomputable section

set_option maxHeartbeats 800000

variable {host : Host.{u}} {scope : Scope.{u}} {X : Context.{u}} (chart : Map X scope.total)

/-- The actual evaluated scope keeps the original external projection
    and pulls all lexical locals along the reached chart. -/
def localScope : Scope.{u} where
  base := scope.base
  total := X
  parameters := chart.thenMap scope.parameters
  locals := scope.locals.map (Value.weaken chart)

private def weakening : ScopeWeakening scope (localScope chart) where
  map := chart
  offset := 0
  locals _ := List.getElem?_map

private theorem variable_read (host : Host.{u}) (slot : Nat) :
    RawTerm.elaborate host (localScope chart) (.variable slot) =
      (RawTerm.elaborate host scope (.variable slot)).map (Value.weaken chart) :=
  List.getElem?_map

private def selectedCode (slot : Nat) {code : Term scope.total russellUniverse.{u}}
    (found : RawTerm.code host scope (.variable slot) = some code) :
    Codes (old := scope) (next := localScope chart) host chart (.variable slot) :=
  let read := (weakening chart).variable_code found
  ⟨code, Classical.choose read, found, (Classical.choose_spec read).1, (Classical.choose_spec read).2⟩

private def selectedMember (slot : Nat) {code : Map scope.total russellUniverse.{u}} {member : MemberAt code}
    (found : (RawTerm.elaborate host scope (.variable slot)).bind Value.eraseCore = some (.member code member)) :
    Members (old := scope) (next := localScope chart) host chart (.variable slot) := by
  have existsRead : ∃ nextCode : Map X russellUniverse.{u}, ∃ moved : MemberAt nextCode,
      (RawTerm.elaborate host (localScope chart) (.variable slot)).bind Value.eraseCore = some (.member nextCode moved) ∧
      MemberChart chart member moved := by
    obtain ⟨value, checked, stored⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨nextCode, moved, erased, fits⟩ := eraseCore_weaken_member chart stored
    exact ⟨nextCode, moved, Option.bind_eq_some_iff.mpr
      ⟨value.weaken chart, (variable_read chart host slot).trans (congrArg (Option.map (Value.weaken chart)) checked), erased⟩, fits⟩
  let nextCode := Classical.choose existsRead
  let read := Classical.choose_spec existsRead
  exact ⟨code, nextCode, member, Classical.choose read, found, (Classical.choose_spec read).1, (Classical.choose_spec read).2⟩

private theorem cast_observes {A : Context.{u}} {first last : Map A russellUniverse.{u}}
    (same : first = last) (value : MemberAt first) :
    observeMember (show MemberAt last from same ▸ value) = observeMember value := by
  cases same
  rfl

private theorem cast_member {A : Context.{u}} {first last : Map A russellUniverse.{u}}
    (same : first = last) (value : MemberAt first) :
    Synthesized.member first value = .member last (same ▸ value) := by
  cases same
  rfl

variable (original : PrefixRead host scope)

/-- Recover the original four slots independently in the reached
    scope, using the actual local Russell charts and loop types. -/
def prefixAt : PrefixTransport (next := localScope chart) chart original := by
  let atCode := selectedCode chart 3 original.domainAt
  let atPoint := selectedMember chart 2 original.pointAt
  have matchPoint : atPoint.nextCode = atCode.second.name := atPoint.chart.code_exact.trans atCode.chart.symm
  let chosen : MemberAt atCode.second.name := matchPoint ▸ atPoint.second
  have pointChart : MemberChart chart original.point chosen :=
    ⟨atCode.chart, (cast_observes matchPoint atPoint.second).trans atPoint.chart.observed⟩
  let atLoop := fun side => selectedMember chart (loopIndex side) (original.loopAt side)
  let loopCode := (SignatureSurface.Binding.memberMeaning chosen chosen).code
  have loopChart : loopCode = chart.thenMap original.loopCode := memberMeaning_code_along pointChart pointChart
  have matchLoop (side : Bool) : (atLoop side).nextCode = loopCode :=
    (atLoop side).chart.code_exact.trans loopChart.symm
  let actual : PrefixRead host (localScope chart) := {
    domain := atCode.second
    domainAt := atCode.reread
    point := chosen
    pointAt := atPoint.reread.trans (congrArg some (cast_member matchPoint atPoint.second))
    loop := fun side => (show MemberAt loopCode from matchLoop side ▸ (atLoop side).second)
    loopAt := fun side => (atLoop side).reread.trans (congrArg some (cast_member (matchLoop side) (atLoop side).second)) }
  refine ⟨actual, atCode.chart, pointChart, ?_⟩
  intro side
  exact ⟨loopChart, (cast_observes (matchLoop side) (atLoop side).second).trans (atLoop side).chart.observed⟩

variable (converts : Reflexive host)

/-- Both actual written J calls run in the reached scope, with exact
    comparison of their emitted Russell members and whole names. -/
def compositeReplay (side : Bool) : CompositeReplay (next := localScope chart) original chart side :=
  replay (next := localScope chart) original chart (prefixAt chart original) converts side

private def endpoints (side : Bool) :
    Members (old := scope) (next := localScope chart) host chart (composite side) :=
  let read := compositeReplay chart original converts side
  ⟨original.loopCode, chart.thenMap original.loopCode, read.original.member, read.shifted.member,
    Option.bind_eq_some_iff.mpr ⟨read.original.value, read.original.checked, read.original.erased⟩,
    Option.bind_eq_some_iff.mpr ⟨read.shifted.value, read.shifted.checked, read.shifted.erased⟩,
    read.chart⟩

private def annotation :
    Codes (old := scope) (next := localScope chart) host chart loopAnnotation :=
  ⟨Term.named original.loopCode, Term.named (prefixAt chart original).after.loopCode,
    original.loopAnnotation_reads converts, (prefixAt chart original).after.loopAnnotation_reads converts,
    memberMeaning_code_along (prefixAt chart original).point (prefixAt chart original).point⟩

include original converts in
/-- Independently recheck the entire fifth code at the actual evaluated
    scope, then compare the two exact compiler returns. -/
theorem code_rechecks {old : Term scope.total russellUniverse.{u}}
    (oldRead : RawTerm.code host scope squareCode = some old) :
    ∃ next : Term X russellUniverse.{u},
      RawTerm.code host (localScope chart) squareCode = some next ∧
      next.name = chart.thenMap old.name := by
  obtain ⟨next, nextRead⟩ := (prefixAt chart original).after.square_reads converts
  exact ⟨next, nextRead, identity_names chart (ConversionReplay.of_reflexive (fun _ type => converts type))
    (annotation chart original converts) (endpoints chart original converts false)
    (endpoints chart original converts true) oldRead nextRead⟩

section BindLocal

variable (scope : Scope.{u}) (host : Host.{u}) (code : Term scope.total russellUniverse.{u})

abbrev boundScope := scope.bind (.decoded code)

abbrev freshCode := (baseProjection (scope := scope) (.decoded code)).thenMap code.name

def fresh : MemberAt (freshCode scope code) :=
  SignatureLexical.member (baseProjection (scope := scope) (.decoded code)) code.name
    (hereMap (.decoded code)).value (hereMap (.decoded code)).over

theorem bound_checks :
    (RawTerm.elaborate host (boundScope scope code) (.variable 0)).bind Value.eraseCore =
      some (.member (freshCode scope code) (fresh scope code)) :=
  rfl

variable (proof : MemberAt code.name)

private abbrev graph : Graph (.decoded code) (Map.identityMap scope.total) :=
  ⟨proof.term.name, Map.equal_of_apply_eq proof.atParameter⟩

/-- Name an evaluated proof in the literal lexical binder used by
    the reached decoder. -/
def bind : Map scope.total (boundScope scope code).total :=
  (graph scope code proof).lift

theorem bind_over :
    (bind scope code proof).thenMap (baseProjection (scope := scope) (.decoded code)) =
      Map.identityMap scope.total :=
  (graph scope code proof).lift_over

/-- Pulling the fresh variable back to its section recovers exactly
    the selected native whole member map. -/
theorem bound_reads :
    (bind scope code proof).thenMap ((fresh scope code).term.name.thenMap
      (SignatureLexical.decodedMap (baseProjection (scope := scope) (.decoded code)) code.name).value) =
      proof.term.name := by
  have own : (fresh scope code).term.name.thenMap
      (SignatureLexical.decodedMap (baseProjection (scope := scope) (.decoded code)) code.name).value =
        (hereMap (.decoded code)).value :=
    Map.equal_of_apply_eq fun point => SignatureLexical.member_reads (baseProjection (scope := scope) (.decoded code))
      code.name (hereMap (.decoded code)).value (hereMap (.decoded code)).over point
  exact (congrArg (bind scope code proof).thenMap own).trans (graph scope code proof).lift_value

theorem bound_observes :
    (bind scope code proof).thenMap (observeMember (fresh scope code)) = observeMember proof :=
  (congrArg (bind scope code proof).thenMap (observe_lift (baseProjection (scope := scope) (.decoded code))
    code.name (hereMap (.decoded code)).value (hereMap (.decoded code)).over)).trans
      (congrArg (fun map => map.thenMap (Russell.decoded.reindexFamilyMap code.name).value) (graph scope code proof).lift_value)

end BindLocal


/-- A fifth declaration that has independently checked at this
    evaluated chart, together with its exact native proof. -/
structure Fifth (host : Host.{u}) where
  original : Term scope.total russellUniverse.{u}
  original_checked : RawTerm.code host scope squareCode = some original
  localCode : Term X russellUniverse.{u}
  local_checked : RawTerm.code host (localScope chart) squareCode = some localCode
  code_name : localCode.name = chart.thenMap original.name
  originalProof : MemberAt (chart.thenMap original.name)

namespace Fifth

variable (selected : Fifth chart host)

def proof : MemberAt selected.localCode.name :=
  selected.code_name.symm ▸ selected.originalProof

theorem formation :
    RawType.elaborate host (localScope chart) squareType = some (.decoded selected.localCode) := by
  change (RawTerm.code host (localScope chart) squareCode).map TypeForm.decoded = _
  rw [selected.local_checked]
  rfl

abbrev finish := boundScope (localScope chart) selected.localCode

abbrev site := bind (localScope chart) selected.localCode selected.proof

theorem fresh_check :
    (RawTerm.elaborate host selected.finish (.variable 0)).bind Value.eraseCore =
      some (.member (freshCode (localScope chart) selected.localCode) (fresh (localScope chart) selected.localCode)) :=
  bound_checks (localScope chart) host selected.localCode

theorem fresh_over :
    selected.site.thenMap (baseProjection (scope := localScope chart) (.decoded selected.localCode)) = Map.identityMap X :=
  bind_over (localScope chart) selected.localCode selected.proof

theorem fresh_read :
    selected.site.thenMap ((fresh (localScope chart) selected.localCode).term.name.thenMap
      (SignatureLexical.decodedMap (baseProjection (scope := localScope chart) (.decoded selected.localCode))
        selected.localCode.name).value) = selected.proof.term.name :=
  bound_reads (localScope chart) selected.localCode selected.proof

theorem fresh_observes :
    selected.site.thenMap (observeMember (fresh (localScope chart) selected.localCode)) =
      observeMember selected.originalProof := by
  calc
    _ = observeMember selected.proof := bound_observes (localScope chart) selected.localCode selected.proof
    _ = _ := cast_observes selected.code_name.symm selected.originalProof

end Fifth

/-- Reconstruct the original checked proof and independently recheck
    its two J terms and their identity in the actual reached scope. -/
def interpret (raw : RawSectionAt original chart) : Fifth chart host :=
  let originalRead := reconstructAt original chart raw converts
  let moved := code_rechecks chart original converts originalRead.2.property
  ⟨originalRead.1, originalRead.2.property, Classical.choose moved,
    (Classical.choose_spec moved).1, (Classical.choose_spec moved).2, originalRead.2.val⟩

section Reached

open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeCheckedTorus (prefixRead loopScope)
open SignatureNativeCheckedTorusPrefix (installed)
open SignatureNativeCheckedTorusReachedSite (namedProof)

variable {B : Context.{u}} {P : Prefix B} {initial : Scope.{u}} (site : Site P.paths initial)
  (host : Host.{u}) (accepted : Reflexive host) (Y : (installed site host accepted).models.Obj)

abbrev reachedChart := @SignatureNativeCheckedTorusReachedSite.chart

variable (raw : RawSectionAt (prefixRead initial host) (reachedChart site host accepted Y))

/-- At any actual native model of the first four declarations, the
    selected raw torus proof belongs to the independently rechecked
    fifth declaration on the precise native evaluated arity. -/
def reached : Fifth (reachedChart site host accepted Y) host :=
  interpret (scope := loopScope initial) (reachedChart site host accepted Y) (prefixRead initial host) accepted raw

theorem reached_source :
    (reached site host accepted Y raw).original =
      (namedProof site host accepted Y raw).1 :=
  rfl

theorem reached_source_member :
    (reached site host accepted Y raw).originalProof =
      (namedProof site host accepted Y raw).2.val :=
  rfl

end Reached

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusFifthLocal
