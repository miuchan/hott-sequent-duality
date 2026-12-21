import CubicalSignatureNativePrefixMemberJSource
import CubicalSignatureFormedMotiveReplay
import CubicalSignatureKaposiKovacsScopedVariableReplay
import CubicalSignatureNativeOccurrenceChecks

namespace NatCubical.Glue.Sections.SignatureNativeTorusCompositeSource

open SignatureIdentityCompiler (Context Binder Arguments)
open SignatureSurface (Term MemberAt Synthesized)
open SignatureLexicalTypeClosure (Value)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType)
open SignatureKaposiKovacsDisplayedTermIdentity (JRead BasedRead)
open SignatureNativePrefixMemberJSource (Center Elimination)
open SignatureLexicalChartReindex (MemberChart observeMember observe_lift eraseCore_weaken_member)
open SignatureFormedIdentityReplay (memberMeaning_code_along)
open SignatureKaposiKovacsScopedVariableReplay (code_iff_erase)

universe u

noncomputable section

abbrev loopIndex (side : Bool) : Nat := if side then 0 else 1

/-- In the motive of path composition, the endpoint and proof occupy
    slots 1 and 0, and the previous point and universe occupy 4 and 5. -/
def motive : RawTerm := .memberIdentity (.variable 5) (.variable 4) (.variable 1)

/-- Kaposi–Kovács path composition eliminates the second path, with
    the first path as its reflexive method. -/
def composite (side : Bool) : RawTerm :=
  .memberJ (.variable 3) (.variable 2) motive (.variable (loopIndex side))
    (.variable 2) (.variable (loopIndex (!side)))

def loopAnnotation : RawTerm := .memberIdentity (.variable 3) (.variable 2) (.variable 2)

def squareCode : RawTerm := .memberIdentity loopAnnotation (composite false) (composite true)

def squareType : RawType := .decode squareCode

/-- Keep the four live lexical variables at their original de Bruijn
    positions. Both paths are at the actual endo-identity of the point. -/
structure PrefixRead (host : Host.{u}) (scope : Scope.{u}) where
  domain : Term scope.total russellUniverse.{u}
  domainAt : RawTerm.code host scope (.variable 3) = some domain
  point : MemberAt domain.name
  pointAt : (RawTerm.elaborate host scope (.variable 2)).bind Value.eraseCore =
    some (.member domain.name point)
  loop : Bool → MemberAt (SignatureSurface.Binding.memberMeaning point point).code
  loopAt : ∀ side, (RawTerm.elaborate host scope (.variable (loopIndex side))).bind Value.eraseCore =
    some (.member (SignatureSurface.Binding.memberMeaning point point).code (loop side))

/-- Only reflexive host conversion is used. All the needed native code
    equalities are proved before the corresponding checker tests. -/
abbrev Reflexive (host : Host.{u}) :=
  ∀ {Γ : Context.{u}} (name : Map Γ russellUniverse.{u}), host.identity.converts name name

variable {host : Host.{u}} {scope : Scope.{u}}

theorem member_reflexive (converts : Reflexive host) {code : Map scope.total russellUniverse.{u}}
    (member : MemberAt code) : host.identity.member member = some member :=
  (host.identity.member_eq_some member member).mpr ⟨converts code, rfl⟩

private theorem atMember_of_conversion {raw : RawTerm} {code : Term scope.total russellUniverse.{u}}
    {actual : Map scope.total russellUniverse.{u}} {input : MemberAt actual} {member : MemberAt code.name}
    (found : (RawTerm.elaborate host scope raw).bind Value.eraseCore = some (.member actual input))
    (converted : host.identity.member input = some member) :
    (RawTerm.elaborate host scope raw).bind (host.atMember code) = some member := by
  obtain ⟨value, valueAt, memberAt⟩ := Option.bind_eq_some_iff.mp found
  refine Option.bind_eq_some_iff.mpr ⟨value, valueAt, ?_⟩
  unfold Host.atMember
  rw [memberAt]
  exact converted

theorem atMember_of_core {raw : RawTerm} {code : Term scope.total russellUniverse.{u}}
    {member : MemberAt code.name} (converts : Reflexive host)
    (found : (RawTerm.elaborate host scope raw).bind Value.eraseCore = some (.member code.name member)) :
    (RawTerm.elaborate host scope raw).bind (host.atMember code) = some member :=
  atMember_of_conversion found (member_reflexive converts member)

private theorem retag_member {first next : Map scope.total russellUniverse.{u}} (value : MemberAt first)
    (same : first = next) : ∃ selected : MemberAt next, Synthesized.member first value = .member next selected := by
  subst next
  exact ⟨value, rfl⟩

private theorem observe_retag {Γ : Context.{u}} {first next : Map Γ russellUniverse.{u}}
    (same : first = next) (value : MemberAt first) :
    observeMember (same ▸ value : MemberAt next) = observeMember value := by
  cases same
  rfl

namespace PrefixRead

variable (prefixRead : PrefixRead host scope)

abbrev loopCode := (SignatureSurface.Binding.memberMeaning prefixRead.point prefixRead.point).code

def center (converts : Reflexive host) : Center host scope (.variable 3) (.variable 2) :=
  ⟨prefixRead.domain, prefixRead.domainAt, prefixRead.point, atMember_of_core converts prefixRead.pointAt⟩

abbrev binder := Binder.members prefixRead.domain.name prefixRead.point.term.name prefixRead.point.atParameter
abbrev opened := scope.underMotive prefixRead.binder

private theorem older_weakens {index : Nat} {value : Value scope.total}
    (found : RawTerm.elaborate host scope (.variable index) = some value) :
    RawTerm.elaborate host prefixRead.opened (.variable (index + 2)) =
      some (value.weaken prefixRead.binder.forget) := by
  change scope.locals[index]? = some value at found
  change prefixRead.opened.locals[index + 2]? = _
  rw [scope.underMotive_local, found]
  rfl

/-- Read the written type of both loops from the same lexical point. -/
theorem loopAnnotation_reads (converts : Reflexive host) :
    RawTerm.code host scope loopAnnotation = some (Term.named prefixRead.loopCode) := by
  let atPoint := atMember_of_core converts (code := prefixRead.domain) prefixRead.pointAt
  exact code_iff_erase.mpr
    (Option.bind_eq_some_iff.mpr ⟨_, (RawTerm.member_identity_iff host scope _ _ _ _).mpr
      ⟨prefixRead.domain, prefixRead.domainAt, prefixRead.point, prefixRead.point, atPoint, atPoint, rfl⟩, rfl⟩)

private def openEndpoint : MemberAt (prefixRead.binder.forget.thenMap prefixRead.domain.name) :=
  SignatureLexical.member prefixRead.binder.forget prefixRead.domain.name prefixRead.binder.endpoint
    prefixRead.binder.endpoint_over

/-- The actual motive is the identity from the retained point to the
    opened endpoint. Simultaneous substitution at the original point
    recovers the original loop code exactly. -/
theorem motive_reads (converts : Reflexive host) :
    ∃ code : Term prefixRead.binder.scope russellUniverse.{u},
      RawTerm.code host prefixRead.opened motive = some code ∧
      ∀ change : Map scope.total prefixRead.binder.scope,
        change.thenMap prefixRead.binder.forget = Map.identityMap scope.total →
        change.thenMap prefixRead.binder.endpoint = prefixRead.point.term.name →
        change.thenMap code.name = prefixRead.loopCode := by
  obtain ⟨domain, domainAt, domainErased⟩ := Option.bind_eq_some_iff.mp (code_iff_erase.mp prefixRead.domainAt)
  obtain ⟨openedDomain, domainWeak, domainName⟩ := Value.eraseCore_weaken_code prefixRead.binder.forget domainErased
  obtain ⟨point, pointAt, pointErased⟩ := Option.bind_eq_some_iff.mp prefixRead.pointAt
  obtain ⟨olderCode, olderPoint, olderWeak, olderChart⟩ := eraseCore_weaken_member prefixRead.binder.forget pointErased
  rcases olderChart with ⟨rfl, olderObserved⟩
  let printed : Term prefixRead.binder.scope russellUniverse.{u} :=
    Term.named (prefixRead.binder.forget.thenMap prefixRead.domain.name)
  have domainFound : RawTerm.code host prefixRead.opened (.variable 5) = some openedDomain :=
    code_iff_erase.mpr (Option.bind_eq_some_iff.mpr ⟨_, prefixRead.older_weakens domainAt, domainWeak⟩)
  have lowerFound : (RawTerm.elaborate host prefixRead.opened (.variable 4)).bind Value.eraseCore =
      some (.member printed.name olderPoint) :=
    Option.bind_eq_some_iff.mpr ⟨_, prefixRead.older_weakens pointAt, olderWeak⟩
  have upperFound : (RawTerm.elaborate host prefixRead.opened (.variable 1)).bind Value.eraseCore =
      some (.member printed.name prefixRead.openEndpoint) :=
    (prefixRead.center converts).endpoint_slot
  -- A term may have a different syntax while naming precisely the
  -- same universe code. Use its actual read name for both conversions.
  let lower : MemberAt openedDomain.name := domainName.symm ▸ olderPoint
  let upper : MemberAt openedDomain.name := domainName.symm ▸ prefixRead.openEndpoint
  have admitted : host.identity.converts printed.name openedDomain.name := by
    rw [domainName]
    exact converts _
  have lowerAt : (RawTerm.elaborate host prefixRead.opened (.variable 4)).bind (host.atMember openedDomain) = some lower :=
    atMember_of_conversion lowerFound ((host.identity.member_eq_some olderPoint lower).mpr ⟨admitted, rfl⟩)
  have upperAt : (RawTerm.elaborate host prefixRead.opened (.variable 1)).bind (host.atMember openedDomain) = some upper :=
    atMember_of_conversion upperFound
      ((host.identity.member_eq_some prefixRead.openEndpoint upper).mpr ⟨admitted, rfl⟩)
  let printedMotive := Term.named (SignatureSurface.Binding.memberMeaning lower upper).code
  have native := (RawTerm.member_identity_iff host prefixRead.opened _ _ _ (.core (.code printedMotive))).mpr
    ⟨openedDomain, domainFound, lower, upper, lowerAt, upperAt, rfl⟩
  refine ⟨printedMotive, code_iff_erase.mpr (Option.bind_eq_some_iff.mpr ⟨_, native, rfl⟩), ?_⟩
  intro change parameter more
  have type : prefixRead.domain.name = change.thenMap openedDomain.name :=
    (congrArg (fun map => map.thenMap prefixRead.domain.name) parameter).symm.trans
      (congrArg (fun name => change.thenMap name) domainName).symm
  have lowerChart : MemberChart change lower prefixRead.point :=
    ⟨type, ((congrArg (fun map => map.thenMap (observeMember prefixRead.point)) parameter).symm).trans
      (congrArg change.thenMap (olderObserved.symm.trans (observe_retag domainName.symm olderPoint).symm))⟩
  have upperObservation :
      observeMember upper = prefixRead.binder.endpoint.thenMap (Russell.decoded.reindexFamilyMap prefixRead.domain.name).value :=
    (observe_retag domainName.symm prefixRead.openEndpoint).trans (observe_lift _ _ _ prefixRead.binder.endpoint_over)
  have upperChart : MemberChart change upper prefixRead.point :=
    ⟨type, (congrArg (fun map => map.thenMap (Russell.decoded.reindexFamilyMap prefixRead.domain.name).value) more).symm.trans
      (congrArg change.thenMap upperObservation.symm)⟩
  exact (memberMeaning_code_along lowerChart upperChart).symm

/-- Both written composites run through the original checked J reader,
    and the result lies at precisely the retained loop code. -/
theorem composite_reads (converts : Reflexive host) (side : Bool) :
    ∃ (found : Elimination host scope (.variable 3) (.variable 2) motive
        (.variable (loopIndex side)) (.variable 2) (.variable (loopIndex (!side))))
      (value : MemberAt prefixRead.loopCode),
      SignatureNativePrefixMemberJSource.readMemberJ host scope (.variable 3) (.variable 2) motive
        (.variable (loopIndex side)) (.variable 2) (.variable (loopIndex (!side))) = some found ∧
      found.output = .core (.member prefixRead.loopCode value) ∧ found.center = prefixRead.center converts := by
  let center := prefixRead.center converts
  obtain ⟨body, bodyAt, specialize⟩ := prefixRead.motive_reads converts
  have fitsMethod : prefixRead.binder.refl.thenMap body.name = prefixRead.loopCode :=
    specialize prefixRead.binder.refl
      (Map.equal_of_apply_eq prefixRead.binder.refl_over)
      (Map.equal_of_apply_eq prefixRead.binder.refl_endpoint)
  obtain ⟨prepared, preparedAt⟩ :=
    (SignatureSurface.Binding.motive_succeeds host.identity prefixRead.binder body (.member prefixRead.loopCode (prefixRead.loop side))).mpr
      (show host.identity.converts prefixRead.loopCode (prefixRead.binder.refl.thenMap body.name) from
        fitsMethod ▸ converts prefixRead.loopCode)
  let endpoint := Synthesized.member prefixRead.domain.name prefixRead.point
  let proof := Synthesized.member prefixRead.loopCode (prefixRead.loop (!side))
  have endConversion := member_reflexive converts prefixRead.point
  have proofConversion := member_reflexive converts (prefixRead.loop (!side))
  obtain ⟨result, checked⟩ := Option.isSome_iff_exists.mp
    ((SignatureNativeOccurrenceChecks.kernel_accepts_iff host.identity center.start rfl
      prepared.1 prepared.2.1 prepared.2.2 endpoint proof).mpr
      (SignatureNativeOccurrenceChecks.member_conversions prefixRead.point (prefixRead.loop (!side))
        host.identity prefixRead.point (prefixRead.loop (!side)) endConversion proofConversion))
  let based : BasedRead host scope prefixRead.binder motive (.variable (loopIndex side)) :=
    ⟨body, bodyAt, _, prefixRead.loopAt side, prepared.1, prepared.2.1, prepared.2.2, preparedAt⟩
  let call : JRead host scope center.start motive (.variable (loopIndex side)) (.variable 2) (.variable (loopIndex (!side))) :=
    ⟨prefixRead.binder, rfl, based, endpoint, prefixRead.pointAt, proof, prefixRead.loopAt (!side), result, checked⟩
  let found : Elimination host scope (.variable 3) (.variable 2) motive (.variable (loopIndex side))
      (.variable 2) (.variable (loopIndex (!side))) := ⟨center, call⟩
  have exactArgs := SignatureBasedJReplay.kernel_member_arguments host.identity prefixRead.point
    prepared.1 prepared.2.1 prepared.2.2 prefixRead.point (prefixRead.loop (!side)) prefixRead.point
      endConversion (prefixRead.loop (!side)) proofConversion checked
  have argumentEnd : result.arguments.endpoint = prefixRead.point.term.name :=
    (congrArg Arguments.endpoint exactArgs)
  have preparedCode := SignatureFormedMotiveReplay.prepared_code_exact host.identity body preparedAt
  have resultType : prepared.1.atArguments result.arguments.identity = prefixRead.loopCode := by
    apply (congrArg result.arguments.identity.thenMap preparedCode).trans
    exact specialize result.arguments.identity (Map.equal_of_apply_eq result.arguments.parameter_at)
      ((Map.equal_of_apply_eq result.arguments.endpoint_at).trans argumentEnd)
  have shaped : ∃ value : MemberAt prefixRead.loopCode, result.output = .member prefixRead.loopCode value :=
    retag_member _ resultType
  obtain ⟨value, exactOutput⟩ := shaped
  exact ⟨found, value, found.replays, congrArg Value.core exactOutput, rfl⟩

include prefixRead in
theorem square_reads (converts : Reflexive host) :
    ∃ code : Term scope.total russellUniverse.{u}, RawTerm.code host scope squareCode = some code := by
  obtain ⟨pq, lower, _, lowerOut, _⟩ := prefixRead.composite_reads converts false
  obtain ⟨qp, upper, _, upperOut, _⟩ := prefixRead.composite_reads converts true
  have lowerCore : (RawTerm.elaborate host scope (composite false)).bind Value.eraseCore =
      some (.member prefixRead.loopCode lower) := by
    rw [show RawTerm.elaborate host scope (composite false) = some pq.output from pq.checks, lowerOut]
    rfl
  have upperCore : (RawTerm.elaborate host scope (composite true)).bind Value.eraseCore =
      some (.member prefixRead.loopCode upper) := by
    rw [show RawTerm.elaborate host scope (composite true) = some qp.output from qp.checks, upperOut]
    rfl
  let code := Term.named (SignatureSurface.Binding.memberMeaning lower upper).code
  have found := (RawTerm.member_identity_iff host scope loopAnnotation (composite false) (composite true)
    (.core (.code code))).mpr
    ⟨Term.named prefixRead.loopCode, prefixRead.loopAnnotation_reads converts, lower, upper,
      atMember_of_core converts lowerCore, atMember_of_core converts upperCore, rfl⟩
  exact ⟨code, code_iff_erase.mpr (Option.bind_eq_some_iff.mpr ⟨_, found, rfl⟩)⟩

end PrefixRead

end
end NatCubical.Glue.Sections.SignatureNativeTorusCompositeSource
