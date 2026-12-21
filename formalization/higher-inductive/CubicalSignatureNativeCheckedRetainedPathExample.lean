import CubicalSignatureNativeCheckedMemberPath
import CubicalSignatureNativeCheckedConstructorExample
import CubicalSignatureFormedIdentityReplay
import CubicalSignatureKaposiKovacsScopedVariableReplay

namespace NatCubical.Glue.Sections.SignatureNativeCheckedRetainedPathExample

open SignatureSurface (Term MemberAt)
open SignatureLexicalTypeClosure (Value TypeAt)
open SignatureKaposiKovacsSyntax (RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (ScopeWeakening)
open SignatureKaposiKovacsDisplayedTelescope (baseProjection)
open SignatureLexicalChartReindex (MemberChart observeMember eraseCore_weaken_member)
open SignatureFormedIdentityReplay (memberMeaning_code_along)
open SignatureNativeAlgebraTelescope (CheckedMemberIdentity)
open SignatureDeclaredVariableReplay (hereMap)
open SignatureNativeCheckedMemberPath (CheckedProof)
open SignatureNativeAlgebraExample (host start parameter)
open SignatureNativeCheckedConstructorExample
  (beforePath finish written checks pathType pathCode pathDomain domain_checked lower upper
    model pathGraph beforeModel pathCall boundaryReading model_signed model_signed_distinct)

noncomputable section

private abbrev change := baseProjection pathType

private abbrev weakens := ScopeWeakening.bind beforePath pathType

def retainedIdentity : RawTerm := .memberIdentity (.variable 3) (.variable 2) (.variable 1)

def retainedProof : RawTerm := .variable 0

theorem prefix_checks : SignatureKaposiKovacsSyntax.checkSignature host start written = some finish :=
  checks

private theorem domain_read :
    ∃ code, RawTerm.code host finish (.variable 3) = some code ∧ code.name = change.thenMap pathDomain.name :=
  weakens.variable_code domain_checked

def domain : Term finish.total russellUniverse.{0} := Classical.choose domain_read

private theorem current_domain : RawTerm.code host finish (.variable 3) = some domain :=
  (Classical.choose_spec domain_read).1

private theorem domain_name : domain.name = change.thenMap pathDomain.name :=
  (Classical.choose_spec domain_read).2

private theorem lower_original :
    (RawTerm.elaborate host beforePath (.variable 1)).bind Value.eraseCore = some (.member pathDomain.name lower) := rfl

private theorem upper_original :
    (RawTerm.elaborate host beforePath (.variable 0)).bind Value.eraseCore = some (.member pathDomain.name upper) := rfl

private theorem moved {index : Nat} {member : MemberAt pathDomain.name}
    (reads : (RawTerm.elaborate host beforePath (.variable index)).bind Value.eraseCore =
      some (.member pathDomain.name member)) :
    ∃ next : MemberAt domain.name,
      (RawTerm.elaborate host finish (.variable (index + 1))).bind Value.eraseCore = some (.member domain.name next) ∧
        MemberChart change member next := by
  obtain ⟨value, selected, erased⟩ := Option.bind_eq_some_iff.mp reads
  obtain ⟨type, next, observed, chart⟩ := eraseCore_weaken_member change erased
  have named : type = domain.name := chart.code_exact.trans domain_name.symm
  subst type
  have actual : RawTerm.elaborate host finish (.variable (index + 1)) = some (value.weaken change) := by
    change beforePath.locals[index]? = some value at selected
    change finish.locals[index + 1]? = _
    exact (weakens.locals index).trans (congrArg (Option.map (Value.weaken change)) selected)
  exact ⟨next, Option.bind_eq_some_iff.mpr ⟨_, actual, observed⟩, chart⟩

def currentLower : MemberAt domain.name := Classical.choose (moved lower_original)
def currentUpper : MemberAt domain.name := Classical.choose (moved upper_original)

private theorem lower_chart : MemberChart change lower currentLower :=
  (Classical.choose_spec (moved lower_original)).2

private theorem upper_chart : MemberChart change upper currentUpper :=
  (Classical.choose_spec (moved upper_original)).2

private theorem atMember {raw : RawTerm} {expected : Term finish.total russellUniverse.{0}}
    {code : Map finish.total russellUniverse.{0}} {original : MemberAt code} {selected : MemberAt expected.name}
    (reads : (RawTerm.elaborate host finish raw).bind Value.eraseCore = some (.member code original))
    (converts : host.identity.member original = some selected) :
    (RawTerm.elaborate host finish raw).bind (host.atMember expected) = some selected := by
  obtain ⟨value, found, erased⟩ := Option.bind_eq_some_iff.mp reads
  refine Option.bind_eq_some_iff.mpr ⟨value, found, ?_⟩
  unfold SignatureKaposiKovacsSyntax.Host.atMember
  rw [erased]
  exact converts

private theorem reflexive {type : Map finish.total russellUniverse.{0}} (member : MemberAt type) :
    host.identity.member member = some member :=
  (host.identity.member_eq_some _ _).mpr ⟨rfl, rfl⟩

def terminalCode : Term finish.total russellUniverse.{0} :=
  .named (SignatureSurface.Binding.memberMeaning currentLower currentUpper).code

private def terminalIdentity : CheckedMemberIdentity host finish (.variable 3) (.variable 2) (.variable 1) terminalCode :=
  ⟨domain, current_domain, currentLower, currentUpper,
    atMember (Classical.choose_spec (moved lower_original)).1 (reflexive currentLower),
    atMember (Classical.choose_spec (moved upper_original)).1 (reflexive currentUpper), rfl⟩

theorem terminal_code_reads : RawTerm.code host finish retainedIdentity = some terminalCode :=
  SignatureKaposiKovacsScopedVariableReplay.code_iff_erase.mpr
    (Option.bind_eq_some_iff.mpr ⟨_, (RawTerm.member_identity_iff host finish _ _ _ (.core (.code terminalCode))).mpr
      ⟨domain, current_domain, currentLower, currentUpper, terminalIdentity.lowerRead, terminalIdentity.upperRead, rfl⟩,
      rfl⟩)

private def freshPath : MemberAt (change.thenMap pathCode.name) :=
  SignatureLexical.member change pathCode.name (hereMap pathType).value (hereMap pathType).over

private theorem fresh_reads : (RawTerm.elaborate host finish retainedProof).bind Value.eraseCore =
    some (.member (change.thenMap pathCode.name) freshPath) := rfl

theorem native_code_transport : terminalCode.name = change.thenMap pathCode.name :=
  memberMeaning_code_along lower_chart upper_chart

/-- The original retained `p` slot passes the actual raw proof check
    at the reread identity of the two surviving distinct point slots. -/
def selected : CheckedProof host finish (.variable 3) (.variable 2) (.variable 1) retainedProof :=
  let member : MemberAt terminalCode.name := native_code_transport.symm ▸ freshPath
  ⟨terminalCode, terminal_code_reads, member, atMember fresh_reads
    ((host.identity.member_eq_some freshPath member).mpr ⟨native_code_transport.symm, rfl⟩)⟩

theorem reads : CheckedProof.read host finish (.variable 3) (.variable 2) (.variable 1) retainedProof = some selected :=
  selected.replays

private theorem identity_exact : selected.identity = terminalIdentity := by
  rcases selected.identity with ⟨code, codeAt, first, next, firstAt, nextAt, selectedCode⟩
  have sameCode : code = domain := Option.some.inj (codeAt.symm.trans current_domain)
  subst code
  have sameLower := Option.some.inj (firstAt.symm.trans terminalIdentity.lowerRead)
  have sameUpper := Option.some.inj (nextAt.symm.trans terminalIdentity.upperRead)
  subst first
  subst next
  rfl

theorem path_end (side : Bool) :
    (selected.path.atEnd side).value.thenMap (Russell.decoded.reindexFamilyMap selected.identity.domain.name).value =
      if side then observeMember currentUpper else observeMember currentLower := by
  have named := congrArg (fun map => map.thenMap (Russell.decoded.reindexFamilyMap selected.identity.domain.name).value)
    (selected.path_end side)
  cases side
  · have read := congrArg (fun (entry : CheckedMemberIdentity host finish (.variable 3) (.variable 2)
        (.variable 1) terminalCode) => observeMember entry.lower) identity_exact
    exact named.trans read
  · have read := congrArg (fun (entry : CheckedMemberIdentity host finish (.variable 3) (.variable 2)
        (.variable 1) terminalCode) => observeMember entry.upper) identity_exact
    exact named.trans read

private theorem model_forget : model.thenMap change = beforeModel := pathGraph.lift_over

/-- The checked path's two endpoint sections are still different in the
    existing nondegenerate Boolean-label realization of the full prefix. -/
theorem model_distinct :
    model.thenMap (selected.path.atEnd false).value ≠ model.thenMap (selected.path.atEnd true).value := by
  intro same
  have chosen : model.thenMap (observeMember currentLower) = model.thenMap (observeMember currentUpper) :=
    (congrArg model.thenMap (path_end false)).symm.trans
      ((congrArg (fun map => map.thenMap (Russell.decoded.reindexFamilyMap selected.identity.domain.name).value) same).trans
        (congrArg model.thenMap (path_end true)))
  have observed : beforeModel.thenMap (observeMember lower) = beforeModel.thenMap (observeMember upper) :=
    (congrArg (fun map => map.thenMap (observeMember lower)) model_forget).symm.trans
      ((congrArg model.thenMap lower_chart.observed).symm.trans
        (chosen.trans ((congrArg model.thenMap upper_chart.observed).trans
          (congrArg (fun map => map.thenMap (observeMember upper)) model_forget))))
  have equal : beforeModel.thenMap lower.term.name = beforeModel.thenMap upper.term.name := by
    apply Map.equal_of_apply_eq
    intro d point
    apply (Russell.decoded.reindexLift pathDomain.name).ext
    · exact (lower.atParameter (beforeModel.apply point)).trans (upper.atParameter (beforeModel.apply point)).symm
    · exact congrArg (fun map => map.apply point) observed
  exact model_signed_distinct ((model_signed false).trans (equal.trans (model_signed true).symm))

end
end NatCubical.Glue.Sections.SignatureNativeCheckedRetainedPathExample
