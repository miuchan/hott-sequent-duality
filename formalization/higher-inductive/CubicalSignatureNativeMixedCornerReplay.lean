import CubicalSignatureNativeCornerPrimitiveReplay
import CubicalSignatureNativePrefixMemberJSource

namespace NatCubical.Glue.Sections.SignatureNativeMixedCornerReplay

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureSurface (Term MemberAt)
open SignatureLexicalTypeClosure (Value)
open SignatureKaposiKovacsDisplayedTermIdentity (BasedRead JRead)
open SignatureNativePrefixMemberJSource (Center Elimination)
open SignatureNativeCornerPrimitiveReplay (Codes Members convert)
open SignatureNativeLexicalCechDescent (Checked)
open SignatureKaposiKovacsDeclarativeFormations (memberRefl_exact memberReflexivity)
open SignatureLexicalReflexivityRecheck (memberIdentity member_code_along member_coordinates_along)
open SignatureMemberConversionReplay (ConversionReplay)

universe u

noncomputable section

variable {host : Host.{u}} {scope : Scope.{u}}

section J

variable {domain point motive method endpoint proof : RawTerm}
  (first : Elimination host scope domain point motive method endpoint proof)

/-- The alternate spelling is checked only at the reached code and
    two-variable motive scope of the actual originally selected kernel. -/
structure ChildrenAt {newDomain newPoint newMotive newMethod newEndpoint newProof : RawTerm} where
  domain : RawTerm.code host scope newDomain = some first.center.code
  point : (RawTerm.elaborate host scope newPoint).bind (host.atMember first.center.code) = some first.center.member
  motive : RawTerm.code host (scope.underMotive first.center.binder) newMotive = some first.fixed.premises.code
  method : (RawTerm.elaborate host scope newMethod).bind Value.eraseCore = some first.fixed.premises.method
  endpoint : (RawTerm.elaborate host scope newEndpoint).bind Value.eraseCore = some first.call.endpoint
  proof : (RawTerm.elaborate host scope newProof).bind Value.eraseCore = some first.call.proof

variable {newDomain newPoint newMotive newMethod newEndpoint newProof : RawTerm}
  (children : ChildrenAt first (newDomain := newDomain) (newPoint := newPoint) (newMotive := newMotive)
    (newMethod := newMethod) (newEndpoint := newEndpoint) (newProof := newProof))

/-- Re-run the native source rule on different written proper children.
    Their actual matching reads preserve the original whole kernel result. -/
def replayJ : Elimination host scope newDomain newPoint newMotive newMethod newEndpoint newProof :=
  let center : Center host scope newDomain newPoint :=
    ⟨first.center.code, children.domain, first.center.member, children.point⟩
  let based : BasedRead host scope center.binder newMotive newMethod :=
    ⟨first.fixed.premises.code, children.motive, first.fixed.premises.method, children.method,
      first.fixed.premises.data, first.fixed.premises.body, first.fixed.premises.converted, first.fixed.premises.prepared⟩
  let call : JRead host scope center.start newMotive newMethod newEndpoint newProof :=
    ⟨center.binder, rfl, based, first.call.endpoint, children.endpoint, first.call.proof, children.proof,
      first.fixed.result, first.fixed.read⟩
  ⟨center, call⟩

theorem replayJ_output : (replayJ first children).output = first.output :=
  congrArg Value.core first.fixed.same

include children in
/-- This is an equality of actual checked readings of distinct raw
    source forms, derived from the proper children. -/
theorem replayJ_check : RawTerm.elaborate host scope (.memberJ newDomain newPoint newMotive newMethod newEndpoint newProof) =
    some first.output :=
  (replayJ first children).checks.trans (congrArg some (replayJ_output first children))

/-- A single checked change of method spelling preserves the entire
    enclosing J, including its actual proof and dependent motive. -/
theorem method_check {nextMethod : RawTerm}
    (agree : (RawTerm.elaborate host scope nextMethod).bind Value.eraseCore = some first.fixed.premises.method) :
    RawTerm.elaborate host scope (.memberJ domain point motive nextMethod endpoint proof) = some first.output :=
  replayJ_check first ⟨first.center.codeAt, first.center.memberAt, first.fixed.premises.codeAt, agree,
    first.call.endpointAt, first.call.proofAt⟩

end J

/-- An enclosing native reflexivity expression uses its actual checked
    child. Equality of two different spellings' readings composes here. -/
theorem reflect_congr {annotation first next : RawTerm}
    (reads : RawTerm.elaborate host scope first = RawTerm.elaborate host scope next) :
    RawTerm.elaborate host scope (.memberRefl annotation first) =
      RawTerm.elaborate host scope (.memberRefl annotation next) := by
  simp only [RawTerm.elaborate, reads]

section Reflect

variable {old next : Scope.{u}} (change : Map next.total old.total) (converts : ConversionReplay host.identity host.identity)
  {type point : RawTerm} (domain : Codes host change type) (names : Members host change point)

/-- Recheck native reflexivity of two related actual child readings
    after lexical transport. The degenerate proof's whole native cube
    follows by strict identity formation and the actual selected conversion. -/
def reflect {first : MemberAt domain.first.name}
    (found : (RawTerm.elaborate host old point).bind (host.atMember domain.first) = some first) :
    Members host change (.memberRefl type point) := by
  have existence : Nonempty (Members host change (.memberRefl type point)) := by
    obtain ⟨shifted, actual, chart⟩ := convert change names converts domain.chart found
    have before := (memberRefl_exact host old).mpr ⟨domain.first, first, domain.read, found, rfl⟩
    have after := (memberRefl_exact host next).mpr ⟨domain.second, shifted, domain.reread, actual, rfl⟩
    let original := SignatureLexicalReflexivityRecheck.memberReflexivity domain.first.name first
    let target := SignatureLexicalReflexivityRecheck.memberReflexivity domain.second.name shifted
    exact ⟨⟨(memberIdentity domain.first.name first).code, (memberIdentity domain.second.name shifted).code,
      original, target, Option.bind_eq_some_iff.mpr ⟨memberReflexivity first, before, rfl⟩,
      Option.bind_eq_some_iff.mpr ⟨memberReflexivity shifted, after, rfl⟩,
      ⟨member_code_along change first shifted chart.code_exact chart.observed,
        member_coordinates_along change first shifted chart.code_exact chart.observed⟩⟩⟩
  exact Classical.choice existence

end Reflect
end
end NatCubical.Glue.Sections.SignatureNativeMixedCornerReplay
