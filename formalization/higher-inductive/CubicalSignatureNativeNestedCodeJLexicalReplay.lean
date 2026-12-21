import CubicalSignatureNativePrefixRawCodeElimination
import CubicalSignatureNativeRawMemberSlotTransport

namespace NatCubical.Glue.Sections.SignatureNativeNestedCodeJLexicalReplay

open SignatureIdentityCompiler (Context Binder MotiveJudgement)
open SignatureSurface (MemberAt)
open SignatureSurface.Binding (motive_succeeds MethodPremise)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureLexicalTypeClosure (Value)
open SignatureKaposiKovacsDisplayedTermIdentity (BasedRead)
open SignatureBasedSourceReindex (universeRead)
open SignatureLexicalChartReindex (observeMember)
open SignatureNativePrefixCodeJSource (Elimination)
open SignatureNativePrefixRawCodeElimination (jCode jMember jErased)
open SignatureNativeRawMemberSlotTransport (MemberRead)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)

universe u

noncomputable section

variable {host : Host.{u}} {scope : Scope.{u}} {binder : Binder scope.total} {motive method : RawTerm}
  {code : Map scope.total russellUniverse.{u}}

/-- The supplied lexical member is the actual method prepared at
    reflexivity, with its checked conversion and complete decoded value. -/
structure MethodSelection (premises : BasedRead host scope binder motive method) (member : MemberAt code) : Prop where
  lexical : premises.method = .member code member
  converts : host.identity.converts code (premises.data.atArguments binder.refl)
  observes : observeMember member = premises.data.method.thenMap (universeRead premises.data.code)

theorem MethodSelection.code_eq {premises : BasedRead host scope binder motive method} {member : MemberAt code}
    (selected : MethodSelection premises member) : code = premises.data.atArguments binder.refl :=
  host.identity.sound selected.converts

theorem MethodSelection.member_exact {premises : BasedRead host scope binder motive method} {member : MemberAt code}
    (selected : MethodSelection premises member) :
    host.identity.member (expected := premises.data.atArguments binder.refl) member = some (selected.code_eq ▸ member) :=
  (host.identity.member_eq_some member _).mpr ⟨selected.converts, rfl⟩

/-- Recheck the supplied method at its original source occurrence.
    Motive preparation determines its exact reflexivity type. -/
theorem selectedMethod (premises : BasedRead host scope binder motive method) {member : MemberAt code}
    (methodAt : (RawTerm.elaborate host scope method).bind Value.eraseCore = some (.member code member)) :
    MethodSelection premises member := by
  have lexical : premises.method = .member code member := Option.some.inj (premises.methodAt.symm.trans methodAt)
  have accepted : ∃ checked, SignatureSurface.Binding.motive host.identity binder premises.code (.member code member) = some checked :=
    ⟨_, lexical ▸ premises.prepared⟩
  have converts := (motive_succeeds host.identity binder premises.code (.member code member)).mp accepted
  refine ⟨lexical, ?_, SignatureNativePrefixMemberJSource.BasedRead.lexical_method_chart premises lexical⟩
  change host.identity.converts code (binder.refl.thenMap premises.code.name) at converts
  simpa only [MotiveJudgement.atArguments, premises.code_exact] using converts

section Nested

variable {innerStart innerMotive innerMethod innerEndpoint innerProof : RawTerm}
  (inner : Elimination host scope innerStart innerMotive innerMethod innerEndpoint innerProof)

theorem outputAt :
    (RawTerm.elaborate host scope (.codeJ innerStart innerMotive innerMethod innerEndpoint innerProof)).bind Value.eraseCore =
      some (.member (jCode inner) (jMember inner)) := by
  rw [inner.checks, Option.bind_some, jErased]

/-- An outer J whose method is a literal earlier J prepares that
    very kernel member in its own reflexivity fibre. -/
theorem nestedMethod {start endpoint proof : RawTerm}
    (outer : Elimination host scope start motive (.codeJ innerStart innerMotive innerMethod innerEndpoint innerProof) endpoint proof) :
    MethodSelection outer.fixed.premises (jMember inner) :=
  selectedMethod outer.fixed.premises (outputAt inner)

end Nested

section Transport

variable {B : Context.{u}} {P : Prefix B} {site : Site P.paths scope}

/-- A transported native section still selects its actual rechecked
    lexical member when it supplies the later method. -/
theorem transportedMethod (premises : BasedRead host scope binder motive method) (earlier : MemberRead host site method) :
    MethodSelection premises earlier.sectionRead.value.member :=
  selectedMethod premises (Option.bind_eq_some_iff.mpr
    ⟨_, earlier.sectionRead.value.checked, earlier.sectionRead.value.erased⟩)

end Transport
end
end NatCubical.Glue.Sections.SignatureNativeNestedCodeJLexicalReplay
