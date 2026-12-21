import CubicalSignatureKaposiKovacsDeclarativeApplications

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDeclarativeIdentityRules

open SignatureIdentityCompiler (Binder CodeIdentity Context Expr MotiveJudgement)
open SignatureSurface (Host LargePathAt MemberAt SectionAt Synthesized Term)
open SignatureLexicalTypeClosure (TypeForm Value)
open SignatureLargeApplication (Over codePathLine)
open SignatureBasedJReplay (KernelResult)

universe u

abbrev Prepared {Γ : Context.{u}} (binder : Binder Γ) :=
  (data : MotiveJudgement binder) × (Expr data.code × Expr data.method)

/-- The method resides over the actual reflexivity argument of the motive. -/
def prepare {Γ : Context.{u}} (binder : Binder Γ) (body : Term binder.scope russellUniverse.{u})
    (method : MemberAt (binder.refl.thenMap body.name)) : Prepared binder :=
  let type := Russell.decodeFibrant body.name
  have reindex : type.reindex binder.refl = Russell.decodeFibrant (binder.refl.thenMap body.name) :=
    (⟨Russell.decoded, Russell.decodedKan⟩ : Fibrant.{u+1,u} russellUniverse.{u}).reindex_compose body.name binder.refl
  let comparison := type.family.realizedMap binder.refl (congrArg Fibrant.family reindex)
  let echo := method.term.follow comparison.value
  let data : MotiveJudgement binder :=
    ⟨body.name, echo.name, fun point =>
      (comparison.over (method.term.name.apply point)).trans (congrArg binder.refl.apply (method.atParameter point))⟩
  ⟨data, body.expr, echo.expr⟩

/-- A method is licensed by the host conversion at reflexivity, with a
    specified complete member of the written motive there. -/
inductive Method (host : Host.{u}) {Γ : Context.{u}} (binder : Binder Γ)
    (body : Term binder.scope russellUniverse.{u}) : Synthesized Γ → Prepared binder → Prop where
  | checked {code : Map Γ russellUniverse.{u}} (method : MemberAt code)
      (same : host.converts code (binder.refl.thenMap body.name)) :
      Method host binder body (.member code method) (prepare binder body (host.sound same ▸ method))

theorem Method.exact {host : Host.{u}} {Γ : Context.{u}} {binder : Binder Γ} {body : Term binder.scope russellUniverse.{u}}
    {method : Synthesized Γ} {prepared : Prepared binder} :
    Method host binder body method prepared ↔ SignatureSurface.Binding.motive host binder body method = some prepared := by
  constructor
  · intro checked
    cases checked with
    | checked method same =>
      have accepted := (host.member_eq_some method (host.sound same ▸ method)).mpr ⟨same, rfl⟩
      change ((host.member method).bind fun checked => some (prepare binder body checked)) = _
      rw [accepted]
      rfl
  · intro accepted
    cases method with
    | code _ | codePath _ _ => cases accepted
    | member code member =>
      unfold SignatureSurface.Binding.motive at accepted
      obtain ⟨checked, found, result⟩ := Option.bind_eq_some_iff.mp accepted
      obtain ⟨conversion, rfl⟩ := (host.member_eq_some member checked).mp found
      have same : prepare binder body (host.sound conversion ▸ member) = prepared := Option.some.inj result
      subst prepared
      exact .checked member conversion

/-- A universe path is a whole synthesized large path, including when
    obtained from a suitably typed lexical section by its actual line. -/
inductive PathView {Γ : Context.{u}} : Value Γ → (identity : CodeIdentity Γ) → LargePathAt identity → Prop where
  | core {identity : CodeIdentity Γ} (proof : LargePathAt identity) :
      PathView (.core (.codePath identity proof)) identity proof
  | bound {base : Context.{u}} (first next : Term base russellUniverse.{u}) (change : Map Γ base)
      (proof : Term Γ (TypeForm.codeIdentity first next).formed.total)
      (over : Over (TypeForm.codeIdentity first next).formed.projection change proof) :
      PathView (.bound ⟨base, .codeIdentity first next, change⟩ proof over)
        (codePathLine change ⟨first.name, next.name⟩ proof over).codeIdentity
        ⟨Term.named (codePathLine change ⟨first.name, next.name⟩ proof over).codeProof, fun _ => rfl⟩

theorem PathView.exact {Γ : Context.{u}} {value : Value Γ} {identity : CodeIdentity Γ} {proof : LargePathAt identity} :
    PathView value identity proof ↔ value.eraseCore = some (.codePath identity proof) := by
  constructor
  · intro view
    cases view <;> rfl
  · intro accepted
    cases value with
    | core entry =>
      have equal : entry = .codePath identity proof := Option.some.inj accepted
      subst entry
      exact .core proof
    | bound type term over =>
      obtain ⟨base, formation, change⟩ := type
      cases formation with
      | codeIdentity first next =>
        let line := codePathLine change ⟨first.name, next.name⟩ term over
        change some (Synthesized.codePath line.codeIdentity ⟨Term.named line.codeProof, fun _ => rfl⟩) =
          some (Synthesized.codePath identity proof) at accepted
        cases accepted
        exact .bound first next change term over
      | universeType | decoded _ | inductiveProduct _ _ | externalProduct _ _ =>
        cases accepted

def memberElimination {Γ : Context.{u}} {code : Map Γ russellUniverse.{u}} (start target : MemberAt code)
    (prepared : Prepared (.members code start.term.name start.atParameter))
    (proof : MemberAt (SignatureSurface.Binding.memberMeaning start target).code) : Synthesized Γ :=
  let identity := SignatureSurface.Binding.memberMeaning start target
  let decoded : SectionAt identity.family := cast (congrArg SectionAt identity.code_decodes) proof
  let arguments := identity.arguments decoded.term.name decoded.atParameter
  let expression := Expr.memberJ identity prepared.1 decoded.atParameter prepared.2.1 prepared.2.2 target.term.expr decoded.term.expr
  (⟨arguments, expression⟩ : KernelResult prepared.1).output

theorem codeIdentity_eq {Γ : Context.{u}} {written expected : CodeIdentity Γ}
    (lower : written.first = expected.first) (upper : written.next = expected.next) : written = expected := by
  cases written
  cases expected
  cases lower
  cases upper
  rfl

def codeElimination {Γ : Context.{u}} (start target : Term Γ russellUniverse.{u})
    (prepared : Prepared (.codes start.name)) (proof : LargePathAt (⟨start.name, target.name⟩ : CodeIdentity Γ)) :
    Synthesized Γ :=
  let identity : CodeIdentity Γ := ⟨start.name, target.name⟩
  let arguments := identity.arguments proof.term.name proof.atParameter
  let expression := Expr.codeJ identity prepared.1 proof.atParameter prepared.2.1 prepared.2.2 (.named identity.endpoint) proof.term.expr
  (⟨arguments, expression⟩ : KernelResult prepared.1).output

/-- The native case and path of a member eliminator are chosen by the
    endpoint conversion followed by conversion to the resulting small identity. -/
inductive MemberCase (host : Host.{u}) {Γ : Context.{u}} {code : Map Γ russellUniverse.{u}} (start : MemberAt code)
    (prepared : Prepared (.members code start.term.name start.atParameter)) :
    Synthesized Γ → Synthesized Γ → Synthesized Γ → Prop where
  | checked {endpointCode proofCode : Map Γ russellUniverse.{u}}
      (endpoint : MemberAt endpointCode) (proof : MemberAt proofCode)
      (endpointFits : host.converts endpointCode code)
      (proofFits : host.converts proofCode
        (SignatureSurface.Binding.memberMeaning start (host.sound endpointFits ▸ endpoint)).code) :
      MemberCase host start prepared (.member endpointCode endpoint) (.member proofCode proof)
        (memberElimination start (host.sound endpointFits ▸ endpoint) prepared (host.sound proofFits ▸ proof))

/-- Both endpoints of a large proof must convert to the actual code
    arguments, and its whole proof is transported to that code identity. -/
inductive CodeCase (host : Host.{u}) {Γ : Context.{u}} (start : Term Γ russellUniverse.{u})
    (prepared : Prepared (.codes start.name)) : Synthesized Γ → Synthesized Γ → Synthesized Γ → Prop where
  | checked (target : Term Γ russellUniverse.{u}) {identity : CodeIdentity Γ} (proof : LargePathAt identity)
      (lower : host.converts identity.first start.name) (upper : host.converts identity.next target.name) :
      CodeCase host start prepared (.code target) (.codePath identity proof)
        (codeElimination start target prepared (codeIdentity_eq (written := identity) (expected := ⟨start.name, target.name⟩) (host.sound lower) (host.sound upper) ▸ proof))

theorem MemberCase.exact {host : Host.{u}} {Γ : Context.{u}} {code : Map Γ russellUniverse.{u}}
    {start : MemberAt code} {prepared : Prepared (.members code start.term.name start.atParameter)}
    {target proof result : Synthesized Γ} :
    MemberCase host start prepared target proof result ↔
      SignatureSurface.Binding.applyMember host start prepared.1 prepared.2.1 prepared.2.2 target proof = some result := by
  constructor
  · intro typed
    cases typed with
    | checked endpoint proof endpointFits proofFits =>
      have endpointAt := (host.member_eq_some endpoint (host.sound endpointFits ▸ endpoint)).mpr ⟨endpointFits, rfl⟩
      have proofAt := (host.member_eq_some proof (host.sound proofFits ▸ proof)).mpr ⟨proofFits, rfl⟩
      unfold SignatureSurface.Binding.applyMember
      simp only [Option.bind_eq_bind, endpointAt, Option.bind_some, proofAt]
      rfl
  · intro accepted
    cases target with
    | code _ | codePath _ _ => cases accepted
    | member endpointCode endpoint =>
      unfold SignatureSurface.Binding.applyMember at accepted
      obtain ⟨target, targetAt, tail⟩ := Option.bind_eq_some_iff.mp accepted
      obtain ⟨endpointFits, rfl⟩ := (host.member_eq_some endpoint target).mp targetAt
      cases proof with
      | code _ | codePath _ _ => cases tail
      | member proofCode proof =>
        obtain ⟨actualProof, proofAt, output⟩ := Option.bind_eq_some_iff.mp tail
        obtain ⟨proofFits, rfl⟩ := (host.member_eq_some proof actualProof).mp proofAt
        have same : memberElimination start (host.sound endpointFits ▸ endpoint) prepared
            (host.sound proofFits ▸ proof) = result := Option.some.inj output
        subst result
        exact .checked endpoint proof endpointFits proofFits

theorem CodeCase.exact {host : Host.{u}} {Γ : Context.{u}} {start : Term Γ russellUniverse.{u}}
    {prepared : Prepared (.codes start.name)} {target proof result : Synthesized Γ} :
    CodeCase host start prepared target proof result ↔
      SignatureSurface.Binding.applyCode host start prepared.1 prepared.2.1 prepared.2.2 target proof = some result := by
  constructor
  · intro typed
    cases typed with
    | checked target proof lower upper =>
      obtain ⟨lowerRead, firstAt⟩ := (host.conversion_exists _ _).mpr lower
      obtain ⟨upperRead, nextAt⟩ := (host.conversion_exists _ _).mpr upper
      unfold SignatureSurface.Binding.applyCode
      simp only [Option.bind_eq_bind, firstAt, Option.bind_some, nextAt]
      rfl
  · intro accepted
    cases target with
    | member _ _ | codePath _ _ => cases accepted
    | code target =>
      cases proof with
      | code _ | member _ _ => cases accepted
      | codePath identity proof =>
        unfold SignatureSurface.Binding.applyCode at accepted
        obtain ⟨first, firstAt, tail⟩ := Option.bind_eq_some_iff.mp accepted
        obtain ⟨next, nextAt, output⟩ := Option.bind_eq_some_iff.mp tail
        have lower := (host.conversion_exists _ _).mp ⟨first, firstAt⟩
        have upper := (host.conversion_exists _ _).mp ⟨next, nextAt⟩
        have same : codeElimination start target prepared
            (codeIdentity_eq (written := identity) (expected := ⟨start.name, target.name⟩) (host.sound lower) (host.sound upper) ▸ proof) = result := Option.some.inj output
        subst result
        exact .checked target proof lower upper

end NatCubical.Glue.Sections.SignatureKaposiKovacsDeclarativeIdentityRules
