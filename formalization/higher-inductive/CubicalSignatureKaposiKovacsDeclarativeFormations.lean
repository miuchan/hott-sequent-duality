import CubicalSignatureKaposiKovacsDeclarativeIdentityRules

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDeclarativeFormations

open SignatureIdentityCompiler (Binder CodeIdentity Context MemberIdentity)
open SignatureSurface (MemberAt SectionAt Synthesized Term)
open SignatureLexicalTypeClosure (TypeForm Value)
open SignatureKaposiKovacsSyntax (Host RawTerm RawType Scope)
open SignatureKaposiKovacsDeclarativeApplications (LocalAt MemberView PositiveCut ExternalCut)
open SignatureExternalProducts (Product)
open SignatureLargeApplication (Over)
open SignatureKaposiKovacsDeclarativeIdentityRules (CodeCase MemberCase Method PathView Prepared)

universe u

/-- A universe code is either an ordinary synthesized code or the actual
    universe coordinate of a bound section. -/
inductive CodeView {Γ : Context.{u}} : Value Γ → Term Γ russellUniverse.{u} → Prop where
  | core (code : Term Γ russellUniverse.{u}) : CodeView (.core (.code code)) code
  | bound {base : Context.{u}} (change : Map Γ base)
      (term : Term Γ (TypeForm.universeType (Γ := base)).formed.total)
      (over : Over (TypeForm.universeType (Γ := base)).formed.projection change term) :
      CodeView (.bound ⟨base, .universeType, change⟩ term over)
        (term.follow ⟨fun entry => entry.2, fun _ _ => rfl⟩)

theorem CodeView.exact {Γ : Context.{u}} {value : Value Γ} {code : Term Γ russellUniverse.{u}} :
    CodeView value code ↔ Host.asCode value = some code := by
  constructor
  · intro view
    cases view <;> rfl
  · intro accepted
    cases value with
    | core entry =>
      cases entry with
      | code original =>
        have equal : original = code := Option.some.inj accepted
        subst code
        exact .core original
      | member _ _ | codePath _ _ => cases accepted
    | bound type term over =>
      obtain ⟨base, formation, change⟩ := type
      cases formation with
      | universeType =>
        have equal : term.follow ⟨fun entry => entry.2, fun _ _ => rfl⟩ = code := Option.some.inj accepted
        subst code
        exact .bound change term over
      | decoded _ | codeIdentity _ _ | inductiveProduct _ _ | externalProduct _ _ => cases accepted

/-- Checking a member at its written code uses the independent host conversion
    judgment and transports its actual lexical member along that equality. -/
inductive ChecksMember (host : Host.{u}) {Γ : Context.{u}} (domain : Term Γ russellUniverse.{u}) :
    Value Γ → MemberAt domain.name → Prop where
  | converted {value : Value Γ} {actual : Map Γ russellUniverse.{u}} {member : MemberAt actual}
      (view : MemberView value actual member) (same : host.identity.converts actual domain.name) :
      ChecksMember host domain value (host.identity.sound same ▸ member)

theorem ChecksMember.exact {host : Host.{u}} {Γ : Context.{u}} {domain : Term Γ russellUniverse.{u}}
    {value : Value Γ} {member : MemberAt domain.name} :
    ChecksMember host domain value member ↔ host.atMember domain value = some member := by
  constructor
  · intro typed
    cases typed with
    | @converted actual source view same =>
      exact Option.bind_eq_some_iff.mpr ⟨.member actual source, MemberView.exact.mp view,
        (host.identity.member_eq_some source _).mpr ⟨same, rfl⟩⟩
  · intro accepted
    obtain ⟨entry, erased, cut⟩ := Option.bind_eq_some_iff.mp accepted
    cases entry with
    | member actual source =>
      obtain ⟨same, rfl⟩ := (host.identity.member_eq_some source member).mp cut
      exact .converted (MemberView.exact.mpr erased) same
    | code _ | codePath _ _ => cases cut

/-- The native small reflexivity member, with its fiber transported along
    the selected identity family's decoding equation. -/
def memberReflexivity {Γ : Context.{u}} {code : Map Γ russellUniverse.{u}}
    (point : MemberAt code) : Value Γ :=
  let identity := MemberIdentity.reflexive code point.term.name point.atParameter
  let sectionValue : SectionAt identity.family := ⟨Term.named (MemberIdentity.refl code point.term.name point.atParameter), fun _ => rfl⟩
  .core (.member identity.code (cast (congrArg SectionAt identity.code_decodes.symm) sectionValue))

/-- Reflexivity of universe codes is a large path. -/
def codeReflexivity {Γ : Context.{u}} (point : Term Γ russellUniverse.{u}) : Value Γ :=
  .core (.codePath (CodeIdentity.reflexive point.name) ⟨Term.named (CodeIdentity.refl point.name), fun _ => rfl⟩)

section Native

variable (host : Host.{u}) (scope : Scope.{u})

theorem code_read_exact {source : RawTerm} {code : Term scope.total russellUniverse.{u}} :
    RawTerm.code host scope source = some code ↔
      ∃ value, RawTerm.elaborate host scope source = some value ∧ CodeView value code := by
  constructor
  · intro found
    obtain ⟨value, read, codeAt⟩ := Option.bind_eq_some_iff.mp found
    exact ⟨value, read, CodeView.exact.mpr codeAt⟩
  · rintro ⟨value, read, codeAt⟩
    exact Option.bind_eq_some_iff.mpr ⟨value, read, CodeView.exact.mp codeAt⟩

theorem member_read_exact {source : RawTerm} {code : Term scope.total russellUniverse.{u}} {member : MemberAt code.name} :
    (RawTerm.elaborate host scope source).bind (host.atMember code) = some member ↔
      ∃ value, RawTerm.elaborate host scope source = some value ∧ ChecksMember host code value member := by
  constructor
  · intro found
    obtain ⟨value, read, memberAt⟩ := Option.bind_eq_some_iff.mp found
    exact ⟨value, read, ChecksMember.exact.mpr memberAt⟩
  · rintro ⟨value, read, memberAt⟩
    exact Option.bind_eq_some_iff.mpr ⟨value, read, ChecksMember.exact.mp memberAt⟩

theorem memberRefl_exact {domain point : RawTerm} {result : Value scope.total} :
    RawTerm.elaborate host scope (.memberRefl domain point) = some result ↔
      ∃ (code : Term scope.total russellUniverse.{u}) (member : MemberAt code.name),
        RawTerm.code host scope domain = some code ∧
        (RawTerm.elaborate host scope point).bind (host.atMember code) = some member ∧
        result = memberReflexivity member := by
  rw [RawTerm.elaborate]
  constructor
  · intro accepted
    obtain ⟨code, found, tail⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨member, read, selected⟩ := Option.bind_eq_some_iff.mp tail
    exact ⟨code, member, found, read, (Option.some.inj selected).symm⟩
  · rintro ⟨code, member, found, read, rfl⟩
    exact Option.bind_eq_some_iff.mpr ⟨code, found, Option.bind_eq_some_iff.mpr ⟨member, read, rfl⟩⟩

theorem codeRefl_exact {point : RawTerm} {result : Value scope.total} :
    RawTerm.elaborate host scope (.codeRefl point) = some result ↔
      ∃ code : Term scope.total russellUniverse.{u},
        RawTerm.code host scope point = some code ∧ result = codeReflexivity code := by
  rw [RawTerm.elaborate]
  constructor
  · intro accepted
    obtain ⟨code, found, selected⟩ := Option.bind_eq_some_iff.mp accepted
    exact ⟨code, found, (Option.some.inj selected).symm⟩
  · rintro ⟨code, found, rfl⟩
    exact Option.bind_eq_some_iff.mpr ⟨code, found, rfl⟩

end Native

/-- The three lexical shapes consumed by the native identity rules. -/
inductive CoreView {Γ : Context.{u}} : Value Γ → Synthesized Γ → Prop where
  | code {value : Value Γ} {code : Term Γ russellUniverse.{u}} :
      CodeView value code → CoreView value (.code code)
  | member {value : Value Γ} {code : Map Γ russellUniverse.{u}} {member : MemberAt code} :
      MemberView value code member → CoreView value (.member code member)
  | path {value : Value Γ} {identity : CodeIdentity Γ} {proof : SignatureSurface.LargePathAt identity} :
      PathView value identity proof → CoreView value (.codePath identity proof)

theorem CoreView.exact {Γ : Context.{u}} {value : Value Γ} {actual : Synthesized Γ} :
    CoreView value actual ↔ value.eraseCore = some actual := by
  constructor
  · intro recognized
    cases recognized with
    | code view => cases view <;> rfl
    | member view => exact MemberView.exact.mp view
    | path view => exact PathView.exact.mp view
  · intro read
    cases actual with
    | code code =>
      apply CoreView.code (CodeView.exact.mpr ?_)
      unfold Host.asCode
      change value.eraseCore.bind _ = _
      rw [read]
      rfl
    | member _ _ => exact .member (MemberView.exact.mpr read)
    | codePath _ _ => exact .path (PathView.exact.mpr read)

theorem core_read_exact (host : Host.{u}) (scope : Scope.{u}) {source : RawTerm} {actual : Synthesized scope.total} :
    (RawTerm.elaborate host scope source).bind Value.eraseCore = some actual ↔
      ∃ value, RawTerm.elaborate host scope source = some value ∧ CoreView value actual := by
  constructor
  · intro native
    obtain ⟨value, found, seen⟩ := Option.bind_eq_some_iff.mp native
    exact ⟨value, found, CoreView.exact.mpr seen⟩
  · rintro ⟨value, found, view⟩
    exact Option.bind_eq_some_iff.mpr ⟨value, found, CoreView.exact.mp view⟩

/-- Invert the native based reader at the binder already determined by the
    actual start point. The shape of the selected method is declarative. -/
theorem checkedJ_inputs_exact (host : Host.{u}) {Γ : Context.{u}} {start : Synthesized Γ} {binder : Binder Γ}
    (bound : SignatureSurface.Binding.fromPoint start = some binder)
    (motive : (b : Binder Γ) → Option (Term b.scope russellUniverse.{u}))
    (method endpoint proof : Option (Synthesized Γ)) {output : Synthesized Γ} :
    host.checkedJ start motive method endpoint proof = some output ↔
      ∃ (body : Term binder.scope russellUniverse.{u}) (methodValue target path : Synthesized Γ) (prepared : Prepared binder),
        motive binder = some body ∧ method = some methodValue ∧ endpoint = some target ∧ proof = some path ∧
        Method host.identity binder body methodValue prepared ∧
        SignatureSurface.Binding.eliminate host.identity start binder bound prepared.1 prepared.2.1 prepared.2.2 target path = some output := by
  unfold Host.checkedJ
  rw [SignatureSurface.Binding.binderView_found _ _ bound]
  change ((motive binder).bind _) = some output ↔ _
  constructor
  · intro accepted
    obtain ⟨body, bodyAt, tail⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨methodValue, methodAt, tail⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨prepared, preparedAt, tail⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨target, targetAt, tail⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨path, pathAt, run⟩ := Option.bind_eq_some_iff.mp tail
    exact ⟨body, methodValue, target, path, prepared, bodyAt, methodAt, targetAt, pathAt, Method.exact.mpr preparedAt, run⟩
  · rintro ⟨body, methodValue, target, path, prepared, bodyAt, methodAt, targetAt, pathAt, methodTyped, run⟩
    exact Option.bind_eq_some_iff.mpr ⟨body, bodyAt, Option.bind_eq_some_iff.mpr
      ⟨methodValue, methodAt, Option.bind_eq_some_iff.mpr ⟨prepared, Method.exact.mp methodTyped,
        Option.bind_eq_some_iff.mpr ⟨target, targetAt, Option.bind_eq_some_iff.mpr ⟨path, pathAt, run⟩⟩⟩⟩⟩

/-- Native beta uses the same selected method and the actual reflexivity
    argument. Its result is the whole propositional computation. -/
theorem checkedBeta_inputs_exact (host : Host.{u}) {Γ : Context.{u}} {start : Synthesized Γ} {binder : Binder Γ}
    (bound : SignatureSurface.Binding.fromPoint start = some binder)
    (motive : (b : Binder Γ) → Option (Term b.scope russellUniverse.{u})) (method : Option (Synthesized Γ))
    {output : Synthesized Γ} :
    host.checkedBeta start motive method = some output ↔
      ∃ (body : Term binder.scope russellUniverse.{u}) (methodValue : Synthesized Γ) (prepared : Prepared binder),
        motive binder = some body ∧ method = some methodValue ∧ Method host.identity binder body methodValue prepared ∧
        output = SignatureSurface.Binding.beta prepared.1 prepared.2.1 prepared.2.2 := by
  rw [host.checkedBeta_iff start motive method output]
  constructor
  · rintro ⟨chosen, chosenAt, body, bodyAt, methodValue, methodAt, prepared, checked, rfl⟩
    have same : chosen = binder := Option.some.inj (chosenAt.symm.trans bound)
    subst chosen
    exact ⟨body, methodValue, prepared, bodyAt, methodAt, Method.exact.mpr checked, rfl⟩
  · rintro ⟨body, methodValue, prepared, bodyAt, methodAt, checked, rfl⟩
    exact ⟨binder, bound, body, bodyAt, methodValue, methodAt, prepared, Method.exact.mp checked, rfl⟩

section RawIdentity

variable (host : Host.{u}) (scope : Scope.{u})

private theorem memberBeta_exact {domain point motive method : RawTerm} {value : Value scope.total} :
    RawTerm.elaborate host scope (.memberBeta domain point motive method) = some value ↔
      ∃ (code : Term scope.total russellUniverse.{u}) (start : MemberAt code.name) (output : Synthesized scope.total),
        RawTerm.code host scope domain = some code ∧
        (RawTerm.elaborate host scope point).bind (host.atMember code) = some start ∧
        host.checkedBeta (.member code.name start) (fun binder => RawTerm.code host (scope.underMotive binder) motive)
          ((RawTerm.elaborate host scope method).bind Value.eraseCore) = some output ∧ value = .core output := by
  rw [RawTerm.elaborate]
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff]
  constructor
  · rintro ⟨code, codeAt, start, startAt, output, outputAt, rfl⟩
    exact ⟨code, start, output, codeAt, startAt, outputAt, rfl⟩
  · rintro ⟨code, start, output, codeAt, startAt, outputAt, rfl⟩
    exact ⟨code, codeAt, start, startAt, output, outputAt, rfl⟩

private theorem codeJ_exact {point motive method endpoint proof : RawTerm} {value : Value scope.total} :
    RawTerm.elaborate host scope (.codeJ point motive method endpoint proof) = some value ↔
      ∃ (start : Term scope.total russellUniverse.{u}) (output : Synthesized scope.total),
        RawTerm.code host scope point = some start ∧
        host.checkedJ (.code start) (fun binder => RawTerm.code host (scope.underMotive binder) motive)
          ((RawTerm.elaborate host scope method).bind Value.eraseCore)
          ((RawTerm.elaborate host scope endpoint).bind Value.eraseCore)
          ((RawTerm.elaborate host scope proof).bind Value.eraseCore) = some output ∧ value = .core output := by
  rw [RawTerm.elaborate]
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff]
  constructor
  · rintro ⟨start, startAt, output, outputAt, rfl⟩
    exact ⟨start, output, startAt, outputAt, rfl⟩
  · rintro ⟨start, output, startAt, outputAt, rfl⟩
    exact ⟨start, startAt, output, outputAt, rfl⟩

private theorem codeBeta_exact {point motive method : RawTerm} {value : Value scope.total} :
    RawTerm.elaborate host scope (.codeBeta point motive method) = some value ↔
      ∃ (start : Term scope.total russellUniverse.{u}) (output : Synthesized scope.total),
        RawTerm.code host scope point = some start ∧
        host.checkedBeta (.code start) (fun binder => RawTerm.code host (scope.underMotive binder) motive)
          ((RawTerm.elaborate host scope method).bind Value.eraseCore) = some output ∧ value = .core output := by
  rw [RawTerm.elaborate]
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff]
  constructor
  · rintro ⟨start, startAt, output, outputAt, rfl⟩
    exact ⟨start, output, startAt, outputAt, rfl⟩
  · rintro ⟨start, output, startAt, outputAt, rfl⟩
    exact ⟨start, startAt, output, outputAt, rfl⟩

end RawIdentity

abbrev memberBinder {Γ : Context.{u}} {code : Map Γ russellUniverse.{u}} (start : MemberAt code) : Binder Γ :=
  .members code start.term.name start.atParameter

abbrev codeBinder {Γ : Context.{u}} (start : Term Γ russellUniverse.{u}) : Binder Γ := .codes start.name

/-- Native terms formed from lexical variables, large applications,
    identity introduction and elimination, and small product formation. -/
inductive Supported : RawTerm → Prop where
  | lexical (index : Nat) : Supported (.variable index)
  | positive {function argument : RawTerm} :
      Supported function → Supported argument → Supported (.positiveApply function argument)
  | external {function : RawTerm} (token : Nat) :
      Supported function → Supported (.externalApply function token)
  | memberIdentity {domain first next : RawTerm} :
      Supported domain → Supported first → Supported next → Supported (.memberIdentity domain first next)
  | memberRefl {domain point : RawTerm} :
      Supported domain → Supported point → Supported (.memberRefl domain point)
  | codeRefl {point : RawTerm} : Supported point → Supported (.codeRefl point)
  | memberJ {domain point motive method endpoint proof : RawTerm} :
      Supported domain → Supported point → Supported motive → Supported method → Supported endpoint → Supported proof →
      Supported (.memberJ domain point motive method endpoint proof)
  | memberBeta {domain point motive method : RawTerm} :
      Supported domain → Supported point → Supported motive → Supported method → Supported (.memberBeta domain point motive method)
  | codeJ {point motive method endpoint proof : RawTerm} :
      Supported point → Supported motive → Supported method → Supported endpoint → Supported proof →
      Supported (.codeJ point motive method endpoint proof)
  | codeBeta {point motive method : RawTerm} :
      Supported point → Supported motive → Supported method → Supported (.codeBeta point motive method)
  | smallProduct (token : Nat) {body : RawTerm} : Supported body → Supported (.infinitaryProduct token body)

/-- An independent native judgment for this fragment. Product formation
    extends the actual external scope, and all term premises are derivations. -/
inductive Derives (host : Host.{u}) : (scope : Scope.{u}) → RawTerm → Value scope.total → Prop where
  | lexical {scope : Scope.{u}} {index : Nat} {value : Value scope.total} :
      LocalAt scope.locals index value → Derives host scope (.variable index) value
  | positive {scope : Scope.{u}} {function argument : RawTerm} {fn input result : Value scope.total} :
      Derives host scope function fn → Derives host scope argument input →
      PositiveCut host.identity fn input result → Derives host scope (.positiveApply function argument) result
  | external {scope : Scope.{u}} {function : RawTerm} {token : Nat} {fn result : Value scope.total} :
      Derives host scope function fn → ExternalCut host scope fn token result →
      Derives host scope (.externalApply function token) result
  | memberIdentity {scope : Scope.{u}} {domain first next : RawTerm} {A a b : Value scope.total}
      {code : Term scope.total russellUniverse.{u}} {left right : MemberAt code.name} :
      Derives host scope domain A → CodeView A code →
      Derives host scope first a → ChecksMember host code a left →
      Derives host scope next b → ChecksMember host code b right →
      Derives host scope (.memberIdentity domain first next)
        (.core (.code (Term.named (SignatureSurface.Binding.memberMeaning left right).code)))
  | memberRefl {scope : Scope.{u}} {domain point : RawTerm} {A a : Value scope.total}
      {code : Term scope.total russellUniverse.{u}} {member : MemberAt code.name} :
      Derives host scope domain A → CodeView A code →
      Derives host scope point a → ChecksMember host code a member →
      Derives host scope (.memberRefl domain point) (memberReflexivity member)
  | codeRefl {scope : Scope.{u}} {point : RawTerm} {A : Value scope.total} {code : Term scope.total russellUniverse.{u}} :
      Derives host scope point A → CodeView A code →
      Derives host scope (.codeRefl point) (codeReflexivity code)
  | memberJ {scope : Scope.{u}} {domain point motive method endpoint proof : RawTerm}
      {A a m e p : Value scope.total} {code : Term scope.total russellUniverse.{u}} {start : MemberAt code.name}
      {bodyValue : Value (scope.underMotive (memberBinder start)).total}
      {body : Term (memberBinder start).scope russellUniverse.{u}} {prepared : Prepared (memberBinder start)}
      {methodValue target path output : Synthesized scope.total} :
      Derives host scope domain A → CodeView A code →
      Derives host scope point a → ChecksMember host code a start →
      Derives host (scope.underMotive (memberBinder start)) motive bodyValue → CodeView bodyValue body →
      Derives host scope method m → CoreView m methodValue → Method host.identity (memberBinder start) body methodValue prepared →
      Derives host scope endpoint e → CoreView e target →
      Derives host scope proof p → CoreView p path → MemberCase host.identity start prepared target path output →
      Derives host scope (.memberJ domain point motive method endpoint proof) (.core output)
  | memberBeta {scope : Scope.{u}} {domain point motive method : RawTerm} {A a m : Value scope.total}
      {code : Term scope.total russellUniverse.{u}} {start : MemberAt code.name}
      {bodyValue : Value (scope.underMotive (memberBinder start)).total}
      {body : Term (memberBinder start).scope russellUniverse.{u}} {prepared : Prepared (memberBinder start)}
      {methodValue : Synthesized scope.total} :
      Derives host scope domain A → CodeView A code →
      Derives host scope point a → ChecksMember host code a start →
      Derives host (scope.underMotive (memberBinder start)) motive bodyValue → CodeView bodyValue body →
      Derives host scope method m → CoreView m methodValue → Method host.identity (memberBinder start) body methodValue prepared →
      Derives host scope (.memberBeta domain point motive method)
        (.core (SignatureSurface.Binding.beta prepared.1 prepared.2.1 prepared.2.2))
  | codeJ {scope : Scope.{u}} {point motive method endpoint proof : RawTerm} {a m e p : Value scope.total}
      {start : Term scope.total russellUniverse.{u}}
      {bodyValue : Value (scope.underMotive (codeBinder start)).total}
      {body : Term (codeBinder start).scope russellUniverse.{u}} {prepared : Prepared (codeBinder start)}
      {methodValue target path output : Synthesized scope.total} :
      Derives host scope point a → CodeView a start →
      Derives host (scope.underMotive (codeBinder start)) motive bodyValue → CodeView bodyValue body →
      Derives host scope method m → CoreView m methodValue → Method host.identity (codeBinder start) body methodValue prepared →
      Derives host scope endpoint e → CoreView e target →
      Derives host scope proof p → CoreView p path → CodeCase host.identity start prepared target path output →
      Derives host scope (.codeJ point motive method endpoint proof) (.core output)
  | codeBeta {scope : Scope.{u}} {point motive method : RawTerm} {a m : Value scope.total}
      {start : Term scope.total russellUniverse.{u}}
      {bodyValue : Value (scope.underMotive (codeBinder start)).total}
      {body : Term (codeBinder start).scope russellUniverse.{u}} {prepared : Prepared (codeBinder start)}
      {methodValue : Synthesized scope.total} :
      Derives host scope point a → CodeView a start →
      Derives host (scope.underMotive (codeBinder start)) motive bodyValue → CodeView bodyValue body →
      Derives host scope method m → CoreView m methodValue → Method host.identity (codeBinder start) body methodValue prepared →
      Derives host scope (.codeBeta point motive method)
        (.core (SignatureSurface.Binding.beta prepared.1 prepared.2.1 prepared.2.2))
  | smallProduct {scope : Scope.{u}} {token : Nat} {body : RawTerm}
      {domain : Fibrant.{u+1,u} scope.base} {B : Value (scope.underExternal domain).total}
      {code : Term (scope.underExternal domain).total russellUniverse.{u}} :
      host.external.type scope.base token = some domain →
      Derives host (scope.underExternal domain) body B → CodeView B code →
      Derives host scope (.infinitaryProduct token body) (.core (.code (Product.form ⟨domain.reindex scope.parameters, code⟩)))

theorem Derives.ofApplication {host : Host.{u}} {scope : Scope.{u}} {source : RawTerm} {value : Value scope.total}
    (typed : SignatureKaposiKovacsDeclarativeApplications.Derives host scope source value) : Derives host scope source value := by
  induction typed with
  | lexical atSlot => exact .lexical atSlot
  | positive _ _ cut fn input => exact .positive fn input cut
  | external _ cut fn => exact .external fn cut

theorem Derives.supported {host : Host.{u}} {scope : Scope.{u}} {source : RawTerm} {value : Value scope.total}
    (typed : Derives host scope source value) : Supported source := by
  induction typed with
  | lexical => exact .lexical _
  | positive _ _ _ fn input => exact .positive fn input
  | external _ _ fn => exact .external _ fn
  | memberIdentity _ _ _ _ _ _ domain first next => exact .memberIdentity domain first next
  | memberRefl _ _ _ _ domain point => exact .memberRefl domain point
  | codeRefl _ _ point => exact .codeRefl point
  | memberJ _ _ _ _ _ _ _ _ _ _ _ _ _ _ domain point motive method endpoint proof =>
    exact .memberJ domain point motive method endpoint proof
  | memberBeta _ _ _ _ _ _ _ _ _ domain point motive method => exact .memberBeta domain point motive method
  | codeJ _ _ _ _ _ _ _ _ _ _ _ _ point motive method endpoint proof =>
    exact .codeJ point motive method endpoint proof
  | codeBeta _ _ _ _ _ _ _ point motive method => exact .codeBeta point motive method
  | smallProduct _ _ _ body => exact .smallProduct _ body

theorem Derives.elaborates {host : Host.{u}} {scope : Scope.{u}} {source : RawTerm} {value : Value scope.total}
    (typed : Derives host scope source value) : RawTerm.elaborate host scope source = some value := by
  induction typed with
  | lexical atSlot =>
    rw [RawTerm.elaborate]
    exact LocalAt.exact.mp atSlot
  | positive _ _ cut fn input =>
    exact (RawTerm.positive_apply_iff host _ _ _ _).mpr ⟨_, _, fn, input, PositiveCut.exact.mp cut⟩
  | external _ cut fn =>
    rw [RawTerm.elaborate, fn]
    exact ExternalCut.exact.mp cut
  | memberIdentity _ codeView _ leftView _ rightView domain first next =>
    exact (RawTerm.member_identity_iff host _ _ _ _ _).mpr
      ⟨_, (code_read_exact host _).mpr ⟨_, domain, codeView⟩, _, _,
        (member_read_exact host _).mpr ⟨_, first, leftView⟩, (member_read_exact host _).mpr ⟨_, next, rightView⟩, rfl⟩
  | memberRefl _ codeView _ memberView domain point =>
    exact (memberRefl_exact host _).mpr
      ⟨_, _, (code_read_exact host _).mpr ⟨_, domain, codeView⟩, (member_read_exact host _).mpr ⟨_, point, memberView⟩, rfl⟩
  | codeRefl _ codeView point =>
    exact (codeRefl_exact host _).mpr ⟨_, (code_read_exact host _).mpr ⟨_, point, codeView⟩, rfl⟩
  | memberJ _ domainView _ startView _ motiveView _ rawMethod methodTyped
      _ rawEndpoint _ rawProof caseTyped domain point motive method endpoint proof =>
    apply (RawTerm.member_j_iff host _ _ _ _ _ _ _ _).mpr
    refine ⟨_, _, (code_read_exact host _).mpr ⟨_, domain, domainView⟩,
      (member_read_exact host _).mpr ⟨_, point, startView⟩, _, ?_, rfl⟩
    apply (checkedJ_inputs_exact host rfl _ _ _ _).mpr
    exact ⟨_, _, _, _, _, (code_read_exact host _).mpr ⟨_, motive, motiveView⟩,
      (core_read_exact host _).mpr ⟨_, method, rawMethod⟩,
      (core_read_exact host _).mpr ⟨_, endpoint, rawEndpoint⟩,
      (core_read_exact host _).mpr ⟨_, proof, rawProof⟩, methodTyped, MemberCase.exact.mp caseTyped⟩
  | memberBeta _ domainView _ startView _ motiveView _ rawMethod methodTyped domain point motive method =>
    apply (memberBeta_exact host _).mpr
    refine ⟨_, _, _, (code_read_exact host _).mpr ⟨_, domain, domainView⟩,
      (member_read_exact host _).mpr ⟨_, point, startView⟩, ?_, rfl⟩
    apply (checkedBeta_inputs_exact host rfl _ _).mpr
    exact ⟨_, _, _, (code_read_exact host _).mpr ⟨_, motive, motiveView⟩,
      (core_read_exact host _).mpr ⟨_, method, rawMethod⟩, methodTyped, rfl⟩
  | codeJ _ startView _ motiveView _ rawMethod methodTyped
      _ rawEndpoint _ rawProof caseTyped point motive method endpoint proof =>
    apply (codeJ_exact host _).mpr
    refine ⟨_, _, (code_read_exact host _).mpr ⟨_, point, startView⟩, ?_, rfl⟩
    apply (checkedJ_inputs_exact host rfl _ _ _ _).mpr
    exact ⟨_, _, _, _, _, (code_read_exact host _).mpr ⟨_, motive, motiveView⟩,
      (core_read_exact host _).mpr ⟨_, method, rawMethod⟩,
      (core_read_exact host _).mpr ⟨_, endpoint, rawEndpoint⟩,
      (core_read_exact host _).mpr ⟨_, proof, rawProof⟩, methodTyped, CodeCase.exact.mp caseTyped⟩
  | codeBeta _ startView _ motiveView _ rawMethod methodTyped point motive method =>
    apply (codeBeta_exact host _).mpr
    refine ⟨_, _, (code_read_exact host _).mpr ⟨_, point, startView⟩, ?_, rfl⟩
    apply (checkedBeta_inputs_exact host rfl _ _).mpr
    exact ⟨_, _, _, (code_read_exact host _).mpr ⟨_, motive, motiveView⟩,
      (core_read_exact host _).mpr ⟨_, method, rawMethod⟩, methodTyped, rfl⟩
  | smallProduct found _ codeView body =>
    exact (RawTerm.infinitary_product_iff host _ _ _ _).mpr
      ⟨_, found, _, (code_read_exact host _).mpr ⟨_, body, codeView⟩, rfl⟩

theorem Supported.invert {host : Host.{u}} {source : RawTerm} (supported : Supported source)
    {scope : Scope.{u}} {value : Value scope.total} (accepted : RawTerm.elaborate host scope source = some value) :
    Derives host scope source value := by
  induction supported generalizing scope with
  | lexical =>
    rw [RawTerm.elaborate] at accepted
    exact .lexical (LocalAt.exact.mpr accepted)
  | positive _ _ fn input =>
    obtain ⟨f, a, functionAt, argumentAt, cut⟩ := (RawTerm.positive_apply_iff host scope _ _ value).mp accepted
    exact .positive (fn functionAt) (input argumentAt) (PositiveCut.exact.mpr cut)
  | external token _ fn =>
    rw [RawTerm.elaborate] at accepted
    obtain ⟨f, functionAt, cut⟩ := Option.bind_eq_some_iff.mp accepted
    exact .external (fn functionAt) (ExternalCut.exact.mpr cut)
  | memberIdentity _ _ _ domain first next =>
    obtain ⟨code, domainAt, left, right, leftAt, rightAt, rfl⟩ :=
      (RawTerm.member_identity_iff host scope _ _ _ value).mp accepted
    obtain ⟨A, domainRead, codeView⟩ := (code_read_exact host scope).mp domainAt
    obtain ⟨a, firstRead, leftView⟩ := (member_read_exact host scope).mp leftAt
    obtain ⟨b, nextRead, rightView⟩ := (member_read_exact host scope).mp rightAt
    exact .memberIdentity (domain domainRead) codeView (first firstRead) leftView (next nextRead) rightView
  | memberRefl _ _ domain point =>
    obtain ⟨code, member, domainAt, memberAt, rfl⟩ := (memberRefl_exact host scope).mp accepted
    obtain ⟨A, domainRead, codeView⟩ := (code_read_exact host scope).mp domainAt
    obtain ⟨a, pointRead, memberView⟩ := (member_read_exact host scope).mp memberAt
    exact .memberRefl (domain domainRead) codeView (point pointRead) memberView
  | codeRefl _ point =>
    obtain ⟨code, pointAt, rfl⟩ := (codeRefl_exact host scope).mp accepted
    obtain ⟨A, pointRead, codeView⟩ := (code_read_exact host scope).mp pointAt
    exact .codeRefl (point pointRead) codeView
  | memberJ _ _ _ _ _ _ domain point motive method endpoint proof =>
    obtain ⟨code, start, codeAt, pointAt, output, checked, rfl⟩ :=
      (RawTerm.member_j_iff host scope _ _ _ _ _ _ value).mp accepted
    obtain ⟨body, methodValue, target, path, prepared, motiveAt, methodAt, endpointAt, proofAt, methodTyped, run⟩ :=
      (checkedJ_inputs_exact host (binder := memberBinder start) rfl _ _ _ _).mp checked
    obtain ⟨_, domainRead, domainView⟩ := (code_read_exact host scope).mp codeAt
    obtain ⟨_, pointRead, startView⟩ := (member_read_exact host scope).mp pointAt
    obtain ⟨_, motiveRead, motiveView⟩ := (code_read_exact host _).mp motiveAt
    obtain ⟨_, methodRead, methodView⟩ := (core_read_exact host scope).mp methodAt
    obtain ⟨_, endpointRead, endpointView⟩ := (core_read_exact host scope).mp endpointAt
    obtain ⟨_, proofRead, proofView⟩ := (core_read_exact host scope).mp proofAt
    exact .memberJ (domain domainRead) domainView (point pointRead) startView (motive motiveRead) motiveView
      (method methodRead) methodView methodTyped (endpoint endpointRead) endpointView (proof proofRead) proofView
      (MemberCase.exact.mpr run)
  | memberBeta _ _ _ _ domain point motive method =>
    obtain ⟨code, start, output, codeAt, pointAt, checked, rfl⟩ := (memberBeta_exact host scope).mp accepted
    obtain ⟨body, methodValue, prepared, motiveAt, methodAt, methodTyped, rfl⟩ :=
      (checkedBeta_inputs_exact host (binder := memberBinder start) rfl _ _).mp checked
    obtain ⟨_, domainRead, domainView⟩ := (code_read_exact host scope).mp codeAt
    obtain ⟨_, pointRead, startView⟩ := (member_read_exact host scope).mp pointAt
    obtain ⟨_, motiveRead, motiveView⟩ := (code_read_exact host _).mp motiveAt
    obtain ⟨_, methodRead, methodView⟩ := (core_read_exact host scope).mp methodAt
    exact .memberBeta (domain domainRead) domainView (point pointRead) startView (motive motiveRead) motiveView
      (method methodRead) methodView methodTyped
  | codeJ _ _ _ _ _ point motive method endpoint proof =>
    obtain ⟨start, output, pointAt, checked, rfl⟩ := (codeJ_exact host scope).mp accepted
    obtain ⟨body, methodValue, target, path, prepared, motiveAt, methodAt, endpointAt, proofAt, methodTyped, run⟩ :=
      (checkedJ_inputs_exact host (binder := codeBinder start) rfl _ _ _ _).mp checked
    obtain ⟨_, pointRead, startView⟩ := (code_read_exact host scope).mp pointAt
    obtain ⟨_, motiveRead, motiveView⟩ := (code_read_exact host _).mp motiveAt
    obtain ⟨_, methodRead, methodView⟩ := (core_read_exact host scope).mp methodAt
    obtain ⟨_, endpointRead, endpointView⟩ := (core_read_exact host scope).mp endpointAt
    obtain ⟨_, proofRead, proofView⟩ := (core_read_exact host scope).mp proofAt
    exact .codeJ (point pointRead) startView (motive motiveRead) motiveView
      (method methodRead) methodView methodTyped (endpoint endpointRead) endpointView (proof proofRead) proofView (CodeCase.exact.mpr run)
  | codeBeta _ _ _ point motive method =>
    obtain ⟨start, output, pointAt, checked, rfl⟩ := (codeBeta_exact host scope).mp accepted
    obtain ⟨body, methodValue, prepared, motiveAt, methodAt, methodTyped, rfl⟩ :=
      (checkedBeta_inputs_exact host (binder := codeBinder start) rfl _ _).mp checked
    obtain ⟨_, pointRead, startView⟩ := (code_read_exact host scope).mp pointAt
    obtain ⟨_, motiveRead, motiveView⟩ := (code_read_exact host _).mp motiveAt
    obtain ⟨_, methodRead, methodView⟩ := (core_read_exact host scope).mp methodAt
    exact .codeBeta (point pointRead) startView (motive motiveRead) motiveView (method methodRead) methodView methodTyped
  | smallProduct token _ checkedBody =>
    obtain ⟨domain, found, code, bodyAt, rfl⟩ := (RawTerm.infinitary_product_iff host scope token _ value).mp accepted
    obtain ⟨B, bodyRead, codeView⟩ := (code_read_exact host (scope.underExternal domain)).mp bodyAt
    exact .smallProduct found (checkedBody bodyRead) codeView

theorem elaborate_exact {host : Host.{u}} {scope : Scope.{u}} {source : RawTerm}
    (supported : Supported source) {value : Value scope.total} :
    RawTerm.elaborate host scope source = some value ↔ Derives host scope source value :=
  ⟨supported.invert, Derives.elaborates⟩

theorem code_exact {host : Host.{u}} {scope : Scope.{u}} {source : RawTerm}
    (supported : Supported source) {code : Term scope.total russellUniverse.{u}} :
    RawTerm.code host scope source = some code ↔ ∃ value, Derives host scope source value ∧ CodeView value code := by
  rw [code_read_exact]
  constructor
  · rintro ⟨value, native, view⟩
    exact ⟨value, supported.invert native, view⟩
  · rintro ⟨value, typed, view⟩
    exact ⟨value, typed.elaborates, view⟩

/-- All five type constructors may use the supported term fragment in
    their code premises. -/
inductive TypeSupported : RawType → Prop where
  | typeUniverse : TypeSupported .typeUniverse
  | decoded {source : RawTerm} : Supported source → TypeSupported (.decode source)
  | codeIdentity {first next : RawTerm} :
      Supported first → Supported next → TypeSupported (.codeIdentity first next)
  | positive {domain : RawTerm} {body : RawType} :
      Supported domain → TypeSupported body → TypeSupported (.positiveProduct domain body)
  | external (token : Nat) {body : RawType} : TypeSupported body → TypeSupported (.externalProduct token body)

/-- Native formation with genuine derivations in every code premise.
    The identity of codes forms a large type with its two checked endpoints. -/
inductive TypeDerives (host : Host.{u}) : (scope : Scope.{u}) → RawType → TypeForm scope.total → Prop where
  | typeUniverse (scope : Scope.{u}) : TypeDerives host scope .typeUniverse .universeType
  | decoded {scope : Scope.{u}} {source : RawTerm} {value : Value scope.total} {code : Term scope.total russellUniverse.{u}} :
      Derives host scope source value → CodeView value code → TypeDerives host scope (.decode source) (.decoded code)
  | codeIdentity {scope : Scope.{u}} {first next : RawTerm} {a b : Value scope.total}
      {left right : Term scope.total russellUniverse.{u}} :
      Derives host scope first a → CodeView a left → Derives host scope next b → CodeView b right →
      TypeDerives host scope (.codeIdentity first next) (.codeIdentity left right)
  | positive {scope : Scope.{u}} {domain : RawTerm} {body : RawType} {A : Value scope.total}
      {code : Term scope.total russellUniverse.{u}} {codomain : TypeForm (scope.decoded code).total} :
      Derives host scope domain A → CodeView A code → TypeDerives host (scope.decoded code) body codomain →
      TypeDerives host scope (.positiveProduct domain body) (.inductiveProduct code codomain)
  | external {scope : Scope.{u}} {token : Nat} {body : RawType} {domain : Fibrant.{u+1,u} scope.base}
      {codomain : TypeForm (scope.underExternal domain).total} :
      host.external.type scope.base token = some domain → TypeDerives host (scope.underExternal domain) body codomain →
      TypeDerives host scope (.externalProduct token body) (.externalProduct (domain.reindex scope.parameters) codomain)

theorem TypeDerives.elaborates {host : Host.{u}} {scope : Scope.{u}} {source : RawType} {formation : TypeForm scope.total}
    (typed : TypeDerives host scope source formation) : RawType.elaborate host scope source = some formation := by
  apply (RawType.elaborate_iff host).mpr
  induction typed with
  | typeUniverse => exact .typeUniverse _
  | decoded found view =>
    exact .decode ((code_read_exact host _).mpr ⟨_, found.elaborates, view⟩)
  | codeIdentity first left next right =>
    exact .codeIdentity ((code_read_exact host _).mpr ⟨_, first.elaborates, left⟩)
      ((code_read_exact host _).mpr ⟨_, next.elaborates, right⟩)
  | positive found view _ body =>
    exact .positiveProduct ((code_read_exact host _).mpr ⟨_, found.elaborates, view⟩) body
  | external found _ body => exact .externalProduct found body

theorem TypeSupported.invert {host : Host.{u}} {source : RawType} (supported : TypeSupported source)
    {scope : Scope.{u}} {formation : TypeForm scope.total} (accepted : RawType.elaborate host scope source = some formation) :
    TypeDerives host scope source formation := by
  have native := (RawType.elaborate_iff host).mp accepted
  clear accepted
  induction supported generalizing scope with
  | typeUniverse =>
    cases native
    exact .typeUniverse _
  | decoded supported =>
    cases native with
    | decode codeAt =>
      obtain ⟨_, found, view⟩ := (code_exact supported).mp codeAt
      exact .decoded found view
  | codeIdentity first next =>
    cases native with
    | codeIdentity firstAt nextAt =>
      obtain ⟨_, firstRead, leftView⟩ := (code_exact first).mp firstAt
      obtain ⟨_, nextRead, rightView⟩ := (code_exact next).mp nextAt
      exact .codeIdentity firstRead leftView nextRead rightView
  | positive domain _ body =>
    cases native with
    | positiveProduct domainAt bodyAt =>
      obtain ⟨_, found, view⟩ := (code_exact domain).mp domainAt
      exact .positive found view (body bodyAt)
  | external _ _ body =>
    cases native with
    | externalProduct domainAt bodyAt => exact .external domainAt (body bodyAt)

theorem type_elaborate_exact {host : Host.{u}} {scope : Scope.{u}} {source : RawType}
    (supported : TypeSupported source) {formation : TypeForm scope.total} :
    RawType.elaborate host scope source = some formation ↔ TypeDerives host scope source formation :=
  ⟨supported.invert, TypeDerives.elaborates⟩

end NatCubical.Glue.Sections.SignatureKaposiKovacsDeclarativeFormations
