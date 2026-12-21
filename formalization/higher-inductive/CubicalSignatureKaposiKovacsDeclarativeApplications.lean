import CubicalSignatureKaposiKovacsSyntax

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDeclarativeApplications

open SignatureIdentityCompiler (Context)
open SignatureSurface (MemberAt Synthesized Term)
open SignatureLexicalTypeClosure (TypeForm Value)
open SignatureKaposiKovacsSyntax (ExternalTheory Host RawTerm Scope)
open SignatureExternalProducts (Argument)
open SignatureLargeApplication (Over decodedArgument decodedArgument_at externalArgument externalArgument_at)

universe u v

/-- A lexical address denotes the value at that slot. -/
inductive LocalAt {α : Type v} : List α → Nat → α → Prop where
  | here (value : α) (rest : List α) : LocalAt (value :: rest) 0 value
  | there (front : α) {rest : List α} {index : Nat} {value : α} :
      LocalAt rest index value → LocalAt (front :: rest) (index + 1) value

theorem LocalAt.exact {α : Type v} {locals : List α} {index : Nat} {value : α} :
    LocalAt locals index value ↔ locals[index]? = some value := by
  constructor
  · intro atSlot
    induction atSlot with
    | here => rfl
    | there _ _ ih => simpa using ih
  · induction locals generalizing index with
    | nil =>
      simp
    | cons first rest ih =>
      cases index with
      | zero =>
        intro found
        have equal : first = value := Option.some.inj found
        subst value
        exact .here first rest
      | succ index =>
        intro found
        exact .there first (ih (by simpa using found))

/-- A positive argument is already a named member, or is the actual
    section of a decoded lexical variable at its retained parameter map. -/
inductive MemberView {Γ : Context.{u}} :
    Value Γ → (code : Map Γ russellUniverse.{u}) → MemberAt code → Prop where
  | core {code : Map Γ russellUniverse.{u}} (member : MemberAt code) :
      MemberView (.core (.member code member)) code member
  | decoded {base : Context.{u}} (code : Term base russellUniverse.{u}) (change : Map Γ base)
      (value : Term Γ (Russell.decodeFibrant code.name).family.total)
      (over : Over (Russell.decodeFibrant code.name).family.projection change value) :
      MemberView (.bound ⟨base, .decoded code, change⟩ value over) (change.thenMap code.name)
        (SignatureLexical.member change code.name value.name over)

theorem MemberView.exact {Γ : Context.{u}} {value : Value Γ} {code : Map Γ russellUniverse.{u}}
    {member : MemberAt code} :
    MemberView value code member ↔ value.eraseCore = some (.member code member) := by
  constructor
  · intro view
    cases view <;> rfl
  · intro erased
    cases value with
    | core entry =>
      have same : entry = .member code member := Option.some.inj erased
      subst entry
      exact .core member
    | bound type term over =>
      obtain ⟨base, formation, change⟩ := type
      cases formation with
      | decoded original =>
        change some (Synthesized.member (change.thenMap original.name)
          (SignatureLexical.member change original.name term.name over)) = some (Synthesized.member code member) at erased
        cases erased
        exact .decoded original change term over
      | universeType | codeIdentity _ _ | inductiveProduct _ _ | externalProduct _ _ =>
        cases erased

private noncomputable def positiveResult {Γ base : Context.{u}} (change : Map Γ base)
    (domain : Term base russellUniverse.{u}) (body : TypeForm (Russell.decodeFibrant domain.name).family.total)
    (function : Term Γ (TypeForm.inductiveProduct domain body).formed.total)
    (over : Over (TypeForm.inductiveProduct domain body).formed.projection change function)
    (argument : MemberAt (change.thenMap domain.name)) : Value Γ :=
  Value.applyAt change body function over (decodedArgument change domain argument) (decodedArgument_at change domain argument)

private noncomputable def externalResult {Γ base : Context.{u}} (change : Map Γ base)
    (domain : Fibrant.{u+1,u} base) (body : TypeForm domain.family.total)
    (function : Term Γ (TypeForm.externalProduct domain body).formed.total)
    (over : Over (TypeForm.externalProduct domain body).formed.projection change function)
    (argument : Argument (domain.reindex change)) : Value Γ :=
  Value.applyAt change body function over (externalArgument change domain argument) (externalArgument_at change domain argument)

/-- The positive cut is licensed by its dependent product and the host
    conversion of an independently obtained decoded member. -/
inductive PositiveCut (host : SignatureSurface.Host.{u}) {Γ : Context.{u}} :
    Value Γ → Value Γ → Value Γ → Prop where
  | checked {base : Context.{u}} {change : Map Γ base}
      {domain : Term base russellUniverse.{u}} {body : TypeForm (Russell.decodeFibrant domain.name).family.total}
      {function : Term Γ (TypeForm.inductiveProduct domain body).formed.total}
      {over : Over (TypeForm.inductiveProduct domain body).formed.projection change function}
      {argument : Value Γ} {actual : Map Γ russellUniverse.{u}} {member : MemberAt actual}
      (view : MemberView argument actual member)
      (conversion : host.converts actual (change.thenMap domain.name)) :
      PositiveCut host (.bound ⟨base, .inductiveProduct domain body, change⟩ function over) argument
        (positiveResult change domain body function over (host.sound conversion ▸ member))

/-- The external cut reads a host argument only in the external context.
    Its type must agree after pulling the two domains to the current context. -/
inductive ExternalCut (host : Host.{u}) (scope : Scope.{u}) :
    Value scope.total → Nat → Value scope.total → Prop where
  | checked {base : Context.{u}} {change : Map scope.total base}
      {domain : Fibrant.{u+1,u} base} {body : TypeForm domain.family.total}
      {function : Term scope.total (TypeForm.externalProduct domain body).formed.total}
      {over : Over (TypeForm.externalProduct domain body).formed.projection change function}
      {token : Nat} {external : Fibrant.{u+1,u} scope.base} {argument : Argument external}
      (read : host.external.term scope.base token = some ⟨external, argument⟩)
      (aligns : external.reindex scope.parameters = domain.reindex change) :
      ExternalCut host scope (.bound ⟨base, .externalProduct domain body, change⟩ function over) token
        (externalResult change domain body function over (aligns ▸ ExternalTheory.pullArgument scope.parameters argument))

theorem PositiveCut.exact {host : SignatureSurface.Host.{u}} {Γ : Context.{u}}
    {function argument result : Value Γ} :
    PositiveCut host function argument result ↔ Value.positiveApply host function argument = some result := by
  constructor
  · intro cut
    cases cut with
    | @checked base change domain body fn over argument actual member view conversion =>
      exact (Value.positiveApply_product_iff host change domain body fn over argument _).mpr
        ⟨actual, member, _, MemberView.exact.mp view, (host.member_eq_some member _).mpr ⟨conversion, rfl⟩, rfl⟩
  · intro accepted
    cases function with
    | core entry =>
      cases accepted
    | bound type term over =>
      obtain ⟨base, formation, change⟩ := type
      cases formation with
      | inductiveProduct domain body =>
        obtain ⟨actual, member, converted, erased, chosen, rfl⟩ :=
          (Value.positiveApply_product_iff host change domain body term over argument result).mp accepted
        obtain ⟨conversion, rfl⟩ := (host.member_eq_some member converted).mp chosen
        exact .checked (over := over) (MemberView.exact.mpr erased) conversion
      | universeType | decoded _ | codeIdentity _ _ | externalProduct _ _ =>
        cases accepted

theorem ExternalCut.exact {host : Host.{u}} {scope : Scope.{u}}
    {function result : Value scope.total} {token : Nat} :
    ExternalCut host scope function token result ↔ host.largeApply scope function token = some result := by
  constructor
  · intro cut
    cases cut with
    | @checked base change domain body fn over token external argument read aligns =>
      exact (host.largeApply_iff scope change domain body fn over token _).mpr ⟨external, argument, aligns, read, rfl⟩
  · intro accepted
    cases function with
    | core entry =>
      obtain ⟨selected, _, impossible⟩ := Option.bind_eq_some_iff.mp accepted
      cases selected
      cases impossible
    | bound type term over =>
      obtain ⟨base, formation, change⟩ := type
      cases formation with
      | externalProduct domain body =>
        obtain ⟨external, argument, aligns, read, rfl⟩ :=
          (host.largeApply_iff scope change domain body term over token result).mp accepted
        exact .checked (over := over) read aligns
      | universeType | decoded _ | codeIdentity _ _ | inductiveProduct _ _ =>
        obtain ⟨selected, _, impossible⟩ := Option.bind_eq_some_iff.mp accepted
        cases selected
        cases impossible

/-- The written application fragment has lexical leaves, positive cuts,
    and external cuts. The support test makes no typing commitments. -/
inductive Supported : RawTerm → Prop where
  | lexical (index : Nat) : Supported (.variable index)
  | positive {function argument : RawTerm} :
      Supported function → Supported argument → Supported (.positiveApply function argument)
  | external {function : RawTerm} (token : Nat) :
      Supported function → Supported (.externalApply function token)

/-- An independent derivation of an exact result in the application fragment. -/
inductive Derives (host : Host.{u}) (scope : Scope.{u}) : RawTerm → Value scope.total → Prop where
  | lexical {index : Nat} {value : Value scope.total} :
      LocalAt scope.locals index value → Derives host scope (.variable index) value
  | positive {function argument : RawTerm} {fn input result : Value scope.total} :
      Derives host scope function fn → Derives host scope argument input →
      PositiveCut host.identity fn input result → Derives host scope (.positiveApply function argument) result
  | external {function : RawTerm} {token : Nat} {fn result : Value scope.total} :
      Derives host scope function fn → ExternalCut host scope fn token result →
      Derives host scope (.externalApply function token) result

theorem Derives.supported {host : Host.{u}} {scope : Scope.{u}} {source : RawTerm} {value : Value scope.total}
    (typed : Derives host scope source value) : Supported source := by
  induction typed with
  | lexical => exact .lexical _
  | positive _ _ _ typedFunction typedArgument => exact .positive typedFunction typedArgument
  | external _ _ typedFunction => exact .external _ typedFunction

theorem Derives.elaborates {host : Host.{u}} {scope : Scope.{u}} {source : RawTerm} {value : Value scope.total}
    (typed : Derives host scope source value) : RawTerm.elaborate host scope source = some value := by
  induction typed with
  | lexical atSlot =>
    rw [RawTerm.elaborate]
    exact LocalAt.exact.mp atSlot
  | positive _ _ cut fn input =>
    exact (RawTerm.positive_apply_iff host scope _ _ _).mpr ⟨_, _, fn, input, PositiveCut.exact.mp cut⟩
  | external _ cut fn =>
    rw [RawTerm.elaborate, fn]
    exact ExternalCut.exact.mp cut

theorem Supported.invert {host : Host.{u}} {scope : Scope.{u}} {source : RawTerm}
    (supported : Supported source) {value : Value scope.total}
    (accepted : RawTerm.elaborate host scope source = some value) : Derives host scope source value := by
  induction supported generalizing value with
  | lexical =>
    rw [RawTerm.elaborate] at accepted
    exact .lexical (LocalAt.exact.mpr accepted)
  | positive _ _ fn input =>
    obtain ⟨function, argument, functionAt, argumentAt, cut⟩ :=
      (RawTerm.positive_apply_iff host scope _ _ value).mp accepted
    exact .positive (fn functionAt) (input argumentAt) (PositiveCut.exact.mpr cut)
  | external token _ fn =>
    rw [RawTerm.elaborate] at accepted
    obtain ⟨function, functionAt, cut⟩ := Option.bind_eq_some_iff.mp accepted
    exact .external (fn functionAt) (ExternalCut.exact.mpr cut)

/-- The native checker and declarative application rules select exactly the
    same lexical values for every written term of this fragment. -/
theorem elaborate_exact {host : Host.{u}} {scope : Scope.{u}} {source : RawTerm}
    (supported : Supported source) {value : Value scope.total} :
    RawTerm.elaborate host scope source = some value ↔ Derives host scope source value :=
  ⟨supported.invert, Derives.elaborates⟩

end NatCubical.Glue.Sections.SignatureKaposiKovacsDeclarativeApplications
