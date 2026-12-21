import CubicalSignatureCompleteSignature
import CubicalSignatureBasedJReplay

namespace NatCubical.Glue.Sections.SignatureExternalProducts

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term MemberAt)

universe u

variable {X Y : Context.{u}}

/-- Keep the inherited function code, evaluate the chosen original product
under the Cartesian reindexing isomorphism, and return the literal cut type. -/
def Product.applyAlong (product : Product X) (change : Map Y X)
    (function : MemberAt (change.thenMap product.form.name))
    (argument : Argument (product.domain.reindex change)) :
    MemberAt (argument.term.name.thenMap (product.reindex change).body.name) :=
  let iso := product.form_reindexIso change
  let selected : MemberAt (product.reindex change).form.name :=
    ⟨Term.named (function.term.name.thenMap iso.backward.value), fun entry =>
      (iso.backward.over (function.term.name.apply entry)).trans (function.atParameter entry)⟩
  (product.reindex change).apply selected argument

def Product.headAlong (product : Product X) (change : Map Y X)
    {code : Map Y russellUniverse.{u}} (oldCode : change.thenMap product.form.name = code)
    (function : MemberAt code) (argument : Argument (product.domain.reindex change)) :
    MemberAt (argument.term.name.thenMap (product.reindex change).body.name) :=
  product.applyAlong change (oldCode.symm ▸ function) argument

end NatCubical.Glue.Sections.SignatureExternalProducts

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsSyntax

open SignatureIdentityCompiler SignatureSurface SignatureLexicalTypeClosure
open SignatureCompleteSignature (Locals)
open SignatureExternalProducts (Argument Product ProductHead)
open SignatureLargeApplication (Over)

/-! The seven groups of signature rules in Kaposi–Kovács, LMCS 16
(2020), figures 1–2, with separate external and signature contexts.
The external type theory is represented by its contextual type and
typed term readings. Signature variables use de Bruijn indices. -/

universe u

/-- Types of the signature theory. An identity of codes and both large
product formers have no constructor producing a small universe code. -/
inductive RawTerm where
  | variable (index : Nat)
  | positiveApply (function argument : RawTerm)
  | memberIdentity (code first next : RawTerm)
  | memberRefl (code point : RawTerm)
  | memberJ (code point motive method endpoint proof : RawTerm)
  | memberBeta (code point motive method : RawTerm)
  | codeRefl (point : RawTerm)
  | codeJ (point motive method endpoint proof : RawTerm)
  | codeBeta (point motive method : RawTerm)
  | externalApply (function : RawTerm) (argument : Nat)
  | infinitaryProduct (domain : Nat) (body : RawTerm)
  | infinitaryApply (function : RawTerm) (argument : Nat)

inductive RawType where
  | typeUniverse
  | decode (code : RawTerm)
  | codeIdentity (first next : RawTerm)
  | positiveProduct (domain : RawTerm) (body : RawType)
  | externalProduct (domain : Nat) (body : RawType)

/-- An external argument is a locally synthesized external type and
a section of that type. Neither external reader can inspect the
signature locals or their combined context. -/
structure ExternalTheory where
  type : ∀ Γ : Context.{u}, Nat → Option (Fibrant.{u+1,u} Γ)
  term : ∀ Γ : Context.{u}, Nat → Option ((type : Fibrant.{u+1,u} Γ) × Argument type)

/-- The semantic signature interface uses the existing Russell
conversion and small product-head reading. Ordinary external types
and arguments are resolved by the separate external theory. -/
structure Host where
  external : ExternalTheory.{u}
  identity : SignatureSurface.Host.{u}
  smallProduct : ∀ Ξ : Context.{u}, (code : Map Ξ russellUniverse.{u}) → Option (ProductHead code)

/-- A semantic instance of the two-zone judgement `Γ; Δ`. The map
to the external base is retained while recursive variables are added. -/
structure Scope where
  base : Context.{u}
  total : Context.{u}
  parameters : Map total base
  locals : Locals total

namespace Scope

def empty (Γ : Context.{u}) : Scope.{u} :=
  ⟨Γ, Γ, Map.identityMap Γ, []⟩

variable (scope : Scope.{u})

noncomputable def decoded (code : Term scope.total russellUniverse.{u}) : Scope.{u} :=
  let domain := Russell.decodeFibrant code.name
  ⟨scope.base, domain.family.total, domain.family.projection.thenMap scope.parameters,
    SignatureCompleteSignature.extendDecoded code scope.locals⟩

noncomputable def underMotive (binder : Binder scope.total) : Scope.{u} :=
  let read := SignatureLexical.bound binder
  ⟨scope.base, binder.scope, binder.forget.thenMap scope.parameters,
    .core read.1 :: .core read.2 :: scope.locals.map (Value.weaken binder.forget)⟩

noncomputable def underExternal (domain : Fibrant.{u+1,u} scope.base) : Scope.{u} :=
  let pulled := domain.reindex scope.parameters
  ⟨domain.family.total, pulled.family.total, (domain.family.reindexFamilyMap scope.parameters).value,
    scope.locals.map (Value.weaken pulled.family.projection)⟩

noncomputable def bind (type : TypeForm scope.total) : Scope.{u} :=
  let next := SignatureCompleteSignature.bind scope.locals type
  ⟨scope.base, next.formation.total, next.formation.projection.thenMap scope.parameters, next.locals⟩

theorem underExternal_base (domain : Fibrant.{u+1,u} scope.base) :
    (scope.underExternal domain).base = domain.family.total := rfl

theorem underExternal_local (domain : Fibrant.{u+1,u} scope.base) (index : Nat) :
    (scope.underExternal domain).locals[index]? =
      scope.locals[index]?.map (Value.weaken (domain.reindex scope.parameters).family.projection) := by
  exact List.getElem?_map

/-- The proof and endpoint occupy de Bruijn positions zero and one;
all previous signature values weaken through the actual based map. -/
theorem underMotive_local (binder : Binder scope.total) (index : Nat) :
    (scope.underMotive binder).locals[index + 2]? =
      scope.locals[index]?.map (Value.weaken binder.forget) := by
  change (scope.locals.map (Value.weaken binder.forget))[index]? = _
  exact List.getElem?_map

theorem underMotive_base (binder : Binder scope.total) :
    (scope.underMotive binder).base = scope.base := rfl

theorem decoded_base (code : Term scope.total russellUniverse.{u}) :
    (scope.decoded code).base = scope.base := rfl

end Scope

namespace ExternalTheory

variable {Γ Ξ : Context.{u}} {domain : Fibrant.{u+1,u} Γ}
  (change : Map Ξ Γ) (argument : Argument domain)

/-- Transport a genuine section of an external type to the combined
context by the Cartesian lift, without re-reading the argument there. -/
def pullArgument : Argument (domain.reindex change) := by
  let comparison := domain.family.reindexFamilyMap change
  let lift := domain.family.reindexLift change
  let pull := change.thenMap argument.term.name
  have over {d : Nat} (parameter : Ξ.At d) : domain.family.projection.apply (pull.apply parameter) = change.apply parameter :=
    argument.over (change.apply parameter)
  let name : Map Ξ (domain.reindex change).family.total := {
    apply := fun parameter => lift.lift parameter (pull.apply parameter) (over parameter)
    natural := by
      intro d e parameter sub
      apply lift.ext
      · exact (((domain.reindex change).family.projection.natural _ _).symm.trans
          (congrArg (fun value => Ξ.restrict value sub) (lift.lift_parameter _ _ _))).trans
          (lift.lift_parameter _ _ _).symm
      · exact ((comparison.value.natural _ _).symm.trans
          (congrArg (fun value => domain.family.total.restrict value sub) (lift.lift_value _ _ _))).trans
          ((pull.natural _ _).trans (lift.lift_value _ _ _).symm) }
  exact ⟨Term.named name, fun parameter => lift.lift_parameter parameter (pull.apply parameter) (over parameter)⟩

theorem pulledArgument_over :
    (pullArgument change argument).term.name.thenMap (domain.family.reindexFamilyMap change).value =
      change.thenMap argument.term.name := by
  apply Map.equal_of_apply_eq
  intro d parameter
  exact (domain.family.reindexLift change).lift_value parameter (argument.term.name.apply (change.apply parameter))
    (argument.over (change.apply parameter))

end ExternalTheory

namespace Host

variable (host : Host.{u}) (scope : Scope.{u})

/-- Rule (6) checks its argument at the actual external base, then
identifies the pulled type with the inferred function's domain. -/
noncomputable def largeApply (function : Value scope.total) (token : Nat) : Option (Value scope.total) := by
  classical
  exact do
    let ⟨external, argument⟩ ← host.external.term scope.base token
    match function with
    | .bound ⟨base, .externalProduct domain body, change⟩ value over =>
      if equal : external.reindex scope.parameters = domain.reindex change then
        let checked : Argument (domain.reindex change) := equal ▸ ExternalTheory.pullArgument scope.parameters argument
        some (Value.applyAt change body value over (SignatureLargeApplication.externalArgument change domain checked)
          (SignatureLargeApplication.externalArgument_at change domain checked))
      else none
    | _ => none

/-- Rule (7) tests the domain of the decoded small product after the
same external judgement and its Cartesian pullback. -/
noncomputable def smallApply (function : Value scope.total) (token : Nat) : Option (Value scope.total) := by
  classical
  exact do
    let ⟨external, argument⟩ ← host.external.term scope.base token
    let .member code member ← function.eraseCore | none
    let head ← host.smallProduct scope.total code
    if equal : external.reindex scope.parameters = head.product.domain then
      let checked : Argument head.product.domain := equal ▸ ExternalTheory.pullArgument scope.parameters argument
      return .core (head.apply member checked)
    else none

/-- The large application is exactly an external typed read followed
by the existing dependent cut at the pulled external argument. -/
theorem largeApply_iff {base : Context.{u}} (change : Map scope.total base)
    (domain : Fibrant.{u+1,u} base) (body : TypeForm domain.family.total)
    (fn : Term scope.total (TypeForm.externalProduct domain body).formed.total)
    (over : Over (TypeForm.externalProduct domain body).formed.projection change fn)
    (token : Nat) (result : Value scope.total) :
    host.largeApply scope (.bound ⟨base, .externalProduct domain body, change⟩ fn over) token = some result ↔
      ∃ (external : Fibrant.{u+1,u} scope.base) (argument : Argument external)
        (same : external.reindex scope.parameters = domain.reindex change),
        host.external.term scope.base token = some ⟨external, argument⟩ ∧
        let checked : Argument (domain.reindex change) := same ▸ ExternalTheory.pullArgument scope.parameters argument
        result = Value.applyAt change body fn over (SignatureLargeApplication.externalArgument change domain checked)
          (SignatureLargeApplication.externalArgument_at change domain checked) := by
  classical
  unfold largeApply
  constructor
  · intro accepted
    obtain ⟨⟨external, argument⟩, found, tail⟩ := Option.bind_eq_some_iff.mp accepted
    change (if same : external.reindex scope.parameters = domain.reindex change then _ else none) = some result at tail
    by_cases same : external.reindex scope.parameters = domain.reindex change
    · rw [dite_eq_left same] at tail
      exact ⟨external, argument, same, found, (Option.some.inj tail).symm⟩
    · rw [dite_eq_right same] at tail
      cases tail
  · rintro ⟨external, argument, same, found, rfl⟩
    refine Option.bind_eq_some_iff.mpr ⟨⟨external, argument⟩, found, ?_⟩
    change (if same : external.reindex scope.parameters = domain.reindex change then _ else none) = _
    rw [dite_eq_left same] <;> rfl

/-- The small application additionally checks the exact small
product code, and still obtains its argument solely in the external
context. -/
theorem smallApply_iff (function : Value scope.total) (token : Nat) (result : Value scope.total) :
    host.smallApply scope function token = some result ↔
      ∃ (external : Fibrant.{u+1,u} scope.base) (argument : Argument external)
        (code : Map scope.total russellUniverse.{u}) (member : MemberAt code)
        (head : ProductHead code) (same : external.reindex scope.parameters = head.product.domain),
        host.external.term scope.base token = some ⟨external, argument⟩ ∧
        function.eraseCore = some (.member code member) ∧
        host.smallProduct scope.total code = some head ∧
        result = .core (head.apply member (same ▸ ExternalTheory.pullArgument scope.parameters argument)) := by
  classical
  unfold smallApply
  constructor
  · intro accepted
    obtain ⟨⟨external, argument⟩, found, tail⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨value, functionAt, tail⟩ := Option.bind_eq_some_iff.mp tail
    cases value with
    | code _ => cases tail
    | codePath _ _ => cases tail
    | member code member =>
      obtain ⟨head, headAt, tail⟩ := Option.bind_eq_some_iff.mp tail
      change (if same : external.reindex scope.parameters = head.product.domain then _ else none) = some result at tail
      by_cases same : external.reindex scope.parameters = head.product.domain
      · rw [dite_eq_left same] at tail
        exact ⟨external, argument, code, member, head, same, found, functionAt, headAt, (Option.some.inj tail).symm⟩
      · rw [dite_eq_right same] at tail
        cases tail
  · rintro ⟨external, argument, code, member, head, same, found, functionAt, headAt, rfl⟩
    refine Option.bind_eq_some_iff.mpr ⟨⟨external, argument⟩, found,
      Option.bind_eq_some_iff.mpr ⟨.member code member, functionAt,
        Option.bind_eq_some_iff.mpr ⟨head, headAt, ?_⟩⟩⟩
    change (if same : external.reindex scope.parameters = head.product.domain then _ else none) = _
    rw [dite_eq_left same] <;> rfl

theorem largeApply_no_external (function : Value scope.total) {token : Nat}
    (missing : host.external.term scope.base token = none) : host.largeApply scope function token = none := by
  unfold largeApply
  rw [missing]
  rfl

theorem smallApply_no_external (function : Value scope.total) {token : Nat}
    (missing : host.external.term scope.base token = none) : host.smallApply scope function token = none := by
  unfold smallApply
  rw [missing]
  rfl

/-- Read the original decoded function and pull its checked external argument
    to the actual current scope before making the cut. -/
noncomputable def smallApplyAtOrigin (function : Value scope.total) (token : Nat) : Option (Value scope.total) := by
  classical
  exact do
    let ⟨external, argument⟩ ← host.external.term scope.base token
    match function with
    | .bound ⟨origin, .decoded code, change⟩ value over =>
      let head ← host.smallProduct origin code.name
      if aligns : external.reindex scope.parameters = head.product.domain.reindex change then
        let pulled : Argument (head.product.domain.reindex change) :=
          aligns ▸ ExternalTheory.pullArgument scope.parameters argument
        let member := SignatureLexical.member change code.name value.name over
        let inherited := congrArg change.thenMap head.formed
        let result := head.product.headAlong change inherited member pulled
        return .core (.member (pulled.term.name.thenMap (head.product.reindex change).body.name) result)
      else none
    | _ => none

section Bound

variable {origin : Context.{u}}
  (code : Term origin russellUniverse.{u}) (change : Map scope.total origin)
  (value : Term scope.total (Russell.decodeFibrant code.name).family.total)
  (over : Over (Russell.decodeFibrant code.name).family.projection change value)
  (token : Nat)

private abbrev decodedFunction : Value scope.total := .bound ⟨origin, .decoded code, change⟩ value over

/-- A fallback cut requires the actual original head, external argument and
    its pulled domain equality. The result is the exact native cut. -/
theorem smallApplyAtOrigin_iff (result : Value scope.total) :
    host.smallApplyAtOrigin scope (decodedFunction scope code change value over) token = some result ↔
      ∃ (external : Fibrant.{u+1,u} scope.base) (argument : Argument external)
        (head : ProductHead code.name)
        (aligns : external.reindex scope.parameters = head.product.domain.reindex change),
        host.external.term scope.base token = some ⟨external, argument⟩ ∧
        host.smallProduct origin code.name = some head ∧
        let pulled : Argument (head.product.domain.reindex change) :=
          aligns ▸ ExternalTheory.pullArgument scope.parameters argument
        let member := SignatureLexical.member change code.name value.name over
        result = .core (.member (pulled.term.name.thenMap (head.product.reindex change).body.name)
          (head.product.headAlong change (congrArg change.thenMap head.formed) member pulled)) := by
  classical
  unfold smallApplyAtOrigin
  constructor
  · intro accepted
    obtain ⟨⟨external, argument⟩, externalRead, next⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨head, headRead, next⟩ := Option.bind_eq_some_iff.mp next
    by_cases aligns : external.reindex scope.parameters = head.product.domain.reindex change
    · rw [dite_eq_left aligns] at next
      exact ⟨external, argument, head, aligns, externalRead, headRead, (Option.some.inj next).symm⟩
    · rw [dite_eq_right aligns] at next
      cases next
  · rintro ⟨external, argument, head, aligns, externalRead, headRead, rfl⟩
    refine Option.bind_eq_some_iff.mpr ⟨⟨external, argument⟩, externalRead,
      Option.bind_eq_some_iff.mpr ⟨head, headRead, ?_⟩⟩
    rw [dite_eq_left aligns]
    rfl

theorem smallApplyAtOrigin_no_head
    (missing : host.smallProduct origin code.name = none) :
    host.smallApplyAtOrigin scope (decodedFunction scope code change value over) token = none := by
  unfold smallApplyAtOrigin
  cases externalRead : host.external.term scope.base token with
  | none => rfl
  | some selected =>
    rcases selected with ⟨external, argument⟩
    simp only [Option.bind_eq_bind, Option.bind_some, missing, Option.bind_none]

end Bound

theorem smallApplyAtOrigin_no_external (function : Value scope.total) {token : Nat}
    (missing : host.external.term scope.base token = none) :
    host.smallApplyAtOrigin scope function token = none := by
  unfold smallApplyAtOrigin
  rw [missing]
  rfl

theorem smallApplyAtOrigin_core (entry : SignatureSurface.Synthesized scope.total) (token : Nat) :
    host.smallApplyAtOrigin scope (.core entry) token = none := by
  unfold smallApplyAtOrigin
  cases host.external.term scope.base token with
  | none => rfl
  | some selected => cases selected; rfl

/-- Preserve every successful current-head rule, with origin lookup as its fallback. -/
noncomputable def smallApplyWithOrigin (function : Value scope.total) (token : Nat) : Option (Value scope.total) :=
  (host.smallApply scope function token).orElse (fun _ => host.smallApplyAtOrigin scope function token)

theorem smallApplyWithOrigin_iff (function : Value scope.total) (token : Nat) (result : Value scope.total) :
    host.smallApplyWithOrigin scope function token = some result ↔
      host.smallApply scope function token = some result ∨
        (host.smallApply scope function token = none ∧ host.smallApplyAtOrigin scope function token = some result) := by
  unfold smallApplyWithOrigin
  cases host.smallApply scope function token with
  | none => simp
  | some value => simp

theorem smallApplyWithOrigin_eq_none_iff (function : Value scope.total) (token : Nat) :
    host.smallApplyWithOrigin scope function token = none ↔
      host.smallApply scope function token = none ∧ host.smallApplyAtOrigin scope function token = none := by
  unfold smallApplyWithOrigin
  cases host.smallApply scope function token with
  | none => simp
  | some value => simp

theorem smallApplyWithOrigin_no_external (function : Value scope.total) {token : Nat}
    (missing : host.external.term scope.base token = none) :
    host.smallApplyWithOrigin scope function token = none :=
  (host.smallApplyWithOrigin_eq_none_iff scope function token).mpr
    ⟨host.smallApply_no_external scope function missing, host.smallApplyAtOrigin_no_external scope function missing⟩

/-- A small equality or based eliminator checks the actual written
universe code, even when the point previously synthesized another
definitionally convertible presentation. -/
noncomputable def atMember {Ξ : Context.{u}} (code : Term Ξ russellUniverse.{u}) (value : Value Ξ) : Option (MemberAt code.name) := do
  let .member _ sectionValue ← value.eraseCore | none
  host.identity.member sectionValue

noncomputable def asCode {Ξ : Context.{u}} (value : Value Ξ) : Option (Term Ξ russellUniverse.{u}) := do
  let .code code ← value.eraseCore | none
  return code

def checkedJ {Ξ : Context.{u}} (start : Synthesized Ξ)
    (motive : (binder : Binder Ξ) → Option (Term binder.scope russellUniverse.{u}))
    (method endpoint proof : Option (Synthesized Ξ)) : Option (Synthesized Ξ) := do
  let checked ← Binding.binderView start
  let body ← motive checked.val
  let methodValue ← method
  let ⟨prepared, code, checkedMethod⟩ ← Binding.motive host.identity checked.val body methodValue
  let target ← endpoint
  let identity ← proof
  Binding.eliminate host.identity start checked.val checked.property prepared code checkedMethod target identity

def checkedBeta {Ξ : Context.{u}} (start : Synthesized Ξ)
    (motive : (binder : Binder Ξ) → Option (Term binder.scope russellUniverse.{u}))
    (method : Option (Synthesized Ξ)) : Option (Synthesized Ξ) := do
  let binder ← Binding.fromPoint start
  let body ← motive binder
  let methodValue ← method
  let ⟨prepared, code, checkedMethod⟩ ← Binding.motive host.identity binder body methodValue
  return Binding.beta prepared code checkedMethod


/-- Acceptance of the propositional β rule retains the original
motive code, converted method and their exact checked based payload. -/
theorem checkedBeta_iff {Ξ : Context.{u}} (start : Synthesized Ξ)
    (motive : (binder : Binder Ξ) → Option (Term binder.scope russellUniverse.{u}))
    (method : Option (Synthesized Ξ)) (result : Synthesized Ξ) :
    host.checkedBeta start motive method = some result ↔
      ∃ (binder : Binder Ξ), Binding.fromPoint start = some binder ∧
        ∃ (code : Term binder.scope russellUniverse.{u}), motive binder = some code ∧
          ∃ (methodValue : Synthesized Ξ), method = some methodValue ∧
            ∃ (checked : (data : MotiveJudgement binder) × (Expr data.code × Expr data.method)),
              Binding.motive host.identity binder code methodValue = some checked ∧
              result = Binding.beta checked.1 checked.2.1 checked.2.2 := by
  constructor
  · intro accepted
    obtain ⟨binder, bound, tail⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨code, body, tail⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨methodValue, step, tail⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨checked, kept, same⟩ := Option.bind_eq_some_iff.mp tail
    exact ⟨binder, bound, code, body, methodValue, step, checked, kept, (Option.some.inj same).symm⟩
  · rintro ⟨binder, bound, code, body, methodValue, step, checked, kept, rfl⟩
    exact Option.bind_eq_some_iff.mpr ⟨binder, bound, Option.bind_eq_some_iff.mpr
      ⟨code, body, Option.bind_eq_some_iff.mpr ⟨methodValue, step,
        Option.bind_eq_some_iff.mpr ⟨checked, kept, rfl⟩⟩⟩⟩


/-- The original product and the exact substitution supplied by the kernel of
    a based eliminator whose written motive was a small product. -/
structure ComputedProductHead where
  origin : Context.{u}
  product : Product origin
  substitution : Map scope.total origin

/-- Each step retains a literal product or its historical substitution,
    checked against the actual code of the previous product body. -/
inductive ProductTail : {Γ : Context.{u}} → Product Γ → Type (u + 2)
  | last {Γ : Context.{u}} {product : Product Γ} : ProductTail product
  | next {Γ : Context.{u}} {product : Product Γ} (body : Product product.domain.family.total)
      (formed : body.form.name = product.body.name) (tail : ProductTail body) : ProductTail product
  | transported {Γ : Context.{u}} {product : Product Γ} {origin : Context.{u}} (body : Product origin)
      (change : Map product.domain.family.total origin)
      (formed : change.thenMap body.form.name = product.body.name) (tail : ProductTail body) : ProductTail product

structure ProductReading (Γ : Context.{u}) where
  product : Product Γ
  tail : ProductTail product

structure ComputedProductProvenance where
  head : ComputedProductHead scope
  tail : ProductTail head.product

/-- Retain a checked nested body only when its formation reads exactly the
    body of the surrounding product. -/
noncomputable def ProductTail.ofBody {Γ : Context.{u}} (product : Product Γ)
    (checked : Option (ProductReading product.domain.family.total)) : ProductTail product := by
  classical
  exact match checked with
  | none => .last
  | some body =>
    if formed : body.product.form.name = product.body.name then
      .next body.product formed body.tail
    else .last

theorem ProductTail.ofBody_replays {Γ : Context.{u}} (product : Product Γ)
    (body : ProductReading product.domain.family.total) (formed : body.product.form.name = product.body.name) :
    ProductTail.ofBody product (some body) = .next body.product formed body.tail := by
  unfold ProductTail.ofBody
  simp only [dite_eq_left formed]

/-- A nonliteral code can retain a previously checked head only at the
    actual code equality, keeping the old context and its substitution. -/
noncomputable def ProductTail.ofCheckedBody {Γ : Context.{u}} (product : Product Γ)
    {bodyScope : Scope.{u}} (sameContext : bodyScope.total = product.domain.family.total)
    (literal : Option (ProductReading product.domain.family.total))
    (computed : Unit → Option (ComputedProductProvenance bodyScope)) : ProductTail product := by
  classical
  exact match literal with
  | some body => ProductTail.ofBody product (some body)
  | none =>
    match computed () with
    | none => .last
    | some original =>
      let change : Map product.domain.family.total original.head.origin := sameContext ▸ original.head.substitution
      if formed : change.thenMap original.head.product.form.name = product.body.name then
        .transported original.head.product change formed original.tail
      else .last

theorem ProductTail.ofCheckedBody_replays {Γ : Context.{u}} (product : Product Γ)
    {bodyScope : Scope.{u}} (sameContext : bodyScope.total = product.domain.family.total)
    (computed : Unit → Option (ComputedProductProvenance bodyScope))
    (original : ComputedProductProvenance bodyScope) (found : computed () = some original)
    (formed : (show Map product.domain.family.total original.head.origin from sameContext ▸ original.head.substitution).thenMap
      original.head.product.form.name = product.body.name) :
    ProductTail.ofCheckedBody product sameContext none computed =
      .transported original.head.product (sameContext ▸ original.head.substitution) formed original.tail := by
  unfold ProductTail.ofCheckedBody
  dsimp only
  rw [found]
  exact dite_eq_left formed

/-- Reconstruct a small product from the external domain actually used by the
    formation rule and the code read in its extended scope. -/
def readInfinitaryProduct (token : Nat)
    (readBody : (domain : Fibrant.{u+1,u} scope.base) →
      Option (Term (scope.underExternal domain).total russellUniverse.{u})) :
    Option (Product scope.total) :=
  (host.external.type scope.base token).bind fun domain =>
    (readBody domain).map fun body => ⟨domain.reindex scope.parameters, body⟩

def readJProductWith (start : Synthesized scope.total)
    (product : (binder : Binder scope.total) → Option (ProductReading binder.scope))
    (method endpoint proof : Option (Synthesized scope.total)) :
    Option (ComputedProductProvenance scope) := do
  let bound ← Binding.binderView start
  let formed ← product bound.val
  let sectionValue ← method
  let ⟨motive, body, checkedMethod⟩ ← Binding.motive host.identity bound.val formed.product.form sectionValue
  let target ← endpoint
  let identity ← proof
  let result ← SignatureBasedJReplay.kernelCheck host.identity start bound.property motive body checkedMethod target identity
  return ⟨⟨bound.val.scope, formed.product, result.arguments.identity⟩, formed.tail⟩

theorem readJProductWith_replays {start : Synthesized scope.total} {binder : Binder scope.total}
    (inferred : Binding.fromPoint start = some binder)
    (product : (bound : Binder scope.total) → Option (ProductReading bound.scope))
    (formed : ProductReading binder.scope) (formation : product binder = some formed)
    (readMethod readEndpoint readProof : Option (Synthesized scope.total))
    {method endpoint proof : Synthesized scope.total}
    (methodAt : readMethod = some method) (endpointAt : readEndpoint = some endpoint)
    (proofAt : readProof = some proof) {data : MotiveJudgement binder}
    {body : Expr data.code} {converted : Expr data.method}
    (prepared : Binding.motive host.identity binder formed.product.form method = some ⟨data, body, converted⟩)
    {result : SignatureBasedJReplay.KernelResult data}
    (checked : SignatureBasedJReplay.kernelCheck host.identity start inferred data body converted endpoint proof = some result) :
    host.readJProductWith scope start product readMethod readEndpoint readProof =
      some ⟨⟨binder.scope, formed.product, result.arguments.identity⟩, formed.tail⟩ := by
  unfold readJProductWith
  simp only [Binding.binderView_found _ _ inferred, Option.bind_eq_bind, Option.bind_some,
    formation, methodAt, prepared, endpointAt, proofAt, checked]
  rfl

def readJProduct (start : Synthesized scope.total)
    (product : (binder : Binder scope.total) → Option (Product binder.scope))
    (method endpoint proof : Option (Synthesized scope.total)) : Option (ComputedProductHead scope) :=
  (host.readJProductWith scope start
    (fun binder => (product binder).map fun formed => ⟨formed, .last⟩)
    method endpoint proof).map ComputedProductProvenance.head

theorem readJProduct_replays {start : Synthesized scope.total} {binder : Binder scope.total}
    (inferred : Binding.fromPoint start = some binder)
    (product : (bound : Binder scope.total) → Option (Product bound.scope))
    (formed : Product binder.scope) (formation : product binder = some formed)
    (readMethod readEndpoint readProof : Option (Synthesized scope.total))
    {method endpoint proof : Synthesized scope.total}
    (methodAt : readMethod = some method) (endpointAt : readEndpoint = some endpoint)
    (proofAt : readProof = some proof) {data : MotiveJudgement binder}
    {body : Expr data.code} {converted : Expr data.method}
    (prepared : Binding.motive host.identity binder formed.form method = some ⟨data, body, converted⟩)
    {result : SignatureBasedJReplay.KernelResult data}
    (checked : SignatureBasedJReplay.kernelCheck host.identity start inferred data body converted endpoint proof = some result) :
    host.readJProduct scope start product readMethod readEndpoint readProof =
      some ⟨binder.scope, formed, result.arguments.identity⟩ := by
  let read : ProductReading binder.scope := ⟨formed, .last⟩
  have readAt : (product binder).map (fun value => (⟨value, .last⟩ : ProductReading binder.scope)) = some read := by
    rw [formation]
    rfl
  exact congrArg (Option.map ComputedProductProvenance.head)
    (host.readJProductWith_replays scope inferred _ read readAt readMethod readEndpoint readProof
      methodAt endpointAt proofAt prepared checked)

/-- Cut an already checked core member against its recovered original product.
    Both the inherited native code and the external domain are checked literally. -/
noncomputable def smallApplyComputed (function : Value scope.total) (token : Nat)
    (recover : Unit → Option (ComputedProductHead scope)) : Option (Value scope.total) := by
  classical
  exact do
    let ⟨external, chosen⟩ ← host.external.term scope.base token
    let .core (.member code member) := function | none
    let retained ← recover ()
    if exactCode : retained.substitution.thenMap retained.product.form.name = code then
      if aligns : external.reindex scope.parameters = retained.product.domain.reindex retained.substitution then
        let argument : Argument (retained.product.domain.reindex retained.substitution) :=
          aligns ▸ ExternalTheory.pullArgument scope.parameters chosen
        let result := retained.product.headAlong retained.substitution exactCode member argument
        return .core (.member (argument.term.name.thenMap (retained.product.reindex retained.substitution).body.name) result)
      else none
    else none

theorem smallApplyComputed_no_external (function : Value scope.total) {token : Nat}
    (recover : Unit → Option (ComputedProductHead scope))
    (missing : host.external.term scope.base token = none) :
    host.smallApplyComputed scope function token recover = none := by
  unfold smallApplyComputed
  rw [missing]
  rfl

theorem smallApplyComputed_replays {token : Nat} {code : Map scope.total russellUniverse.{u}}
    (member : MemberAt code) (recover : Unit → Option (ComputedProductHead scope))
    (retained : ComputedProductHead scope) (recovered : recover () = some retained)
    (exactCode : retained.substitution.thenMap retained.product.form.name = code)
    {external : Fibrant.{u+1,u} scope.base} (chosen : Argument external)
    (selected : host.external.term scope.base token = some ⟨external, chosen⟩)
    (aligns : external.reindex scope.parameters = retained.product.domain.reindex retained.substitution) :
    let argument : Argument (retained.product.domain.reindex retained.substitution) :=
      aligns ▸ ExternalTheory.pullArgument scope.parameters chosen
    host.smallApplyComputed scope (.core (.member code member)) token recover =
      some (.core (.member (argument.term.name.thenMap (retained.product.reindex retained.substitution).body.name)
        (retained.product.headAlong retained.substitution exactCode member argument))) := by
  dsimp only
  unfold smallApplyComputed
  simp only [selected, recovered, Option.bind_eq_bind, Option.bind_some, dite_eq_left exactCode, dite_eq_left aligns]
  rfl

section BodySubstitution

variable {scope}

/-- The substitution into the original checked body of a product cut. -/
abbrev ComputedProductHead.bodySubstitution (head : ComputedProductHead scope)
    (argument : Argument (head.product.domain.reindex head.substitution)) : Map scope.total head.product.domain.family.total :=
  argument.term.name.thenMap (head.product.domain.family.reindexFamilyMap head.substitution).value

theorem ComputedProductHead.bodySubstitution_over (head : ComputedProductHead scope)
    (argument : Argument (head.product.domain.reindex head.substitution)) :
    (head.bodySubstitution argument).thenMap head.product.domain.family.projection = head.substitution := by
  apply Map.equal_of_apply_eq
  intro d point
  exact ((head.product.domain.family.reindexFamilyMap head.substitution).over (argument.term.name.apply point)).trans
    (congrArg head.substitution.apply (argument.over point))

theorem ComputedProductHead.bodySubstitution_code (head : ComputedProductHead scope)
    (argument : Argument (head.product.domain.reindex head.substitution))
    (body : Product head.product.domain.family.total) (formed : body.form.name = head.product.body.name) :
    (head.bodySubstitution argument).thenMap body.form.name =
      argument.term.name.thenMap (head.product.reindex head.substitution).body.name := by
  rw [formed]
  rfl

/-- Compose the first argument chart with the original checked code change
    without forming a fresh small product over the current context. -/
theorem ComputedProductHead.bodySubstitution_transported_code (head : ComputedProductHead scope)
    (argument : Argument (head.product.domain.reindex head.substitution)) {origin : Context.{u}}
    (body : Product origin) (change : Map head.product.domain.family.total origin)
    (formed : change.thenMap body.form.name = head.product.body.name) :
    ((head.bodySubstitution argument).thenMap change).thenMap body.form.name =
      argument.term.name.thenMap (head.product.reindex head.substitution).body.name :=
  congrArg (head.bodySubstitution argument).thenMap formed

end BodySubstitution

/-- Advance an original body using the actual first accepted cut. This also
    covers an earlier successful current-head cut whose code agrees
    exactly with the result expected from this original product. -/
noncomputable def advanceProduct (prior : ComputedProductProvenance scope) (token : Nat)
    (actual : Value scope.total) : Option (ComputedProductProvenance scope) := by
  classical
  let head := prior.head
  let advance {origin : Context.{u}} (body : Product origin) (tail : ProductTail body)
      (bindArgument : Argument (head.product.domain.reindex head.substitution) → Map scope.total origin) :
      Option (ComputedProductProvenance scope) :=
    match actual with
    | .core (.member code _) =>
      (host.external.term scope.base token).bind fun ⟨external, chosen⟩ =>
        if aligns : external.reindex scope.parameters = head.product.domain.reindex head.substitution then
          let argument : Argument (head.product.domain.reindex head.substitution) :=
            aligns ▸ ExternalTheory.pullArgument scope.parameters chosen
          let next : ComputedProductHead scope := ⟨origin, body, bindArgument argument⟩
          if next.substitution.thenMap next.product.form.name = code then
            some ⟨next, tail⟩
          else none
        else none
    | _ => none
  exact match prior.tail with
  | .last => none
  | .next body _ tail => advance body tail head.bodySubstitution
  | .transported body change _ tail =>
    advance body tail fun argument => (head.bodySubstitution argument).thenMap change

theorem advanceProduct_replays (head : ComputedProductHead scope) {token : Nat}
    (body : Product head.product.domain.family.total) (formed : body.form.name = head.product.body.name)
    (tail : ProductTail body)
    {external : Fibrant.{u+1,u} scope.base} (chosen : Argument external)
    (found : host.external.term scope.base token = some ⟨external, chosen⟩)
    (aligns : external.reindex scope.parameters = head.product.domain.reindex head.substitution)
    {code : Map scope.total russellUniverse.{u}} (member : MemberAt code)
    (bodyCode : (head.bodySubstitution (aligns ▸ ExternalTheory.pullArgument scope.parameters chosen)).thenMap body.form.name = code) :
    let argument : Argument (head.product.domain.reindex head.substitution) :=
      aligns ▸ ExternalTheory.pullArgument scope.parameters chosen
    let next : ComputedProductHead scope := ⟨head.product.domain.family.total, body, head.bodySubstitution argument⟩
    host.advanceProduct scope ⟨head, .next body formed tail⟩ token (.core (.member code member)) =
      some ⟨next, tail⟩ := by
  dsimp only
  unfold advanceProduct
  simp only [found, Option.bind_some, dite_eq_left aligns, ite_eq_left bodyCode]

theorem advanceProduct_transported_replays (head : ComputedProductHead scope) {token : Nat}
    {origin : Context.{u}} (body : Product origin) (change : Map head.product.domain.family.total origin)
    (formed : change.thenMap body.form.name = head.product.body.name) (tail : ProductTail body)
    {external : Fibrant.{u+1,u} scope.base} (chosen : Argument external)
    (found : host.external.term scope.base token = some ⟨external, chosen⟩)
    (aligns : external.reindex scope.parameters = head.product.domain.reindex head.substitution)
    {code : Map scope.total russellUniverse.{u}} (member : MemberAt code)
    (bodyCode : ((head.bodySubstitution (aligns ▸ ExternalTheory.pullArgument scope.parameters chosen)).thenMap change).thenMap
      body.form.name = code) :
    let argument : Argument (head.product.domain.reindex head.substitution) :=
      aligns ▸ ExternalTheory.pullArgument scope.parameters chosen
    let next : ComputedProductHead scope := ⟨origin, body, (head.bodySubstitution argument).thenMap change⟩
    host.advanceProduct scope ⟨head, .transported body change formed tail⟩ token (.core (.member code member)) =
      some ⟨next, tail⟩ := by
  dsimp only
  unfold advanceProduct
  simp only [found, Option.bind_some, dite_eq_left aligns, ite_eq_left bodyCode]

end Host

namespace RawTerm

variable (host : Host.{u})

mutual

/-- Read all term constructors of the two figures. The new external
base follows only external binders, while the signature zone follows
the actual members and both bound variables of the motive. -/
noncomputable def elaborate : ∀ scope : Scope.{u}, RawTerm → Option (Value scope.total)
  | scope, .variable index => scope.locals[index]?
  | scope, .positiveApply function argument => do
    let fn ← elaborate scope function
    let input ← elaborate scope argument
    Value.positiveApply host.identity fn input
  | scope, .memberIdentity code first next => do
    let domain ← (elaborate scope code).bind Host.asCode
    let left ← (elaborate scope first).bind (host.atMember domain)
    let right ← (elaborate scope next).bind (host.atMember domain)
    return .core (.code (Term.named (Binding.memberMeaning left right).code))
  | scope, .memberRefl code point => do
    let domain ← (elaborate scope code).bind Host.asCode
    let member ← (elaborate scope point).bind (host.atMember domain)
    (Binding.reflectReflexivity (.member domain.name member)).map Value.core
  | scope, .memberJ code point motive method endpoint proof => do
    let domain ← (elaborate scope code).bind Host.asCode
    let member ← (elaborate scope point).bind (host.atMember domain)
    (host.checkedJ (.member domain.name member)
      (fun binder => (elaborate (scope.underMotive binder) motive).bind Host.asCode)
      ((elaborate scope method).bind Value.eraseCore) ((elaborate scope endpoint).bind Value.eraseCore)
      ((elaborate scope proof).bind Value.eraseCore)).map Value.core
  | scope, .memberBeta code point motive method => do
    let domain ← (elaborate scope code).bind Host.asCode
    let member ← (elaborate scope point).bind (host.atMember domain)
    (host.checkedBeta (.member domain.name member)
      (fun binder => (elaborate (scope.underMotive binder) motive).bind Host.asCode)
      ((elaborate scope method).bind Value.eraseCore)).map Value.core
  | scope, .codeRefl point => do
    let code ← (elaborate scope point).bind Host.asCode
    (Binding.reflectReflexivity (.code code)).map Value.core
  | scope, .codeJ point motive method endpoint proof => do
    let code ← (elaborate scope point).bind Host.asCode
    (host.checkedJ (.code code)
      (fun binder => (elaborate (scope.underMotive binder) motive).bind Host.asCode)
      ((elaborate scope method).bind Value.eraseCore) ((elaborate scope endpoint).bind Value.eraseCore)
      ((elaborate scope proof).bind Value.eraseCore)).map Value.core
  | scope, .codeBeta point motive method => do
    let code ← (elaborate scope point).bind Host.asCode
    (host.checkedBeta (.code code)
      (fun binder => (elaborate (scope.underMotive binder) motive).bind Host.asCode)
      ((elaborate scope method).bind Value.eraseCore)).map Value.core
  | scope, .externalApply function token => do
    let fn ← elaborate scope function
    host.largeApply scope fn token
  | scope, .infinitaryProduct token body =>
    match host.external.type scope.base token with
    | none => none
    | some domain =>
      ((elaborate (scope.underExternal domain) body).bind Host.asCode).map
        fun codomain => .core (.code (Product.form ⟨domain.reindex scope.parameters, codomain⟩))
  | scope, .infinitaryApply function token => do
    let fn ← elaborate scope function
    (host.smallApplyWithOrigin scope fn token).orElse fun _ =>
      host.smallApplyComputed scope fn token fun _ =>
        (readComputedProductProvenance scope function).map Host.ComputedProductProvenance.head
termination_by structural _scope written => written

/-- Re-read literal product formations in their genuine external scopes,
    retaining an exact historical head for a computed body when available. -/
noncomputable def readProductFormation : (scope : Scope.{u}) → RawTerm → Option (Host.ProductReading scope.total)
  | scope, .infinitaryProduct token body =>
    (host.external.type scope.base token).bind fun domain =>
      let extended := scope.underExternal domain
      ((elaborate extended body).bind Host.asCode).map fun native =>
        let formed : Product scope.total := ⟨domain.reindex scope.parameters, native⟩
        ⟨formed, Host.ProductTail.ofCheckedBody formed rfl (readProductFormation extended body)
          (fun _ => readCodeProductOperand extended native.name body)⟩
  | _, _ => none
termination_by structural _scope written => written

/-- Start from the actual J formation, then follow accepted small application
    cuts for as many original product bodies as the checked source supplies. -/
noncomputable def readComputedProductProvenance : (scope : Scope.{u}) → RawTerm → Option (Host.ComputedProductProvenance scope)
  | scope, .codeJ point motive method endpoint proof => do
    let start ← (elaborate scope point).bind Host.asCode
    host.readJProductWith scope (.code start) (fun binder => readProductFormation (scope.underMotive binder) motive)
      ((elaborate scope method).bind Value.eraseCore) ((elaborate scope endpoint).bind Value.eraseCore)
      ((elaborate scope proof).bind Value.eraseCore)
  | scope, .memberJ code point motive method endpoint proof => do
    let start ← (elaborate scope code).bind Host.asCode
    let member ← (elaborate scope point).bind (host.atMember start)
    host.readJProductWith scope (.member start.name member) (fun binder => readProductFormation (scope.underMotive binder) motive)
      ((elaborate scope method).bind Value.eraseCore) ((elaborate scope endpoint).bind Value.eraseCore)
      ((elaborate scope proof).bind Value.eraseCore)
  | scope, .infinitaryApply function token => do
    let functionValue ← elaborate scope function
    let prior ← readComputedProductProvenance scope function
    let actual ← (host.smallApplyWithOrigin scope functionValue token).orElse fun _ =>
      host.smallApplyComputed scope functionValue token fun _ => some prior.head
    host.advanceProduct scope prior token actual
  | _, _ => none
termination_by structural _scope written => written

/-- A U-valued large application may compute the very code of one of its
    written positive operands. Search the finite source spine and retain a
    candidate only when its native code agrees literally. -/
noncomputable def readCodeProductOperand :
    (scope : Scope.{u}) → Map scope.total russellUniverse.{u} → RawTerm → Option (Host.ComputedProductProvenance scope)
  | scope, expected, .positiveApply function input => by
    classical
    exact ((readComputedProductProvenance scope input).filter fun body =>
      body.head.substitution.thenMap body.head.product.form.name = expected).orElse
      (fun _ => readCodeProductOperand scope expected function)
  | scope, expected, .externalApply function _ => readCodeProductOperand scope expected function
  | _, _, _ => none
termination_by structural _scope _expected written => written

end

/-- The native cut only needs the current coordinates of the original product. -/
noncomputable def readComputedProduct (scope : Scope.{u}) (source : RawTerm) : Option (Host.ComputedProductHead scope) :=
  (readComputedProductProvenance host scope source).map Host.ComputedProductProvenance.head

noncomputable abbrev code (scope : Scope.{u}) (written : RawTerm) : Option (Term scope.total russellUniverse.{u}) :=
  (elaborate host scope written).bind Host.asCode


theorem readProductFormation_replays (scope : Scope.{u}) {token : Nat} {body : RawTerm}
    {external : Fibrant.{u+1,u} scope.base}
    (domain : host.external.type scope.base token = some external)
    {native : Term (scope.underExternal external).total russellUniverse.{u}}
    (bodyAt : code host (scope.underExternal external) body = some native) :
    let formed : Product scope.total := ⟨external.reindex scope.parameters, native⟩
    readProductFormation host scope (.infinitaryProduct token body) =
      some ⟨formed, Host.ProductTail.ofCheckedBody formed rfl
        (readProductFormation host (scope.underExternal external) body)
        (fun _ => readCodeProductOperand host (scope.underExternal external) native.name body)⟩ := by
  dsimp only
  rw [readProductFormation, domain]
  change (code host (scope.underExternal external) body).map _ = _
  rw [bodyAt]
  rfl

/-- A retained actual operand wins only after exact equality with the
    computed code. -/
theorem readCodeProductOperand_positive_replays (scope : Scope.{u})
    {fn input : RawTerm} {expected : Map scope.total russellUniverse.{u}}
    {original : Host.ComputedProductProvenance scope}
    (retained : readComputedProductProvenance host scope input = some original)
    (formed : original.head.substitution.thenMap original.head.product.form.name = expected) :
    readCodeProductOperand host scope expected (.positiveApply fn input) = some original := by
  rw [readCodeProductOperand, retained]
  simp [Option.filter, formed]

theorem readCodeProductOperand_external_replays (scope : Scope.{u})
    (expected : Map scope.total russellUniverse.{u}) (fn : RawTerm) (token : Nat) :
    readCodeProductOperand host scope expected (.externalApply fn token) =
      readCodeProductOperand host scope expected fn := by
  rw [readCodeProductOperand]

/-- Recover a further original head only from the exact value accepted by the
    same earlier-priority application as the ordinary native checker. -/
theorem readComputedProductProvenance_of_apply (scope : Scope.{u}) {function : RawTerm} {token : Nat}
    {functionValue actual : Value scope.total} (fnAt : elaborate host scope function = some functionValue)
    {prior : Host.ComputedProductProvenance scope}
    (priorAt : readComputedProductProvenance host scope function = some prior)
    (accepted : elaborate host scope (.infinitaryApply function token) = some actual) :
    readComputedProductProvenance host scope (.infinitaryApply function token) =
      host.advanceProduct scope prior token actual := by
  rw [elaborate, fnAt] at accepted
  rw [readComputedProductProvenance, fnAt]
  simp only [Option.bind_eq_bind, Option.bind_some, priorAt, Option.map_some] at accepted ⊢
  rw [accepted]
  rfl

theorem positive_apply_iff (scope : Scope.{u}) (function argument : RawTerm) (result : Value scope.total) :
    elaborate host scope (.positiveApply function argument) = some result ↔
      ∃ fn actual, elaborate host scope function = some fn ∧ elaborate host scope argument = some actual ∧
        Value.positiveApply host.identity fn actual = some result := by
  rw [elaborate]
  constructor
  · intro accepted
    obtain ⟨fn, readFn, tail⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨actual, readActual, applied⟩ := Option.bind_eq_some_iff.mp tail
    exact ⟨fn, actual, readFn, readActual, applied⟩
  · rintro ⟨fn, actual, readFn, readActual, applied⟩
    exact Option.bind_eq_some_iff.mpr ⟨fn, readFn, Option.bind_eq_some_iff.mpr ⟨actual, readActual, applied⟩⟩

theorem infinitary_product_iff (scope : Scope.{u}) (token : Nat) (body : RawTerm) (value : Value scope.total) :
    elaborate host scope (.infinitaryProduct token body) = some value ↔
      ∃ (domain : Fibrant.{u+1,u} scope.base), host.external.type scope.base token = some domain ∧
        ∃ (codomain : Term (scope.underExternal domain).total russellUniverse.{u}),
          code host (scope.underExternal domain) body = some codomain ∧
          value = .core (.code (Product.form ⟨domain.reindex scope.parameters, codomain⟩)) := by
  constructor
  · intro accepted
    cases found : host.external.type scope.base token with
    | none => rw [elaborate, found] at accepted; cases accepted
    | some domain =>
      rw [elaborate, found] at accepted
      obtain ⟨codomain, seen, output⟩ := Option.map_eq_some_iff.mp accepted
      exact ⟨domain, rfl, codomain, seen, output.symm⟩
  · rintro ⟨domain, found, codomain, seen, rfl⟩
    rw [elaborate, found]
    exact Option.map_eq_some_iff.mpr ⟨codomain, seen, rfl⟩

theorem member_identity_iff (scope : Scope.{u}) (firstCode first next : RawTerm) (value : Value scope.total) :
    elaborate host scope (.memberIdentity firstCode first next) = some value ↔
      ∃ (domain : Term scope.total russellUniverse.{u}), code host scope firstCode = some domain ∧
        ∃ left right : MemberAt domain.name,
          (elaborate host scope first).bind (host.atMember domain) = some left ∧
          (elaborate host scope next).bind (host.atMember domain) = some right ∧
          value = .core (.code (Term.named (Binding.memberMeaning left right).code)) := by
  simp only [elaborate, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq]
  constructor
  · rintro ⟨domain, domainAt, left, leftAt, right, rightAt, rfl⟩
    exact ⟨domain, domainAt, left, right, leftAt, rightAt, rfl⟩
  · rintro ⟨domain, domainAt, left, right, leftAt, rightAt, rfl⟩
    exact ⟨domain, domainAt, left, leftAt, right, rightAt, rfl⟩

/-- For the annotated small J, the actual written code and point are
checked before the based eliminator can see either motive binder. -/
theorem member_j_iff (scope : Scope.{u}) (type point motive method endpoint proof : RawTerm) (value : Value scope.total) :
    elaborate host scope (.memberJ type point motive method endpoint proof) = some value ↔
      ∃ (domain : Term scope.total russellUniverse.{u}) (member : MemberAt domain.name),
        code host scope type = some domain ∧
        (elaborate host scope point).bind (host.atMember domain) = some member ∧
        ∃ output, host.checkedJ (.member domain.name member)
          (fun binder => code host (scope.underMotive binder) motive)
          ((elaborate host scope method).bind Value.eraseCore)
          ((elaborate host scope endpoint).bind Value.eraseCore)
          ((elaborate host scope proof).bind Value.eraseCore) = some output ∧ value = .core output := by
  rw [elaborate]
  constructor
  · intro accepted
    obtain ⟨domain, domainAt, tail⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨member, memberAt, tail⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨output, outputAt, same⟩ := Option.map_eq_some_iff.mp tail
    exact ⟨domain, member, domainAt, memberAt, output, outputAt, same.symm⟩
  · rintro ⟨domain, member, domainAt, memberAt, output, outputAt, rfl⟩
    exact Option.bind_eq_some_iff.mpr ⟨domain, domainAt, Option.bind_eq_some_iff.mpr
      ⟨member, memberAt, Option.map_eq_some_iff.mpr ⟨output, outputAt, rfl⟩⟩⟩

theorem external_apply_uses_base (scope : Scope.{u}) (function : RawTerm) {token : Nat}
    (missing : host.external.term scope.base token = none) :
    elaborate host scope (.externalApply function token) = none := by
  rw [elaborate]
  cases found : elaborate host scope function with
  | none => rfl
  | some fn => exact host.largeApply_no_external scope fn missing

theorem infinitary_apply_uses_base (scope : Scope.{u}) (function : RawTerm) {token : Nat}
    (missing : host.external.term scope.base token = none) :
    elaborate host scope (.infinitaryApply function token) = none := by
  rw [elaborate]
  cases found : elaborate host scope function with
  | none => rfl
  | some fn =>
    simp only [Option.bind_eq_bind, Option.bind_some, host.smallApplyWithOrigin_no_external scope fn missing,
      Option.orElse_none, host.smallApplyComputed_no_external scope fn _ missing]

theorem infinitary_apply_of_current (scope : Scope.{u}) {function : RawTerm} {token : Nat}
    {selected result : Value scope.total} (read : elaborate host scope function = some selected)
    (cut : host.smallApply scope selected token = some result) :
    elaborate host scope (.infinitaryApply function token) = some result := by
  rw [elaborate, read]
  simp only [Option.bind_eq_bind, Option.bind_some,
    (host.smallApplyWithOrigin_iff scope selected token result).mpr (Or.inl cut), Option.orElse_some]

theorem infinitary_apply_of_origin (scope : Scope.{u}) {function : RawTerm} {token : Nat}
    {selected result : Value scope.total} (read : elaborate host scope function = some selected)
    (currentMiss : host.smallApply scope selected token = none)
    (cut : host.smallApplyAtOrigin scope selected token = some result) :
    elaborate host scope (.infinitaryApply function token) = some result := by
  rw [elaborate, read]
  simp only [Option.bind_eq_bind, Option.bind_some,
    (host.smallApplyWithOrigin_iff scope selected token result).mpr (Or.inr ⟨currentMiss, cut⟩), Option.orElse_some]

/-- The new native route runs only after both earlier small application
    checks fail, and it uses the exact typed cut of the recovered product. -/
theorem infinitary_apply_of_computed (scope : Scope.{u}) {function : RawTerm} {token : Nat}
    {selected result : Value scope.total} (read : elaborate host scope function = some selected)
    (oldMiss : host.smallApplyWithOrigin scope selected token = none)
    (cut : host.smallApplyComputed scope selected token (fun _ => readComputedProduct host scope function) = some result) :
    elaborate host scope (.infinitaryApply function token) = some result := by
  rw [elaborate, read]
  simp only [Option.bind_eq_bind, Option.bind_some, oldMiss, Option.orElse_none]
  exact cut

/-- An external Π can use a previous signature code at its original
position. Its name in the extended context is precisely the weakened
old name, not a second external reading of the code. -/
theorem code_under_external (scope : Scope.{u}) (domain : Fibrant.{u+1,u} scope.base)
    (index : Nat) {localValue : Value scope.total} {original : Term scope.total russellUniverse.{u}}
    (declared : scope.locals[index]? = some localValue) (isCode : localValue.eraseCore = some (.code original)) :
    ∃ shifted, code host (scope.underExternal domain) (.variable index) = some shifted ∧
      shifted.name = (domain.reindex scope.parameters).family.projection.thenMap original.name := by
  let projection := (domain.reindex scope.parameters).family.projection
  have variableAt : (scope.underExternal domain).locals[index]? = some (localValue.weaken projection) := by
    rw [scope.underExternal_local, declared]
    rfl
  obtain ⟨shifted, taken, same⟩ := Value.eraseCore_weaken_code projection isCode
  refine ⟨shifted, ?_, same⟩
  change ((scope.underExternal domain).locals[index]?).bind Host.asCode = some shifted
  rw [variableAt]
  change Host.asCode (localValue.weaken projection) = _
  unfold Host.asCode
  rw [taken]
  rfl

end RawTerm

namespace RawType

variable (host : Host.{u})

noncomputable def elaborate : ∀ scope : Scope.{u}, RawType → Option (TypeForm scope.total)
  | _, .typeUniverse => some .universeType
  | scope, .decode code => (RawTerm.code host scope code).map .decoded
  | scope, .codeIdentity first next => do
    let left ← RawTerm.code host scope first
    let right ← RawTerm.code host scope next
    return .codeIdentity left right
  | scope, .positiveProduct token body => do
    let domain ← RawTerm.code host scope token
    let codomain ← elaborate (scope.decoded domain) body
    return .inductiveProduct domain codomain
  | scope, .externalProduct token body =>
    match host.external.type scope.base token with
    | none => none
    | some domain =>
      (elaborate (scope.underExternal domain) body).map (.externalProduct (domain.reindex scope.parameters))

/-- Declarative type formation in the actual two-zone contexts. -/
inductive Derives : ∀ scope : Scope.{u}, RawType → TypeForm scope.total → Prop where
  | typeUniverse (scope : Scope.{u}) : Derives scope .typeUniverse .universeType
  | decode {scope term code} (checked : RawTerm.code host scope term = some code) :
    Derives scope (.decode term) (.decoded code)
  | codeIdentity {scope first next left right}
      (firstAt : RawTerm.code host scope first = some left) (nextAt : RawTerm.code host scope next = some right) :
    Derives scope (.codeIdentity first next) (.codeIdentity left right)
  | positiveProduct {scope token body domain codomain}
      (domainAt : RawTerm.code host scope token = some domain)
      (bodyAt : Derives (scope.decoded domain) body codomain) :
    Derives scope (.positiveProduct token body) (.inductiveProduct domain codomain)
  | externalProduct {scope token body domain codomain} (domainAt : host.external.type scope.base token = some domain)
      (bodyAt : Derives (scope.underExternal domain) body codomain) :
    Derives scope (.externalProduct token body) (.externalProduct (domain.reindex scope.parameters) codomain)

theorem elaborate_iff {scope : Scope.{u}} {written : RawType} {formation : TypeForm scope.total} :
    elaborate host scope written = some formation ↔ Derives host scope written formation := by
  constructor
  · revert scope formation
    induction written with
    | typeUniverse =>
      intro scope formation read
      exact (Option.some.inj read) ▸ .typeUniverse scope
    | decode term =>
      intro scope formation read
      obtain ⟨_, checked, rfl⟩ := Option.map_eq_some_iff.mp read
      exact .decode checked
    | codeIdentity first next =>
      intro scope formation read
      rw [elaborate, Option.bind_eq_bind, Option.bind_eq_some_iff] at read
      obtain ⟨left, firstAt, tail⟩ := read
      obtain ⟨right, nextAt, same⟩ := Option.bind_eq_some_iff.mp tail
      exact (Option.some.inj same) ▸ .codeIdentity firstAt nextAt
    | positiveProduct token body ih =>
      intro scope formation read
      rw [elaborate, Option.bind_eq_bind, Option.bind_eq_some_iff] at read
      obtain ⟨domain, found, tail⟩ := read
      obtain ⟨codomain, bodyAt, same⟩ := Option.bind_eq_some_iff.mp tail
      exact (Option.some.inj same) ▸ .positiveProduct found (ih bodyAt)
    | externalProduct token body ih =>
      intro scope formation read
      cases found : host.external.type scope.base token with
      | none => simp only [elaborate, found] at read; cases read
      | some domain =>
        rw [elaborate, found] at read
        obtain ⟨codomain, bodyAt, rfl⟩ := Option.map_eq_some_iff.mp read
        exact .externalProduct found (ih bodyAt)
  · intro formed
    induction formed with
    | typeUniverse => rfl
    | decode checked => simp only [elaborate, checked, Option.map_some]
    | codeIdentity firstAt nextAt => simp only [elaborate, firstAt, nextAt, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    | positiveProduct found _ bodyAt => simp only [elaborate, found, bodyAt, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    | externalProduct found _ bodyAt =>
      rw [elaborate, found]
      exact congrArg (Option.map _) bodyAt

end RawType

section Signatures

variable (host : Host.{u})

abbrev RawSignature := List RawType

/-- Context formation of the signature leaves the external base
fixed. Each new signature variable is the actual generic local. -/
noncomputable def checkSignature : Scope.{u} → RawSignature → Option Scope.{u}
  | scope, [] => some scope
  | scope, written :: later => do
    let formed ← RawType.elaborate host scope written
    checkSignature (scope.bind formed) later

inductive SignatureDerives : Scope.{u} → RawSignature → Scope.{u} → Prop where
  | empty (scope : Scope.{u}) : SignatureDerives scope [] scope
  | extend {scope written rest finish formation}
      (checked : RawType.Derives host scope written formation)
      (tail : SignatureDerives (scope.bind formation) rest finish) :
    SignatureDerives scope (written :: rest) finish

theorem checkSignature_iff {scope finish : Scope.{u}} {written : RawSignature} :
    checkSignature host scope written = some finish ↔ SignatureDerives host scope written finish := by
  constructor
  · revert scope finish
    induction written with
    | nil =>
      intro scope finish checked
      exact (Option.some.inj checked) ▸ .empty scope
    | cons first later ih =>
      intro scope finish accepted
      obtain ⟨formed, checkType, tail⟩ := Option.bind_eq_some_iff.mp accepted
      exact .extend (RawType.elaborate_iff host |>.mp checkType) (ih tail)
  · intro checked
    induction checked with
    | empty => rfl
    | extend read _ replay =>
      exact Option.bind_eq_some_iff.mpr ⟨_, (RawType.elaborate_iff host).mpr read, replay⟩

theorem signature_preserves_external {scope finish : Scope.{u}} {written : RawSignature}
    (checked : checkSignature host scope written = some finish) :
    finish.base = scope.base := by
  have typing := (checkSignature_iff host).mp checked
  clear checked
  induction typing with
  | empty => rfl
  | extend checked _ ih => exact ih

/-- The concrete generic universe entry can serve as the codomain code
of both (6) and (7). The only supplied external judgement is the
arity formation in the original external base. -/
theorem universe_external_products (scope : Scope.{u}) (token : Nat)
    (domain : Fibrant.{u+1,u} scope.base) (externalAt : host.external.type scope.base token = some domain) :
    let localScope := scope.bind .universeType
    (RawType.elaborate host localScope (.externalProduct token (.decode (.variable 0)))).isSome ∧
    (RawTerm.elaborate host localScope (.infinitaryProduct token (.variable 0))).isSome := by
  let localScope := scope.bind .universeType
  let generic := Value.boundVariable (TypeAt.here (.universeType : TypeForm scope.total))
  have declared : localScope.locals[0]? = some generic := rfl
  have name : ∃ first, generic.eraseCore = some (.code first) := by
    refine ⟨?first, ?recorded⟩
    case recorded => rfl
  obtain ⟨first, recorded⟩ := name
  have actual : host.external.type localScope.base token = some domain := externalAt
  obtain ⟨shifted, read, _⟩ := RawTerm.code_under_external host localScope domain 0 declared recorded
  constructor
  · exact Option.isSome_of_eq_some ((RawType.elaborate_iff host).mpr (.externalProduct actual (.decode read)))
  · exact Option.isSome_of_eq_some ((RawTerm.infinitary_product_iff host localScope token (.variable 0) _).mpr
      ⟨domain, actual, shifted, read, rfl⟩)

end Signatures

end NatCubical.Glue.Sections.SignatureKaposiKovacsSyntax
