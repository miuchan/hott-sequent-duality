import CubicalSignatureLargeApplication

namespace NatCubical.Glue.Sections.SignatureLexicalTypeClosure

open SignatureIdentityCompiler SignatureLargeFormations SignatureSurface
open SignatureLargeApplication (Over weakenTerm)

universe u

/-- Retain the formation of a type so that a bound value of product
type carries its actual dependent domain and codomain. -/
inductive TypeForm : Context.{u} → Type (u + 2) where
  | universeType {Γ} : TypeForm Γ
  | decoded {Γ} (code : Term Γ russellUniverse.{u}) : TypeForm Γ
  | codeIdentity {Γ} (first next : Term Γ russellUniverse.{u}) : TypeForm Γ
  | inductiveProduct {Γ} (code : Term Γ russellUniverse.{u})
      (body : TypeForm (Russell.decodeFibrant code.name).family.total) : TypeForm Γ
  | externalProduct {Γ} (domain : Fibrant.{u+1,u} Γ) (body : TypeForm domain.family.total) : TypeForm Γ

namespace TypeForm

noncomputable def formed : ∀ {Γ}, TypeForm.{u} Γ → Formed Γ
  | Γ, .universeType => Formed.typeUniverse Γ
  | _, .decoded code => Formed.decoded code
  | _, .codeIdentity first next => Formed.codeIdentity first next
  | _, .inductiveProduct code body => Formed.product (Russell.decodeFibrant code.name) (formed body)
  | _, .externalProduct domain body => Formed.product domain (formed body)

end TypeForm

private def pull {Γ Δ : Context.{u}} (change : Map Δ Γ) : Formed Γ → Formed Δ
  | .small family => .small (family.reindex change)
  | .large family => .large (family.reindex change)

private def comparison {Γ Δ : Context.{u}} (change : Map Δ Γ) (type : Formed Γ) :
    FamilyMap (pull change type).projection type.projection change := by
  cases type with
  | small family => exact family.family.reindexFamilyMap change
  | large family => exact family.family.reindexFamilyMap change

structure TypeAt (Γ : Context.{u}) where
  base : Context.{u}
  formation : TypeForm base
  parameters : Map Γ base

namespace TypeAt

variable {Γ Δ : Context.{u}}

def here (formation : TypeForm Γ) : TypeAt Γ := ⟨Γ, formation, Map.identityMap Γ⟩

def weaken (type : TypeAt Γ) (change : Map Δ Γ) : TypeAt Δ :=
  ⟨type.base, type.formation, change.thenMap type.parameters⟩

noncomputable def atCurrent (type : TypeAt Γ) : Formed Γ := pull type.parameters type.formation.formed

end TypeAt

/-- Lexical values retain their original type and actual parameter
map. Weakening changes that map, including for previously bound large
functions and for their dependent codomains. -/
inductive Value (Γ : Context.{u}) where
  | core (entry : Synthesized Γ)
  | bound (type : TypeAt Γ) (term : Term Γ type.formation.formed.total)
      (over : Over type.formation.formed.projection type.parameters term)

namespace Value

variable {Γ Δ : Context.{u}}

noncomputable def weaken (change : Map Δ Γ) : Value Γ → Value Δ
  | .core entry => .core (SignatureLexical.weaken change entry)
  | .bound type term over => .bound (type.weaken change) (weakenTerm change term)
      (fun point => over (change.apply point))

noncomputable def boundTerm (type : TypeAt Γ) : Term type.atCurrent.total type.formation.formed.total :=
  Term.named (comparison type.parameters type.formation.formed).value

theorem boundTerm_over (type : TypeAt Γ) : Over type.formation.formed.projection
    (type.atCurrent.projection.thenMap type.parameters) (boundTerm type) :=
  (comparison type.parameters type.formation.formed).over

noncomputable def boundVariable (type : TypeAt Γ) : Value type.atCurrent.total :=
  .bound (type.weaken type.atCurrent.projection) (boundTerm type) (boundTerm_over type)

private noncomputable def coreAt {base : Context.{u}} (change : Map Γ base) :
    (formation : TypeForm base) → (term : Term Γ formation.formed.total) →
    Over formation.formed.projection change term → Option (Synthesized Γ)
  | .universeType, term, _ => some (.code (term.follow ⟨fun value => value.2, fun _ _ => rfl⟩))
  | .decoded code, term, over => some (.member (change.thenMap code.name) (SignatureLexical.member change code.name term.name over))
  | .codeIdentity first next, term, over => some (SignatureLargeApplication.reflectCodePath change ⟨first.name, next.name⟩ term over)
  | .inductiveProduct _ _, _, _ => none
  | .externalProduct _ _, _, _ => none

noncomputable def eraseCore : Value Γ → Option (Synthesized Γ)
  | .core entry => some entry
  | .bound type term over => coreAt type.parameters type.formation term over

theorem eraseCore_core (entry : Synthesized Γ) : eraseCore (.core entry) = some entry := rfl

/-- A code variable retains its actual name under lexical weakening,
including when its reading came from the generic universe element. -/
theorem eraseCore_weaken_code (change : Map Δ Γ) {value : Value Γ} {code : Term Γ russellUniverse.{u}}
    (read : value.eraseCore = some (.code code)) :
    ∃ shifted : Term Δ russellUniverse.{u}, (value.weaken change).eraseCore = some (.code shifted) ∧
      shifted.name = change.thenMap code.name := by
  cases value with
  | core entry =>
    have same : entry = .code code := Option.some.inj read
    subst entry
    exact ⟨_, rfl, rfl⟩
  | bound type term over =>
    rcases type with ⟨base, formation, parameters⟩
    cases formation with
    | universeType =>
      have same := Synthesized.code.inj (Option.some.inj read)
      subst code
      exact ⟨_, rfl, Map.equal_of_apply_eq (fun _ => rfl)⟩
    | decoded _ | codeIdentity _ _ | inductiveProduct _ _ | externalProduct _ _ =>
      simp only [eraseCore, coreAt] at read
      cases read

noncomputable def applyAt {base : Context.{u}} {domain : Fibrant.{u+1,u} base}
    (change : Map Γ base) (body : TypeForm domain.family.total)
    (function : Term Γ (Formed.product domain body.formed).total)
    (functionOver : Over (Formed.product domain body.formed).projection change function)
    (argument : Term Γ domain.family.total) (argumentOver : Over domain.family.projection change argument) : Value Γ :=
  .bound ⟨domain.family.total, body, argument.name⟩
    (SignatureLargeApplication.apply change body.formed function functionOver argument argumentOver)
    (SignatureLargeApplication.apply_at change body.formed function functionOver argument argumentOver)

private noncomputable def positiveAt {base : Context.{u}} (host : SignatureSurface.Host.{u}) (change : Map Γ base)
    (operand : Value Γ) : (formation : TypeForm base) → (fn : Term Γ formation.formed.total) →
    Over formation.formed.projection change fn → Option (Value Γ)
  | .inductiveProduct code body, fn, fnOver => do
    let .member _ member ← operand.eraseCore | none
    let actual ← host.member (expected := change.thenMap code.name) member
    return applyAt change body fn fnOver (SignatureLargeApplication.decodedArgument change code actual)
      (SignatureLargeApplication.decodedArgument_at change code actual)
  | _, _, _ => none

noncomputable def positiveApply (host : SignatureSurface.Host.{u}) (function argument : Value Γ) : Option (Value Γ) :=
  match function with
  | .core _ => none
  | .bound type fn over => positiveAt host type.parameters argument type.formation fn over

theorem positiveApply_product_iff {base : Context.{u}} (host : SignatureSurface.Host.{u}) (change : Map Γ base)
    (domain : Term base russellUniverse.{u}) (body : TypeForm (Russell.decodeFibrant domain.name).family.total)
    (fn : Term Γ (TypeForm.inductiveProduct domain body).formed.total)
    (over : Over (TypeForm.inductiveProduct domain body).formed.projection change fn)
    (argument result : Value Γ) :
    positiveApply host (.bound ⟨base, .inductiveProduct domain body, change⟩ fn over) argument = some result ↔
      ∃ (argCode : Map Γ russellUniverse.{u}) (read : MemberAt argCode)
        (checked : MemberAt (change.thenMap domain.name)),
        argument.eraseCore = some (.member argCode read) ∧ host.member read = some checked ∧
        result = applyAt change body fn over (SignatureLargeApplication.decodedArgument change domain checked)
          (SignatureLargeApplication.decodedArgument_at change domain checked) := by
  change ((argument.eraseCore.bind fun entry => match entry with
    | .member _ read => (host.member (expected := change.thenMap domain.name) read).bind (fun checked =>
      some (applyAt change body fn over (SignatureLargeApplication.decodedArgument change domain checked)
        (SignatureLargeApplication.decodedArgument_at change domain checked)))
    | _ => none) = some result) ↔ _
  constructor
  · intro accepted
    obtain ⟨seen, located, run⟩ := Option.bind_eq_some_iff.mp accepted
    cases seen with
    | code _ => cases run
    | codePath _ _ => cases run
    | member code read =>
      obtain ⟨checked, converted, output⟩ := Option.bind_eq_some_iff.mp run
      exact ⟨code, read, checked, located, converted, (Option.some.inj output).symm⟩
  · rintro ⟨code, read, checked, located, converted, rfl⟩
    exact Option.bind_eq_some_iff.mpr ⟨.member code read, located, Option.bind_eq_some_iff.mpr ⟨checked, converted, rfl⟩⟩

/-- Applying a variable whose codomain is the universe produces a code
at the actual checked argument, usable in the next declaration. -/
theorem positiveApply_universe {base : Context.{u}} (host : SignatureSurface.Host.{u}) (change : Map Γ base)
    (domain : Term base russellUniverse.{u})
    (fn : Term Γ (TypeForm.inductiveProduct domain .universeType).formed.total)
    (over : Over (TypeForm.inductiveProduct domain .universeType).formed.projection change fn)
    {argument : Value Γ} {argCode : Map Γ russellUniverse.{u}} {read : MemberAt argCode}
    (found : argument.eraseCore = some (.member argCode read))
    (valid : host.converts argCode (change.thenMap domain.name)) :
    ∃ (result : Value Γ) (code : Term Γ russellUniverse.{u}),
      positiveApply host (.bound ⟨base, .inductiveProduct domain .universeType, change⟩ fn over) argument = some result ∧
      result.eraseCore = some (.code code) := by
  obtain ⟨checked, selected⟩ := (host.member_exists (expected := change.thenMap domain.name) read).mpr valid
  let evaluated := applyAt change .universeType fn over (SignatureLargeApplication.decodedArgument change domain checked)
    (SignatureLargeApplication.decodedArgument_at change domain checked)
  exact ⟨evaluated, _, (positiveApply_product_iff host change domain .universeType fn over argument evaluated).mpr
    ⟨argCode, read, checked, found, selected, rfl⟩, rfl⟩

private noncomputable def externalAt {base : Context.{u}} (host : SignatureExternalProducts.Host.{u})
    (change : Map Γ base) (token : Nat) : (formation : TypeForm base) → (fn : Term Γ formation.formed.total) →
    Over formation.formed.projection change fn → Option (Value Γ)
  | .externalProduct domain body, fn, fnOver =>
    match host.argument Γ (domain.reindex change) token with
    | none => none
    | some actual =>
      some (applyAt change body fn fnOver (SignatureLargeApplication.externalArgument change domain actual)
        (SignatureLargeApplication.externalArgument_at change domain actual))
  | _, _, _ => none

noncomputable def externalLargeApply (host : SignatureExternalProducts.Host.{u}) (function : Value Γ) (token : Nat) : Option (Value Γ) :=
  match function with
  | .core _ => none
  | .bound type fn over => externalAt host type.parameters token type.formation fn over

theorem externalLargeApply_product_iff {base : Context.{u}} (host : SignatureExternalProducts.Host.{u})
    (change : Map Γ base) (domain : Fibrant.{u+1,u} base) (body : TypeForm domain.family.total)
    (fn : Term Γ (TypeForm.externalProduct domain body).formed.total)
    (over : Over (TypeForm.externalProduct domain body).formed.projection change fn) (token : Nat) (result : Value Γ) :
    externalLargeApply host (.bound ⟨base, .externalProduct domain body, change⟩ fn over) token = some result ↔
      ∃ actual : SignatureExternalProducts.Argument (domain.reindex change), host.argument Γ (domain.reindex change) token = some actual ∧
        result = applyAt change body fn over (SignatureLargeApplication.externalArgument change domain actual)
          (SignatureLargeApplication.externalArgument_at change domain actual) := by
  cases found : host.argument Γ (domain.reindex change) token with
  | none => simp [externalLargeApply, externalAt, found]
  | some actual =>
    simp only [externalLargeApply, externalAt, found, Option.some.injEq]
    constructor
    · intro same
      exact ⟨actual, rfl, same.symm⟩
    · rintro ⟨chosen, same, computed⟩
      cases same
      exact computed.symm

end Value

end NatCubical.Glue.Sections.SignatureLexicalTypeClosure
