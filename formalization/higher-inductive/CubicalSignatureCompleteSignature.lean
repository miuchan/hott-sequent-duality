import CubicalSignatureLexicalTypeClosure
import CubicalSignatureCompleteTerms
import CubicalSignatureDeclarationTelescope

namespace NatCubical.Glue.Sections.SignatureCompleteSignature

open SignatureIdentityCompiler SignatureSurface SignatureLexicalTypeClosure
open SignatureDeclarationTelescope (Step Telescope)

universe u v m

abbrev Locals (Γ : Context.{u}) := List (Value Γ)

/-- The same term elaborator is used for expressions in type declarations
and for the inhabitants of those declarations. -/
structure TypeHost (TermSyntax : Type v) where
  term : ∀ Γ : Context.{u}, Locals Γ → TermSyntax → Option (Value Γ)
  external : ∀ Γ : Context.{u}, Nat → Option (Fibrant.{u+1,u} Γ)

namespace TypeHost

variable {TermSyntax : Type v} (host : TypeHost.{u,v} TermSyntax)

noncomputable def code (Γ : Context.{u}) (locals : Locals Γ) (written : TermSyntax) : Option (Term Γ russellUniverse.{u}) := do
  let resolved ← host.term Γ locals written
  let .code code ← resolved.eraseCore | none
  return code

theorem code_iff (Γ : Context.{u}) (locals : Locals Γ) (written : TermSyntax) (actual : Term Γ russellUniverse.{u}) :
    host.code Γ locals written = some actual ↔
      ∃ resolved, host.term Γ locals written = some resolved ∧ resolved.eraseCore = some (.code actual) := by
  unfold code
  constructor
  · intro checked
    obtain ⟨value, found, read⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨seen, observed, matched⟩ := Option.bind_eq_some_iff.mp read
    cases seen with
    | code selected => exact ⟨value, found, Option.some.inj matched ▸ observed⟩
    | member _ _ => cases matched
    | codePath _ _ => cases matched
  · rintro ⟨value, found, read⟩
    exact Option.bind_eq_some_iff.mpr ⟨value, found, Option.bind_eq_some_iff.mpr ⟨.code actual, read, rfl⟩⟩

end TypeHost

noncomputable def extendDecoded {Γ : Context.{u}} (code : Term Γ russellUniverse.{u}) (locals : Locals Γ) :
    Locals (Russell.decodeFibrant code.name).family.total :=
  .core (SignatureLargeFormations.genericArgument code) ::
    locals.map (Value.weaken (Russell.decodeFibrant code.name).family.projection)

namespace Types

open SignatureLargeFormations (Raw)

variable {TermSyntax : Type v} (host : TypeHost.{u,v} TermSyntax)

noncomputable def elaborate : ∀ Γ : Context.{u}, Locals Γ → Raw TermSyntax → Option (TypeForm Γ)
  | _, _, .typeUniverse => some .universeType
  | Γ, locals, .decode code => (host.code Γ locals code).map .decoded
  | Γ, locals, .codeIdentity first next => do
    let a ← host.code Γ locals first
    let b ← host.code Γ locals next
    return .codeIdentity a b
  | Γ, locals, .inductiveProduct token body => do
    let code ← host.code Γ locals token
    let codomain ← elaborate (Russell.decodeFibrant code.name).family.total (extendDecoded code locals) body
    return .inductiveProduct code codomain
  | Γ, locals, .externalProduct token body =>
    match host.external Γ token with
    | none => none
    | some domain =>
      (elaborate domain.family.total (locals.map (Value.weaken domain.family.projection)) body).map (.externalProduct domain)

/-- The local formation rules refer to the selected codes and external
judgments, and retain the product head for later uses of a bound term. -/
inductive Derives : ∀ Γ : Context.{u}, Locals Γ → Raw TermSyntax → TypeForm Γ → Prop
  | universeType (Γ locals) : Derives Γ locals .typeUniverse .universeType
  | decode {Γ locals token code} (found : host.code Γ locals token = some code) :
      Derives Γ locals (.decode token) (.decoded code)
  | identity {Γ locals first next a b} (left : host.code Γ locals first = some a) (right : host.code Γ locals next = some b) :
      Derives Γ locals (.codeIdentity first next) (.codeIdentity a b)
  | inductiveProduct {Γ locals token body code codomain} (found : host.code Γ locals token = some code)
      (checked : Derives (Russell.decodeFibrant code.name).family.total (extendDecoded code locals) body codomain) :
      Derives Γ locals (.inductiveProduct token body) (.inductiveProduct code codomain)
  | externalProduct {Γ locals token body domain codomain} (found : host.external Γ token = some domain)
      (checked : Derives domain.family.total (locals.map (Value.weaken domain.family.projection)) body codomain) :
      Derives Γ locals (.externalProduct token body) (.externalProduct domain codomain)

theorem elaborate_replays {Γ : Context.{u}} {locals : Locals Γ} {written : Raw TermSyntax} {formed : TypeForm Γ}
    (checked : Derives host Γ locals written formed) : elaborate host Γ locals written = some formed := by
  induction checked with
  | universeType => rfl
  | decode found => simp only [elaborate, found, Option.map_some]
  | identity left right => simp only [elaborate, left, right, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  | inductiveProduct found _ read => simp only [elaborate, found, Option.bind_eq_bind, Option.bind_some, Option.pure_def, read]
  | externalProduct found _ read => simp only [elaborate, found, read, Option.map_some]

theorem elaborate_derives (written : Raw TermSyntax) : ∀ (Γ : Context.{u}) (locals : Locals Γ) (formed : TypeForm Γ),
    elaborate host Γ locals written = some formed → Derives host Γ locals written formed := by
  induction written with
  | typeUniverse =>
    intro Γ locals formed read
    exact (Option.some.inj read) ▸ .universeType Γ locals
  | decode token =>
    intro Γ locals formed read
    obtain ⟨code, found, rfl⟩ := Option.map_eq_some_iff.mp read
    exact .decode found
  | codeIdentity first next =>
    intro Γ locals formed read
    simp only [elaborate, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at read
    obtain ⟨a, left, b, right, same⟩ := read
    exact (Option.some.inj same) ▸ .identity left right
  | inductiveProduct token body ih =>
    intro Γ locals formed read
    simp only [elaborate, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at read
    obtain ⟨code, found, codomain, next, same⟩ := read
    exact (Option.some.inj same) ▸ .inductiveProduct found (ih _ _ codomain next)
  | externalProduct token body ih =>
    intro Γ locals formed read
    cases found : host.external Γ token with
    | none => simp only [elaborate, found] at read; cases read
    | some domain =>
      simp only [elaborate, found, Option.map_eq_some_iff] at read
      obtain ⟨codomain, next, rfl⟩ := read
      exact .externalProduct found (ih _ _ codomain next)

theorem elaborate_iff {Γ : Context.{u}} {locals : Locals Γ} {written : Raw TermSyntax} {formed : TypeForm Γ} :
    elaborate host Γ locals written = some formed ↔ Derives host Γ locals written formed :=
  ⟨elaborate_derives host written Γ locals formed, elaborate_replays host⟩

end Types

section Declarations

variable {TermSyntax : Type v} (host : TypeHost.{u,v} TermSyntax)

/-- Introduce the actual generic local of the newly formed type, then
transport the whole preceding environment along its projection. -/
noncomputable def bind {Γ : Context.{u}} (locals : Locals Γ) (formation : TypeForm Γ) : Step Locals Γ :=
  let type := TypeAt.here formation
  ⟨type.atCurrent, Value.boundVariable type :: locals.map (Value.weaken type.atCurrent.projection)⟩

noncomputable def declarationHost : SignatureDeclarationTelescope.Host (SignatureLargeFormations.Raw TermSyntax) Locals where
  read Γ locals written := (Types.elaborate host Γ locals written).map (bind locals)

def DeclarationRule (Γ : Context.{u}) (locals : Locals Γ) (written : SignatureLargeFormations.Raw TermSyntax)
    (step : Step Locals Γ) : Prop :=
  ∃ formation, Types.Derives host Γ locals written formation ∧ step = bind locals formation

theorem declaration_exact (Γ : Context.{u}) (locals : Locals Γ) (written : SignatureLargeFormations.Raw TermSyntax)
    (step : Step Locals Γ) : (declarationHost host).read Γ locals written = some step ↔ DeclarationRule host Γ locals written step := by
  change ((Types.elaborate host Γ locals written).map (bind locals) = some step) ↔ _
  constructor
  · intro checked
    obtain ⟨formation, checked, identified⟩ := Option.map_eq_some_iff.mp checked
    exact ⟨formation, (Types.elaborate_iff host).mp checked, identified.symm⟩
  · rintro ⟨formation, checked, rfl⟩
    exact Option.map_eq_some_iff.mpr ⟨formation, (Types.elaborate_iff host).mpr checked, rfl⟩

noncomputable def elaborate (Γ : Context.{u}) (locals : Locals Γ) (written : List (SignatureLargeFormations.Raw TermSyntax)) :
    Option (Telescope Locals Γ) := SignatureDeclarationTelescope.elaborate (declarationHost host) Γ locals written

theorem elaborate_iff {Γ : Context.{u}} {locals : Locals Γ} {written : List (SignatureLargeFormations.Raw TermSyntax)}
    {checked : Telescope Locals Γ} :
    elaborate host Γ locals written = some checked ↔ SignatureDeclarationTelescope.Derives (DeclarationRule host) Γ locals written checked :=
  SignatureDeclarationTelescope.elaborate_iff_rule (declarationHost host) (DeclarationRule host) (declaration_exact host)

end Declarations

section ActualFrontend

open PrincipalMatching PrincipalMatching.DecodedConstructors

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {signature : InterleavedSignature J} {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  {records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}

noncomputable def termAdapter (identity : SignatureSurface.Host.{u}) (external : SignatureExternalProducts.Host.{u}) :
    SignatureCompleteTerms.Adapter Value where
  reflect := Value.core
  eraseCore := Value.eraseCore
  weaken := Value.weaken
  positiveApply := Value.positiveApply identity
  externalLargeApply := Value.externalLargeApply external

/-- Declarations actually use the recursive constructor and identity
frontend. Its lexical application cases read the values introduced by
the preceding declarations. -/
noncomputable def fullHost (registry : HeadResolution.Registry signature)
    (environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains records)
    (external : SignatureExternalProducts.Host.{u}) (full : LedgerIteration.FullTarget records (domains.templates C))
    (supplier : SignatureCompleteTerms.Supplier registry environment Value) : TypeHost (SignatureCompleteTerms.Raw registry) :=
  ⟨SignatureCompleteTerms.elaborate registry environment external full supplier
    (termAdapter environment.localCompiler.identity external), external.domain⟩

end ActualFrontend

section CodeFamilyExample

open PrincipalMatching PrincipalMatching.DecodedConstructors
open SignatureLargeApplication (Over)

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {signature : InterleavedSignature J} {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  {records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  (registry : HeadResolution.Registry signature)
  (environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains records)
  (external : SignatureExternalProducts.Host.{u}) (full : LedgerIteration.FullTarget records (domains.templates C))
  (supplier : SignatureCompleteTerms.Supplier registry environment Value)

/-- The declaration of `b` uses the previously bound large function `f`
against an argument from the dependent prefix. -/
def codeFamilySignature : List (SignatureLargeFormations.Raw (SignatureCompleteTerms.Raw registry)) :=
  [.typeUniverse, .inductiveProduct (.localVar 0) .typeUniverse, .decode (.localVar 1),
    .decode (.positiveApply (.localVar 1) (.localVar 0))]

theorem codeFamilySignature_accepts (Γ : Context.{u})
    (reflexive : ∀ {Δ : Context.{u}} (code : Map Δ russellUniverse.{u}),
      environment.localCompiler.identity.converts code code) :
    ∃ checked, elaborate (fullHost registry environment external full supplier) Γ [] (codeFamilySignature registry) = some checked := by
  let host := fullHost registry environment external full supplier
  let firstType : TypeForm Γ := .universeType
  let first := bind [] firstType
  let namedA := Value.boundVariable (TypeAt.here firstType)
  have foundA : ∃ actual : Term first.formation.total russellUniverse.{u},
      namedA.eraseCore = some (.code actual) := ⟨_, rfl⟩
  obtain ⟨domain, found⟩ := foundA
  have domainRead : host.code first.formation.total first.locals (.localVar 0) = some domain :=
    (host.code_iff _ _ _ _).mpr ⟨namedA, rfl, found⟩
  let product : TypeForm first.formation.total := .inductiveProduct domain .universeType
  let second := bind first.locals product
  obtain ⟨argCode, readArgCode, sameCode⟩ := Value.eraseCore_weaken_code second.formation.projection found
  have argumentRead : host.code second.formation.total second.locals (.localVar 1) = some argCode :=
    (host.code_iff _ _ _ _).mpr ⟨namedA.weaken second.formation.projection, rfl, readArgCode⟩
  let argumentType : TypeForm second.formation.total := .decoded argCode
  let third := bind second.locals argumentType
  let arg := Value.boundVariable (TypeAt.here argumentType)
  let fn := (Value.boundVariable (TypeAt.here product)).weaken third.formation.projection
  let parameters := third.formation.projection.thenMap
    (second.formation.projection.thenMap (Map.identityMap first.formation.total))
  let obtained := (third.formation.projection.thenMap (Map.identityMap second.formation.total)).thenMap argCode.name
  let f := SignatureLargeApplication.weakenTerm third.formation.projection (Value.boundTerm (TypeAt.here product))
  have fOver : Over product.formed.projection parameters f := fun point =>
    Value.boundTerm_over (TypeAt.here product) (third.formation.projection.apply point)
  have exactFn : fn = .bound ⟨first.formation.total, product, parameters⟩ f fOver := rfl
  obtain ⟨member, memberAt⟩ : ∃ m : MemberAt obtained, arg.eraseCore = some (.member obtained m) := ⟨_, rfl⟩
  have codeEq : obtained = parameters.thenMap domain.name := by
    dsimp only [obtained, parameters]
    rw [sameCode]
    exact Map.equal_of_apply_eq (fun _ => rfl)
  have compatible : environment.localCompiler.identity.converts obtained (parameters.thenMap domain.name) := by
    rw [codeEq]
    exact reflexive _
  obtain ⟨value, code, applied, codeAt⟩ :=
    Value.positiveApply_universe environment.localCompiler.identity parameters domain f fOver memberAt compatible
  have termRead : host.term third.formation.total third.locals (.positiveApply (.localVar 1) (.localVar 0)) = some value := by
    change Value.positiveApply environment.localCompiler.identity fn arg = some value
    rw [exactFn]
    exact applied
  have codeRead : host.code third.formation.total third.locals (.positiveApply (.localVar 1) (.localVar 0)) = some code :=
    (host.code_iff _ _ _ _).mpr ⟨value, termRead, codeAt⟩
  refine ⟨.extend first (.extend second (.extend third (.extend (bind third.locals (.decoded code)) .empty))), ?_⟩
  apply (elaborate_iff host).mpr
  exact .extend ⟨firstType, .universeType Γ [], rfl⟩
    (.extend ⟨product, .inductiveProduct domainRead (.universeType _ _), rfl⟩
      (.extend ⟨argumentType, .decode argumentRead, rfl⟩
        (.extend ⟨.decoded code, .decode codeRead, rfl⟩ (.empty _ _))))

end CodeFamilyExample

end NatCubical.Glue.Sections.SignatureCompleteSignature
