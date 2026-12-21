import CubicalSignatureInferredComputationSemantics

namespace NatCubical.Glue.Sections.SignatureGeneratedDeclarationProgram

open SignatureIdentityCompiler SignatureSurface
open SignatureLexicalTypeClosure (Value)
open SignatureCompleteSignature
open SignatureComputationScopes (State)
open SignatureLargeFormations (Raw)
open SignatureDeclarationTelescope (Telescope)

universe u v

variable {TermSyntax : Type v}

/-- A term root in a written type, distinguished by its actual source
    address even if the same term is written at two positions. -/
inductive TypeAddress : Raw TermSyntax → TermSyntax → Type v where
  | decode {code} : TypeAddress (.decode code) code
  | identityFirst {first next} : TypeAddress (.codeIdentity first next) first
  | identityNext {first next} : TypeAddress (.codeIdentity first next) next
  | positiveDomain {domain body} : TypeAddress (.inductiveProduct domain body) domain
  | positiveBody {domain body term} : TypeAddress body term → TypeAddress (.inductiveProduct domain body) term
  | externalBody {domain body term} : TypeAddress body term → TypeAddress (.externalProduct domain body) term

/-- A term root in the declared telescope, before choosing occurrences
    within that term. -/
inductive DeclarationAddress : List (Raw TermSyntax) → TermSyntax → Type v where
  | first {type rest term} : TypeAddress type term → DeclarationAddress (type :: rest) term
  | later {type rest term} : DeclarationAddress rest term → DeclarationAddress (type :: rest) term

variable (host : TypeHost.{u,v} TermSyntax)

/-- Reconstruct the exact lexical state used to read a term root in a
    type declaration. Each dependent product uses its checked domain. -/
noncomputable def followType : (current : State.{u} Value) → ∀ {type : Raw TermSyntax} {term : TermSyntax},
    TypeAddress type term → Option (State.{u} Value)
  | current, _, _, .decode => some current
  | current, _, _, .identityFirst => some current
  | current, _, _, .identityNext => some current
  | current, _, _, .positiveDomain => some current
  | current, _, _, .positiveBody (domain := domain) address =>
    (host.code current.context current.locals domain).bind fun checked =>
      followType ⟨(Russell.decodeFibrant checked.name).family.total,
        SignatureCompleteSignature.extendDecoded checked current.locals⟩ address
  | current, _, _, .externalBody (domain := domain) address =>
    (host.external current.context domain).bind fun checked =>
      followType ⟨checked.family.total, current.locals.map (Value.weaken checked.family.projection)⟩ address

/-- The root used in the computation compiler was actually accepted
    as a universe code by the original type reader. -/
structure CheckedRoot (current : State.{u} Value) (term : TermSyntax) where
  code : Term current.context russellUniverse.{u}
  value : Value current.context
  read : host.term current.context current.locals term = some value
  erased : value.eraseCore = some (.code code)

theorem checkedRoot_of_code {current : State.{u} Value} {term : TermSyntax}
    {code : Term current.context russellUniverse.{u}} (found : host.code current.context current.locals term = some code) :
    Nonempty (CheckedRoot host current term) := by
  obtain ⟨value, read, erased⟩ := (host.code_iff _ _ _ _).mp found
  exact ⟨⟨code, value, read, erased⟩⟩

theorem followType_checked {type : Raw TermSyntax} {term : TermSyntax} (address : TypeAddress type term)
    (current : State.{u} Value) {formation : SignatureLexicalTypeClosure.TypeForm current.context}
    (checked : Types.Derives host current.context current.locals type formation) :
    ∃ active, followType host current address = some active ∧ Nonempty (CheckedRoot host active term) := by
  revert current
  induction address with
  | decode =>
    intro current formation checked
    cases checked with
    | decode found => exact ⟨current, rfl, checkedRoot_of_code host found⟩
  | identityFirst =>
    intro current formation checked
    cases checked with
    | identity left right => exact ⟨current, rfl, checkedRoot_of_code host left⟩
  | identityNext =>
    intro current formation checked
    cases checked with
    | identity left right => exact ⟨current, rfl, checkedRoot_of_code host right⟩
  | positiveDomain =>
    intro current formation checked
    cases checked with
    | inductiveProduct found _ => exact ⟨current, rfl, checkedRoot_of_code host found⟩
  | positiveBody inner ih =>
    intro current formation checked
    cases checked with
    | @inductiveProduct _ _ _ _ code _ found tail =>
      obtain ⟨active, followed, read⟩ := ih
        ⟨(Russell.decodeFibrant code.name).family.total, extendDecoded code current.locals⟩ tail
      exact ⟨active, by rw [followType, found]; exact followed, read⟩
  | externalBody inner ih =>
    intro current formation checked
    cases checked with
    | @externalProduct _ _ _ _ domain _ found tail =>
      obtain ⟨active, followed, read⟩ := ih
        ⟨domain.family.total, current.locals.map (Value.weaken domain.family.projection)⟩ tail
      exact ⟨active, by rw [followType, found]; exact followed, read⟩

/-- Follow the declarations in the original checked order. Every prior
    declaration contributes its actual displayed extension and local. -/
noncomputable def followDeclarations : (current : State.{u} Value) → ∀ {written : List (Raw TermSyntax)} {term : TermSyntax},
    DeclarationAddress written term → Option (State.{u} Value)
  | current, _, _, .first address => followType host current address
  | current, _, _, .later (type := type) address =>
    ((SignatureCompleteSignature.declarationHost host).read current.context current.locals type).bind fun step =>
      followDeclarations ⟨step.formation.total, step.locals⟩ address

theorem locate_checked {written : List (Raw TermSyntax)} {term : TermSyntax}
    (address : DeclarationAddress written term) (current : State.{u} Value)
    {telescope : Telescope Locals current.context}
    (checked : SignatureCompleteSignature.elaborate host current.context current.locals written = some telescope) :
    ∃ active, followDeclarations host current address = some active ∧ Nonempty (CheckedRoot host active term) := by
  revert current
  induction address with
  | first localAddress =>
    intro current telescope checked
    rw [SignatureCompleteSignature.elaborate, SignatureDeclarationTelescope.elaborate] at checked
    obtain ⟨step, prefixRead, _⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨_, fromType, _⟩ := (SignatureCompleteSignature.declaration_exact host _ _ _ _).mp prefixRead
    exact followType_checked host localAddress current fromType
  | later remaining ih =>
    intro current telescope checked
    rw [SignatureCompleteSignature.elaborate, SignatureDeclarationTelescope.elaborate] at checked
    obtain ⟨step, prefixRead, tail⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨suffix, suffixRead, _⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨active, followed, read⟩ := ih ⟨step.formation.total, step.locals⟩ (telescope := suffix) suffixRead
    exact ⟨active, by rw [followDeclarations, prefixRead]; exact followed, read⟩

theorem followDeclarations_checked {written : List (Raw TermSyntax)} {term : TermSyntax}
    (address : DeclarationAddress written term) (current : State.{u} Value)
    {telescope : Telescope Locals current.context}
    (checked : SignatureDeclarationTelescope.Derives (SignatureCompleteSignature.DeclarationRule host)
      current.context current.locals written telescope) :
    ∃ active, followDeclarations host current address = some active ∧ Nonempty (CheckedRoot host active term) :=
  locate_checked host address current ((SignatureCompleteSignature.elaborate_iff host).mpr checked)

end NatCubical.Glue.Sections.SignatureGeneratedDeclarationProgram
