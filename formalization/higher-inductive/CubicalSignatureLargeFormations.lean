import CubicalSignatureInfinitaryProductSurface
import CubicalRussellUniverseKan

namespace NatCubical.Glue.Sections.SignatureLargeFormations

open SignatureIdentityCompiler SignatureSurface

universe u v

/-- A signature type is an actual displayed fibrant family. The size of
the fibres records whether the formation came from decoding a code. -/
inductive Formed (Γ : Context.{u}) where
  | small (value : Fibrant.{u+1,u} Γ)
  | large (value : Fibrant.{u+1,u+1} Γ)

namespace Formed

variable {Γ : Context.{u}}

def total : Formed Γ → Context.{u}
  | .small value => value.family.total
  | .large value => value.family.total

def projection : (formation : Formed Γ) → Map formation.total Γ
  | .small value => value.family.projection
  | .large value => value.family.projection

private def terminalMap (Γ : Context.{u}) : Map Γ Russell.terminalContext := ⟨fun _ => (), fun _ _ => rfl⟩

noncomputable def universeFamily (Γ : Context.{u}) : Fibrant.{u+1,u+1} Γ :=
  (Russell.fibrantUniverse.{u}).reindex (terminalMap Γ)

noncomputable def typeUniverse (Γ : Context.{u}) : Formed Γ := .large (universeFamily Γ)

def decoded (code : Term Γ russellUniverse.{u}) : Formed Γ := .small (Russell.decodeFibrant code.name)

noncomputable def codeIdentity (first next : Term Γ russellUniverse.{u}) : Formed Γ :=
  let meaning : CodeIdentity Γ := ⟨first.name, next.name⟩
  .large (meaning.line.fibrant (universeFamily Γ).kan)

/-- Both products that form large types use the actual dependent
codomain over the displayed total of the small domain. -/
def product (domain : Fibrant.{u+1,u} Γ) : Formed domain.family.total → Formed Γ
  | .small codomain => .large (domain.pi codomain)
  | .large codomain => .large (domain.pi codomain)

end Formed

/-- A section of a large formation retains both its checked expression
and its actual projection to the signature parameters. -/
structure Member {Γ : Context.{u}} (formation : Formed Γ) where
  term : Term Γ formation.total
  over : ∀ {d} (parameter : Γ.At d), formation.projection.apply (term.name.apply parameter) = parameter

namespace Member

variable {Γ : Context.{u}} {domain : Fibrant.{u+1,u} Γ}

/-- Decode a product-valued term as a natural section in its actual
extended parameter context. -/
def openProduct : (codomain : Formed domain.family.total) →
    Member (Formed.product domain codomain) → Map domain.family.total codomain.total
  | .small _, member => DependentProduct.applyMap member.term.name member.over
  | .large _, member => DependentProduct.applyMap member.term.name member.over

theorem openProduct_at (codomain : Formed domain.family.total) (member : Member (Formed.product domain codomain))
    (argument : domain.family.total.At d) :
    codomain.projection.apply ((member.openProduct codomain).apply argument) = argument := by
  cases codomain <;> exact DependentProduct.applyMap_at member.term.name member.over argument

def productCut (codomain : Formed domain.family.total) (member : Member (Formed.product domain codomain))
    (argument : SignatureExternalProducts.Argument domain) :
    Expr (argument.term.name.thenMap (member.openProduct codomain)) :=
  .substitute (.named (member.openProduct codomain)) argument.term.expr

theorem productCut_executes (codomain : Formed domain.family.total) (member : Member (Formed.product domain codomain))
    (argument : SignatureExternalProducts.Argument domain) :
    (member.productCut codomain argument).compile.code.execute = argument.term.name.thenMap (member.openProduct codomain) :=
  (member.productCut codomain argument).compile.exactName

theorem productCut_at (codomain : Formed domain.family.total) (member : Member (Formed.product domain codomain))
    (argument : SignatureExternalProducts.Argument domain) (parameter : Γ.At d) :
    codomain.projection.apply ((member.productCut codomain argument).compile.code.execute.apply parameter) =
      argument.term.name.apply parameter := by
  rw [member.productCut_executes]
  exact member.openProduct_at codomain (argument.term.name.apply parameter)

end Member

abbrev Locals (Γ : Context.{u}) := List (Synthesized Γ)

def weaken {Γ Δ : Context.{u}} (map : Map Δ Γ) (locals : Locals Γ) : Locals Δ :=
  locals.map (SignatureLexical.weaken map)

def genericArgument {Γ : Context.{u}} (code : Term Γ russellUniverse.{u}) :
    Synthesized (Russell.decodeFibrant code.name).family.total :=
  let family := (Russell.decodeFibrant code.name).family
  .member (family.projection.thenMap code.name)
    (SignatureLexical.member family.projection code.name (Map.identityMap family.total) (fun _ => rfl))

def extendDecoded {Γ : Context.{u}} (code : Term Γ russellUniverse.{u}) (locals : Locals Γ) :
    Locals (Russell.decodeFibrant code.name).family.total :=
  genericArgument code :: weaken (Russell.decodeFibrant code.name).family.projection locals

/-- The type checker uses the actual term elaborator for expressions in
the signature and the external theory for its external domain names. -/
structure Host (TermSyntax : Type v) where
  term : ∀ Γ : Context.{u}, Locals Γ → TermSyntax → Option (Synthesized Γ)
  external : ∀ Γ : Context.{u}, Nat → Option (Fibrant.{u+1,u} Γ)

inductive Raw (TermSyntax : Type v) where
  | typeUniverse
  | decode (code : TermSyntax)
  | codeIdentity (first next : TermSyntax)
  | inductiveProduct (domain : TermSyntax) (body : Raw TermSyntax)
  | externalProduct (domain : Nat) (body : Raw TermSyntax)

namespace Host

variable {TermSyntax : Type v} (host : Host.{u,v} TermSyntax)

def code (Γ : Context.{u}) (locals : Locals Γ) (written : TermSyntax) : Option (Term Γ russellUniverse.{u}) :=
  (host.term Γ locals written).bind fun entry => match entry with
  | .code actual => some actual
  | _ => none

theorem code_exact (Γ : Context.{u}) (locals : Locals Γ) (written : TermSyntax) (actual : Term Γ russellUniverse.{u}) :
    host.code Γ locals written = some actual ↔ host.term Γ locals written = some (.code actual) := by
  unfold code
  constructor
  · intro checked
    obtain ⟨entry, found, matched⟩ := Option.bind_eq_some_iff.mp checked
    cases entry with
    | code value => exact (Option.some.inj matched) ▸ found
    | member _ _ => cases matched
    | codePath _ _ => cases matched
  · intro found
    rw [found]
    rfl

end Host

namespace Raw

variable {TermSyntax : Type v} (host : Host.{u,v} TermSyntax)

noncomputable def elaborate : ∀ Γ : Context.{u}, Locals Γ → Raw TermSyntax → Option (Formed Γ)
  | Γ, _, .typeUniverse => some (Formed.typeUniverse Γ)
  | Γ, locals, .decode token => (host.code Γ locals token).map Formed.decoded
  | Γ, locals, .codeIdentity first next => do
    let a ← host.code Γ locals first
    let b ← host.code Γ locals next
    return Formed.codeIdentity a b
  | Γ, locals, .inductiveProduct token body => do
    let code ← host.code Γ locals token
    let domain := Russell.decodeFibrant code.name
    let codomain ← elaborate domain.family.total (extendDecoded code locals) body
    return Formed.product domain codomain
  | Γ, locals, .externalProduct token body =>
    match host.external Γ token with
    | none => none
    | some domain =>
      (elaborate domain.family.total (weaken domain.family.projection locals) body).map (Formed.product domain)

/-- Syntax-directed formation over the original external and signature
lookup judgments, including both large product rules. -/
inductive Reads : ∀ Γ : Context.{u}, Locals Γ → Raw TermSyntax → Formed Γ → Prop
  | typeUniverse (Γ locals) : Reads Γ locals .typeUniverse (Formed.typeUniverse Γ)
  | decoded {Γ locals token code} (found : host.term Γ locals token = some (.code code)) :
      Reads Γ locals (.decode token) (Formed.decoded code)
  | codeIdentity {Γ locals start finish first next}
      (left : host.term Γ locals start = some (.code first)) (right : host.term Γ locals finish = some (.code next)) :
      Reads Γ locals (.codeIdentity start finish) (Formed.codeIdentity first next)
  | inductiveProduct {Γ locals token body code codomain} (found : host.term Γ locals token = some (.code code))
      (child : Reads (Russell.decodeFibrant code.name).family.total (extendDecoded code locals) body codomain) :
      Reads Γ locals (.inductiveProduct token body) (Formed.product (Russell.decodeFibrant code.name) codomain)
  | externalProduct {Γ locals token body domain codomain} (found : host.external Γ token = some domain)
      (child : Reads domain.family.total (weaken domain.family.projection locals) body codomain) :
      Reads Γ locals (.externalProduct token body) (Formed.product domain codomain)

theorem reads_replay {Γ : Context.{u}} {locals : Locals Γ} {written : Raw TermSyntax} {result : Formed Γ}
    (checked : Reads host Γ locals written result) : elaborate host Γ locals written = some result := by
  induction checked with
  | typeUniverse => rfl
  | decoded found => simp only [elaborate, (host.code_exact _ _ _ _).mpr found, Option.map_some]
  | codeIdentity left right =>
    simp only [elaborate, (host.code_exact _ _ _ _).mpr left, (host.code_exact _ _ _ _).mpr right,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  | inductiveProduct found child result =>
    simp only [elaborate, (host.code_exact _ _ _ _).mpr found, Option.bind_eq_bind, Option.bind_some, Option.pure_def, result]
  | externalProduct found child result =>
    simp only [elaborate, found, Option.map_some, result]

theorem elaborate_reads (written : Raw TermSyntax) :
    ∀ (Γ : Context.{u}) (locals : Locals Γ) (result : Formed Γ),
      elaborate host Γ locals written = some result → Reads host Γ locals written result := by
  induction written with
  | typeUniverse =>
    intro Γ locals result checked
    exact (Option.some.inj checked) ▸ .typeUniverse Γ locals
  | decode token =>
    intro Γ locals result checked
    obtain ⟨code, found, rfl⟩ := Option.map_eq_some_iff.mp checked
    exact .decoded ((host.code_exact _ _ _ _).mp found)
  | codeIdentity first next =>
    intro Γ locals result checked
    simp only [elaborate, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at checked
    obtain ⟨left, foundLeft, right, foundRight, same⟩ := checked
    exact (Option.some.inj same) ▸ .codeIdentity ((host.code_exact _ _ _ _).mp foundLeft)
      ((host.code_exact _ _ _ _).mp foundRight)
  | inductiveProduct token body ih =>
    intro Γ locals result checked
    simp only [elaborate, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at checked
    obtain ⟨code, found, codomain, child, same⟩ := checked
    exact (Option.some.inj same) ▸ .inductiveProduct ((host.code_exact _ _ _ _).mp found) (ih _ _ _ child)
  | externalProduct token body ih =>
    intro Γ locals result checked
    cases found : host.external Γ token with
    | none => simp only [elaborate, found] at checked; cases checked
    | some domain =>
      simp only [elaborate, found, Option.map_eq_some_iff] at checked
      obtain ⟨codomain, child, rfl⟩ := checked
      exact .externalProduct found (ih _ _ codomain child)

theorem elaborate_iff {Γ : Context.{u}} {locals : Locals Γ} {written : Raw TermSyntax} {result : Formed Γ} :
    elaborate host Γ locals written = some result ↔ Reads host Γ locals written result :=
  ⟨elaborate_reads host written Γ locals result, reads_replay host⟩

end Raw

section InfinitaryHost

open PrincipalMatching PrincipalMatching.DecodedConstructors

universe m
variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {signature : InterleavedSignature J} {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  {records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}

/-- Use the verified infinitary constructor, external product and
identity elaborator for the term annotations of large formations. -/
def infinitaryHost (registry : HeadResolution.Registry signature)
    (environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains records)
    (external : SignatureExternalProducts.Host.{u}) (full : LedgerIteration.FullTarget records (domains.templates C))
    (supplier : SignatureInfinitaryProductSurface.Supplier registry environment) :
    Host (SignatureInfinitaryProductSurface.Raw registry) :=
  ⟨SignatureInfinitaryProductSurface.elaborate registry environment external full supplier, external.domain⟩

end InfinitaryHost

end NatCubical.Glue.Sections.SignatureLargeFormations
