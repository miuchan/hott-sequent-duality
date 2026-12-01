import CubicalSignatureRawBoundary

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.RawBoundary

open BoundSides (CubeSub)
open HeadResolution (Registry Names)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {signature : InterleavedSignature J} (registry : Registry signature)

/-- A fibre declaration in the prefix of the lexical argument
    telescope. Its expected index is unelaborated source. -/
structure RawIndex (prior : Arity J) (sort : J.Obj) (cube : Nat) where
  parent : J.Obj
  indexCube : Nat
  project : J.Hom sort parent
  restrict : CubeSub cube indexCube
  expected : Raw registry prior.scope

/-- Relative argument declarations preserve their full external index
    type, with a separately written fibre at any position. -/
inductive RawContext : Arity J → Type (m+1) where
  | empty : RawContext .empty
  | extend {prior : Arity J} {I : Type m} {sort : I → J.Obj} {cube : I → Nat}
      (prev : RawContext prior) (fields : ∀ tag, Option (RawIndex registry prior (sort tag) (cube tag))) :
      RawContext (.extend prior I sort cube)

variable {registry} (resolutionDomains : Signature.Domains signature.lower)

/-- This pass resolves scopes and sort/cube information only.
    Licensing against real dependent guards follows after collecting
    all the decoded operation domains. -/
structure ScopeReader where
  variables : ∀ arity : Arity J, Names arity.scope.Variable
  supplier : ∀ arity, Supplier (C := C) (registry := registry) (variables arity) resolutionDomains (fun _ => True)

variable (reader : ScopeReader (C := C) (registry := registry) resolutionDomains)

namespace RawIndex

variable {prior : Arity J} {sort : J.Obj} {cube : Nat} (written : RawIndex registry prior sort cube)

abbrev Certificate :=
  Checked (C := C) (reader.variables prior) resolutionDomains (fun _ => True) written.expected written.parent written.indexCube

def check : Option (written.Certificate resolutionDomains reader) :=
  RawBoundary.check (reader.variables prior) resolutionDomains (fun _ => True) (reader.supplier prior)
    written.expected written.parent written.indexCube

def decode (checked : written.Certificate resolutionDomains reader) :
    Signature.IndexAt signature.lower prior.scope sort cube where
  parent := written.parent
  indexCube := written.indexCube
  project := written.project
  restrict := written.restrict
  expected := checked.code

private theorem license_unconditionally {i : J.Obj} {d : Nat} (code : Signature.Code signature.lower prior.scope i d) :
    code.Licensed resolutionDomains C (fun _ => True) := by
  induction code with
  | var name => exact .var name
  | restrict sub _ child => exact .restrict sub child
  | project arrow _ child => exact .project arrow child
  | apply op branches children => exact .apply op branches children (fun _ => True.intro)

/-- Resolving a raw index finds the declared result sort and cube
    precisely when its source code is well-scoped at those indices. -/
theorem check_iff (complete : Supplier.Complete (reader.variables prior) resolutionDomains (fun _ => True) (reader.supplier prior)) :
    (∃ accepted, written.check resolutionDomains reader = some accepted) ↔
      ∃ decoded : Signature.Code signature.lower prior.scope written.parent written.indexCube,
        Reads (reader.variables prior) written.expected decoded :=
  (RawBoundary.check_iff _ _ _ _ complete _ _ _).trans
    ⟨fun ⟨decoded, resolved, _⟩ => ⟨decoded, resolved⟩,
      fun ⟨decoded, resolved⟩ => ⟨decoded, resolved, license_unconditionally resolutionDomains decoded⟩⟩

end RawIndex

namespace RawContext

private def FieldCertificate {prior : Arity J} {sort : J.Obj} {cube : Nat} :
    Option (RawIndex registry prior sort cube) → Type (m+1)
  | none => PUnit
  | some index => index.Certificate resolutionDomains reader

/-- The evidence covers every actually present guard. An absent
    guard needs no evidence, and a failed guard cannot be omitted. -/
def Certificate : ∀ {arity}, RawContext registry arity → Type (m+1)
  | _, .empty => PUnit
  | _, .extend prev fields =>
    Certificate prev × (∀ tag, FieldCertificate resolutionDomains reader (fields tag))

def decode : ∀ {arity} (written : RawContext registry arity), Certificate resolutionDomains reader written →
    Signature.Context signature.lower arity
  | _, .empty, _ => .empty
  | _, .extend prev fields, cert =>
    .extend (decode prev cert.1) fun tag =>
      match h : fields tag with
      | none => none
      | some index =>
        let checked : index.Certificate resolutionDomains reader := by
          have available := cert.2 tag
          rw [h] at available
          exact available
        some (index.decode resolutionDomains reader checked)

end RawContext

structure RawDomains where
  context : ∀ op : signature.lower.Operation, RawContext registry (signature.lower.head op).inputs

namespace RawDomains

variable (declared : RawDomains (registry := registry))

abbrev Certificates :=
  ∀ op, (declared.context op).Certificate resolutionDomains reader

def decode (accepted : Certificates resolutionDomains reader declared) : Signature.Domains signature.lower where
  context op := (declared.context op).decode resolutionDomains reader (accepted op)

end RawDomains

namespace DecodedTyping

variable (domains : Signature.Domains signature.lower)

def InPrefix {arity : Arity J} (earlier : Signature.Context signature.lower arity)
    (test : DemandTest (signature.lower.profile C) arity.scope) : Prop :=
  ∃ guard, earlier.test C guard = test

/-- Successive index expressions must be licensed using just the
    guards of their earlier prefix. Called constructors now use the
    fully decoded domains, rather than those of the scoping pass. -/
def ContextTyped : ∀ {arity}, Signature.Context signature.lower arity → Prop
  | _, .empty => True
  | _, .extend prev fields => ContextTyped prev ∧
    ∀ tag : {tag // (fields tag).isSome},
      ((fields tag.val).get tag.property).expected.Licensed domains C (InPrefix (C := C) prev)

def DomainsTyped : Prop :=
  ∀ op, ContextTyped (C := C) domains (domains.context op)

variable {Y : Diagram.{m,m,m} J}
  {records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}

/-- In any full model, an expected index is total on a valid lexical
    prefix. This holds even when no lifted value lies over that index. -/
theorem index_total {arity : Arity J} (earlier : Signature.Context signature.lower arity)
    {i : J.Obj} {d : Nat} (code : Signature.Code signature.lower arity.scope i d)
    (typed : code.Licensed domains C (InPrefix (C := C) earlier))
    (full : LedgerIteration.FullTarget records (domains.templates C))
    (env : arity.scope.Env Y) (valid : earlier.Valid records env) :
    ∃ value, DemandTerm.Eval records env (code.lower C) value := by
  apply DemandTerm.Licensed.evaluate full env _ (typed.lower domains fun _ fact => fact)
  rintro test ⟨guard, rfl⟩
  exact (earlier.valid_iff_checks records full.functional env).mp valid guard

end DecodedTyping

/-- The raw dependent argument declarations and raw computation laws
    specify a single signature, over the same interleaved head registry. -/
structure RawSignature where
  arguments : RawDomains (registry := registry)
  laws : Presentation registry

namespace RawSignature

variable (written : RawSignature (registry := registry))

/-- Resolve all the original source index terms, then check their
    licensing and that of the computation laws against those very
    decoded domains. -/
structure Certified where
  arguments : written.arguments.Certificates resolutionDomains reader
  domainsTyped : DecodedTyping.DomainsTyped (C := C) (written.arguments.decode resolutionDomains reader arguments)
  lawReader : LawReader (C := C) (written.arguments.decode resolutionDomains reader arguments) registry
  laws : written.laws.Certified (written.arguments.decode resolutionDomains reader arguments) lawReader

namespace Certified

variable {resolutionDomains reader written} (source : Certified resolutionDomains reader written)

def lower : signature.lower.Presentation := source.laws.lower

theorem domains_typed : DecodedTyping.DomainsTyped (C := C) source.lower.domains := source.domainsTyped

theorem typed : source.lower.Typed C := source.laws.typed

end Certified
end RawSignature

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.RawBoundary
