import CubicalSignatureConstructorOperands
import CubicalSignatureLexical

namespace NatCubical.Glue.Sections.SignatureUnifiedSurface

open SignatureIdentityCompiler SignatureSurface
open NatCubical.Glue.Sections.PrincipalMatching
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ConstructorOperands
open NatCubical.Glue.Sections.ConstructorIdentityIntegration

universe u m

/-- The result sort is interpreted either as an actual Russell code or
    as a member of a specified small chosen-Kan sort. The parameter name
    lives in the actual output cube. -/
inductive ResultName (Γ : Context.{u}) (family : Presheaf.{m}) (cube : Nat) : Type (max (u+2) (m+1))
  | code (parameter : Map Γ (representable cube)) (interpret : Map family russellUniverse.{u})
  | member (parameter : Map Γ (representable cube)) (target : Fibrant.{0,u} Russell.terminalContext)
      (interpret : Map family target.family.total)

namespace ResultName

variable {Γ : Context.{u}} {family : Presheaf.{m}} {cube : Nat}

def read : ResultName Γ family cube → family.At cube → Synthesized Γ
  | .code parameter interpret, value =>
    .code (Term.named (parameter.thenMap ((nameMap value).thenMap interpret)))
  | .member parameter target interpret, value =>
    let selected := parameter.thenMap ((nameMap value).thenMap interpret)
    .member (MemberInput.typeCode target Γ) ⟨Term.named (MemberInput.memberTerm target selected),
      MemberInput.memberTerm_at target selected⟩

end ResultName

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {signature : InterleavedSignature J} (registry : HeadResolution.Registry signature)
  (domains : Signature.Domains signature.lower) {Y : Diagram.{m,m,m} J}
  (records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y)
  (full : LedgerIteration.FullTarget records (domains.templates C))

/-- Host conversions at small named types and host operand judgements
    are given separately. The constructor checker combines them through
    the generated slot and domain templates. -/
structure Environment where
  identity : Host.{u}
  operands : ∀ Γ : Context.{u}, Kernel domains records (Synthesized Γ)
  result : ∀ (Γ : Context.{u}) (op : signature.lower.Operation),
    ResultName Γ (Y.carrier (signature.lower.head op).sort) (signature.lower.head op).cube

namespace Environment

variable (environment : Environment domains records)

def constructor {Γ : Context.{u}} (written : Kernel.Call (Synthesized Γ)) : Option (Synthesized Γ) :=
  (Kernel.check registry domains records (environment.operands Γ) full written).map
    fun checked => (environment.result Γ checked.operation).read
      (Kernel.Checked.value registry domains records (environment.operands Γ) checked)

theorem constructor_succeeds {Γ : Context.{u}} (written : Kernel.Call (Synthesized Γ)) :
    (∃ result, constructor registry domains records full environment written = some result) ↔
      Kernel.Admitted registry domains records (environment.operands Γ) written := by
  unfold constructor
  refine Iff.trans ?_ (Kernel.check_succeeds registry domains records (environment.operands Γ) full written)
  constructor
  · rintro ⟨value, preceded⟩
    obtain ⟨checked, found, _⟩ := Option.map_eq_some_iff.mp preceded
    exact ⟨checked, found⟩
  · rintro ⟨checked, found⟩
    exact ⟨_, Option.map_eq_some_iff.mpr ⟨checked, found, rfl⟩⟩

end Environment

/-- Local names are de Bruijn indices. Constructor arguments are
    written in the source and can themselves contain constructors or J. -/
inductive Raw where
  | global (name : Nat)
  | localVar (index : Nat)
  | constructor (head : Nat) (external : List Nat) (count : Nat) (operands : Fin count → Raw)
  | memberIdentity (first next : Raw)
  | refl (point : Raw)
  | j (point motive method endpoint proof : Raw)
  | jBeta (point motive method : Raw)

/-- Raw lexical traversal accepts a constructor handler for the current
    context. A signature may contain both finitely checked calls and
    separately certified arbitrary-index calls. -/
structure LocalCompiler where
  identity : Host.{u}
  constructor : ∀ Γ : Context.{u}, Kernel.Call (Synthesized Γ) → Option (Synthesized Γ)

namespace Raw

/-- Each raw child is compiled in its own actual context. Inside the
    generated motive scope positions zero and one are the bound proof
    and endpoint, followed by the weakened prefix. -/
def elaborateWith (localCompiler : LocalCompiler.{u}) : ∀ Γ : Context.{u}, List (Synthesized Γ) → Raw → Option (Synthesized Γ)
  | Γ, _, .global name => localCompiler.identity.lookup Γ name
  | _, locals, .localVar name => locals[name]?
  | Γ, locals, .constructor head external count operands => do
    let arguments ← Finite.tables count (fun i => elaborateWith localCompiler Γ locals (operands i))
    localCompiler.constructor Γ ⟨head, external, count, arguments⟩
  | Γ, locals, .memberIdentity first next => do
    let left ← elaborateWith localCompiler Γ locals first
    let right ← elaborateWith localCompiler Γ locals next
    return .code (← Binding.ordinaryIdentity localCompiler.identity left right)
  | Γ, locals, .refl point => (elaborateWith localCompiler Γ locals point).bind Binding.reflectReflexivity
  | Γ, locals, .j point motive method endpoint proof => do
    let start ← elaborateWith localCompiler Γ locals point
    let scope ← Binding.binderView start
    let .code body ← elaborateWith localCompiler scope.val.scope (SignatureLexical.extend scope.val locals) motive | none
    let methodValue ← elaborateWith localCompiler Γ locals method
    let ⟨prepared, body, method⟩ ← Binding.motive localCompiler.identity scope.val body methodValue
    let endValue ← elaborateWith localCompiler Γ locals endpoint
    let proofValue ← elaborateWith localCompiler Γ locals proof
    Binding.eliminate localCompiler.identity start scope.val scope.property prepared body method endValue proofValue
  | Γ, locals, .jBeta point motive method => do
    let start ← elaborateWith localCompiler Γ locals point
    let scope ← Binding.fromPoint start
    let .code body ← elaborateWith localCompiler scope.scope (SignatureLexical.extend scope locals) motive | none
    let methodValue ← elaborateWith localCompiler Γ locals method
    let ⟨prepared, body, method⟩ ← Binding.motive localCompiler.identity scope body methodValue
    return Binding.beta prepared body method

variable (environment : Environment domains records)

def elaborate (Γ : Context.{u}) (locals : List (Synthesized Γ)) (written : Raw) : Option (Synthesized Γ) :=
  elaborateWith ⟨environment.identity, fun _ => Environment.constructor registry domains records full environment⟩ Γ locals written

/-- The recursively elaborated operands are exactly the inputs used
    in the declarative generated constructor judgement. -/
theorem constructor_accepted (Γ : Context.{u}) (locals : List (Synthesized Γ))
    (head : Nat) (external : List Nat) (count : Nat) (operands : Fin count → Raw) :
    (∃ result, elaborate registry domains records full environment Γ locals (.constructor head external count operands) =
      some result) ↔
    ∃ actual : Fin count → Synthesized Γ,
      (∀ i, elaborate registry domains records full environment Γ locals (operands i) = some (actual i)) ∧
        Kernel.Admitted registry domains records (environment.operands Γ) ⟨head, external, count, actual⟩ := by
  change (∃ result, (Finite.tables count (fun i => elaborate registry domains records full environment Γ locals (operands i))).bind
    (fun arguments => Environment.constructor registry domains records full environment ⟨head, external, count, arguments⟩) =
      some result) ↔ _
  constructor
  · rintro ⟨result, found⟩
    obtain ⟨actual, read, applied⟩ := Option.bind_eq_some_iff.mp found
    exact ⟨actual, (Finite.tables_eq_some _ _ _).mp read,
      (environment.constructor_succeeds registry domains records full _).mp ⟨result, applied⟩⟩
  · rintro ⟨actual, read, typed⟩
    obtain ⟨result, applied⟩ := (environment.constructor_succeeds registry domains records full _).mpr typed
    exact ⟨result, Option.bind_eq_some_iff.mpr ⟨actual, (Finite.tables_eq_some _ _ _).mpr read, applied⟩⟩

theorem constructor_rejected (Γ : Context.{u}) (locals : List (Synthesized Γ))
    (head : Nat) (external : List Nat) (count : Nat) (operands : Fin count → Raw) :
    elaborate registry domains records full environment Γ locals (.constructor head external count operands) = none ↔
    ¬ ∃ actual : Fin count → Synthesized Γ,
      (∀ i, elaborate registry domains records full environment Γ locals (operands i) = some (actual i)) ∧
        Kernel.Admitted registry domains records (environment.operands Γ) ⟨head, external, count, actual⟩ := by
  rw [← constructor_accepted registry domains records full environment Γ locals head external count operands]
  cases elaborate registry domains records full environment Γ locals (.constructor head external count operands) <;> simp

theorem motive_proof {Γ : Context.{u}} (locals : List (Synthesized Γ)) (binder : Binder Γ) :
    elaborate registry domains records full environment binder.scope (SignatureLexical.extend binder locals) (.localVar 0) =
      some (SignatureLexical.bound binder).1 :=
  SignatureLexical.extend_proof binder locals

theorem motive_endpoint {Γ : Context.{u}} (locals : List (Synthesized Γ)) (binder : Binder Γ) :
    elaborate registry domains records full environment binder.scope (SignatureLexical.extend binder locals) (.localVar 1) =
      some (SignatureLexical.bound binder).2 :=
  SignatureLexical.extend_endpoint binder locals

theorem motive_prior {Γ : Context.{u}} (locals : List (Synthesized Γ)) (binder : Binder Γ) (index : Nat) :
    elaborate registry domains records full environment binder.scope (SignatureLexical.extend binder locals) (.localVar (index + 2)) =
      locals[index]?.map (SignatureLexical.weaken binder.forget) :=
  SignatureLexical.extend_prior binder locals index

/-- The raw elimination is accepted precisely on its lexical binder,
    small method, and member or universe-code proof premises. -/
theorem j_accepted (Γ : Context.{u}) (locals : List (Synthesized Γ))
    (point motive method endpoint proof : Raw) :
    (∃ result, elaborate registry domains records full environment Γ locals (.j point motive method endpoint proof) = some result) ↔
    ∃ start, elaborate registry domains records full environment Γ locals point = some start ∧
      ∃ binder, Binding.fromPoint start = some binder ∧
        ∃ body : Term binder.scope russellUniverse.{u},
          elaborate registry domains records full environment binder.scope (SignatureLexical.extend binder locals) motive =
            some (.code body) ∧
          ∃ methodValue, elaborate registry domains records full environment Γ locals method = some methodValue ∧
            Binding.MethodPremise environment.identity binder body methodValue ∧
            ∃ endValue, elaborate registry domains records full environment Γ locals endpoint = some endValue ∧
              ∃ proofValue, elaborate registry domains records full environment Γ locals proof = some proofValue ∧
                Binding.IdentityPremises environment.identity start endValue proofValue := by
  rw [elaborate, elaborateWith]
  constructor
  · rintro ⟨result, compiled⟩
    obtain ⟨start, startRead, rest⟩ := Option.bind_eq_some_iff.mp compiled
    obtain ⟨⟨binder, binderRead⟩, _, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨body, bodyRead, rest⟩ := Option.bind_eq_some_iff.mp rest
    cases body with
    | member _ _ => cases rest
    | codePath _ _ => cases rest
    | code codeTerm =>
      obtain ⟨methodValue, methodRead, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨⟨prepared, bodyExpr, methodExpr⟩, preparedRead, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨endValue, endRead, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨proofValue, proofRead, applied⟩ := Option.bind_eq_some_iff.mp rest
      exact ⟨start, startRead, binder, binderRead, codeTerm, bodyRead, methodValue, methodRead,
        (Binding.motive_succeeds environment.identity binder codeTerm methodValue).mp ⟨_, preparedRead⟩,
        endValue, endRead, proofValue, proofRead,
        (Binding.eliminate_succeeds environment.identity start binder binderRead prepared bodyExpr methodExpr endValue proofValue).mp
          ⟨result, applied⟩⟩
  · rintro ⟨start, startRead, binder, binderRead, body, bodyRead, methodValue, methodRead, methodFits,
      endValue, endRead, proofValue, proofRead, proofFits⟩
    obtain ⟨⟨prepared, bodyExpr, methodExpr⟩, preparedRead⟩ :=
      (Binding.motive_succeeds environment.identity binder body methodValue).mpr methodFits
    obtain ⟨result, applied⟩ :=
      (Binding.eliminate_succeeds environment.identity start binder binderRead prepared bodyExpr methodExpr endValue proofValue).mpr proofFits
    exact ⟨result, Option.bind_eq_some_iff.mpr ⟨start, startRead,
      Option.bind_eq_some_iff.mpr ⟨⟨binder, binderRead⟩, Binding.binderView_found _ _ binderRead,
        Option.bind_eq_some_iff.mpr ⟨.code body, bodyRead,
          Option.bind_eq_some_iff.mpr ⟨methodValue, methodRead,
            Option.bind_eq_some_iff.mpr ⟨⟨prepared, bodyExpr, methodExpr⟩, preparedRead,
              Option.bind_eq_some_iff.mpr ⟨endValue, endRead,
                Option.bind_eq_some_iff.mpr ⟨proofValue, proofRead, applied⟩⟩⟩⟩⟩⟩⟩⟩

theorem jBeta_accepted (Γ : Context.{u}) (locals : List (Synthesized Γ)) (point motive method : Raw) :
    (∃ result, elaborate registry domains records full environment Γ locals (.jBeta point motive method) = some result) ↔
    ∃ start, elaborate registry domains records full environment Γ locals point = some start ∧
      ∃ binder, Binding.fromPoint start = some binder ∧
        ∃ body : Term binder.scope russellUniverse.{u},
          elaborate registry domains records full environment binder.scope (SignatureLexical.extend binder locals) motive =
            some (.code body) ∧
          ∃ methodValue, elaborate registry domains records full environment Γ locals method = some methodValue ∧
            Binding.MethodPremise environment.identity binder body methodValue := by
  rw [elaborate, elaborateWith]
  constructor
  · rintro ⟨result, compiled⟩
    obtain ⟨start, startRead, rest⟩ := Option.bind_eq_some_iff.mp compiled
    obtain ⟨binder, binderRead, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨body, bodyRead, rest⟩ := Option.bind_eq_some_iff.mp rest
    cases body with
    | member _ _ => cases rest
    | codePath _ _ => cases rest
    | code codeTerm =>
      obtain ⟨methodValue, methodRead, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨prepared, preparedRead, _⟩ := Option.bind_eq_some_iff.mp rest
      exact ⟨start, startRead, binder, binderRead, codeTerm, bodyRead, methodValue, methodRead,
        (Binding.motive_succeeds environment.identity binder codeTerm methodValue).mp ⟨prepared, preparedRead⟩⟩
  · rintro ⟨start, startRead, binder, binderRead, body, bodyRead, methodValue, methodRead, methodFits⟩
    obtain ⟨⟨prepared, bodyExpr, methodExpr⟩, preparedRead⟩ :=
      (Binding.motive_succeeds environment.identity binder body methodValue).mpr methodFits
    exact ⟨Binding.beta prepared bodyExpr methodExpr,
      Option.bind_eq_some_iff.mpr ⟨start, startRead,
        Option.bind_eq_some_iff.mpr ⟨binder, binderRead,
          Option.bind_eq_some_iff.mpr ⟨.code body, bodyRead,
            Option.bind_eq_some_iff.mpr ⟨methodValue, methodRead,
              Option.bind_eq_some_iff.mpr ⟨⟨prepared, bodyExpr, methodExpr⟩, preparedRead, rfl⟩⟩⟩⟩⟩⟩

end Raw

end NatCubical.Glue.Sections.SignatureUnifiedSurface
