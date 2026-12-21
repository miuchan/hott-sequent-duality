import CubicalSignatureInfinitaryOperands
import CubicalPresheafNatElimination

namespace NatCubical.Glue.Sections.SignatureNestedInfinitary

open PrincipalMatching PrincipalMatching.DecodedConstructors
open InfinitaryOperands (Slot SlotValue Inputs)
open SignatureIdentityCompiler SignatureSurface SignatureUnifiedSurface

universe m u

variable {J : SortCategory.{m,m}} {signature : InterleavedSignature J}
  (registry : HeadResolution.Registry signature)

abbrev Resolved (head : Nat) (external : List Nat) :=
  {op : signature.lower.Operation // registry.resolves head external (signature.decode op)}

/-- Inductive source terms may have a family of immediate children at the
    actual small arity of an operation. A lexical binding passes the result
    of such a child to any of the ordinary surface forms. -/
inductive Raw where
  | surface : SignatureUnifiedSurface.Raw → Raw
  | letE (value body : Raw)
  | call (head : Nat) (external : List Nat)
      (operands : ∀ resolved : Resolved registry head external, Slot resolved.val → Raw)
  | j (point motive method endpoint proof : Raw)
  | jBeta (point motive method : Raw)

variable {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  {records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  (environment : InfinitaryEnvironment.{m,u} domains records)

abbrev Attempts (Γ : Context.{u}) (op : signature.lower.Operation) :=
  Slot op → Option (Synthesized Γ)

def checkedInput {Γ : Context.{u}} {op : signature.lower.Operation}
    (children : Attempts Γ op) (slot : Slot op) : Option (SlotValue Y op slot) :=
  (children slot).bind ((environment.host Γ).read)

/-- The certificate concerns the recursive readings of this very source
    node. The proof fields do not ask for a decision over its entire arity. -/
structure NodeCertificate {Γ : Context.{u}} {op : signature.lower.Operation}
    (children : Attempts Γ op) : Type where
  each : ∀ slot, (checkedInput environment children slot).isSome
  guards : ConstructorOperands.Kernel.GeneratedDomain domains records op
    (InfinitaryOperands.Pointwise.collect (checkedInput environment children) each)

namespace NodeCertificate

variable {environment} {Γ : Context.{u}} {op : signature.lower.Operation} {children : Attempts Γ op}
  (cert : NodeCertificate environment children)

def inputs : Inputs Y op :=
  InfinitaryOperands.Pointwise.collect (checkedInput environment children) cert.each

theorem typed (slot : Slot op) :
    ∃ child, children slot = some child ∧ (environment.host Γ).operand child (cert.inputs slot) :=
  let ⟨child, resolved, read⟩ := Option.bind_eq_some_iff.mp (Option.some_get (cert.each slot)).symm
  ⟨child, resolved, ((environment.host Γ).read_exact _ _).mp read⟩

theorem domain (full : LedgerIteration.FullTarget records (domains.templates C)) : (domains.context op).Valid records cert.inputs :=
  (ConstructorOperands.Kernel.generated_domain_iff domains records full op cert.inputs).mp cert.guards

def row (full : LedgerIteration.FullTarget records (domains.templates C)) : {actual : records.Row op // ∀ slot, records.input actual slot = cert.inputs slot} :=
  (environment.host Γ).row op cert.inputs (cert.domain full)

def result (full : LedgerIteration.FullTarget records (domains.templates C)) : Synthesized Γ :=
  (environment.result Γ op).read (records.output (cert.row full).val)

theorem evaluates (full : LedgerIteration.FullTarget records (domains.templates C)) {scope : DemandScope.{m,m,m} J} (env : scope.Env Y)
    (entries : ∀ slot : Slot op, Signature.Code signature.lower scope
      ((signature.lower.head op).inputs.scope.sort slot) ((signature.lower.head op).inputs.scope.cube slot))
    (evaluated : ∀ slot, DemandTerm.Eval records env ((entries slot).lower C) (cert.inputs slot)) :
    DemandTerm.Eval records env ((Signature.Code.apply op entries).lower C) (records.output (cert.row full).val) :=
  .call (fun slot => (entries slot).lower C) (cert.row full).val
    (fun slot => ((cert.row full).property slot).symm ▸ evaluated slot)

end NodeCertificate

theorem certificate_iff (full : LedgerIteration.FullTarget records (domains.templates C)) {Γ : Context.{u}} {op : signature.lower.Operation} (children : Attempts Γ op) :
    Nonempty (NodeCertificate environment children) ↔
      ∃ values : Inputs Y op,
        (∀ slot, ∃ child, children slot = some child ∧ (environment.host Γ).operand child (values slot)) ∧
          (domains.context op).Valid records values := by
  constructor
  · rintro ⟨cert⟩
    exact ⟨cert.inputs, cert.typed, cert.domain full⟩
  · rintro ⟨values, typed, domain⟩
    have reads : ∀ slot, checkedInput environment children slot = some (values slot) := fun slot => by
      obtain ⟨child, read, operand⟩ := typed slot
      exact Option.bind_eq_some_iff.mpr ⟨child, read, ((environment.host Γ).read_exact _ _).mpr operand⟩
    let each := fun slot => Option.isSome_of_eq_some (reads slot)
    have eq := (InfinitaryOperands.Pointwise.collect_iff _ each values).mpr reads
    exact ⟨⟨each, eq.symm ▸ (ConstructorOperands.Kernel.generated_domain_iff domains records full op values).mpr domain⟩⟩

/-- A supplier may verify an externally prepared proof, or decline a
    request. Its signature imposes neither completeness nor a decision
    on arbitrary function spaces. -/
structure Supplier where
  node : ∀ (Γ : Context.{u}) (_locals : List (Synthesized Γ)) (head : Nat) (external : List Nat)
    (resolved : Resolved registry head external)
    (_source : Slot resolved.val → Raw registry)
    (children : Attempts Γ resolved.val), Option (NodeCertificate environment children)

abbrev Motivation (Γ : Context.{u}) := (binder : Binder Γ) → Option (Synthesized binder.scope)

def checkJ {Γ : Context.{u}} (start : Synthesized Γ) (motives : Motivation Γ)
    (method endpoint proof : Option (Synthesized Γ)) : Option (Synthesized Γ) := do
  let scope ← Binding.binderView start
  let .code body ← motives scope.val | none
  let methodValue ← method
  let ⟨prepared, body, method⟩ ← Binding.motive environment.localCompiler.identity scope.val body methodValue
  let endValue ← endpoint
  let proofValue ← proof
  Binding.eliminate environment.localCompiler.identity start scope.val scope.property prepared body method endValue proofValue

def checkJBeta {Γ : Context.{u}} (start : Synthesized Γ) (motives : Motivation Γ)
    (method : Option (Synthesized Γ)) : Option (Synthesized Γ) := do
  let scope ← Binding.fromPoint start
  let .code body ← motives scope | none
  let methodValue ← method
  let ⟨prepared, body, method⟩ ← Binding.motive environment.localCompiler.identity scope body methodValue
  return Binding.beta prepared body method

namespace Raw

/-- The recursion traverses the supplied branch as a genuine family, and
    motive children run in the actual based context. The supplier sees the
    recursive readings without requiring these to be enumerated. -/
def elaborate (full : LedgerIteration.FullTarget records (domains.templates C)) (supplier : Supplier registry environment) :
    ∀ (Γ : Context.{u}) (_locals : List (Synthesized Γ)), Raw registry → Option (Synthesized Γ)
  | Γ, locals, .surface term => SignatureUnifiedSurface.Raw.elaborateWith environment.localCompiler Γ locals term
  | Γ, locals, .letE value body => do
    let bound ← elaborate full supplier Γ locals value
    elaborate full supplier Γ (bound :: locals) body
  | Γ, locals, .call head external operands =>
    (registry.check head external).bind fun resolved =>
      let source := operands resolved
      let children := fun slot => elaborate full supplier Γ locals (source slot)
      (supplier.node Γ locals head external resolved source children).map (fun cert => cert.result full)
  | Γ, locals, .j point motive method endpoint proof => do
    let start ← elaborate full supplier Γ locals point
    checkJ environment start
      (fun scope => elaborate full supplier scope.scope (SignatureLexical.extend scope locals) motive)
      (elaborate full supplier Γ locals method) (elaborate full supplier Γ locals endpoint) (elaborate full supplier Γ locals proof)
  | Γ, locals, .jBeta point motive method => do
    let start ← elaborate full supplier Γ locals point
    checkJBeta environment start
      (fun scope => elaborate full supplier scope.scope (SignatureLexical.extend scope locals) motive)
      (elaborate full supplier Γ locals method)

end Raw

/-- A successful derivation witnesses every recursive operand, the entire
    generated domain of each call, and the typed motive and method of J. -/
inductive Derives (full : LedgerIteration.FullTarget records (domains.templates C)) :
    ∀ (Γ : Context.{u}), List (Synthesized Γ) → Raw registry → Synthesized Γ → Prop where
  | surface {Γ locals source value}
      (read : SignatureUnifiedSurface.Raw.elaborateWith environment.localCompiler Γ locals source = some value) :
      Derives full Γ locals (.surface source) value
  | letE {Γ locals source body value output}
      (bound : Derives full Γ locals source value)
      (inside : Derives full Γ (value :: locals) body output) :
      Derives full Γ locals (.letE source body) output
  | call {Γ locals head external operands}
      (resolved : Resolved registry head external)
      (attempts : Attempts Γ resolved.val)
      (cert : NodeCertificate environment attempts)
      (premises : ∀ slot value, attempts slot = some value →
        Derives full Γ locals (operands resolved slot) value) :
      Derives full Γ locals (.call head external operands) (cert.result full)
  | j {Γ locals point motive method endpoint proof output}
      {start : Synthesized Γ} {scope : Binder Γ}
      (formed : Binding.fromPoint start = some scope)
      {body : Term scope.scope russellUniverse.{u}} {methodValue endValue proofValue : Synthesized Γ}
      (prepared : MotiveJudgement scope) (bodyExpr : Expr prepared.code) (methodExpr : Expr prepared.method)
      (startTyped : Derives full Γ locals point start)
      (bodyTyped : Derives full scope.scope (SignatureLexical.extend scope locals) motive (.code body))
      (methodTyped : Derives full Γ locals method methodValue)
      (endTyped : Derives full Γ locals endpoint endValue)
      (proofTyped : Derives full Γ locals proof proofValue)
      (ready : Binding.motive environment.localCompiler.identity scope body methodValue = some ⟨prepared, bodyExpr, methodExpr⟩)
      (applied : Binding.eliminate environment.localCompiler.identity start scope formed
        prepared bodyExpr methodExpr endValue proofValue = some output) :
      Derives full Γ locals (.j point motive method endpoint proof) output
  | jBeta {Γ locals point motive method}
      {start : Synthesized Γ} {scope : Binder Γ}
      (formed : Binding.fromPoint start = some scope)
      {body : Term scope.scope russellUniverse.{u}} {methodValue : Synthesized Γ}
      (prepared : MotiveJudgement scope) (bodyExpr : Expr prepared.code) (methodExpr : Expr prepared.method)
      (startTyped : Derives full Γ locals point start)
      (bodyTyped : Derives full scope.scope (SignatureLexical.extend scope locals) motive (.code body))
      (methodTyped : Derives full Γ locals method methodValue)
      (ready : Binding.motive environment.localCompiler.identity scope body methodValue = some ⟨prepared, bodyExpr, methodExpr⟩) :
      Derives full Γ locals (.jBeta point motive method) (Binding.beta prepared bodyExpr methodExpr)

namespace Raw

variable (full : LedgerIteration.FullTarget records (domains.templates C)) (supplier : Supplier registry environment)

/-- Success always gives a derivation of the actual output, including
    both branches of the mixed lexical and infinitary grammar. -/
theorem sound : ∀ (Γ : Context.{u}) (_locals : List (Synthesized Γ)) (source : Raw registry) {result},
    elaborate registry environment full supplier Γ _locals source = some result →
    Derives registry environment full Γ _locals source result
  | Γ, locals, .surface source, _, read => .surface read
  | Γ, locals, .letE value body, output, read => by
    rw [elaborate] at read
    obtain ⟨bound, valueRead, bodyRead⟩ := Option.bind_eq_some_iff.mp read
    exact .letE (sound Γ locals value valueRead) (sound Γ (bound :: locals) body bodyRead)
  | Γ, locals, .call head external operands, _, read => by
    rw [elaborate] at read
    obtain ⟨resolved, _, applied⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨cert, _, rfl⟩ := Option.map_eq_some_iff.mp applied
    exact .call resolved _ cert (fun slot _ read => sound Γ locals (operands resolved slot) read)
  | Γ, locals, .j point motive method endpoint proof, output, read => by
    rw [elaborate] at read
    obtain ⟨start, startRead, rest⟩ := Option.bind_eq_some_iff.mp read
    unfold checkJ at rest
    obtain ⟨⟨scope, formed⟩, _, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨motived, motiveRead, rest⟩ := Option.bind_eq_some_iff.mp rest
    cases motived with
    | member _ _ => cases rest
    | codePath _ _ => cases rest
    | code body =>
      obtain ⟨methodValue, methodRead, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨⟨prepared, bodyExpr, methodExpr⟩, ready, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨endValue, endRead, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨proofValue, proofRead, checked⟩ := Option.bind_eq_some_iff.mp rest
      exact .j formed prepared bodyExpr methodExpr (sound Γ locals point startRead)
        (sound scope.scope (SignatureLexical.extend scope locals) motive motiveRead)
        (sound Γ locals method methodRead) (sound Γ locals endpoint endRead)
        (sound Γ locals proof proofRead) ready checked
  | Γ, locals, .jBeta point motive method, output, read => by
    rw [elaborate] at read
    obtain ⟨start, startRead, rest⟩ := Option.bind_eq_some_iff.mp read
    unfold checkJBeta at rest
    obtain ⟨scope, formed, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨motived, motiveRead, rest⟩ := Option.bind_eq_some_iff.mp rest
    cases motived with
    | member _ _ => cases rest
    | codePath _ _ => cases rest
    | code body =>
      obtain ⟨methodValue, methodRead, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨⟨prepared, bodyExpr, methodExpr⟩, ready, finished⟩ := Option.bind_eq_some_iff.mp rest
      have computed : Binding.beta prepared bodyExpr methodExpr = output := Option.some.inj finished
      cases computed
      exact .jBeta formed prepared bodyExpr methodExpr (sound Γ locals point startRead)
        (sound scope.scope (SignatureLexical.extend scope locals) motive motiveRead)
        (sound Γ locals method methodRead) ready

theorem call_succeeds (Γ : Context.{u}) (locals : List (Synthesized Γ)) (head : Nat) (external : List Nat)
    (operands : ∀ resolved : Resolved registry head external, Slot resolved.val → Raw registry) :
    (∃ value, elaborate registry environment full supplier Γ locals (.call head external operands) = some value) ↔
      ∃ resolved : Resolved registry head external, registry.check head external = some resolved ∧
        ∃ cert, supplier.node Γ locals head external resolved (operands resolved)
          (fun slot => elaborate registry environment full supplier Γ locals (operands resolved slot)) = some cert := by
  rw [elaborate]
  constructor
  · rintro ⟨value, checked⟩
    obtain ⟨resolved, found, applied⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨cert, supplied, _⟩ := Option.map_eq_some_iff.mp applied
    exact ⟨resolved, found, cert, supplied⟩
  · rintro ⟨resolved, found, cert, supplied⟩
    exact ⟨cert.result full, Option.bind_eq_some_iff.mpr
      ⟨resolved, found, Option.map_eq_some_iff.mpr ⟨cert, supplied, rfl⟩⟩⟩

end Raw

namespace Derives

variable (full : LedgerIteration.FullTarget records (domains.templates C))

/-- The nested call judgement is exact for recursively typed children,
    all dependent fibres, and the output of a row on those very inputs. -/
theorem call_iff {Γ : Context.{u}} {locals : List (Synthesized Γ)} {head : Nat} {external : List Nat}
    {operands : ∀ resolved : Resolved registry head external, Slot resolved.val → Raw registry}
    {result : Synthesized Γ} :
    Derives registry environment full Γ locals (.call head external operands) result ↔
    ∃ resolved : Resolved registry head external, ∃ children : Slot resolved.val → Synthesized Γ,
      ∃ inputs : Inputs Y resolved.val,
        (∀ slot, Derives registry environment full Γ locals (operands resolved slot) (children slot) ∧
          (environment.host Γ).operand (children slot) (inputs slot)) ∧
        (domains.context resolved.val).Valid records inputs ∧
        ∃ row : records.Row resolved.val, (∀ slot, records.input row slot = inputs slot) ∧
          result = (environment.result Γ resolved.val).read (records.output row) := by
  constructor
  · intro checked
    cases checked with
    | call resolved attempts cert premises =>
      have available (slot : Slot resolved.val) : (attempts slot).isSome := by
        obtain ⟨_, found, _⟩ := cert.typed slot
        exact Option.isSome_of_eq_some found
      let children := InfinitaryOperands.Pointwise.collect attempts available
      have read (slot : Slot resolved.val) : attempts slot = some (children slot) :=
        (Option.some_get (available slot)).symm
      refine ⟨resolved, children, cert.inputs, fun slot => ?_, cert.domain full,
        (cert.row full).val, (cert.row full).property, rfl⟩
      obtain ⟨other, found, typed⟩ := cert.typed slot
      have agrees := Option.some.inj (found.symm.trans (read slot))
      exact ⟨premises _ _ (read slot), agrees ▸ typed⟩
  · rintro ⟨resolved, children, inputs, actual, valid, row, rowInputs, resultEq⟩
    let attempts : Attempts Γ resolved.val := fun slot => some (children slot)
    have read (slot : Slot resolved.val) : checkedInput environment attempts slot = some (inputs slot) :=
      ((environment.host Γ).read_exact _ _).mpr (actual slot).2
    let each := fun slot => Option.isSome_of_eq_some (read slot)
    have same := (InfinitaryOperands.Pointwise.collect_iff _ each inputs).mpr read
    let cert : NodeCertificate environment attempts :=
      ⟨each, same.symm ▸ (ConstructorOperands.Kernel.generated_domain_iff domains records full _ _).mpr valid⟩
    have rowEq := full.functional (cert.row full).val row
      (fun slot => ((cert.row full).property slot).trans ((congrFun same slot).trans (rowInputs slot).symm))
    rw [resultEq, ← rowEq]
    exact .call resolved attempts cert (fun slot _ selected => Option.some.inj selected ▸ (actual slot).1)

end Derives

/-- Typed data can be composed directly when its certificate is already
    supplied, independently of an optional certificate search procedure. -/
structure Certified (full : LedgerIteration.FullTarget records (domains.templates C))
    (Γ : Context.{u}) (locals : List (Synthesized Γ)) (source : Raw registry) where
  value : Synthesized Γ
  derives : Derives registry environment full Γ locals source value

namespace Certified

variable (full : LedgerIteration.FullTarget records (domains.templates C))
  {Γ : Context.{u}} {locals : List (Synthesized Γ)}

def surface {source : SignatureUnifiedSurface.Raw} {value : Synthesized Γ}
    (read : SignatureUnifiedSurface.Raw.elaborateWith environment.localCompiler Γ locals source = some value) :
    Certified registry environment full Γ locals (.surface source) :=
  ⟨value, .surface read⟩

def letE {source body : Raw registry}
    (value : Certified registry environment full Γ locals source)
    (inside : Certified registry environment full Γ (value.value :: locals) body) :
    Certified registry environment full Γ locals (.letE source body) :=
  ⟨inside.value, .letE value.derives inside.derives⟩

def call {head : Nat} {external : List Nat}
    {operands : ∀ resolved : Resolved registry head external, Slot resolved.val → Raw registry}
    (resolved : Resolved registry head external)
    (children : ∀ slot, Certified registry environment full Γ locals (operands resolved slot))
    (cert : NodeCertificate environment (fun slot => some (children slot).value)) :
    Certified registry environment full Γ locals (.call head external operands) :=
  ⟨cert.result full, .call resolved _ cert (fun slot _ read => Option.some.inj read ▸ (children slot).derives)⟩

end Certified

end NatCubical.Glue.Sections.SignatureNestedInfinitary

namespace NatCubical.Glue.Sections.SignatureNestedInfinitary.Examples

open PrincipalMatching PrincipalMatching.DecodedConstructors
open InfinitaryOperands (Slot Inputs)
open SignatureIdentityCompiler SignatureSurface SignatureUnifiedSurface
open ConstructorIdentityIntegration

private def signature : InterleavedSignature UnboundedProfile.sorts where
  Constructor := Unit
  declare _ := .smallProduct Nat (fun _ => ()) (fun _ => 0) (.result () 0)

private def registry : HeadResolution.Registry signature where
  constructors :=
    { read := fun name => if name = 0 then some () else none
      denotes := fun name _ => name = 0
      exact_read := by intro name value; cases value; simp }
  binders _ := .smallProduct .result

private def domains : Signature.Domains signature.lower where
  context _ := .extend .empty (fun _ => none)

private def diagram : Diagram UnboundedProfile.sorts where
  carrier _ := PresheafNat.naturals
  arrow _ := Map.identityMap _
  identity _ := rfl
  compose _ _ _ := rfl

private def index (op : signature.lower.Operation) (n : Nat) : Slot op := .inr n

private def records : DemandInterpretation (signature.lower.profile UnboundedProfile.chain) diagram where
  Row op := Inputs diagram op
  input row slot := row slot
  output {op} row := Nat.succ (row (index op 4096))

private theorem full : LedgerIteration.FullTarget records (domains.templates UnboundedProfile.chain) where
  functional _ _ same := congrArg Nat.succ (same (index _ 4096))
  eligible values _ := ⟨values, fun _ => rfl⟩
  reverse _ impossible := by
    rcases impossible with unused | ⟨_, absent⟩
    · exact PEmpty.elim unused
    · cases absent

private def identity : SignatureSurface.Host.{0} where
  lookup _ _ := none
  names _ _ _ := False
  lookup_exact _ _ _ := by simp
  converts _ _ := False
  decide _ _ := .isFalse id
  sound absent := False.elim absent

private def readToken {Γ : Context.{0}} : Synthesized Γ → Option Nat
  | .code _ => some 7
  | .member _ _ => some 8
  | .codePath _ _ => none

private def parameter (Γ : Context.{0}) : Map Γ (representable 0) where
  apply _ := Quot.mk _ Fin.elim0
  natural _ _ := Quot.sound fun i => i.elim0

private def environment : InfinitaryEnvironment.{0,0} domains records where
  localCompiler := ⟨identity, fun _ _ => none⟩
  host _ :=
    { read := readToken
      operand := fun term value => readToken term = some value
      read_exact := fun _ _ => Iff.rfl
      row := fun _ values _ => ⟨values, fun _ => rfl⟩ }
  result Γ _ := .member (parameter Γ) PresheafNat.fibrantNat
    ⟨fun value => ⟨(), value⟩, fun _ _ => rfl⟩

private def resolved : Resolved registry 0 [] := ⟨⟨(), PUnit.unit⟩, ⟨rfl, rfl⟩⟩
private def context : Context.{0} := russellUniverse.{0}

private def seed : Synthesized context :=
  .code (Term.named (MemberInput.typeCode PresheafNat.fibrantNat context))

private def lexical : Nat → Raw registry
  | 0 => .surface (.localVar 0)
  | n+1 => .letE (.surface (.localVar 0)) (lexical n)

private def lexicalCert (token : Synthesized context) (locals : List (Synthesized context)) :
    (n : Nat) → Certified registry environment full context (token :: locals) (lexical n)
  | 0 => Certified.surface registry environment full rfl
  | n+1 => Certified.letE registry environment full
    (Certified.surface registry environment full (value := token) rfl)
    (lexicalCert token (token :: locals) n)

private theorem lexicalValue (token : Synthesized context) (locals : List (Synthesized context)) :
    ∀ n, (lexicalCert token locals n).value = token
  | 0 => rfl
  | n+1 => lexicalValue token (token :: locals) n

private def inner (n : Nat) : Raw registry :=
  .call 0 [] fun _ _ => lexical n

private theorem guardFree {op : signature.lower.Operation} (values : Inputs diagram op) :
    ConstructorOperands.Kernel.GeneratedDomain domains records op values := by
  intro guard
  rcases guard with unused | ⟨_, absent⟩
  · exact PEmpty.elim unused
  · cases absent

private def innerCert (n : Nat) : Certified registry environment full context [seed] (inner n) :=
  Certified.call registry environment full resolved (fun _ => lexicalCert seed [] n)
    { each := fun _ => by
        change (readToken (lexicalCert seed [] n).value).isSome
        rw [lexicalValue]
        rfl
      guards := guardFree _ }

private def children (operation : Resolved registry 0 []) (slot : Slot operation.val) : Raw registry :=
  Sum.elim PEmpty.elim inner slot

private def nested : Raw registry := .call 0 [] children

private def childrenCert : ∀ slot, Certified registry environment full context [seed] (children resolved slot)
  | .inl impossible => PEmpty.elim impossible
  | .inr n => innerCert n

private def nestedCert : Certified registry environment full context [seed] nested :=
  Certified.call registry environment full resolved childrenCert
    { each := fun
        | .inl impossible => PEmpty.elim impossible
        | .inr _ => rfl
      guards := guardFree _ }

/-- The selected outer slot reads a nested operation whose own children
    elaborate through lexical bindings. The outer row returns nine. -/
theorem nested_computes : nestedCert.value =
    (environment.result context resolved.val).read (9 : Nat) := rfl

/-- The successful derivation validates the infinite child family,
    whose lexical nesting depths vary with the natural-number index. -/
theorem nested_derives :
    Derives registry environment full context [seed] nested
      ((environment.result context resolved.val).read (9 : Nat)) :=
  nested_computes ▸ nestedCert.derives

theorem direct_computes : (innerCert 0).value =
    (environment.result context resolved.val).read (8 : Nat) := rfl

end NatCubical.Glue.Sections.SignatureNestedInfinitary.Examples
