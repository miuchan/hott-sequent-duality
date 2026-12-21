import CubicalSignatureInfinitaryProductSurface

namespace NatCubical.Glue.Sections.SignatureCompleteTerms

open PrincipalMatching PrincipalMatching.DecodedConstructors
open InfinitaryOperands (Slot Inputs)
open SignatureIdentityCompiler SignatureSurface
open SignatureUnifiedSurface (InfinitaryEnvironment)
open SignatureNestedInfinitary (Resolved Attempts NodeCertificate)
open PrincipalMatching.DecodedConstructors.ConstructorOperands

universe m u

/-- The lexical environment may contain large functions alongside the
ordinary codes, elements and paths used by the existing checked rules. -/
structure Adapter (Value : Context.{u} → Type (u+2)) where
  reflect : ∀ {Γ}, Synthesized Γ → Value Γ
  eraseCore : ∀ {Γ}, Value Γ → Option (Synthesized Γ)
  weaken : ∀ {Γ Δ}, Map Δ Γ → Value Γ → Value Δ
  positiveApply : ∀ {Γ}, Value Γ → Value Γ → Option (Value Γ)
  externalLargeApply : ∀ {Γ}, Value Γ → Nat → Option (Value Γ)

namespace Adapter

variable {Value : Context.{u} → Type (u+2)} (adapter : Adapter Value)

/-- The motive introduces its proof and endpoint at the first two
positions and weakens every existing local along the actual projection. -/
def extendBinder {Γ : Context.{u}} (binder : Binder Γ) (locals : List (Value Γ)) : List (Value binder.scope) :=
  adapter.reflect (SignatureLexical.bound binder).1 ::
    adapter.reflect (SignatureLexical.bound binder).2 :: locals.map (adapter.weaken binder.forget)

theorem prior_in_binder {Γ : Context.{u}} (binder : Binder Γ) (locals : List (Value Γ)) (index : Nat) :
    (adapter.extendBinder binder locals)[index + 2]? = locals[index]?.map (adapter.weaken binder.forget) := by
  simp [extendBinder]

end Adapter

variable {J : SortCategory.{m,m}} {signature : InterleavedSignature J}
  (registry : HeadResolution.Registry signature)

inductive Raw where
  | global (name : Nat)
  | localVar (index : Nat)
  | finiteCall (head : Nat) (external : List Nat) (count : Nat) (operands : Fin count → Raw)
  | letE (value body : Raw)
  | call (head : Nat) (external : List Nat)
      (operands : ∀ resolved : Resolved registry head external, Slot resolved.val → Raw)
  | memberIdentity (first next : Raw)
  | refl (point : Raw)
  | j (point motive method endpoint proof : Raw)
  | jBeta (point motive method : Raw)
  | externalProduct (domain : Nat) (body : Raw)
  | externalApply (function : Raw) (argument : Nat)
  | positiveApply (function argument : Raw)
  | externalLargeApply (function : Raw) (argument : Nat)

variable {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  {records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  (environment : InfinitaryEnvironment.{m,u} domains records)
  {Value : Context.{u} → Type (u+2)}

structure Supplier (Value : Context.{u} → Type (u+2)) where
  node : ∀ (Γ : Context.{u}) (_locals : List (Value Γ)) (head : Nat) (labels : List Nat)
      (resolved : Resolved registry head labels) (_source : Slot resolved.val → Raw registry)
      (children : Attempts Γ resolved.val), Option (NodeCertificate environment children)

namespace Supplier

def Complete (supplier : Supplier registry environment Value) : Prop :=
  ∀ Γ locals head labels resolved source children,
    Nonempty (NodeCertificate environment children) →
    (supplier.node Γ locals head labels resolved source children).isSome

noncomputable def classical : Supplier registry environment Value where
  node := fun _ _ _ _ _ _ children => by
    classical
    exact if available : Nonempty (NodeCertificate environment children) then
      some (Classical.choice available) else none

theorem classical_complete : (classical (Value := Value) registry environment).Complete := by
  intro Γ locals head labels resolved source children available
  simp only [classical, dite_eq_left available]
  rfl

end Supplier

/-- Read the result of an already certified constructor call. The
reader acts on the selected certificate, so it cannot supply a result
when the operands or dependent guards fail. -/
abbrev OutputReader (environment : InfinitaryEnvironment.{m,u} domains records)
    (Value : Context.{u} → Type (u+2)) :=
  ∀ {Γ : Context.{u}} {op : signature.lower.Operation} {children : Attempts Γ op},
    NodeCertificate environment children → Option (Value Γ)

variable (external : SignatureExternalProducts.Host.{u})

/-- Every recursive position uses the same output reader, including the
actual opened motive and external argument contexts. -/
def elaborateWithOutput (full : LedgerIteration.FullTarget records (domains.templates C))
    (supplier : Supplier registry environment Value) (adapter : Adapter Value) (output : OutputReader environment Value) :
    ∀ Γ : Context.{u}, List (Value Γ) → Raw registry → Option (Value Γ)
  | Γ, _, .global name => (environment.localCompiler.identity.lookup Γ name).map adapter.reflect
  | _, locals, .localVar index => locals[index]?
  | Γ, locals, .finiteCall head labels count operands => do
    let arguments ← Finite.tables count (fun slot => (elaborateWithOutput full supplier adapter output Γ locals (operands slot)).bind adapter.eraseCore)
    (environment.localCompiler.constructor Γ ⟨head, labels, count, arguments⟩).map adapter.reflect
  | Γ, locals, .letE value body => do
    let read ← elaborateWithOutput full supplier adapter output Γ locals value
    elaborateWithOutput full supplier adapter output Γ (read :: locals) body
  | Γ, locals, .call head labels operands =>
    (registry.check head labels).bind fun resolved =>
      let written := operands resolved
      let children := fun slot => (elaborateWithOutput full supplier adapter output Γ locals (written slot)).bind adapter.eraseCore
      (supplier.node Γ locals head labels resolved written children).bind output
  | Γ, locals, .memberIdentity first next => do
    let left ← (elaborateWithOutput full supplier adapter output Γ locals first).bind adapter.eraseCore
    let right ← (elaborateWithOutput full supplier adapter output Γ locals next).bind adapter.eraseCore
    let code ← Binding.ordinaryIdentity environment.localCompiler.identity left right
    return adapter.reflect (.code code)
  | Γ, locals, .refl point => do
    let entry ← (elaborateWithOutput full supplier adapter output Γ locals point).bind adapter.eraseCore
    (Binding.reflectReflexivity entry).map adapter.reflect
  | Γ, locals, .j point motive method endpoint proof => do
    let start ← (elaborateWithOutput full supplier adapter output Γ locals point).bind adapter.eraseCore
    (SignatureNestedInfinitary.checkJ environment start
      (fun scope => (elaborateWithOutput full supplier adapter output scope.scope (adapter.extendBinder scope locals) motive).bind adapter.eraseCore)
      ((elaborateWithOutput full supplier adapter output Γ locals method).bind adapter.eraseCore)
      ((elaborateWithOutput full supplier adapter output Γ locals endpoint).bind adapter.eraseCore)
      ((elaborateWithOutput full supplier adapter output Γ locals proof).bind adapter.eraseCore)).map adapter.reflect
  | Γ, locals, .jBeta point motive method => do
    let start ← (elaborateWithOutput full supplier adapter output Γ locals point).bind adapter.eraseCore
    (SignatureNestedInfinitary.checkJBeta environment start
      (fun scope => (elaborateWithOutput full supplier adapter output scope.scope (adapter.extendBinder scope locals) motive).bind adapter.eraseCore)
      ((elaborateWithOutput full supplier adapter output Γ locals method).bind adapter.eraseCore)).map adapter.reflect
  | Γ, locals, .externalProduct token body =>
    match external.domain Γ token with
    | none => none
    | some domain => do
      let .code codomain ← (elaborateWithOutput full supplier adapter output domain.family.total
        (locals.map (adapter.weaken domain.family.projection)) body).bind adapter.eraseCore | none
      return adapter.reflect (.code (SignatureExternalProducts.Product.form ⟨domain, codomain⟩))
  | Γ, locals, .externalApply function token => do
    let .member code value ← (elaborateWithOutput full supplier adapter output Γ locals function).bind adapter.eraseCore | none
    let head ← external.product Γ code
    let argument ← external.argument Γ head.product.domain token
    return adapter.reflect (head.apply value argument)
  | Γ, locals, .positiveApply function argument => do
    let fn ← elaborateWithOutput full supplier adapter output Γ locals function
    let arg ← elaborateWithOutput full supplier adapter output Γ locals argument
    adapter.positiveApply fn arg
  | Γ, locals, .externalLargeApply function token => do
    let fn ← elaborateWithOutput full supplier adapter output Γ locals function
    adapter.externalLargeApply fn token

variable (full : LedgerIteration.FullTarget records (domains.templates C))
  (supplier : Supplier registry environment Value) (adapter : Adapter Value)

/-- The original output reader names the selected model row at its
ordinary chosen result interpretation. -/
def ordinaryOutput : OutputReader environment Value :=
  fun cert => some (adapter.reflect (cert.result full))

/-- The ordinary lexical checker is the specialization of the shared
recursive evaluator to its original output reader. -/
def elaborate : ∀ Γ : Context.{u}, List (Value Γ) → Raw registry → Option (Value Γ) :=
  elaborateWithOutput registry environment external full supplier adapter (ordinaryOutput environment full adapter)

theorem elaborateWithOutput_ordinary (Γ : Context.{u}) (locals : List (Value Γ)) (source : Raw registry) :
    elaborateWithOutput registry environment external full supplier adapter (ordinaryOutput environment full adapter) Γ locals source =
      elaborate registry environment external full supplier adapter Γ locals source := rfl

section OrdinaryEquations

variable (Γ : Context.{u}) (locals : List (Value Γ))

local notation "read" => elaborate registry environment external full supplier adapter
local notation "here" => read Γ locals

theorem elaborate_global (name : Nat) :
    here (.global name) = (environment.localCompiler.identity.lookup Γ name).map adapter.reflect := rfl

theorem elaborate_local (index : Nat) :
    here (.localVar index) = locals[index]? := rfl

theorem elaborate_finiteCall (head : Nat) (labels : List Nat) (count : Nat) (operands : Fin count → Raw registry) :
    here (.finiteCall head labels count operands) = (do
      let arguments ← Finite.tables count (fun slot => (here (operands slot)).bind adapter.eraseCore)
      (environment.localCompiler.constructor Γ ⟨head, labels, count, arguments⟩).map adapter.reflect) := rfl

theorem elaborate_let (value body : Raw registry) :
    here (.letE value body) = (do
      let bound ← here value
      read Γ (bound :: locals) body) := rfl

theorem elaborate_call (head : Nat) (labels : List Nat)
    (operands : ∀ resolved : Resolved registry head labels, Slot resolved.val → Raw registry) :
    here (.call head labels operands) =
      (registry.check head labels).bind fun resolved =>
        let written := operands resolved
        let children := fun slot => (here (written slot)).bind adapter.eraseCore
        (supplier.node Γ locals head labels resolved written children).map (fun cert => adapter.reflect (cert.result full)) := by
  rw [elaborate, elaborateWithOutput]
  apply congrArg ((registry.check head labels).bind)
  funext resolved
  let selected := supplier.node Γ locals head labels resolved (operands resolved)
    (fun slot => (here (operands resolved slot)).bind adapter.eraseCore)
  change selected.bind (fun cert => some (adapter.reflect (cert.result full))) =
    selected.map (fun cert => adapter.reflect (cert.result full))
  cases selected <;> rfl

theorem elaborate_identity (first next : Raw registry) :
    here (.memberIdentity first next) = (do
      let left ← (here first).bind adapter.eraseCore
      let right ← (here next).bind adapter.eraseCore
      let code ← Binding.ordinaryIdentity environment.localCompiler.identity left right
      return adapter.reflect (.code code)) := rfl

theorem elaborate_refl (point : Raw registry) :
    here (.refl point) = (do
      let entry ← (here point).bind adapter.eraseCore
      (Binding.reflectReflexivity entry).map adapter.reflect) := rfl

theorem elaborate_j (point motive method endpoint proof : Raw registry) :
    here (.j point motive method endpoint proof) = (do
      let start ← (here point).bind adapter.eraseCore
      (SignatureNestedInfinitary.checkJ environment start
        (fun opened => (read opened.scope (adapter.extendBinder opened locals) motive).bind adapter.eraseCore)
        ((here method).bind adapter.eraseCore) ((here endpoint).bind adapter.eraseCore)
        ((here proof).bind adapter.eraseCore)).map adapter.reflect) := rfl

theorem elaborate_beta (point motive method : Raw registry) :
    here (.jBeta point motive method) = (do
      let start ← (here point).bind adapter.eraseCore
      (SignatureNestedInfinitary.checkJBeta environment start
        (fun opened => (read opened.scope (adapter.extendBinder opened locals) motive).bind adapter.eraseCore)
        ((here method).bind adapter.eraseCore)).map adapter.reflect) := rfl

theorem elaborate_product (token : Nat) (body : Raw registry) :
    here (.externalProduct token body) =
      match external.domain Γ token with
      | none => none
      | some domain => do
        let .code codomain ← (read domain.family.total
          (locals.map (adapter.weaken domain.family.projection)) body).bind adapter.eraseCore | none
        return adapter.reflect (.code (SignatureExternalProducts.Product.form ⟨domain, codomain⟩)) := rfl

theorem elaborate_apply (function : Raw registry) (token : Nat) :
    here (.externalApply function token) = (do
      let .member code value ← (here function).bind adapter.eraseCore | none
      let head ← external.product Γ code
      let argument ← external.argument Γ head.product.domain token
      return adapter.reflect (head.apply value argument)) := rfl

theorem elaborate_positive (function argument : Raw registry) :
    here (.positiveApply function argument) = (do
      let fn ← here function
      let arg ← here argument
      adapter.positiveApply fn arg) := rfl

theorem elaborate_large (function : Raw registry) (token : Nat) :
    here (.externalLargeApply function token) = (do
      let fn ← here function
      adapter.externalLargeApply fn token) := rfl

end OrdinaryEquations

section Exact

variable {Γ : Context.{u}} {locals : List (Value Γ)}

local notation "check" => elaborate registry environment external full supplier adapter Γ locals

theorem local_exact (index : Nat) : check (.localVar index) = locals[index]? := rfl

theorem positive_apply_iff (function argument : Raw registry) (result : Value Γ) :
    check (.positiveApply function argument) = some result ↔
      ∃ fn arg, check function = some fn ∧ check argument = some arg ∧ adapter.positiveApply fn arg = some result := by
  simp only [elaborate_positive, Option.bind_eq_bind, Option.bind_eq_some_iff]
  exact ⟨fun ⟨fn, fnAt, arg, argAt, applied⟩ => ⟨fn, arg, fnAt, argAt, applied⟩,
    fun ⟨fn, arg, fnAt, argAt, applied⟩ => ⟨fn, fnAt, arg, argAt, applied⟩⟩

theorem external_large_apply_iff (function : Raw registry) (token : Nat) (result : Value Γ) :
    check (.externalLargeApply function token) = some result ↔
      ∃ fn, check function = some fn ∧ adapter.externalLargeApply fn token = some result := by
  simp only [elaborate_large, Option.bind_eq_bind, Option.bind_eq_some_iff]

theorem let_iff (value body : Raw registry) (result : Value Γ) :
    check (.letE value body) = some result ↔
      ∃ bound, check value = some bound ∧
        elaborate registry environment external full supplier adapter Γ (bound :: locals) body = some result := by
  simp only [elaborate_let, Option.bind_eq_bind, Option.bind_eq_some_iff]

/-- The result equation also covers rejection after resolving both
local variables. Their complete values reach the large application. -/
theorem local_positive_application (function argument : Nat) {fn arg : Value Γ}
    (functionAt : locals[function]? = some fn) (argumentAt : locals[argument]? = some arg) :
    check (.positiveApply (.localVar function) (.localVar argument)) = adapter.positiveApply fn arg := by
  simp only [elaborate_positive, elaborate_local, functionAt, argumentAt, Option.bind_eq_bind, Option.bind_some]

theorem local_external_application (function token : Nat) {fn : Value Γ}
    (functionAt : locals[function]? = some fn) :
    check (.externalLargeApply (.localVar function) token) = adapter.externalLargeApply fn token := by
  simp only [elaborate_large, elaborate_local, functionAt, Option.bind_eq_bind, Option.bind_some]

theorem external_product_iff (token : Nat) (body : Raw registry) (result : Value Γ) :
    check (.externalProduct token body) = some result ↔
      ∃ (domain : Fibrant.{u+1,u} Γ) (codomain : Term domain.family.total russellUniverse.{u}),
        external.domain Γ token = some domain ∧
        (elaborate registry environment external full supplier adapter domain.family.total
          (locals.map (adapter.weaken domain.family.projection)) body).bind adapter.eraseCore = some (.code codomain) ∧
        result = adapter.reflect (.code (SignatureExternalProducts.Product.form ⟨domain, codomain⟩)) := by
  rw [elaborate_product]
  cases found : external.domain Γ token with
  | none =>
    constructor
    · intro impossible
      cases impossible
    · rintro ⟨domain, codomain, impossible, _, _⟩
      cases impossible
  | some domain =>
    constructor
    · intro reading
      obtain ⟨value, checked, same⟩ := Option.bind_eq_some_iff.mp reading
      cases value with
      | member _ _ => cases same
      | codePath _ _ => cases same
      | code name => exact ⟨domain, name, rfl, checked, (Option.some.inj same).symm⟩
    · rintro ⟨chosen, codomain, same, checked, rfl⟩
      cases Option.some.inj same
      exact Option.bind_eq_some_iff.mpr ⟨.code codomain, checked, rfl⟩

/-- A successful large-surface J is the result of the same checked
identity eliminator at the actual bound endpoint and proof. -/
theorem j_iff (point motive method endpoint proof : Raw registry) (result : Value Γ) :
    check (.j point motive method endpoint proof) = some result ↔
      ∃ start, (check point).bind adapter.eraseCore = some start ∧
        ∃ output, SignatureNestedInfinitary.checkJ environment start
          (fun scope => (elaborate registry environment external full supplier adapter scope.scope
            (adapter.extendBinder scope locals) motive).bind adapter.eraseCore)
          ((check method).bind adapter.eraseCore) ((check endpoint).bind adapter.eraseCore)
          ((check proof).bind adapter.eraseCore) = some output ∧ adapter.reflect output = result := by
  simp only [elaborate_j, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff]

theorem jBeta_iff (point motive method : Raw registry) (result : Value Γ) :
    check (.jBeta point motive method) = some result ↔
      ∃ start, (check point).bind adapter.eraseCore = some start ∧
        ∃ output, SignatureNestedInfinitary.checkJBeta environment start
          (fun scope => (elaborate registry environment external full supplier adapter scope.scope
            (adapter.extendBinder scope locals) motive).bind adapter.eraseCore)
          ((check method).bind adapter.eraseCore) = some output ∧ adapter.reflect output = result := by
  simp only [elaborate_beta, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff]

theorem call_iff (complete : supplier.Complete) (head : Nat) (labels : List Nat)
    (operands : ∀ resolved : Resolved registry head labels, Slot resolved.val → Raw registry) (result : Value Γ) :
    check (.call head labels operands) = some result ↔
      ∃ resolved : Resolved registry head labels, registry.check head labels = some resolved ∧
        ∃ inputs : Inputs Y resolved.val,
          (∀ slot, ∃ child core, check (operands resolved slot) = some child ∧ adapter.eraseCore child = some core ∧
            (environment.host Γ).operand core (inputs slot)) ∧
          (domains.context resolved.val).Valid records inputs ∧
          ∃ row : records.Row resolved.val,
            (∀ slot, records.input row slot = inputs slot) ∧
            result = adapter.reflect ((environment.result Γ resolved.val).read (records.output row)) := by
  rw [elaborate_call]
  constructor
  · intro checked
    obtain ⟨resolved, resolvedAt, reading⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨cert, _, resultAt⟩ := Option.map_eq_some_iff.mp reading
    refine ⟨resolved, resolvedAt, cert.inputs, ?_, cert.domain full,
      (cert.row full).val, (cert.row full).property, resultAt.symm⟩
    intro slot
    obtain ⟨core, coreAt, atSlot⟩ := cert.typed slot
    obtain ⟨child, childAt, erased⟩ := Option.bind_eq_some_iff.mp coreAt
    exact ⟨child, core, childAt, erased, atSlot⟩
  · rintro ⟨resolved, resolvedAt, inputs, terms, valid, row, atRow, resultAt⟩
    let source := operands resolved
    let children : Attempts Γ resolved.val := fun slot => (check (source slot)).bind adapter.eraseCore
    have termProof (slot : Slot resolved.val) : ∃ core, children slot = some core ∧
        (environment.host Γ).operand core (inputs slot) := by
      obtain ⟨child, core, childAt, erased, typed⟩ := terms slot
      exact ⟨core, Option.bind_eq_some_iff.mpr ⟨child, childAt, erased⟩, typed⟩
    have available : Nonempty (NodeCertificate environment children) :=
      (SignatureNestedInfinitary.certificate_iff environment full children).mpr ⟨inputs, termProof, valid⟩
    have accepted := complete Γ locals head labels resolved source children available
    let found := (supplier.node Γ locals head labels resolved source children).get accepted
    have known (slot : Slot resolved.val) : SignatureNestedInfinitary.checkedInput environment children slot =
        some (inputs slot) := by
      obtain ⟨core, coreAt, typed⟩ := termProof slot
      exact Option.bind_eq_some_iff.mpr ⟨core, coreAt, ((environment.host Γ).read_exact _ _).mpr typed⟩
    have agrees : found.inputs = inputs :=
      (InfinitaryOperands.Pointwise.collect_iff _ found.each inputs).mpr known
    have output : records.output (found.row full).val = records.output row :=
      full.functional _ _ (fun slot =>
        ((found.row full).property slot).trans ((congrFun agrees slot).trans (atRow slot).symm))
    have actual : adapter.reflect (found.result full) = result :=
      (congrArg (fun value => adapter.reflect ((environment.result Γ resolved.val).read value)) output).trans resultAt.symm
    exact Option.bind_eq_some_iff.mpr ⟨resolved, resolvedAt,
      Option.map_eq_some_iff.mpr ⟨found, (Option.some_get accepted).symm, actual⟩⟩

end Exact

end NatCubical.Glue.Sections.SignatureCompleteTerms
