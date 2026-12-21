import CubicalSignatureNestedInfinitary
import CubicalSignatureExternalProducts

namespace NatCubical.Glue.Sections.SignatureInfinitaryProductSurface

open PrincipalMatching PrincipalMatching.DecodedConstructors
open InfinitaryOperands (Slot Inputs)
open SignatureIdentityCompiler SignatureSurface
open SignatureUnifiedSurface (InfinitaryEnvironment)
open SignatureNestedInfinitary (Resolved Attempts NodeCertificate)

universe m u

variable {J : SortCategory.{m,m}} {signature : InterleavedSignature J}
  (registry : HeadResolution.Registry signature)

inductive Raw where
  | inherited : SignatureNestedInfinitary.Raw registry → Raw
  | surface : SignatureExternalProducts.Raw → Raw
  | letE (value body : Raw)
  | call (head : Nat) (external : List Nat)
      (operands : ∀ resolved : Resolved registry head external, Slot resolved.val → Raw)
  | j (point motive method endpoint proof : Raw)
  | jBeta (point motive method : Raw)
  | externalProduct (domain : Nat) (body : Raw)
  | externalApply (function : Raw) (argument : Nat)

variable {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  {records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  (environment : InfinitaryEnvironment.{m,u} domains records)

structure Supplier where
  inherited : SignatureNestedInfinitary.Supplier registry environment
  node : ∀ (Γ : Context.{u}) (_locals : List (Synthesized Γ)) (head : Nat) (external : List Nat)
      (resolved : Resolved registry head external)
      (_source : Slot resolved.val → Raw registry) (children : Attempts Γ resolved.val),
    Option (NodeCertificate environment children)

variable (external : SignatureExternalProducts.Host.{u})
  (full : LedgerIteration.FullTarget records (domains.templates C)) (supplier : Supplier registry environment)

/-- The arbitrary-index constructor and product rules share a lexical
    traversal. Inside either an external product or a J motive the
    children are rechecked in the actual extended context. -/
def elaborate : ∀ Γ : Context.{u}, List (Synthesized Γ) → Raw registry → Option (Synthesized Γ)
  | Γ, locals, .inherited written =>
    SignatureNestedInfinitary.Raw.elaborate registry environment full supplier.inherited Γ locals written
  | Γ, locals, .surface written =>
    SignatureExternalProducts.Raw.elaborate {external with core := environment.localCompiler} Γ locals written
  | Γ, locals, .letE value body => do
    let accepted ← elaborate Γ locals value
    elaborate Γ (accepted :: locals) body
  | Γ, locals, .call head labels operands =>
    (registry.check head labels).bind fun resolved =>
      let source := operands resolved
      let children := fun slot => elaborate Γ locals (source slot)
      (supplier.node Γ locals head labels resolved source children).map (fun certificate => certificate.result full)
  | Γ, locals, .j point motive method endpoint proof => do
    let accepted ← elaborate Γ locals point
    SignatureNestedInfinitary.checkJ environment accepted
      (fun scope => elaborate scope.scope (SignatureLexical.extend scope locals) motive)
      (elaborate Γ locals method) (elaborate Γ locals endpoint) (elaborate Γ locals proof)
  | Γ, locals, .jBeta point motive method => do
    let accepted ← elaborate Γ locals point
    SignatureNestedInfinitary.checkJBeta environment accepted
      (fun scope => elaborate scope.scope (SignatureLexical.extend scope locals) motive)
      (elaborate Γ locals method)
  | Γ, locals, .externalProduct token body =>
    match external.domain Γ token with
    | none => none
    | some domain => do
      let .code codomain ← elaborate domain.family.total
        (locals.map (SignatureLexical.weaken domain.family.projection)) body | none
      return .code (SignatureExternalProducts.Product.form ⟨domain, codomain⟩)
  | Γ, locals, .externalApply function token => do
    let .member code value ← elaborate Γ locals function | none
    let head ← external.product Γ code
    let argument ← external.argument Γ head.product.domain token
    return head.apply value argument

theorem inherited_exact (Γ : Context.{u}) (locals : List (Synthesized Γ)) (written : SignatureNestedInfinitary.Raw registry) :
    elaborate registry environment external full supplier Γ locals (.inherited written) =
      SignatureNestedInfinitary.Raw.elaborate registry environment full supplier.inherited Γ locals written :=
  rfl

def Supplier.Complete : Prop :=
  ∀ (Γ : Context.{u}) (locals : List (Synthesized Γ)) (head : Nat) (labels : List Nat)
    (resolved : Resolved registry head labels) (source : Slot resolved.val → Raw registry)
    (children : Attempts Γ resolved.val),
    Nonempty (NodeCertificate environment children) →
    (supplier.node Γ locals head labels resolved source children).isSome

/-- Classical completion of the pointwise supplier, useful for
    expressing the total semantic checker without choosing an
    algorithm for all external function spaces. -/
noncomputable def Supplier.classical (previous : SignatureNestedInfinitary.Supplier registry environment) :
    Supplier registry environment where
  inherited := previous
  node := fun _ _ _ _ _ _ children => by
    classical
    exact if found : Nonempty (NodeCertificate environment children) then
      some (Classical.choice found) else none

theorem Supplier.classical_complete (previous : SignatureNestedInfinitary.Supplier registry environment) :
    (Supplier.classical registry environment previous).Complete := by
  intro Γ locals head labels resolved source children found
  simp only [Supplier.classical, dite_eq_left found]
  rfl

section Exact

variable {Γ : Context.{u}} {locals : List (Synthesized Γ)}

/-- The actual row, its generated guards and every checked operand
    are recovered from a successful arbitrary-index application.
    Sufficiency only asks for a supplier complete for these certificates. -/
theorem call_iff (complete : supplier.Complete) (head : Nat) (labels : List Nat)
    (operands : ∀ resolved : Resolved registry head labels, Slot resolved.val → Raw registry)
    (result : Synthesized Γ) :
    elaborate registry environment external full supplier Γ locals (.call head labels operands) = some result ↔
      ∃ resolved : Resolved registry head labels, registry.check head labels = some resolved ∧
        ∃ inputs : Inputs Y resolved.val,
          (∀ slot, ∃ child, elaborate registry environment external full supplier Γ locals
            (operands resolved slot) = some child ∧ (environment.host Γ).operand child (inputs slot)) ∧
          (domains.context resolved.val).Valid records inputs ∧
          ∃ row : records.Row resolved.val,
            (∀ slot, records.input row slot = inputs slot) ∧
            result = (environment.result Γ resolved.val).read (records.output row) := by
  rw [elaborate]
  constructor
  · intro accepted
    obtain ⟨resolved, read, computes⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨certificate, _, exactResult⟩ := Option.map_eq_some_iff.mp computes
    exact ⟨resolved, read, certificate.inputs, certificate.typed, certificate.domain full,
      (certificate.row full).val, (certificate.row full).property, exactResult.symm⟩
  · rintro ⟨resolved, read, inputs, terms, valid, row, atRow, exactResult⟩
    let source := operands resolved
    let children : Attempts Γ resolved.val :=
      fun slot => elaborate registry environment external full supplier Γ locals (source slot)
    have available : Nonempty (NodeCertificate environment children) :=
      (SignatureNestedInfinitary.certificate_iff environment full children).mpr ⟨inputs, terms, valid⟩
    have accepted := complete Γ locals head labels resolved source children available
    let found := (supplier.node Γ locals head labels resolved source children).get accepted
    have known (slot : Slot resolved.val) : SignatureNestedInfinitary.checkedInput environment children slot =
        some (inputs slot) := by
      obtain ⟨child, childRead, typed⟩ := terms slot
      exact Option.bind_eq_some_iff.mpr ⟨child, childRead, ((environment.host Γ).read_exact _ _).mpr typed⟩
    have agrees : found.inputs = inputs :=
      (InfinitaryOperands.Pointwise.collect_iff _ found.each inputs).mpr known
    have sameValue : records.output (found.row full).val = records.output row :=
      full.functional _ _ (fun slot =>
        ((found.row full).property slot).trans ((congrFun agrees slot).trans (atRow slot).symm))
    have output : found.result full = result :=
      (congrArg (environment.result Γ resolved.val).read sameValue).trans exactResult.symm
    exact Option.bind_eq_some_iff.mpr ⟨resolved, read,
      Option.map_eq_some_iff.mpr ⟨found, (Option.some_get accepted).symm, output⟩⟩

/-- The Rule 7 body may contain arbitrarily many recursive constructor
    arguments and J. The outer binder still preserves its exact code. -/
theorem product_iff (token : Nat) (body : Raw registry) (result : Synthesized Γ) :
    elaborate registry environment external full supplier Γ locals (.externalProduct token body) = some result ↔
      ∃ (domain : Fibrant.{u+1,u} Γ) (codomain : Term domain.family.total russellUniverse.{u}),
        external.domain Γ token = some domain ∧
        elaborate registry environment external full supplier domain.family.total
          (locals.map (SignatureLexical.weaken domain.family.projection)) body = some (.code codomain) ∧
        result = .code (SignatureExternalProducts.Product.form ⟨domain, codomain⟩) := by
  rw [elaborate]
  cases reading : external.domain Γ token with
  | none =>
    constructor
    · intro found
      cases found
    · rintro ⟨domain, codomain, impossible, _, _⟩
      cases impossible
  | some domain =>
    constructor
    · intro found
      obtain ⟨codomain, checked, same⟩ := Option.bind_eq_some_iff.mp found
      cases codomain with
      | member _ _ => cases same
      | codePath _ _ => cases same
      | code name => exact ⟨domain, name, rfl, checked, (Option.some.inj same).symm⟩
    · rintro ⟨chosen, codomain, equal, checked, rfl⟩
      cases Option.some.inj equal
      exact Option.bind_eq_some_iff.mpr ⟨.code codomain, checked, rfl⟩

theorem apply_iff (function : Raw registry) (token : Nat) (result : Synthesized Γ) :
    elaborate registry environment external full supplier Γ locals (.externalApply function token) = some result ↔
      ∃ (type : Map Γ russellUniverse.{u}) (term : MemberAt type)
        (head : SignatureExternalProducts.ProductHead type)
        (argument : SignatureExternalProducts.Argument head.product.domain),
        elaborate registry environment external full supplier Γ locals function = some (.member type term) ∧
        external.product Γ type = some head ∧ external.argument Γ head.product.domain token = some argument ∧
        result = head.apply term argument := by
  rw [elaborate]
  constructor
  · intro found
    obtain ⟨function, checked, rest⟩ := Option.bind_eq_some_iff.mp found
    cases function with
    | code _ => cases rest
    | codePath _ _ => cases rest
    | member type term =>
      obtain ⟨head, resolved, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨argument, read, same⟩ := Option.bind_eq_some_iff.mp rest
      exact ⟨type, term, head, argument, checked, resolved, read, (Option.some.inj same).symm⟩
  · rintro ⟨type, term, head, argument, checked, resolved, read, rfl⟩
    exact Option.bind_eq_some_iff.mpr ⟨.member type term, checked,
      Option.bind_eq_some_iff.mpr ⟨head, resolved, Option.bind_eq_some_iff.mpr ⟨argument, read, rfl⟩⟩⟩


/-- Exact typing for a J node even when its motive or proof uses both
    the external product and the arbitrary-slot constructor rules. -/
theorem j_accepted (point motive method endpoint proof : Raw registry) :
    (∃ result, elaborate registry environment external full supplier Γ locals (.j point motive method endpoint proof) = some result) ↔
      ∃ start, elaborate registry environment external full supplier Γ locals point = some start ∧
        ∃ binder, Binding.fromPoint start = some binder ∧
          ∃ body : Term binder.scope russellUniverse.{u},
            elaborate registry environment external full supplier binder.scope (SignatureLexical.extend binder locals) motive =
              some (.code body) ∧
            ∃ methodValue, elaborate registry environment external full supplier Γ locals method = some methodValue ∧
              Binding.MethodPremise environment.localCompiler.identity binder body methodValue ∧
              ∃ endValue, elaborate registry environment external full supplier Γ locals endpoint = some endValue ∧
                ∃ proofValue, elaborate registry environment external full supplier Γ locals proof = some proofValue ∧
                  Binding.IdentityPremises environment.localCompiler.identity start endValue proofValue := by
  rw [elaborate]
  unfold SignatureNestedInfinitary.checkJ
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
        (Binding.motive_succeeds environment.localCompiler.identity binder codeTerm methodValue).mp ⟨_, preparedRead⟩,
        endValue, endRead, proofValue, proofRead,
        (Binding.eliminate_succeeds environment.localCompiler.identity start binder binderRead
          prepared bodyExpr methodExpr endValue proofValue).mp ⟨result, applied⟩⟩
  · rintro ⟨start, startRead, binder, binderRead, body, bodyRead, methodValue, methodRead, methodFits,
      endValue, endRead, proofValue, proofRead, proofFits⟩
    obtain ⟨⟨prepared, bodyExpr, methodExpr⟩, preparedRead⟩ :=
      (Binding.motive_succeeds environment.localCompiler.identity binder body methodValue).mpr methodFits
    obtain ⟨result, applied⟩ :=
      (Binding.eliminate_succeeds environment.localCompiler.identity start binder binderRead
        prepared bodyExpr methodExpr endValue proofValue).mpr proofFits
    exact ⟨result, Option.bind_eq_some_iff.mpr ⟨start, startRead,
      Option.bind_eq_some_iff.mpr ⟨⟨binder, binderRead⟩, Binding.binderView_found _ _ binderRead,
        Option.bind_eq_some_iff.mpr ⟨.code body, bodyRead,
          Option.bind_eq_some_iff.mpr ⟨methodValue, methodRead,
            Option.bind_eq_some_iff.mpr ⟨⟨prepared, bodyExpr, methodExpr⟩, preparedRead,
              Option.bind_eq_some_iff.mpr ⟨endValue, endRead,
                Option.bind_eq_some_iff.mpr ⟨proofValue, proofRead, applied⟩⟩⟩⟩⟩⟩⟩⟩

theorem jBeta_accepted (point motive method : Raw registry) :
    (∃ result, elaborate registry environment external full supplier Γ locals (.jBeta point motive method) = some result) ↔
      ∃ start, elaborate registry environment external full supplier Γ locals point = some start ∧
        ∃ binder, Binding.fromPoint start = some binder ∧
          ∃ body : Term binder.scope russellUniverse.{u},
            elaborate registry environment external full supplier binder.scope (SignatureLexical.extend binder locals) motive =
              some (.code body) ∧
            ∃ methodValue, elaborate registry environment external full supplier Γ locals method = some methodValue ∧
              Binding.MethodPremise environment.localCompiler.identity binder body methodValue := by
  rw [elaborate]
  unfold SignatureNestedInfinitary.checkJBeta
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
        (Binding.motive_succeeds environment.localCompiler.identity binder codeTerm methodValue).mp ⟨prepared, preparedRead⟩⟩
  · rintro ⟨start, startRead, binder, binderRead, body, bodyRead, methodValue, methodRead, methodFits⟩
    obtain ⟨⟨prepared, bodyExpr, methodExpr⟩, preparedRead⟩ :=
      (Binding.motive_succeeds environment.localCompiler.identity binder body methodValue).mpr methodFits
    exact ⟨Binding.beta prepared bodyExpr methodExpr,
      Option.bind_eq_some_iff.mpr ⟨start, startRead,
        Option.bind_eq_some_iff.mpr ⟨binder, binderRead,
          Option.bind_eq_some_iff.mpr ⟨.code body, bodyRead,
            Option.bind_eq_some_iff.mpr ⟨methodValue, methodRead,
              Option.bind_eq_some_iff.mpr ⟨⟨prepared, bodyExpr, methodExpr⟩, preparedRead, rfl⟩⟩⟩⟩⟩⟩

end Exact

end NatCubical.Glue.Sections.SignatureInfinitaryProductSurface
