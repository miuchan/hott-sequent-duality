import CubicalSignatureCompleteTerms

namespace NatCubical.Glue.Sections.SignatureCompleteTerms

open PrincipalMatching PrincipalMatching.DecodedConstructors
open InfinitaryOperands (Slot)
open SignatureIdentityCompiler (Context)
open SignatureUnifiedSurface (InfinitaryEnvironment)
open SignatureNestedInfinitary (Attempts NodeCertificate Resolved)

universe m u

variable {J : SortCategory.{m,m}} {signature : InterleavedSignature J}
  {registry : HeadResolution.Registry signature}

/-- Only resolved constructor calls whose output reader can be used are
    counted. In particular an unresolved name does not demand output
    agreement for an operation. -/
def Raw.UsesOutputOperations (allowed : signature.lower.Operation → Prop) : Raw registry → Prop
  | .global _ => True
  | .localVar _ => True
  | .finiteCall _ _ _ operands => ∀ slot, (operands slot).UsesOutputOperations allowed
  | .letE value body => value.UsesOutputOperations allowed ∧ body.UsesOutputOperations allowed
  | .call head labels operands =>
    ∀ (resolved : Resolved registry head labels), registry.check head labels = some resolved →
      allowed resolved.val ∧ ∀ slot, (operands resolved slot).UsesOutputOperations allowed
  | .memberIdentity first next => first.UsesOutputOperations allowed ∧ next.UsesOutputOperations allowed
  | .refl point => point.UsesOutputOperations allowed
  | .j point motive method endpoint proof => point.UsesOutputOperations allowed ∧ motive.UsesOutputOperations allowed ∧
      method.UsesOutputOperations allowed ∧ endpoint.UsesOutputOperations allowed ∧ proof.UsesOutputOperations allowed
  | .jBeta point motive method => point.UsesOutputOperations allowed ∧ motive.UsesOutputOperations allowed ∧
      method.UsesOutputOperations allowed
  | .externalProduct _ body => body.UsesOutputOperations allowed
  | .externalApply function _ => function.UsesOutputOperations allowed
  | .positiveApply function argument => function.UsesOutputOperations allowed ∧ argument.UsesOutputOperations allowed
  | .externalLargeApply function _ => function.UsesOutputOperations allowed

variable {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  {records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  (environment : InfinitaryEnvironment.{m,u} domains records)
  (external : SignatureExternalProducts.Host.{u}) (full : LedgerIteration.FullTarget records (domains.templates C))
  {Value : Context.{u} → Type (u+2)} (supplier : Supplier registry environment Value) (adapter : Adapter Value)
  {left right : OutputReader environment Value} {allowed : signature.lower.Operation → Prop}

/-- Changing output readers outside the used operations preserves every
    result and rejection. The comparison follows the actual recursive
    child contexts under both motive and external binders. -/
theorem elaborateWithOutput_agreement
    (agree : ∀ {Γ : Context.{u}} {op : signature.lower.Operation} {children : Attempts Γ op}
      (cert : NodeCertificate environment children), allowed op → left cert = right cert)
    (source : Raw registry) (used : source.UsesOutputOperations allowed) :
    ∀ (Γ : Context.{u}) (locals : List (Value Γ)),
      elaborateWithOutput registry environment external full supplier adapter left Γ locals source =
        elaborateWithOutput registry environment external full supplier adapter right Γ locals source := by
  induction source with
  | global name => intro Γ locals; rfl
  | localVar index => intro Γ locals; rfl
  | finiteCall head labels count operands ih =>
    intro Γ locals
    rw [elaborateWithOutput, elaborateWithOutput]
    have reads : (fun slot => (elaborateWithOutput registry environment external full supplier adapter left Γ locals
        (operands slot)).bind adapter.eraseCore) =
        (fun slot => (elaborateWithOutput registry environment external full supplier adapter right Γ locals
          (operands slot)).bind adapter.eraseCore) :=
      funext fun slot => congrArg (fun found => found.bind adapter.eraseCore) (ih slot (used slot) Γ locals)
    rw [reads]
  | letE value body first next =>
    intro Γ locals
    simp only [elaborateWithOutput, Option.bind_eq_bind, first used.1 Γ locals]
    exact Option.bind_congr fun value _ => next used.2 Γ (value :: locals)
  | call head labels operands ih =>
    intro Γ locals
    rw [elaborateWithOutput, elaborateWithOutput]
    cases resolved : registry.check head labels with
    | none => rfl
    | some selected =>
      have atCall := used selected resolved
      simp only [Option.bind_some]
      have reads : (fun slot => (elaborateWithOutput registry environment external full supplier adapter left Γ locals
          (operands selected slot)).bind adapter.eraseCore) =
          (fun slot => (elaborateWithOutput registry environment external full supplier adapter right Γ locals
            (operands selected slot)).bind adapter.eraseCore) :=
        funext fun slot => congrArg (fun found => found.bind adapter.eraseCore) (ih selected slot (atCall.2 slot) Γ locals)
      rw [reads]
      exact Option.bind_congr fun cert _ => agree cert atCall.1
  | memberIdentity first next firstIH nextIH =>
    intro Γ locals
    simp only [elaborateWithOutput, firstIH used.1 Γ locals, nextIH used.2 Γ locals]
  | refl point ih =>
    intro Γ locals
    simp only [elaborateWithOutput, ih used Γ locals]
  | j point motive method endpoint proof pointIH motiveIH methodIH endpointIH proofIH =>
    intro Γ locals
    simp only [elaborateWithOutput, pointIH used.1, motiveIH used.2.1, methodIH used.2.2.1,
      endpointIH used.2.2.2.1, proofIH used.2.2.2.2]
  | jBeta point motive method pointIH motiveIH methodIH =>
    intro Γ locals
    simp only [elaborateWithOutput, pointIH used.1, motiveIH used.2.1, methodIH used.2.2]
  | externalProduct token body ih =>
    intro Γ locals
    cases external.domain Γ token <;> simp only [elaborateWithOutput, ih used]
  | externalApply function token ih =>
    intro Γ locals
    simp only [elaborateWithOutput, ih used Γ locals]
  | positiveApply function argument fnIH argIH =>
    intro Γ locals
    simp only [elaborateWithOutput, fnIH used.1 Γ locals, argIH used.2 Γ locals]
  | externalLargeApply function token ih =>
    intro Γ locals
    simp only [elaborateWithOutput, ih used Γ locals]

theorem elaborateWithOutput_ordinary_on_support
    (agree : ∀ {Γ : Context.{u}} {op : signature.lower.Operation} {children : Attempts Γ op}
      (cert : NodeCertificate environment children), allowed op → left cert = ordinaryOutput environment full adapter cert)
    (source : Raw registry) (used : source.UsesOutputOperations allowed) (Γ : Context.{u}) (locals : List (Value Γ)) :
    elaborateWithOutput registry environment external full supplier adapter left Γ locals source =
      elaborate registry environment external full supplier adapter Γ locals source :=
  elaborateWithOutput_agreement environment external full supplier adapter agree source used Γ locals

end NatCubical.Glue.Sections.SignatureCompleteTerms
