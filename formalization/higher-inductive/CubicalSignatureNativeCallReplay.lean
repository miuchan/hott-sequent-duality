import CubicalSignatureLexicalRecheckAssembly

namespace NatCubical.Glue.Sections.SignatureNativeCallReplay

open PrincipalMatching PrincipalMatching.DecodedConstructors
open LedgerIteration
open InfinitaryOperands (Slot)
open SignatureIdentityCompiler (Context)
open SignatureSurface (Synthesized)
open SignatureLexicalTypeClosure (Value)
open SignatureComputationScopes (State)
open SignatureComputationScopeReindex (ValueRelation ScopeMap)
open SignatureLexicalRecheckAssembly (ReadAgrees CoreRelation)
open SignatureNestedInfinitary (Resolved Attempts NodeCertificate checkedInput)
open SignatureCompleteTerms (Raw Supplier OutputReader)

universe m u

noncomputable section

variable {J : SortCategory.{m,m}} {signature : InterleavedSignature J}
  {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  {records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  (source target : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains records)
  (full : FullTarget records (domains.templates C))
  (cores : CoreRelation.{u})

/-- The two operand readers refer to the same carrier model. Related
native erasures must compute the same observation when used as operands. -/
def OperandNaturality : Prop :=
  ∀ {Γ Δ : Context.{u}} {change : Map Δ Γ} {before : Synthesized Γ} {after : Synthesized Δ}
    {sort : J.Obj} {degree : Nat} {observed : (Y.carrier sort).At degree},
    cores change before after → (source.host Γ).operand before observed → (target.host Δ).operand after observed

section Certificates

variable {Γ Δ : Context.{u}} (change : Map Δ Γ)
  {op : signature.lower.Operation} (first : Attempts Γ op) (shifted : Attempts Δ op)
  (observations : OperandNaturality source target cores)
  (reads : ∀ slot, ReadAgrees (cores change) (first slot) (shifted slot))
  (accepted : NodeCertificate source first)

include observations reads in
theorem checkedInput_exact (slot : Slot op) :
    checkedInput target shifted slot = some (accepted.inputs slot) := by
  obtain ⟨prior, found, operand⟩ := accepted.typed slot
  obtain ⟨next, located, related⟩ := reads slot prior found
  have moves := observations related operand
  exact Option.bind_eq_some_iff.mpr ⟨next, located, ((target.host Δ).read_exact _ _).mpr moves⟩

private theorem inputs_eq_of_reads (next : NodeCertificate target shifted)
    (checked : ∀ slot, checkedInput target shifted slot = some (accepted.inputs slot)) :
    next.inputs = accepted.inputs :=
  (InfinitaryOperands.Pointwise.collect_iff _ next.each _).mpr checked

include observations reads accepted in
/-- Replay all checked operands on the same retained tuple. The old
certificate's dependent guards are about exactly that tuple. -/
theorem certificate_available :
    Nonempty (NodeCertificate target shifted) := by
  have checked := checkedInput_exact source target cores change first shifted observations reads accepted
  let each := fun slot => Option.isSome_of_eq_some (checked slot)
  let same := (InfinitaryOperands.Pointwise.collect_iff _ each accepted.inputs).mpr checked
  exact ⟨⟨each, same.symm ▸ accepted.guards⟩⟩

/-- Any certificate chosen by the target supplier sees the same tuple
and the same whole output cube. Row functionality proves the latter. -/
theorem certificate_observes (next : NodeCertificate target shifted)
    (checked : ∀ slot, checkedInput target shifted slot = some (accepted.inputs slot)) :
    next.inputs = accepted.inputs ∧
      records.output (next.row full).val = records.output (accepted.row full).val := by
  have same := inputs_eq_of_reads source target first shifted accepted next checked
  refine ⟨same, full.functional _ _ (fun slot => ?_)⟩
  exact ((next.row full).property slot).trans
    ((congrFun same slot).trans ((accepted.row full).property slot).symm)

end Certificates

section Selected

variable (registry : HeadResolution.Registry signature)
  (targetSupplier : Supplier registry target Value)

/-- Keep the actual result of the target supplier, its retained inputs
and the original row's output. No equality of the two row witnesses is used. -/
theorem branch_reads (complete : targetSupplier.Complete)
    {Γ Δ : Context.{u}} (change : Map Δ Γ) (locals : List (Value Δ))
    {head labels} (resolved : Resolved registry head labels) (written : Slot resolved.val → Raw registry)
    (first : Attempts Γ resolved.val) (shifted : Attempts Δ resolved.val)
    (observations : OperandNaturality source target cores)
    (reads : ∀ slot, ReadAgrees (cores change) (first slot) (shifted slot))
    (accepted : NodeCertificate source first) :
    ∃ checked : NodeCertificate target shifted,
      targetSupplier.node Δ locals head labels resolved written shifted = some checked ∧
      checked.inputs = accepted.inputs ∧
      records.output (checked.row full).val = records.output (accepted.row full).val := by
  have usable := certificate_available source target cores change first shifted observations reads accepted
  have found := complete Δ locals head labels resolved written shifted usable
  let actual := (targetSupplier.node Δ locals head labels resolved written shifted).get found
  exact ⟨actual, (Option.some_get found).symm, certificate_observes source target full first shifted accepted actual
    (checkedInput_exact source target cores change first shifted observations reads accepted)⟩

variable (values : ValueRelation.{u})
  (sourceOutput : OutputReader source Value) (targetOutput : OutputReader target Value)

/-- The output reader is compared on its actual selected certificates
when those certificates give equal complete semantic results. -/
def OutputNaturality : Prop :=
  ∀ {Γ Δ : Context.{u}} (change : Map Δ Γ) {op : signature.lower.Operation}
    {first : Attempts Γ op} {shifted : Attempts Δ op}
    (accepted : NodeCertificate source first) (checked : NodeCertificate target shifted),
    records.output (checked.row full).val = records.output (accepted.row full).val →
    ReadAgrees (values change) (sourceOutput accepted) (targetOutput checked)

variable (sourceSupplier : Supplier registry source Value)

/-- This is the arbitrary-slot call clause of lexical rechecking. Both
suppliers and both output callbacks are evaluated at the actual certificates. -/
theorem call_of_complete (complete : targetSupplier.Complete)
    (operands : OperandNaturality source target cores)
    (outputs : OutputNaturality source target full values sourceOutput targetOutput)
    {old next : State.{u} Value} (scope : ScopeMap values old next)
    {head labels} (resolved : Resolved registry head labels)
    (written : Slot resolved.val → Raw registry)
    (first : Attempts old.context resolved.val) (shifted : Attempts next.context resolved.val)
    (reads : ∀ slot, ReadAgrees (cores scope.change) (first slot) (shifted slot)) :
    ReadAgrees (values scope.change)
      ((sourceSupplier.node old.context old.locals head labels resolved written first).bind sourceOutput)
      ((targetSupplier.node next.context next.locals head labels resolved written shifted).bind targetOutput) := by
  intro result read
  obtain ⟨accepted, _, observed⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨checked, supplied, _, same⟩ := branch_reads source target full cores registry targetSupplier complete
    scope.change next.locals resolved written first shifted operands reads accepted
  obtain ⟨shiftedResult, found, related⟩ := outputs scope.change accepted checked same result observed
  exact ⟨shiftedResult, Option.bind_eq_some_iff.mpr ⟨checked, supplied, found⟩, related⟩

end Selected

section Native

open SignatureCompleteSignature (termAdapter)
open SignatureCompleteTerms (elaborateWithOutput ordinaryOutput)

variable (registry : HeadResolution.Registry signature)
  (sourceSupplier : Supplier registry source Value) (targetSupplier : Supplier registry target Value)
  (sourceExternal targetExternal : SignatureExternalProducts.Host.{u})
  (sourceOutput : OutputReader source Value) (targetOutput : OutputReader target Value)
  (values : ValueRelation.{u})

set_option hygiene false in
local notation "OldAdapter" => termAdapter source.localCompiler.identity sourceExternal
set_option hygiene false in
local notation "NextAdapter" => termAdapter target.localCompiler.identity targetExternal
set_option hygiene false in
local notation "OldCheck" => elaborateWithOutput registry source sourceExternal full sourceSupplier OldAdapter sourceOutput
set_option hygiene false in
local notation "NextCheck" => elaborateWithOutput registry target targetExternal full targetSupplier NextAdapter targetOutput

/-- At an unchanged static registry, the actual arbitrary-slot raw
rule replays when its recursively checked and erased children do. -/
theorem elaborate_call_replay (complete : targetSupplier.Complete)
    (observations : OperandNaturality source target cores)
    (outputs : OutputNaturality source target full values sourceOutput targetOutput)
    {old next : State.{u} Value} (scope : ScopeMap values old next) (head : Nat) (labels : List Nat)
    (children : ∀ resolved : Resolved registry head labels, Slot resolved.val → Raw registry)
    (replay : ∀ resolved slot, ReadAgrees (cores scope.change)
      ((OldCheck old.context old.locals (children resolved slot)).bind Value.eraseCore)
      ((NextCheck next.context next.locals (children resolved slot)).bind Value.eraseCore)) :
    ReadAgrees (values scope.change) (OldCheck old.context old.locals (.call head labels children))
      (NextCheck next.context next.locals (.call head labels children)) := by
  intro result found
  obtain ⟨resolved, branch, accepted⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨moved, checked, agrees⟩ := call_of_complete source target full cores registry targetSupplier values
    sourceOutput targetOutput sourceSupplier complete observations outputs scope resolved (children resolved) _ _
    (replay resolved) result accepted
  exact ⟨moved, Option.bind_eq_some_iff.mpr ⟨resolved, branch, checked⟩, agrees⟩

set_option hygiene false in
local notation "OutputSort" op:arg => (signature.lower.head op).sort
set_option hygiene false in
local notation "OutputGrade" op:arg => (signature.lower.head op).cube

/-- For the ordinary output reader, replay at a row depends only on
the chosen native names for that operation's recorded result cube. -/
theorem ordinaryOutput_natural
    (resultNames : ∀ {Γ Δ : Context.{u}} (change : Map Δ Γ) (op : signature.lower.Operation)
      (observed : (Y.carrier (OutputSort op)).At (OutputGrade op)),
      values change (.core ((source.result Γ op).read observed)) (.core ((target.result Δ op).read observed))) :
    OutputNaturality source target full values (ordinaryOutput source full OldAdapter)
      (ordinaryOutput target full NextAdapter) := by
  intro Γ Δ change op first shifted accepted checked equal value found
  have valueAt : value = Value.core (accepted.result full) := (Option.some.inj found).symm
  subst value
  refine ⟨.core (checked.result full), rfl, ?_⟩
  unfold NodeCertificate.result
  rw [equal]
  exact resultNames change op (records.output (accepted.row full).val)

end Native

end
end NatCubical.Glue.Sections.SignatureNativeCallReplay
