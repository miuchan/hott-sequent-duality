import CubicalSignatureOutputInferredSites

namespace NatCubical.Glue.Sections.SignatureNativeParameterClassifier

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler
open DeclarativeRaw.Named (Names)
open LedgerIteration
open SignatureComputationScopes (State)
open SignatureGeneratedComputations (Occurrence ReadingWithOutput)
open SignatureIdentityCompiler (Context)
open SignatureInferredParameters (Labels PrefixState Classifies Candidate Unique Trace order)
open SignatureLexicalTypeClosure (Value)
open SignatureOutputInferredSites (Request)
open SignatureSurface (Synthesized)
open SignatureUnifiedSurface (InfinitaryEnvironment)

universe m u

noncomputable section

/-- A written shape selects an original de Bruijn origin for retention.
The shape may refer to an earlier retained argument. -/
abbrev Policy (SortLabel VarLabel : Type m) := Nat → Option (Shape SortLabel VarLabel)

def retains {SortLabel VarLabel : Type m} (policy : Policy SortLabel VarLabel)
    {Γ : Context.{u}} (index : Nat) (_ : Synthesized Γ) : Bool :=
  (policy index).isSome

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {signature : InterleavedSignature J} {domains : Signature.Domains signature.lower}
  {Y : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  (environment : InfinitaryEnvironment.{m,u} domains rows)
  {SortLabel VarLabel : Type m} (sorts : Names SortLabel J.Obj)
  (state : State.{u} Value) (policy : Policy SortLabel VarLabel)

set_option hygiene false in
local notation "NativeRead" grade:arg core:arg =>
  (environment.host state.context).read (i := (grade).1) (d := (grade).2) core

/-- A classification uses the written policy at the actual local origin
and the ordinary constructor host's read at the selected grade. -/
def classes : Classifies (J := J) (SortLabel := SortLabel) (VarLabel := VarLabel) state.context :=
  fun _ _ _ index core shape grade =>
    policy index = some shape ∧
      (∃ value, state.locals[index]? = some value ∧ value.eraseCore = some core) ∧
      (NativeRead grade core).isSome

structure LocalRead (scope : PrefixState J VarLabel) (index : Nat) (core : Synthesized state.context) where
  raw : Shape SortLabel VarLabel
  selected : policy index = some raw
  formed : Shape.Checked sorts scope.names scope.prior raw
  formation : Shape.check sorts scope.names scope.prior raw = some formed
  observed : (NativeRead formed.profile core).isSome

/-- Read the shape in the actual prior names, then test the exact grade
using the installed constructor host. -/
def readLocal (scope : PrefixState J VarLabel) (index : Nat) (core : Synthesized state.context) :
    Option (LocalRead environment sorts state policy scope index core) :=
  (policy index).attach.bind fun raw =>
    (Shape.check sorts scope.names scope.prior raw.val).attach.bind fun formed =>
      if good : (NativeRead formed.val.profile core).isSome then
        some ⟨raw.val, raw.property, formed.val, formed.property, good⟩
      else none

theorem readLocal_replay {scope : PrefixState J VarLabel} {index : Nat} {core : Synthesized state.context}
    (checked : LocalRead environment sorts state policy scope index core) :
    readLocal environment sorts state policy scope index core = some checked := by
  rcases checked with ⟨raw, selected, formed, formation, observed⟩
  unfold readLocal
  rw [Option.attach_eq_some _ ⟨raw, selected⟩]
  dsimp only [Option.bind_some]
  rw [Option.attach_eq_some _ ⟨formed, formation⟩]
  dsimp only [Option.bind_some]
  rw [dite_eq_left observed]

theorem readLocal_iff (scope : PrefixState J VarLabel) (index : Nat) (core : Synthesized state.context) :
    (readLocal environment sorts state policy scope index core).isSome ↔
      ∃ raw, policy index = some raw ∧
        ∃ formed : Shape.Checked sorts scope.names scope.prior raw,
          Shape.check sorts scope.names scope.prior raw = some formed ∧
            ∃ cube : (Y.carrier formed.profile.1).At formed.profile.2,
              (environment.host state.context).operand core cube := by
  constructor
  · intro reached
    let chosen := (readLocal environment sorts state policy scope index core).get reached
    let cube := (NativeRead chosen.formed.profile core).get chosen.observed
    exact ⟨chosen.raw, chosen.selected, chosen.formed, chosen.formation, cube,
      ((environment.host state.context).read_exact _ _).mp (Option.some_get chosen.observed).symm⟩
  · rintro ⟨raw, selected, formed, formation, cube, observed⟩
    have good := Option.isSome_of_eq_some (((environment.host state.context).read_exact _ _).mpr observed)
    exact Option.isSome_of_eq_some
      (readLocal_replay environment sorts state policy ⟨raw, selected, formed, formation, good⟩)

namespace LocalRead

variable {environment sorts state policy} {scope : PrefixState J VarLabel} {index : Nat}
  {core : Synthesized state.context}

def operand (read : LocalRead environment sorts state policy scope index core) :
    (Y.carrier read.formed.profile.1).At read.formed.profile.2 :=
  (NativeRead read.formed.profile core).get read.observed

theorem operand_exact (read : LocalRead environment sorts state policy scope index core) :
    (environment.host state.context).operand core read.operand :=
  ((environment.host state.context).read_exact _ _).mp (Option.some_get read.observed).symm

/-- The selected written shape and its checked grade uniquely determine
the existing classifier's candidate at this actual origin. -/
def unique (read : LocalRead environment sorts state policy scope index core)
    {value : Value state.context} (found : state.locals[index]? = some value)
    (erased : value.eraseCore = some core) :
    Unique sorts (classes environment state policy) scope index core := by
  let original : Candidate sorts (classes environment state policy) scope index core :=
    ⟨read.raw, read.formed.profile, read.formed.reads, read.selected, ⟨value, found, erased⟩, read.observed⟩
  refine ⟨original, ?_⟩
  rintro ⟨raw, grade, shaped, selected, _, _⟩
  have sameRaw := Option.some.inj (selected.symm.trans read.selected)
  subst raw
  have sameGrade : grade = read.formed.profile :=
    congrArg Shape.Checked.profile (Option.some.inj ((Shape.check_replay sorts scope.names scope.prior
      ⟨grade, shaped⟩).symm.trans read.formation))
  subst grade
  rfl

/-- Recover the deterministic native read from the corresponding
candidate of the ordinary inference trace. -/
def ofUnique (chosen : Unique sorts (classes environment state policy) scope index core) :
    LocalRead environment sorts state policy scope index core :=
  let formed : Shape.Checked sorts scope.names scope.prior chosen.val.shape :=
    ⟨chosen.val.profile, chosen.val.reads⟩
  ⟨chosen.val.shape, chosen.val.explains.1, formed, Shape.check_replay sorts scope.names scope.prior formed,
    chosen.val.explains.2.2⟩

end LocalRead

variable (labels : Labels VarLabel)

/-- The prefix states reached by the actual policy, including erased
and deliberately unretained lexical entries. -/
inductive Reached : PrefixState J VarLabel → List Nat → Prop where
  | start : Reached .empty (order state)
  | erased {scope index tail} (before : Reached scope (index :: tail))
      (value : Value state.context) (found : state.locals[index]? = some value) (erased : value.eraseCore = none) :
      Reached scope tail
  | omitted {scope index tail} (before : Reached scope (index :: tail))
      (value : Value state.context) (found : state.locals[index]? = some value)
      (core : Synthesized state.context) (read : value.eraseCore = some core) (absent : policy index = none) :
      Reached scope tail
  | retained {scope index tail} (before : Reached scope (index :: tail))
      (value : Value state.context) (found : state.locals[index]? = some value)
      (core : Synthesized state.context) (read : value.eraseCore = some core)
      (selected : LocalRead environment sorts state policy scope index core) :
      Reached (scope.extend labels index selected.formed.profile) tail

theorem Reached.in_bounds {scope indices}
    (reached : Reached environment sorts state policy labels scope indices) {index : Nat} (listed : index ∈ indices) :
    index < state.locals.length := by
  induction reached with
  | start => exact List.mem_range.mp (List.mem_reverse.mp listed)
  | erased _ _ _ _ ih => exact ih (List.mem_cons_of_mem _ listed)
  | omitted _ _ _ _ _ _ ih => exact ih (List.mem_cons_of_mem _ listed)
  | retained _ _ _ _ _ _ ih => exact ih (List.mem_cons_of_mem _ listed)

/-- Coverage is local to a prefix already justified by the written
policy, and asks for the actual next constructor read only at retained cores. -/
def Covers : Prop :=
  ∀ {scope index tail} {value : Value state.context} {core : Synthesized state.context},
    Reached environment sorts state policy labels scope (index :: tail) →
    state.locals[index]? = some value → value.eraseCore = some core →
    retains policy index core = true → (readLocal environment sorts state policy scope index core).isSome

variable {environment sorts state policy labels}

private theorem trace_of_coverage (covers : Covers environment sorts state policy labels)
    {scope indices} (reached : Reached environment sorts state policy labels scope indices) :
    Nonempty (Trace labels sorts (classes environment state policy) (retains policy) state.locals scope indices) := by
  induction indices generalizing scope with
  | nil => exact ⟨.done⟩
  | cons index tail ih =>
    let value := state.locals[index]'(Reached.in_bounds environment sorts state policy labels reached List.mem_cons_self)
    have found : state.locals[index]? = some value := List.getElem?_eq_getElem _
    cases read : value.eraseCore with
    | none =>
      obtain ⟨accepted⟩ := ih (.erased reached value found read)
      exact ⟨.erased value found read accepted⟩
    | some core =>
      cases selected : policy index with
      | none =>
        obtain ⟨accepted⟩ := ih (.omitted reached value found core read selected)
        exact ⟨.omitted value found core read (by simp only [retains, selected, Option.isSome_none]) accepted⟩
      | some raw =>
        have retain : retains policy index core = true := by simp only [retains, selected, Option.isSome_some]
        let chosen := (readLocal environment sorts state policy scope index core).get (covers reached found read retain)
        obtain ⟨accepted⟩ := ih (.retained reached value found core read chosen)
        exact ⟨.retained value found core read retain (chosen.unique found read) accepted⟩

private theorem erase_agrees {index : Nat} {first other : Value state.context}
    (found : state.locals[index]? = some first) (also : state.locals[index]? = some other) :
    first.eraseCore = other.eraseCore :=
  congrArg Value.eraseCore (Option.some.inj (found.symm.trans also))

private theorem trace_at_reached
    (trace : Trace labels sorts (classes environment state policy) (retains policy) state.locals .empty (order state))
    {scope indices} (reached : Reached environment sorts state policy labels scope indices) :
    Nonempty (Trace labels sorts (classes environment state policy) (retains policy) state.locals scope indices) := by
  induction reached with
  | start => exact ⟨trace⟩
  | erased reached value found erased ih =>
    obtain ⟨head⟩ := ih
    cases head with
    | erased _ _ _ rest => exact ⟨rest⟩
    | omitted _ also _ read _ _ => cases erased.symm.trans ((erase_agrees found also).trans read)
    | retained _ also _ read _ _ _ => cases erased.symm.trans ((erase_agrees found also).trans read)
  | omitted reached value found core read absent ih =>
    obtain ⟨head⟩ := ih
    cases head with
    | erased _ also erased _ => cases read.symm.trans ((erase_agrees found also).trans erased)
    | omitted _ _ _ _ _ rest => exact ⟨rest⟩
    | retained _ _ _ _ wanted _ _ => simp only [retains, absent, Option.isSome_none, Bool.false_eq_true] at wanted
  | retained reached value found core read selected ih =>
    obtain ⟨head⟩ := ih
    cases head with
    | erased _ also erased _ => cases read.symm.trans ((erase_agrees found also).trans erased)
    | omitted _ _ _ _ skipped _ => simp only [retains, selected.selected, Option.isSome_some, Bool.true_eq_false] at skipped
    | retained _ also actual readAlso retained chosen rest =>
      have sameCore := Option.some.inj (read.symm.trans ((erase_agrees found also).trans readAlso))
      subst actual
      have sameGrade : selected.formed.profile = chosen.val.profile :=
        congrArg Candidate.profile (chosen.property (selected.unique found read).val)
      exact ⟨sameGrade.symm ▸ rest⟩

private theorem coverage_of_trace
    (trace : Trace labels sorts (classes environment state policy) (retains policy) state.locals .empty (order state)) :
    Covers environment sorts state policy labels := by
  intro scope index tail value core reached found read wanted
  obtain ⟨head⟩ := trace_at_reached trace reached
  cases head with
  | erased _ also erased _ => cases read.symm.trans ((erase_agrees found also).trans erased)
  | omitted _ _ _ _ omitted _ =>
    have equallyRetained := omitted.symm.trans wanted
    cases equallyRetained
  | retained _ also actual readAlso _ chosen _ =>
    have sameCore := Option.some.inj (read.symm.trans ((erase_agrees found also).trans readAlso))
    subst actual
    exact Option.isSome_of_eq_some (readLocal_replay environment sorts state policy (LocalRead.ofUnique chosen))

theorem parameters_of_coverage (covers : Covers environment sorts state policy labels) :
    (SignatureInferredParameters.infer labels sorts state (classes environment state policy) (retains policy)).isSome :=
  (SignatureInferredParameters.infer_iff labels sorts state (classes environment state policy) (retains policy)).mpr
    (trace_of_coverage covers .start)

/-- The existing parameter inference succeeds exactly when every reached
retained origin has its indicated written shape and native operand. -/
theorem parameters_iff :
    (SignatureInferredParameters.infer labels sorts state (classes environment state policy) (retains policy)).isSome ↔
      Covers environment sorts state policy labels :=
  ⟨fun accepted =>
    coverage_of_trace ((SignatureInferredParameters.infer labels sorts state
      (classes environment state policy) (retains policy)).get accepted), parameters_of_coverage⟩

section Requests

variable (labels policy)
  {registry : HeadResolution.Registry signature} {external : SignatureExternalProducts.Host.{u}}
  {full : FullTarget rows (domains.templates C)} {supplier : SignatureCompleteTerms.Supplier registry environment Value}
  {output : SignatureCompleteTerms.OutputReader environment Value} {source : Occurrence registry}
  (reading : ReadingWithOutput environment external full supplier
    (SignatureCompleteSignature.termAdapter environment.localCompiler.identity external) output state.locals source)
  {X : Diagram.{m,m,m} J}
  (parameter : (d : Nat) × state.context.At d) (sortEq : DecidableEq J.Obj)
  (catalog : List (SignatureInferredResultSorts.Candidate sorts X reading.binder.scope))

/-- Use the ordinary inferred-site request with a classifier generated
from written origins and the existing constructor observations. -/
def request : Request sorts X VarLabel state reading :=
  ⟨parameter, labels, classes environment state policy, retains policy, sortEq, catalog⟩

theorem request_provides :
    (request (policy := policy) (labels := labels) reading parameter sortEq catalog).ProvidesInputs := by
  intro Scope prior names origin index core shape grade classified
  let cube := (NativeRead grade core).get classified.2.2
  exact ⟨cube, ((environment.host state.context).read_exact _ _).mp (Option.some_get classified.2.2).symm⟩

/-- A generated operand retains the policy's raw shape, checked in
the exact prior prefix, and the ordinary native host's observed value. -/
theorem input_origin_exact
    (checked : (request (policy := policy) (labels := labels) reading parameter sortEq catalog).Checked)
    (slot : checked.site.parameters.inputs.scope.Variable) :
    let input := checked.inputOrigin slot
    policy (checked.trace.final.origin (checked.trace.rawSlot slot)) = some input.classified.val.shape ∧
      Shape.check sorts input.before.names input.before.prior input.classified.val.shape =
        some ⟨input.classified.val.profile, input.classified.val.reads⟩ ∧
      (environment.host state.context).operand input.core
        (checked.operandTuple (request_provides policy labels reading parameter sortEq catalog) slot) := by
  let input := checked.inputOrigin slot
  exact ⟨input.classified.val.explains.1,
    Shape.check_replay sorts input.before.names input.before.prior ⟨_, input.classified.val.reads⟩,
    (checked.operand_exact (request_provides policy labels reading parameter sortEq catalog) slot).2.2⟩

/-- Request inference is equivalent to the indicated reads at reached
origins and a uniquely selected result sort in the native catalogue. -/
theorem request_iff :
    (request (policy := policy) (labels := labels) reading parameter sortEq catalog).infer.isSome ↔
      Covers environment sorts state policy labels ∧
      ∃ candidate ∈ catalog, environment.localCompiler.identity.converts reading.motive.code candidate.code ∧
        ∀ other ∈ catalog, environment.localCompiler.identity.converts reading.motive.code other.code → other.sort = candidate.sort := by
  have parameters := SignatureInferredParameters.infer_iff labels sorts state (classes environment state policy) (retains policy)
  exact (Request.infer_iff _).trans (and_congr (parameters.symm.trans parameters_iff) Iff.rfl)

theorem request_infers (covers : Covers environment sorts state policy labels)
    (uniqueSort : ∃ candidate ∈ catalog, environment.localCompiler.identity.converts reading.motive.code candidate.code ∧
      ∀ other ∈ catalog, environment.localCompiler.identity.converts reading.motive.code other.code → other.sort = candidate.sort) :
    (request (policy := policy) (labels := labels) reading parameter sortEq catalog).infer.isSome :=
  (request_iff (policy := policy) (labels := labels) reading parameter sortEq catalog).mpr ⟨covers, uniqueSort⟩

end Requests

end
end NatCubical.Glue.Sections.SignatureNativeParameterClassifier
