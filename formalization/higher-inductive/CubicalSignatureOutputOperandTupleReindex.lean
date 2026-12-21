import CubicalSignatureOutputRequestReindex
import CubicalSignatureComputationScopeReindex

namespace NatCubical.Glue.Sections.SignatureOutputInferredSites.Request.Pullback

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler
open LedgerIteration
open DeclarativeRaw.Named (Names)
open SignatureLexicalTypeClosure (Value)
open SignatureComputationScopes (State)
open SignatureComputationScopeReindex (ScopeMap ValueRelation)
open SignatureSurface (Synthesized)
open SignatureGeneratedComputations (Occurrence ReadingWithOutput Parameters)
open SignatureInferredParameters (Labels Trace PrefixState order)
open SignatureInferredParameters.Reindex (Replayed)

universe m u

noncomputable section

variable {J : SortCategory.{m,m}} {signature : InterleavedSignature J}
  {registry : HeadResolution.Registry signature}
  {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  {records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains records}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget records (domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier registry environment Value}
  {output : SignatureCompleteTerms.OutputReader environment Value}
  {SortLabel VarLabel : Type m} {sorts : Names SortLabel J.Obj} {X : Diagram.{m,m,m} J}

set_option hygiene false in
local notation "ReadingAt" => ReadingWithOutput environment external full supplier
  (SignatureCompleteSignature.termAdapter environment.localCompiler.identity external) output

variable {before after : State.{u} Value} {occurrence : Occurrence registry}
  {sourceReading : ReadingAt before.locals occurrence} {targetReading : ReadingAt after.locals occurrence}
  {source : Request sorts X VarLabel before sourceReading} {target : Request sorts X VarLabel after targetReading}
  {old : source.Checked} {contextChange : Map after.context before.context}
  {binderChange : Map targetReading.binder.scope sourceReading.binder.scope}
  (data : Pullback source target old contextChange binderChange)

set_option hygiene false in
local notation "FirstArity" => old.site.parameters.inputs
set_option hygiene false in
local notation "NextArity" => data.checked.site.parameters.inputs

theorem arity_exact : FirstArity = NextArity :=
  (congrArg Parameters.inputs data.parameters_exact).symm

/-- The original operand slot is transported along equality of the
actual dependent arity returned by the target request. -/
def targetSlot (slot : (FirstArity).scope.Variable) : (NextArity).scope.Variable :=
  cast (congrArg (fun arity : Arity J => arity.scope.Variable) data.arity_exact) slot

private theorem slot_profile {first next : Arity J} (same : first = next)
    (slot : first.scope.Variable) :
    let shifted := cast (congrArg (fun arity : Arity J => arity.scope.Variable) same) slot
    (first.scope.sort slot, first.scope.cube slot) = (next.scope.sort shifted, next.scope.cube shifted) := by
  cases same
  rfl

theorem targetSlot_profile (slot : (FirstArity).scope.Variable) :
    ((FirstArity).scope.sort slot, (FirstArity).scope.cube slot) =
      ((NextArity).scope.sort (data.targetSlot slot), (NextArity).scope.cube (data.targetSlot slot)) :=
  slot_profile data.arity_exact slot

section Labels

variable {nextLabels : Labels VarLabel} (sameLabels : source.labels = nextLabels)
  (replayed : Replayed old.trace target.classes target.retain after.locals (order after))

private def labeled :
    SignatureInferredParameters.Trace nextLabels sorts target.classes target.retain after.locals PrefixState.empty (order after) :=
  sameLabels ▸ replayed.trace

private theorem labeled_origin
    (same : (FirstArity) = (labeled sameLabels replayed).parameters.inputs)
    (slot : (FirstArity).scope.Variable) :
    (labeled sameLabels replayed).final.origin
        ((labeled sameLabels replayed).rawSlot (cast (congrArg (fun arity : Arity J => arity.scope.Variable) same) slot)) =
      old.trace.final.origin (old.trace.rawSlot slot) := by
  cases sameLabels
  exact replayed.slot_origin slot

private theorem labeled_inputName
    (same : (FirstArity) = (labeled sameLabels replayed).parameters.inputs) (name : VarLabel) :
    (labeled sameLabels replayed).inputNames.lookup name =
      (old.trace.inputNames.lookup name).map (cast (congrArg (fun arity : Arity J => arity.scope.Variable) same)) := by
  cases sameLabels
  exact replayed.inputName_lookup name

end Labels

theorem targetSlot_origin (slot : (FirstArity).scope.Variable) :
    data.checked.trace.final.origin (data.checked.trace.rawSlot (data.targetSlot slot)) =
      old.trace.final.origin (old.trace.rawSlot slot) :=
  labeled_origin data.labels (data.trace.runInferred data.length) data.arity_exact slot

theorem inputName_lookup (name : VarLabel) :
    data.checked.trace.inputNames.lookup name = (old.trace.inputNames.lookup name).map data.targetSlot :=
  labeled_inputName data.labels (data.trace.runInferred data.length) data.arity_exact name

/-- Move a cube to the exact dependent grade of the transported slot. -/
def targetCube (slot : (FirstArity).scope.Variable)
    (cube : (Y.carrier ((FirstArity).scope.sort slot)).At ((FirstArity).scope.cube slot)) :
    (Y.carrier ((NextArity).scope.sort (data.targetSlot slot))).At ((NextArity).scope.cube (data.targetSlot slot)) :=
  cast (congrArg (fun grade : J.Obj × Nat => (Y.carrier grade.1).At grade.2) (data.targetSlot_profile slot)) cube

section Observations

variable {agrees : ValueRelation.{u}} (scope : ScopeMap agrees before after)
  (transported : Pullback source target old scope.change binderChange)

/-- Under the native scope substitution, compare observations of the
actual related locals after erasure. The record model is fixed. -/
def OperandObservationReplay : Prop :=
  ∀ {i d} {first : Value before.context} {next : Value after.context}
    {firstCore : Synthesized before.context} {nextCore : Synthesized after.context}
    {cube : (Y.carrier i).At d},
    agrees scope.change first next →
    first.eraseCore = some firstCore → next.eraseCore = some nextCore →
    (environment.host before.context).operand firstCore cube →
    (environment.host after.context).operand nextCore cube

/-- Match the two actual retained local values at the same lexical
index. The proof uses the alignment stored by the scope map. -/
theorem relatedInput (slot : (FirstArity).scope.Variable) :
    agrees scope.change (old.inputOrigin slot).value
      (transported.checked.inputOrigin (transported.targetSlot slot)).value := by
  let first := old.inputOrigin slot
  let next := transported.checked.inputOrigin (transported.targetSlot slot)
  obtain ⟨shifted, found, related⟩ := scope.locals.lookup first.found
  have same := congrArg (fun index => after.locals[index]?) (transported.targetSlot_origin slot).symm
  have nativeAt := same.trans next.found
  exact Option.some.inj (found.symm.trans nativeAt) ▸ related

private theorem operand_cast {first next : J.Obj × Nat} (same : first = next)
    (core : Synthesized after.context) (cube : (Y.carrier first.1).At first.2)
    (seen : (environment.host after.context).operand core cube) :
    (environment.host after.context).operand core
      (cast (congrArg (fun grade : J.Obj × Nat => (Y.carrier grade.1).At grade.2) same) cube) := by
  cases same
  exact seen

/-- Reindex the actual original tuple one typed input at a time.
The target host returns exactly the same model cube at the transported
grade. No global target operand availability is needed for this read. -/
theorem operandRead_exact (observes : OperandObservationReplay (environment := environment) scope)
    (provided : source.ProvidesInputs) (slot : (FirstArity).scope.Variable) :
    (environment.host after.context).read
        (transported.checked.inputOrigin (transported.targetSlot slot)).core =
      some (transported.targetCube slot (old.operandTuple provided slot)) := by
  let next := transported.checked.inputOrigin (transported.targetSlot slot)
  obtain ⟨_, erased, read⟩ := old.operand_exact provided slot
  have shifted := observes (relatedInput scope transported slot) erased next.read read
  have exact := operand_cast (environment := environment) (transported.targetSlot_profile slot)
    next.core (old.operandTuple provided slot) shifted
  exact ((environment.host after.context).read_exact _ _).mpr exact

theorem operandTuple_at (observes : OperandObservationReplay (environment := environment) scope)
    (provided : source.ProvidesInputs) (providedTarget : target.ProvidesInputs)
    (slot : (FirstArity).scope.Variable) :
    transported.checked.operandTuple providedTarget (transported.targetSlot slot) =
      transported.targetCube slot (old.operandTuple provided slot) := by
  have exact := ((environment.host after.context).read_exact _ _).mpr
    ((transported.checked.operand_exact providedTarget (transported.targetSlot slot)).2.2)
  exact Option.some.inj (exact.symm.trans (operandRead_exact scope transported observes provided slot))

private theorem tuple_eq_of_slots {first next : Arity J} (same : first = next)
    (old : first.scope.Env Y) (new : next.scope.Env Y)
    (aligned : ∀ slot : first.scope.Variable,
      new (cast (congrArg (fun arity : Arity J => arity.scope.Variable) same) slot) =
        cast (congrArg (fun grade : J.Obj × Nat => (Y.carrier grade.1).At grade.2) (slot_profile same slot)) (old slot)) :
    new = cast (congrArg (fun arity : Arity J => arity.scope.Env Y) same) old := by
  cases same
  exact funext aligned

theorem operandTuple_eq (observes : OperandObservationReplay (environment := environment) scope)
    (provided : source.ProvidesInputs) (providedTarget : target.ProvidesInputs) :
    transported.checked.operandTuple providedTarget =
      cast (congrArg (fun arity : Arity J => arity.scope.Env Y) transported.arity_exact) (old.operandTuple provided) :=
  tuple_eq_of_slots transported.arity_exact _ _ (operandTuple_at scope transported observes provided providedTarget)

end Observations

end

end NatCubical.Glue.Sections.SignatureOutputInferredSites.Request.Pullback
