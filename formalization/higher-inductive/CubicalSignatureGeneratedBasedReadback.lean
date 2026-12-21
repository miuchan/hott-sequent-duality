import CubicalSignatureGeneratedBasedMethods

namespace NatCubical.Glue.Sections.SignatureGeneratedBasedMethods

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open SignatureGeneratedComputations
open SignatureComputationScopes (State)
open SignatureOutputDeclarationAppend (Location)
open SignatureOutputDeclarationAppend.Exact (Located Profiles sites)
open SignatureOutputDeclarationScope (locateComputation)
open SignatureOutputInheritedMethodReader (Printing)
open SignatureOutputInferredSites (Request)
open SignatureNestedBasedMethod (methodLocation methodLocation_selected)
open SignatureLexicalTypeClosure (Value)
open SignatureSurface (Synthesized)
open SignatureInferredComputationAssembly (BetaSites)
open DeclarativeRaw.Named (Names)
open LedgerIteration

universe m u

noncomputable section

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  (current : SignatureDynamicComputationSource.State C sorts sortEq VarLabel Token)
  (printing : Printing current.stage)

set_option hygiene false in
local notation "Registry" => printing.registry current.stage

variable {written : List (SignatureLargeFormations.Raw (SignatureCompleteTerms.Raw Registry))}

/-- Invert the actual route, recovering the lexical occurrence and
    the proof that its address extends the parent's one beta-method edge. -/
theorem childLocation_exact {parent child : Location current (registry := Registry) written}
    (routed : childLocation current printing parent = some child) :
    ∃ (occurrence : Occurrence Registry) (point motive : SignatureCompleteTerms.Raw Registry)
      (source : parent.source = .jBeta point motive occurrence.raw),
      child = methodLocation current parent occurrence source := by
  unfold childLocation at routed
  split at routed
  · rename_i point motive method source
    obtain ⟨childRead, _, same⟩ := Option.map_eq_some_iff.mp routed
    exact ⟨childRead.val, point, motive,
      source.trans (congrArg (Occurrence.jBeta point motive) (Occurrence.read_exact.mp childRead.property)), same.symm⟩
  · cases routed

variable {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} current.stage.written.domains current.rows}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget current.rows (current.stage.written.domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier Registry environment Value}
  {output : SignatureCompleteTerms.OutputReader environment Value}

set_option hygiene false in
local notation "Adapter" => SignatureCompleteSignature.termAdapter environment.localCompiler.identity external

set_option hygiene false in
local notation "ReadingAt" => ReadingWithOutput environment external full supplier Adapter output

set_option hygiene false in
local notation "ScopedReading" occurrence:arg => (state : State.{u} Value) × ReadingAt state.locals occurrence

/-- Extract the method core from its actual checked beta reading. -/
def methodCore {state : State.{u} Value} {occurrence : Occurrence Registry}
    (reading : ReadingAt state.locals occurrence) : Option (Synthesized state.context) :=
  match reading with
  | .elimination _ => none
  | .computation beta => some beta.inputs.methodValue

variable (initial : State.{u} Value)

/-- A successful routed child holds exactly the same lexical state and
    actual erased core as the parent's checked native method. -/
theorem routed_method_exact {parent child : Location current (registry := Registry) written}
    (routed : childLocation current printing parent = some child)
    (atParent : ScopedReading parent.source) (atChild : ScopedReading child.source)
    (parentLocated : locateComputation Registry environment external full supplier output initial
      parent.declaration parent.position = some atParent)
    (childLocated : locateComputation Registry environment external full supplier output initial
      child.declaration child.position = some atChild) :
    (⟨atChild.1, atChild.2.lexicalValue.eraseCore⟩ : (active : State.{u} Value) × Option (Synthesized active.context)) =
      ⟨atParent.1, methodCore current printing atParent.2⟩ := by
  obtain ⟨occurrence, point, motive, source, route⟩ := childLocation_exact current printing routed
  subst child
  rcases parent with ⟨root, declaration, original, position⟩
  cases source
  rcases atParent with ⟨scope, reading⟩
  cases reading with
  | computation beta =>
    obtain ⟨exactChild, same, erased⟩ := methodLocation_selected current environment external full supplier output
      initial ⟨root, declaration, .jBeta point motive occurrence.raw, position⟩ occurrence rfl scope beta parentLocated
      atChild childLocated
    cases same
    exact congrArg (Sigma.mk scope) erased

section OperandCoherence

private theorem observed_operand_heq {state : State.{u} Value} (core : Synthesized state.context)
    {first next : J.Obj × Nat} (same : first = next)
    {left : (current.carrier.carrier first.1).At first.2} {right : (current.carrier.carrier next.1).At next.2}
    (leftAt : (environment.host state.context).operand core left)
    (rightAt : (environment.host state.context).operand core right) : HEq left right := by
  cases same
  have leftRead := ((environment.host state.context).read_exact core left).mpr leftAt
  have rightRead := ((environment.host state.context).read_exact core right).mpr rightAt
  exact heq_of_eq (Option.some.inj (leftRead.symm.trans rightRead))

variable {first next : State.{u} Value} {firstSource nextSource : Occurrence Registry}
  {firstRead : ReadingAt first.locals firstSource} {nextRead : ReadingAt next.locals nextSource}
  {firstRequest : Request sorts current.carrier VarLabel first firstRead}
  {nextRequest : Request sorts current.carrier VarLabel next nextRead}
  (firstCheck : firstRequest.Checked) (nextCheck : nextRequest.Checked)
  (firstProvides : firstRequest.ProvidesInputs) (nextProvides : nextRequest.ProvidesInputs)
  (firstSlot : firstCheck.site.parameters.inputs.scope.Variable) (nextSlot : nextCheck.site.parameters.inputs.scope.Variable)

/-- At a common lexical state, a retained origin and its grade uniquely
    determine the operand cube, independently of profile inference. -/
theorem operand_heq_of_origin (scope : first = next)
    (origin : firstCheck.trace.final.origin (firstCheck.trace.rawSlot firstSlot) =
      nextCheck.trace.final.origin (nextCheck.trace.rawSlot nextSlot))
    (grade : (firstCheck.site.parameters.inputs.scope.sort firstSlot, firstCheck.site.parameters.inputs.scope.cube firstSlot) =
      (nextCheck.site.parameters.inputs.scope.sort nextSlot, nextCheck.site.parameters.inputs.scope.cube nextSlot)) :
    HEq (firstCheck.operandTuple firstProvides firstSlot) (nextCheck.operandTuple nextProvides nextSlot) := by
  subst next
  obtain ⟨firstAt, firstCore, firstObserved⟩ := firstCheck.operand_exact firstProvides firstSlot
  obtain ⟨nextAt, nextCore, nextObserved⟩ := nextCheck.operand_exact nextProvides nextSlot
  have sameLookup := congrArg (fun index : Nat => first.locals[index]?) origin
  have sameValue := Option.some.inj (firstAt.symm.trans (sameLookup.trans nextAt))
  have sameCore := Option.some.inj (firstCore.symm.trans ((congrArg Value.eraseCore sameValue).trans nextCore))
  exact observed_operand_heq current (environment := environment) (nextCheck.inputOrigin nextSlot).core
    grade (sameCore ▸ firstObserved) nextObserved

end OperandCoherence

section Selected

variable {Index : Type m} (locations : Index → Location current (registry := Registry) written)

set_option hygiene false in
local notation "Reached" => Located (environment := environment) (external := external)
  (full := full) (supplier := supplier) (output := output) current initial locations

variable (requests : ∀ position (located : Reached position),
  Request sorts current.carrier VarLabel located.val.1 located.val.2)
  (profiles : Profiles current initial locations requests)
  (parent : BetaSites (sites current initial locations requests profiles)) (child : Index)
  (ready : ReadAt current printing initial locations requests profiles parent child)

include ready in
theorem ReadAt.native_method_exact :
    (⟨(profiles child).1.val.1, (profiles child).1.val.2.lexicalValue.eraseCore⟩ :
      (active : State.{u} Value) × Option (Synthesized active.context)) =
    ⟨(profiles parent.val).1.val.1, methodCore current printing (profiles parent.val).1.val.2⟩ :=
  routed_method_exact current printing initial ready.routed (profiles parent.val).1.val (profiles child).1.val
    (profiles parent.val).1.property (profiles child).1.property

include ready in
theorem ReadAt.native_scope_exact : (profiles child).1.val.1 = (profiles parent.val).1.val.1 :=
  congrArg Sigma.fst (native_method_exact current printing initial locations requests profiles parent child ready)

set_option hygiene false in
local notation "Sites" => sites current initial locations requests profiles

set_option hygiene false in
local notation "Joined" => Allocated.appendedHeader (Token := Token) (withCompanions Sites) current.stage.compiled.headers

set_option hygiene false in
local notation "Reference" => Allocated.appended_reference (Token := Token) (withCompanions Sites) current.stage.compiled.headers (.inl child)

set_option hygiene false in
local notation "ChildHead" => (Joined).signature.head (Reference).val

private theorem childInputs : (ChildHead).inputs = (profiles child).2.site.parameters.inputs :=
  congrArg Head.inputs (Allocated.appended_head_exact (Token := Token) (withCompanions Sites) current.stage.compiled.headers (.inl child))

def inferredChildSlot (slot : (ChildHead).inputs.scope.Variable) : (profiles child).2.site.parameters.inputs.scope.Variable :=
  cast (congrArg (fun arity : Arity J => arity.scope.Variable) (childInputs current printing initial locations requests profiles child)) slot

private theorem grade_cast {first next : Arity J} (same : first = next) (slot : first.scope.Variable) :
    let target := cast (congrArg (fun item : Arity J => item.scope.Variable) same) slot
    (next.scope.sort target, next.scope.cube target) = (first.scope.sort slot, first.scope.cube slot) := by
  cases same
  rfl

/-- Moving a joined slot back to the child's original trace preserves its grade. -/
theorem inferredChildSlot_grade (slot : (ChildHead).inputs.scope.Variable) :
    let inferred := inferredChildSlot current printing initial locations requests profiles child slot
    ((profiles child).2.site.parameters.inputs.scope.sort inferred,
      (profiles child).2.site.parameters.inputs.scope.cube inferred) =
        ((ChildHead).inputs.scope.sort slot, (ChildHead).inputs.scope.cube slot) :=
  grade_cast (childInputs current printing initial locations requests profiles child) slot

/-- The installed child argument selected by a header slot is the same
    lexical cube as the actual parent capture for that slot. -/
theorem ReadAt.operand_exact
    (childProvides : (requests child (profiles child).1).ProvidesInputs)
    (parentProvides : (requests parent.val (profiles parent.val).1).ProvidesInputs)
    (slot : (ChildHead).inputs.scope.Variable) :
    HEq ((profiles child).2.operandTuple childProvides (inferredChildSlot current printing initial locations requests profiles child slot))
      ((profiles parent.val).2.operandTuple parentProvides (ready.operands slot).typed) :=
  operand_heq_of_origin current printing (profiles child).2 (profiles parent.val).2 childProvides parentProvides
    (inferredChildSlot current printing initial locations requests profiles child slot) (ready.operands slot).typed
    (native_scope_exact current printing initial locations requests profiles parent child ready)
    (ready.operands slot).origin.symm
    ((grade_cast (childInputs current printing initial locations requests profiles child) slot).trans (ready.operands slot).profile.symm)

end Selected

end

end NatCubical.Glue.Sections.SignatureGeneratedBasedMethods
