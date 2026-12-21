import CubicalSignatureLocatedCallFreeReplay

namespace NatCubical.Glue.Sections.SignatureLocatedLetFreeReplay

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open LedgerIteration
open InfinitaryOperands (Slot)
open DeclarativeRaw.Named (Names)
open SignatureGeneratedComputations
open SignatureLocatedClosureDispatch (CallReference LocatedCall taggedCallReader)
open SignatureLocatedClosureDispatch.LocatedCall (NativeCut)
open SignatureLocatedCallFreeReplay (GeneratedOperand generatedSymbolic generated_operand_evaluates native_call_replays_with_generated)
open SignatureOutputComputationAppend (Runtime Installed)
open SignatureLexicalTypeClosure (Value)
open SignatureNestedInfinitary (Resolved)
open SignatureLexicalBoundaryLowering (HeadNames Denotes)
open SignatureIntrinsicBoundaries (Symbolic)
open SignatureIdentityCompiler (Context)
open SignatureCompleteSignature (Locals)
open SignatureComputationScopes (State followWithOutput stepWithOutput)
open SignatureOutputInferredSites (Request)

universe m u

noncomputable section

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Index : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {earlier : AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq}
  {X : Diagram.{m,m,m} J} (old : earlier.Rows X)

set_option hygiene false in
local notation "Before" => earlier.compiled.headers

variable {registry : HeadResolution.Registry (Before).interleaved}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} earlier.written.domains old}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget old (earlier.written.domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier registry environment Value}
  {output : SignatureCompleteTerms.OutputReader environment Value}
  {sites : Index → Site.{m,u} (VarLabel := VarLabel) sorts registry}

set_option hygiene false in
local notation "Adapter" => SignatureCompleteSignature.termAdapter environment.localCompiler.identity external

variable {runtime : Runtime environment external full supplier Adapter output sites X}
  {additions : Additions (J := J) earlier.table (Allocated.table (Token := Token) sites)}
  (installed : Installed runtime additions)

set_option hygiene false in
local notation "Fresh" => Allocated.checked (Token := Token) sites

set_option hygiene false in
local notation "Joined" => Allocated.appendedHeader (Token := Token) sites (Before)

set_option hygiene false in
local notation "Free" => installed.freeRows old

set_option hygiene false in
local notation "Carrier" => installed.step.next.compiled.Free (installed.seed old)

set_option hygiene false in
local notation "Unit" => installed.unit old

variable {scope : DemandScope.{m,m,m} J} {names : Names VarLabel scope.Variable}
  (valuation : scope.Env (Carrier))

section LetScope

variable {initial : State.{u} Value} {root written body : SignatureCompleteTerms.Raw registry}
  (position : Position root (.letE written body)) (reached : State.{u} Value) {value : Value reached.context}

set_option hygiene false in
local notation "Follow" => followWithOutput registry environment external full supplier Adapter output initial

theorem letBody_scope (found : Follow position = some reached)
    (bound : SignatureCompleteTerms.elaborateWithOutput registry environment external full supplier Adapter output
      reached.context reached.locals written = some value) :
    Follow (.descend position .letBody) = some (reached.bind value) := by
  rw [followWithOutput, found, Option.bind_some, stepWithOutput, bound, Option.map_some]

end LetScope

/-- An actual lexical binding and the term representing it in the free
    model observe the same old cube under the canonical unit. -/
structure ObservedBinding {Γ : Context.{u}} {i d} (term : Symbolic (Joined) names i d) (value : Value Γ) where
  cube : (X.carrier i).At d
  denotes : Denotes (Before) environment value cube
  free : DemandTerm.Eval (Free) valuation (term.code.lower C) (((Unit).component i).apply cube)

section BindingSource

variable (heads : HeadNames (Before) registry) {head : Nat} {labels : List Nat}
  {root : SignatureCompleteTerms.Raw registry}
  {written : ∀ branch : Resolved registry head labels, Slot branch.val → SignatureCompleteTerms.Raw registry}
  {position : Position root (.call head labels written)}
  (call : LocatedCall (taggedCallReader (Before) (Fresh) heads) position)
  {Γ : Context.{u}} (lexical : Locals Γ) {value : Value Γ}
  (checked : NativeCut (external := external) (full := full) (supplier := supplier) call output lexical value)
  (children : CallReference.Operands (joined := Joined) (names := names) (selected := call.selected))

/-- The bound cube is the output of the same original row chosen for the
    native constructor, and its named term uses the actual old tag. -/
def observedBindingOfNativeCall
    (denotes : Denotes (Before) environment value (old.output (checked.certificate.row full).val))
    (observes : ∀ slot, DemandTerm.Eval (Free) valuation ((children slot).code.lower C)
        (((Unit).component _).apply (checked.certificate.inputs slot)) ∨
      Nonempty (GeneratedOperand old installed valuation (children slot) (checked.certificate.inputs slot))) :
    ObservedBinding old installed valuation (call.reference.symbolic children) value where
  cube := old.output (checked.certificate.row full).val
  denotes := denotes
  free := native_call_replays_with_generated old installed valuation heads call lexical checked children observes

end BindingSource

namespace ObservedBinding

def regrade {Γ : Context.{u}} {first next : J.Obj × Nat} (grade : first = next)
    {term : Symbolic (Joined) names first.1 first.2} {value : Value Γ}
    (binding : ObservedBinding old installed valuation term value) :
    ObservedBinding old installed valuation
      (cast (congrArg (fun reading : J.Obj × Nat => Symbolic (Joined) names reading.1 reading.2) grade) term) value := by
  cases grade
  exact binding

theorem regrade_cube {Γ : Context.{u}} {first next : J.Obj × Nat} (grade : first = next)
    {term : Symbolic (Joined) names first.1 first.2} {value : Value Γ}
    (binding : ObservedBinding old installed valuation term value) :
    HEq binding.cube (regrade old installed valuation grade binding).cube := by
  cases grade
  rfl

variable {active : State.{u} Value} {source : Occurrence registry}
  {reading : ReadingWithOutput environment external full supplier Adapter output active.locals source}
  {request : Request sorts X VarLabel active reading}
  (inferred : request.Checked) (provides : request.ProvidesInputs)
  (slot : inferred.site.parameters.inputs.scope.Variable)

set_option hygiene false in
local notation "SortAt" => inferred.site.parameters.inputs.scope.sort slot

set_option hygiene false in
local notation "DegreeAt" => inferred.site.parameters.inputs.scope.cube slot

set_option hygiene false in
local notation "Origin" => inferred.trace.final.origin (inferred.trace.rawSlot slot)

variable {term : Symbolic (Joined) names SortAt DegreeAt} {value : Value active.context}
  (binding : ObservedBinding old installed valuation term value)

/-- The inference trace and the native host force the retained cube to
    be the bound value's observed cube at that same lexical origin. -/
theorem retainedCube_exact (atOrigin : active.locals[Origin]? = some value) :
    binding.cube = inferred.operandTuple provides slot := by
  obtain ⟨recorded, erased, observed⟩ := inferred.operand_exact provides slot
  have valueExact := Option.some.inj (atOrigin.symm.trans recorded)
  obtain ⟨core, coreAt, seen⟩ := binding.denotes
  have coreExact := Option.some.inj (coreAt.symm.trans ((congrArg Value.eraseCore valueExact).trans erased))
  have first := ((environment.host active.context).read_exact _ _).mpr (coreExact ▸ seen)
  have next := ((environment.host active.context).read_exact _ _).mpr observed
  exact Option.some.inj (first.symm.trans next)

include binding in
theorem feeds_retained (atOrigin : active.locals[Origin]? = some value) :
    DemandTerm.Eval (Free) valuation (term.code.lower C)
      (((Unit).component SortAt).apply (inferred.operandTuple provides slot)) :=
  (retainedCube_exact old installed valuation inferred provides slot binding atOrigin) ▸ binding.free

include binding in
theorem feeds_let_zero (tail : Locals active.context) (scopeExact : active.locals = value :: tail)
    (retained : Origin = 0) :
    DemandTerm.Eval (Free) valuation (term.code.lower C)
      (((Unit).component SortAt).apply (inferred.operandTuple provides slot)) := by
  apply feeds_retained old installed valuation inferred provides slot binding
  rw [retained, scopeExact]
  rfl

end ObservedBinding

section InstalledInputs

variable (site : Index) (point : runtime.Parameter site)

set_option hygiene false in
local notation "GeneratedHead" => (Joined).signature.head (installed.batch.operation site)

set_option hygiene false in
local notation "Reference" => installed.placement.reference site

private theorem input_profile : (GeneratedHead).inputs = (sites site).parameters.inputs :=
  congrArg Head.inputs (installed.placement.profile site)

def originalSlot (slot : (GeneratedHead).inputs.scope.Variable) : (sites site).parameters.inputs.scope.Variable :=
  cast (congrArg (fun arity : Arity J => arity.scope.Variable) (input_profile old installed site)) slot

private theorem input_transport {first next : Arity J} (same : first = next)
    (tuple : next.scope.Env X) (slot : first.scope.Variable) :
    HEq ((same.symm ▸ tuple : first.scope.Env X) slot)
      (tuple (cast (congrArg (fun arity : Arity J => arity.scope.Variable) same) slot)) := by
  cases same
  rfl

/-- The installed row uses the actual runtime tuple at the transported
    header slot, with its sort and degree retained. -/
theorem batch_input_exact (slot : (GeneratedHead).inputs.scope.Variable) :
    HEq (installed.batch.inputs site point slot) (runtime.inputs site point (originalSlot old installed site slot)) :=
  input_transport (input_profile old installed site) (runtime.inputs site point) slot

variable {active : State.{u} Value} {source : Occurrence registry}
  {reading : ReadingWithOutput environment external full supplier Adapter output active.locals source}
  {request : Request sorts X VarLabel active reading}
  (inferred : request.Checked) (provides : request.ProvidesInputs)

/-- An observed let binding fills the corresponding installed input
    whenever that input is the actual transported retained operand. -/
theorem feeds_installed_input (slot : (GeneratedHead).inputs.scope.Variable)
    (retained : inferred.site.parameters.inputs.scope.Variable)
    (grade : ((GeneratedHead).inputs.scope.sort slot, (GeneratedHead).inputs.scope.cube slot) =
      (inferred.site.parameters.inputs.scope.sort retained, inferred.site.parameters.inputs.scope.cube retained))
    {term : Symbolic (Joined) names ((GeneratedHead).inputs.scope.sort slot) ((GeneratedHead).inputs.scope.cube slot)}
    {value : Value active.context} (binding : ObservedBinding old installed valuation term value)
    (atOrigin : active.locals[inferred.trace.final.origin (inferred.trace.rawSlot retained)]? = some value)
    (inputExact : HEq (installed.batch.inputs site point slot) (inferred.operandTuple provides retained)) :
    DemandTerm.Eval (Free) valuation (term.code.lower C)
      (((Unit).component _).apply (installed.batch.inputs site point slot)) := by
  let moved := ObservedBinding.regrade old installed valuation grade binding
  have inferredAt := ObservedBinding.retainedCube_exact old installed valuation inferred provides retained moved atOrigin
  have sameInput := eq_of_heq ((ObservedBinding.regrade_cube old installed valuation grade binding).trans
    ((heq_of_eq inferredAt).trans inputExact.symm))
  exact sameInput ▸ binding.free

variable (arguments : SignatureNestedBasedMethod.Operands (names := names) (Joined) (Reference))

/-- Compose observations of lexical bindings with the actual generated
    row, whose full cube is fixed by its stored computation. -/
theorem generated_from_bindings
    (values : (GeneratedHead).inputs.scope.Variable → Value active.context)
    (bindings : ∀ slot, ObservedBinding old installed valuation (arguments slot) (values slot))
    (retained : (GeneratedHead).inputs.scope.Variable → inferred.site.parameters.inputs.scope.Variable)
    (grade : ∀ slot, ((GeneratedHead).inputs.scope.sort slot, (GeneratedHead).inputs.scope.cube slot) =
      (inferred.site.parameters.inputs.scope.sort (retained slot), inferred.site.parameters.inputs.scope.cube (retained slot)))
    (origins : ∀ slot, active.locals[inferred.trace.final.origin (inferred.trace.rawSlot (retained slot))]? = some (values slot))
    (inputs : ∀ slot, HEq (installed.batch.inputs site point slot) (inferred.operandTuple provides (retained slot))) :
    DemandTerm.Eval (Free) valuation ((generatedSymbolic old installed site arguments).code.lower C)
      (((Unit).component _).apply (installed.batch.value site point)) :=
  generated_operand_evaluates old installed valuation site point arguments (fun slot =>
    feeds_installed_input old installed valuation site point inferred provides slot (retained slot) (grade slot)
      (bindings slot) (origins slot) (inputs slot))

end InstalledInputs

end

end NatCubical.Glue.Sections.SignatureLocatedLetFreeReplay
