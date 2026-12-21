import CubicalSignatureNestedBasedMethod
import CubicalSignatureOutputInheritedMethodReader

namespace NatCubical.Glue.Sections.SignatureGeneratedBasedMethods

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open DeclarativeRaw.Named (Names)
open SignatureGeneratedComputations
open SignatureComputationScopes (State)
open SignatureLexicalTypeClosure (Value)
open SignatureOutputDeclarationAppend (Location)
open SignatureOutputDeclarationAppend.Exact (Located Profiles sites)
open SignatureOutputInferredSites (Request)
open SignatureOutputInheritedMethodReader (Printing)
open SignatureOutputInheritedMethod (OperandFit operandFit operandFit_replay capture)
open SignatureInferredComputationAssembly (BetaSites generatedPair)
open SignatureGeneratedComputationGuards (NamesAtBeta)
open SignatureAppendedComputationGuards (variables)
open SignatureIntrinsicBoundaries (Symbolic)
open LedgerIteration

universe m u

noncomputable section

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Index : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  (current : SignatureDynamicComputationSource.State C sorts sortEq VarLabel Token)
  (printing : Printing current.stage)

set_option hygiene false in
local notation "Before" => current.stage.compiled.headers
set_option hygiene false in
local notation "Registry" => printing.registry current.stage

variable {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} current.stage.written.domains current.rows}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget current.rows (current.stage.written.domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier Registry environment Value}
  {output : SignatureCompleteTerms.OutputReader environment Value}
  {written : List (SignatureLargeFormations.Raw (SignatureCompleteTerms.Raw Registry))}
  (initial : State.{u} Value) (locations : Index → Location current (registry := Registry) written)

set_option hygiene false in
local notation "Reached" => Located (environment := environment) (external := external)
  (full := full) (supplier := supplier) (output := output) current initial locations

/-- The lexical position itself determines the possible generated
child. Arguments, roots and declaration addresses stay in their
original dependent indices. -/
def childLocation (parent : Location current (registry := Registry) written) :
    Option (Location current (registry := Registry) written) :=
  match source : parent.source with
  | .jBeta point motive method =>
    (Occurrence.read method).attach.map fun child =>
      SignatureNestedBasedMethod.methodLocation current parent child.val
        (source.trans (congrArg (Occurrence.jBeta point motive) (Occurrence.read_exact.mp child.property)))
  | .j .. => none

variable (requests : ∀ position (located : Reached position),
  Request sorts current.carrier VarLabel located.val.1 located.val.2)
  (profiles : Profiles current initial locations requests)

set_option hygiene false in
local notation "Sites" => sites current initial locations requests profiles
set_option hygiene false in
local notation "Expanded" => withCompanions (Sites)
set_option hygiene false in
local notation "Joined" => Allocated.appendedHeader (Token := Token) Expanded (Before)
set_option hygiene false in
local notation "Fresh" => Allocated.checked (Token := Token) Expanded
set_option hygiene false in
local notation "ReferenceAt" child:arg => Allocated.appended_reference (Token := Token) Expanded (Before) (.inl child)
set_option hygiene false in
local notation "ChildHead" child:arg => (Joined).signature.head (ReferenceAt child).val

variable (parent : BetaSites (Sites))

set_option hygiene false in
local notation "Pair" => generatedPair (Sites) parent
set_option hygiene false in
local notation "ParentCheck" => (profiles parent.val).2

variable (spelling : NamesAtBeta (Token := Token) Expanded Pair)

set_option hygiene false in
local notation "Variables" => variables current.stage Expanded Pair spelling

section Child

variable (child : Index)

private theorem child_arity :
    (ChildHead child).inputs = (profiles child).2.site.parameters.inputs :=
  congrArg Head.inputs (Allocated.appended_head_exact (Token := Token) Expanded (Before) (.inl child))

/-- The child parameter has the original child's lexical origin.
The fit is then found in the actual trace of the calling beta. -/
def sourceIndex (slot : (ChildHead child).inputs.scope.Variable) : Nat :=
  let moved := cast (congrArg (fun arity : Arity J => arity.scope.Variable)
    (child_arity current printing initial locations requests profiles child)) slot
  (profiles child).2.trace.final.origin ((profiles child).2.trace.rawSlot moved)

def slotGrade (slot : (ChildHead child).inputs.scope.Variable) : J.Obj × Nat :=
  ((ChildHead child).inputs.scope.sort slot, (ChildHead child).inputs.scope.cube slot)

set_option hygiene false in
local notation "Grade" => slotGrade current printing initial locations requests profiles child
set_option hygiene false in
local notation "Origin" => sourceIndex current printing initial locations requests profiles child
set_option hygiene false in
local notation "Fits" slot:arg => OperandFit printing.oldRoot printing.token ParentCheck (Origin slot) (Grade slot)
set_option hygiene false in
local notation "FitRead" slot:arg => operandFit printing.oldRoot printing.token ParentCheck (Origin slot) (Grade slot)

structure ReadAt where
  routed : childLocation current printing (locations parent.val) = some (locations child)
  grade : ((ChildHead child).sort, (ChildHead child).cube) = ((Pair).sort, (Pair).degree)
  operands : ∀ slot, Fits slot

def readAt : Option (ReadAt current printing initial locations requests profiles parent child) := by
  classical
  exact if route : childLocation current printing (locations parent.val) = some (locations child) then
    if grade : ((ChildHead child).sort, (ChildHead child).cube) = ((Pair).sort, (Pair).degree) then
      if found : ∀ slot, (FitRead slot).isSome then
        some ⟨route, grade, fun slot => (FitRead slot).get (found slot)⟩
      else none
    else none
  else none

theorem readAt_replay (ready : ReadAt current printing initial locations requests profiles parent child) :
    readAt current printing initial locations requests profiles parent child = some ready := by
  classical
  have selected (slot : (ChildHead child).inputs.scope.Variable) : FitRead slot = some (ready.operands slot) :=
    operandFit_replay _ _ _ (ready.operands slot)
  unfold readAt
  rw [dite_eq_left ready.routed, dite_eq_left ready.grade,
    dite_eq_left (fun slot => Option.isSome_of_eq_some (selected slot))]
  refine congrArg some ?_
  obtain ⟨route, grade, operands⟩ := ready
  congr
  funext slot
  exact Option.get_of_eq_some _ (selected slot)

namespace ReadAt

variable (ready : ReadAt current printing initial locations requests profiles parent child)

def operandsCode (slot : (ChildHead child).inputs.scope.Variable) :
    Symbolic (Joined) (Variables) (Grade slot).1 (Grade slot).2 :=
  (capture printing.oldRoot printing.token ParentCheck (Sites) parent rfl spelling
    (ready.operands slot)).symbolic (Before) (Fresh)

def namedCall : Symbolic (Joined) (Variables) (ChildHead child).sort (ChildHead child).cube :=
  SignatureNestedBasedMethod.callAt (Joined) (ReferenceAt child)
    (operandsCode current printing initial locations requests profiles parent spelling child ready)

def symbolic : Symbolic (Joined) (Variables) (Pair).sort (Pair).degree :=
  cast (congrArg (fun grade : J.Obj × Nat => Symbolic (Joined) (Variables) grade.1 grade.2) ready.grade)
    (namedCall current printing initial locations requests profiles parent spelling child ready)

end ReadAt

end Child

abbrev Reading := Σ child, ReadAt current printing initial locations requests profiles parent child

/-- The selected family is searched for the actual method address.
A successful result names that child and retains its exact inverse
lookup in the original family. -/
def read : Option (Reading current printing initial locations requests profiles parent) := by
  classical
  let candidates := fun child => readAt current printing initial locations requests profiles parent child
  exact if found : ∃ child, (candidates child).isSome then
    some ⟨Classical.choose found, (candidates (Classical.choose found)).get (Classical.choose_spec found)⟩
  else none

theorem read_iff : (read current printing initial locations requests profiles parent).isSome ↔
    Nonempty (Reading current printing initial locations requests profiles parent) := by
  constructor
  · intro found
    exact ⟨(read current printing initial locations requests profiles parent).get found⟩
  · rintro ⟨⟨child, packet⟩⟩
    classical
    unfold read
    have available : ∃ next, (readAt current printing initial locations requests profiles parent next).isSome :=
      ⟨child, Option.isSome_of_eq_some (readAt_replay current printing initial locations requests profiles parent child packet)⟩
    rw [dite_eq_left available]
    rfl

theorem read_exact {packet : Reading current printing initial locations requests profiles parent}
    (found : read current printing initial locations requests profiles parent = some packet) :
    readAt current printing initial locations requests profiles parent packet.1 = some packet.2 := by
  classical
  unfold read at found
  dsimp only at found
  split at found
  · obtain rfl := Option.some.inj found
    exact (Option.some_get _).symm
  · cases found

theorem read_replay_unique {child : Index} (packet : ReadAt current printing initial locations requests profiles parent child)
    (unique : ∀ next, childLocation current printing (locations parent.val) = some (locations next) → next = child) :
    read current printing initial locations requests profiles parent = some ⟨child, packet⟩ := by
  cases found : read current printing initial locations requests profiles parent with
  | none =>
    have possible := (read_iff current printing initial locations requests profiles parent).mpr ⟨⟨child, packet⟩⟩
    rw [found] at possible
    cases possible
  | some other =>
    rcases other with ⟨next, supplied⟩
    have same := unique next supplied.routed
    subst next
    have chosen := read_exact current printing initial locations requests profiles parent found
    have same := Option.some.inj ((readAt_replay current printing initial locations requests profiles parent child packet).symm.trans chosen)
    cases same
    rfl

def Reading.symbolic (packet : Reading current printing initial locations requests profiles parent) :
    Symbolic (Joined) (Variables) (Pair).sort (Pair).degree :=
  packet.2.symbolic current printing initial locations requests profiles parent spelling packet.1

end
end NatCubical.Glue.Sections.SignatureGeneratedBasedMethods
