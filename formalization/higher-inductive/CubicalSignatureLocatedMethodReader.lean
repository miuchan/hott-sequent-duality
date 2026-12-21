import CubicalSignatureLocatedBasedMethod
import CubicalSignatureLocatedClosureDispatch
import CubicalSignatureClosureWidening
import CubicalSignatureOutputRepresentedMethodDriver

namespace NatCubical.Glue.Sections.SignatureLocatedMethodReader

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open DeclarativeRaw.Named (Names)
open SignatureGeneratedComputations
open SignatureComputationScopes (State)
open SignatureLexicalTypeClosure (Value)
open SignatureOutputDeclarationAppend (Location)
open SignatureOutputDeclarationAppend.Exact (Located Profiles sites)
open SignatureOutputInferredSites (Request)
open SignatureOutputInheritedMethodReader (Printing)
open SignatureInferredComputationAssembly (BetaSites generatedPair generated_beta)
open SignatureGeneratedComputationGuards (NamesAtBeta)
open SignatureAppendedComputationGuards (variables)
open SignatureIntrinsicBoundaries (Symbolic Local)
open SignatureSymbolicClosures (Closure)
open LedgerIteration

universe m u

noncomputable section

section OldScope

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {earlier : AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq}
  (printing : Printing earlier)
  {Root Label : Type m} {table : Table SortLabel VarLabel Token Root Label} (fresh : Table.Checked sorts table)
  {scope : DemandScope.{m,m,m} J} (names : Names VarLabel scope.Variable)

set_option hygiene false in
local notation "Prior" => earlier.compiled.headers
set_option hygiene false in
local notation "Widened" => Table.appendChecked earlier.table table sorts (Prior) fresh
set_option hygiene false in
local notation "OldNames" => SignatureLexicalBoundaryLowering.HeadNames.numeric (Prior) printing.oldRoot printing.token

/-- The inherited closure checker reads the original node and the
symbolic stack in the current header. The native lexical context and
the route to the node are absent from this query. -/
noncomputable abbrev unchangedNode (node : SignatureCompleteTerms.Raw (printing.registry earlier))
    (entries : List (Option (Closure (Widened) names))) : Option (Closure (Widened) names) := by
  classical
  exact if ready : ∃ old : List (Option (Closure (Prior) names)), SignatureClosureWidening.stack fresh old = entries ∧
    (SignatureSymbolicClosures.normalize (Prior) names (printing.registry earlier) (OldNames)
      (SignatureNestedInheritedOperands.structural printing names) old node).isSome then
    let normalized := (SignatureSymbolicClosures.normalize (Prior) names (printing.registry earlier) (OldNames)
      (SignatureNestedInheritedOperands.structural printing names) (Classical.choose ready) node).get
        (Classical.choose_spec ready).2
    some (SignatureClosureWidening.closure fresh normalized.value)
  else none

end OldScope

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
local notation "Method" => (Pair).method
set_option hygiene false in
local notation "ParentCheck" => (profiles parent.val).2

variable (spelling : NamesAtBeta (Token := Token) Expanded Pair)

set_option hygiene false in
local notation "Variables" => variables current.stage Expanded Pair spelling
set_option hygiene false in
local notation "Stack" => List (Option (Closure (Joined) (Variables)))
set_option hygiene false in
local notation "OldStack" => List (Option (Closure (Before) (Variables)))

theorem parent_source : (locations parent.val).source = .jBeta (Pair).point (Pair).motive (Pair).method := by
  change (Expanded (.inl parent.val)).source = _
  rw [← generated_beta (Sites) parent]
  exact (Pair).source

/-- Compare the full dependent declaration address obtained by following
the method path, including the actual ordinal of every subterm. -/
def routedLocation (occurrence : Occurrence Registry) (relative : Position Method occurrence.raw) :
    Location current (registry := Registry) written :=
  SignatureLocatedBasedMethod.descendantLocation current (locations parent.val) occurrence
    (parent_source current printing initial locations requests profiles parent) relative

section Capture

variable (entries : Stack) (child : Index)

set_option hygiene false in
local notation "Locals" => SignatureSymbolicClosures.visible (Joined) (Variables) entries

variable (occurrence : Occurrence Registry) (relative : Position Method occurrence.raw)

/-- A generated call is licensed to use a selected location and only
the operands successfully read in that location's symbolic scope. -/
structure CallAt where
  routed : routedLocation current printing initial locations requests profiles parent occurrence relative = locations child
  arguments : SignatureLocatedBasedMethod.ScopedOperands current printing initial locations requests profiles child (Locals)

def readAt : Option (CallAt current printing initial locations requests profiles parent spelling entries child occurrence relative) := by
  classical
  exact if route : routedLocation current printing initial locations requests profiles parent occurrence relative = locations child then
    (SignatureLocatedBasedMethod.readScopedOperands current printing initial locations requests profiles child (Locals)).map
      fun arguments => ⟨route, arguments⟩
  else none

theorem readAt_replay (chosen : CallAt current printing initial locations requests profiles parent spelling entries child occurrence relative) :
    readAt current printing initial locations requests profiles parent spelling entries child occurrence relative = some chosen := by
  classical
  unfold readAt
  rw [dite_eq_left chosen.routed, SignatureLocatedBasedMethod.readScopedOperands_replay _ _ _ _ _ _ _ _ chosen.arguments]
  rfl

/-- Matching the written subterm alone cannot authorize a call at
another declaration or another typed position in the same declaration. -/
theorem readAt_rejects_wrong_location
    (different : routedLocation current printing initial locations requests profiles parent occurrence relative ≠ locations child) :
    readAt current printing initial locations requests profiles parent spelling entries child occurrence relative = none := by
  classical
  unfold readAt
  rw [dite_eq_right different]

def CallAt.symbolic (chosen : CallAt current printing initial locations requests profiles parent spelling entries child occurrence relative) :
    Symbolic (Joined) (Variables) (ChildHead child).sort (ChildHead child).cube :=
  SignatureLocatedBasedMethod.scopedCall current printing initial locations requests profiles child (Locals) chosen.arguments

end Capture

abbrev LocatedCall (occurrence : Occurrence Registry) (relative : Position Method occurrence.raw) (entries : Stack) :=
  Σ child, CallAt current printing initial locations requests profiles parent spelling entries child occurrence relative

/-- Search the selected family for a checked child at this exact path. -/
def readCall (occurrence : Occurrence Registry) (relative : Position Method occurrence.raw) (entries : Stack) :
    Option (LocatedCall current printing initial locations requests profiles parent spelling occurrence relative entries) := by
  classical
  let read := fun child => readAt current printing initial locations requests profiles parent spelling entries child occurrence relative
  exact if ready : ∃ child, (read child).isSome then
    some ⟨Classical.choose ready, (read (Classical.choose ready)).get (Classical.choose_spec ready)⟩
  else none

theorem readCall_exact {occurrence : Occurrence Registry} {relative : Position Method occurrence.raw} {entries : Stack}
    {chosen : LocatedCall current printing initial locations requests profiles parent spelling occurrence relative entries}
    (read : readCall current printing initial locations requests profiles parent spelling occurrence relative entries = some chosen) :
    readAt current printing initial locations requests profiles parent spelling entries chosen.1 occurrence relative = some chosen.2 := by
  classical
  unfold readCall at read
  dsimp only at read
  split at read
  · obtain rfl := Option.some.inj read
    exact (Option.some_get _).symm
  · cases read

theorem readCall_replay_unique {occurrence : Occurrence Registry} {relative : Position Method occurrence.raw} {entries : Stack}
    {child : Index} (chosen : CallAt current printing initial locations requests profiles parent spelling entries child occurrence relative)
    (unique : ∀ other,
      routedLocation current printing initial locations requests profiles parent occurrence relative = locations other → other = child) :
    readCall current printing initial locations requests profiles parent spelling occurrence relative entries = some ⟨child, chosen⟩ := by
  have expected := readAt_replay current printing initial locations requests profiles parent spelling entries child occurrence relative chosen
  cases found : readCall current printing initial locations requests profiles parent spelling occurrence relative entries with
  | none =>
    classical
    unfold readCall at found
    have ready : ∃ child, (readAt current printing initial locations requests profiles parent spelling entries child occurrence relative).isSome :=
      ⟨child, Option.isSome_of_eq_some expected⟩
    rw [dite_eq_left ready] at found
    cases found
  | some other =>
    rcases other with ⟨next, actual⟩
    have exactChild := unique next actual.routed
    subst next
    have chosenAt := readCall_exact current printing initial locations requests profiles parent spelling found
    have same := Option.some.inj (expected.symm.trans chosenAt)
    cases same
    rfl

def resolve : SignatureLocatedClosureDispatch.LeafReader (Joined) (Variables) Registry Method :=
  fun occurrence position entries =>
    (readCall current printing initial locations requests profiles parent spelling occurrence position entries).map fun packet =>
      ⟨_, _, packet.2.symbolic current printing initial locations requests profiles parent spelling entries packet.1 occurrence position⟩

set_option hygiene false in
local notation "OldHeads" => SignatureLexicalBoundaryLowering.HeadNames.numeric (Before) printing.oldRoot printing.token

/-- Reuse an old symbolic reading when its entire input stack is the
typed widening of an original stack. The position still determines
which original raw node is read. -/
def unchanged : SignatureLocatedClosureDispatch.BaseReader (Joined) (Variables) Registry Method :=
  fun {node} _ entries => unchangedNode printing Fresh Variables node entries

/-- Use the actual old operation and exact slot profile in the joined header. -/
def calls : SignatureLocatedClosureDispatch.CallReader (Joined) Registry :=
  SignatureLocatedClosureDispatch.taggedCallReader (Before) (Fresh) (OldHeads)

variable (original : OldStack)

abbrev Supported (finite : SignatureLocatedClosureDispatch.FiniteNumberingReader Registry := SignatureLocatedClosureDispatch.noFiniteNumbering Registry) :=
  SignatureLocatedClosureDispatch.Supported (Joined) (Variables) Registry Method
  (unchanged current printing initial locations requests profiles parent spelling)
  (resolve current printing initial locations requests profiles parent spelling)
  (Position.here : Position Method Method) (SignatureClosureWidening.stack Fresh original) (Pair).sort (Pair).degree
  (calls := calls current printing initial locations requests profiles) (finite := finite)

def read (finite : SignatureLocatedClosureDispatch.FiniteNumberingReader Registry := SignatureLocatedClosureDispatch.noFiniteNumbering Registry) :
    Option (Supported current printing initial locations requests profiles parent spelling original finite) :=
  SignatureLocatedClosureDispatch.compile (Joined) (Variables) Registry Method
    (unchanged current printing initial locations requests profiles parent spelling)
    (resolve current printing initial locations requests profiles parent spelling) .here
    (SignatureClosureWidening.stack Fresh original) (Pair).sort (Pair).degree
    (calls := calls current printing initial locations requests profiles) (finite := finite)

end
end NatCubical.Glue.Sections.SignatureLocatedMethodReader
