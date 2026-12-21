import CubicalSignatureGeneratedBasedReadback
import CubicalSignatureComputationPositionCompose

namespace NatCubical.Glue.Sections.SignatureLocatedBasedMethod

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler
open LedgerIteration
open DeclarativeRaw.Named (Names)
open SignatureComputationScopes (State followWithOutput ReadsWithOutput)
open SignatureGeneratedComputations
open SignatureGeneratedDeclarationProgram (DeclarationAddress)
open SignatureOutputDeclarationAppend (Location)
open SignatureOutputDeclarationScope (locate locateComputation locate_compose)
open SignatureLexicalTypeClosure (Value)
open SignatureBasedJReplay (CheckedBetaWithOutput)

universe m u

noncomputable section

section Address

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  (current : SignatureDynamicComputationSource.State C sorts sortEq VarLabel Token)
  {registry : HeadResolution.Registry current.stage.compiled.headers.interleaved}
  {written : List (SignatureLargeFormations.Raw (SignatureCompleteTerms.Raw registry))}
  (parent : Location current (registry := registry) written)
  {point motive method : SignatureCompleteTerms.Raw registry} (child : Occurrence registry)
  (source : parent.source = .jBeta point motive method) (relative : Position method child.raw)

/-- An indexed descendant always keeps its parent's original declaration
    address. Identical terms at different paths are distinct locations. -/
def descendantLocation : Location current (registry := registry) written where
  root := parent.root
  declaration := parent.declaration
  source := child
  position := (Position.descend (congrArg Occurrence.raw source ▸ parent.position) .betaMethod).compose relative

theorem direct_descendant {source : parent.source = .jBeta point motive child.raw} :
    descendantLocation current parent child source .here = SignatureNestedBasedMethod.methodLocation current parent child source :=
  rfl

theorem original_route_of_here (printing : SignatureOutputInheritedMethodReader.Printing current.stage)
    {written : List (SignatureLargeFormations.Raw (SignatureCompleteTerms.Raw (printing.registry current.stage)))}
    (place : Location current (registry := printing.registry current.stage) written)
    {point motive : SignatureCompleteTerms.Raw (printing.registry current.stage)}
    (occurrence : Occurrence (printing.registry current.stage))
    (isBeta : place.source = .jBeta point motive occurrence.raw) :
    SignatureGeneratedBasedMethods.childLocation current printing place =
      some (descendantLocation current place occurrence isBeta .here) := by
  rcases place with ⟨root, declaration, initialSource, position⟩
  cases isBeta
  rw [SignatureGeneratedBasedMethods.childLocation]
  change (Occurrence.read occurrence.raw).attach.map _ = _
  rw [Option.attach_eq_some _ ⟨occurrence, Occurrence.read_raw occurrence⟩]
  rfl

end Address

section Located

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  (current : SignatureDynamicComputationSource.State C sorts sortEq VarLabel Token)
  {registry : HeadResolution.Registry current.stage.compiled.headers.interleaved}
  (environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} current.stage.written.domains current.rows)
  (external : SignatureExternalProducts.Host.{u})
  (full : FullTarget current.rows (current.stage.written.domains.templates C))
  (supplier : SignatureCompleteTerms.Supplier registry environment Value)
  (output : SignatureCompleteTerms.OutputReader environment Value)
  (initial : State.{u} Value)
  {written : List (SignatureLargeFormations.Raw (SignatureCompleteTerms.Raw registry))}

set_option hygiene false in
local notation "Adapter" => SignatureCompleteSignature.termAdapter environment.localCompiler.identity external

set_option hygiene false in
local notation "Follow" => followWithOutput registry environment external full supplier Adapter output

set_option hygiene false in
local notation "At" place:arg =>
  locateComputation registry environment external full supplier output initial (place).declaration (place).position

set_option hygiene false in
local notation "ScopeAt" place:arg => locate registry environment external full supplier output initial (place).declaration (place).position

set_option hygiene false in
local notation "Read" => readWithOutput environment external full supplier Adapter output

set_option hygiene false in
local notation "ReadingAt" => ReadingWithOutput environment external full supplier Adapter output

abbrev Packet (occurrence : Occurrence registry) := (state : State.{u} Value) × ReadingAt state.locals occurrence

private theorem scope_of_packet (place : Location current (registry := registry) written)
    (packet : Packet current environment external full supplier output place.source) (found : At place = some packet) :
    ScopeAt place = some packet.1 := by
  obtain ⟨active, visited, read⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨_, _, exactPacket⟩ := Option.map_eq_some_iff.mp read
  exact visited.trans (congrArg (fun result : Packet current environment external full supplier output place.source => some result.1) exactPacket)

variable (parent : Location current (registry := registry) written)
  {point motive method : SignatureCompleteTerms.Raw registry} (child : Occurrence registry)
  (source : parent.source = .jBeta point motive method) (relative : Position method child.raw)
  (parentPacket : Packet current environment external full supplier output parent.source)
  (parentLocated : At parent = some parentPacket)

set_option hygiene false in
local notation "ChildLocation" => descendantLocation current parent child source relative

include parentLocated in
/-- Following the selected absolute child is exactly the original
    recursive scope reader on the relative path after the beta-method edge. -/
theorem descendant_scope : ScopeAt (ChildLocation) = Follow parentPacket.1 relative := by
  have reached := scope_of_packet current environment external full supplier output initial parent parentPacket parentLocated
  rcases parent with ⟨root, declaration, original, position⟩
  cases source
  change locate registry environment external full supplier output initial declaration
      ((Position.descend position .betaMethod).compose relative) = _
  have method := (SignatureNestedBasedMethod.locate_method_scope registry environment external full supplier output
    initial declaration position).trans reached
  rw [locate_compose]
  exact congrArg (fun entered : Option (State.{u} Value) => entered.bind (fun active => Follow active relative)) method

include parentLocated in
theorem descendant_replay : At (ChildLocation) =
    (Follow parentPacket.1 relative).bind (fun active => (Read active.locals child).map (Sigma.mk active)) := by
  unfold locateComputation
  rw [descendant_scope current environment external full supplier output initial parent child source relative parentPacket parentLocated]
  rfl

include parentLocated in
theorem descendantLocation_selected (selected : Packet current environment external full supplier output child)
    (childLocated : At (ChildLocation) = some selected) :
    Follow parentPacket.1 relative = some selected.1 ∧ Read selected.1.locals child = some selected.2 := by
  rw [descendant_replay current environment external full supplier output initial parent child source relative parentPacket parentLocated]
    at childLocated
  obtain ⟨active, followed, read⟩ := Option.bind_eq_some_iff.mp childLocated
  obtain ⟨reading, found, same⟩ := Option.map_eq_some_iff.mp read
  cases same
  exact ⟨followed, found⟩

include parentLocated in
/-- Native checking of the enclosing beta gives the actual reading of
    every selected computation inside its method, including under binders. -/
theorem descendantLocation_checked :
    ∃ selected : Packet current environment external full supplier output child,
      Follow parentPacket.1 relative = some selected.1 ∧ Read selected.1.locals child = some selected.2 ∧
      At (ChildLocation) = some selected := by
  have accepted : ReadsWithOutput registry environment external full supplier Adapter output parentPacket.1 method := by
    rcases parent with ⟨root, declaration, original, position⟩
    cases source
    obtain ⟨active, stepped, found⟩ := SignatureComputationScopes.step_checkedWithOutput
      registry environment external full supplier Adapter output parentPacket.1 .betaMethod parentPacket.2.lexical_exact
    change some parentPacket.1 = some active at stepped
    have same := Option.some.inj stepped
    subst active
    exact found
  obtain ⟨active, followed, value, evaluated⟩ := SignatureComputationScopes.follow_checkedWithOutput
    registry environment external full supplier Adapter output parentPacket.1 relative accepted
  obtain ⟨reading, found, _⟩ := Option.map_eq_some_iff.mp
    ((readWithOutput_exact environment external full supplier Adapter output active.locals child).trans evaluated)
  refine ⟨⟨active, reading⟩, followed, found, ?_⟩
  rw [descendant_replay current environment external full supplier output initial parent child source relative parentPacket parentLocated]
  exact Option.bind_eq_some_iff.mpr ⟨active, followed, by rw [found]; rfl⟩

end Located

section Profiles

open SignatureOutputDeclarationAppend.Exact (Located Profiles)
open SignatureOutputInferredSites (Request)

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Index : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  (current : SignatureDynamicComputationSource.State C sorts sortEq VarLabel Token)
  {registry : HeadResolution.Registry current.stage.compiled.headers.interleaved}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} current.stage.written.domains current.rows}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget current.rows (current.stage.written.domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier registry environment Value}
  {output : SignatureCompleteTerms.OutputReader environment Value}
  (initial : State.{u} Value)
  {written : List (SignatureLargeFormations.Raw (SignatureCompleteTerms.Raw registry))}
  (locations : Index → Location current (registry := registry) written)

set_option hygiene false in
local notation "Reached" => Located (environment := environment) (external := external) (full := full)
  (supplier := supplier) (output := output) current initial locations

set_option hygiene false in
local notation "Adapter" => SignatureCompleteSignature.termAdapter environment.localCompiler.identity external

variable (requests : ∀ position (located : Reached position),
    Request sorts current.carrier VarLabel located.val.1 located.val.2)
  (profiles : Profiles current initial locations requests)
  (parent child : Index) {point motive method : SignatureCompleteTerms.Raw registry} (occurrence : Occurrence registry)
  (source : (locations parent).source = .jBeta point motive method) (relative : Position method occurrence.raw)
  (routed : locations child = descendantLocation current (locations parent) occurrence source relative)

include routed in
/-- The selected child profile uses the state reached on the relative
    path from the selected parent, even when the path binds fresh locals. -/
theorem profile_scope_exact :
    followWithOutput registry environment external full supplier Adapter output (profiles parent).1.val.1 relative =
      some (profiles child).1.val.1 := by
  have transform := congrArg (fun place : Location current (registry := registry) written =>
    locate registry environment external full supplier output initial place.declaration place.position) routed
  have followed := descendant_scope current environment external full supplier output initial (locations parent)
    occurrence source relative (profiles parent).1.val (profiles parent).1.property
  exact followed.symm.trans (transform.symm.trans (scope_of_packet current environment external full supplier output
    initial (locations child) (profiles child).1.val (profiles child).1.property))

include routed in
theorem profile_native_exact :
    SignatureCompleteTerms.elaborateWithOutput registry environment external full supplier Adapter output
      (profiles child).1.val.1.context (profiles child).1.val.1.locals occurrence.raw =
        some (profiles child).1.val.2.lexicalValue := by
  have same : (locations child).source.raw = occurrence.raw := congrArg (fun place => place.source.raw) routed
  exact (congrArg (SignatureCompleteTerms.elaborateWithOutput registry environment external full supplier Adapter output
    (profiles child).1.val.1.context (profiles child).1.val.1.locals) same).symm.trans (profiles child).1.val.2.lexical_exact

end Profiles

section Captures

open SignatureOutputDeclarationAppend.Exact (Located Profiles sites)
open SignatureOutputInferredSites (Request)
open SignatureOutputInheritedMethodReader (Printing)
open SignatureIntrinsicBoundaries (Local Symbolic)

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Index : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  (current : SignatureDynamicComputationSource.State C sorts sortEq VarLabel Token)
  (printing : Printing current.stage)

set_option hygiene false in
local notation "Registry" => printing.registry current.stage

variable {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} current.stage.written.domains current.rows}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget current.rows (current.stage.written.domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier Registry environment Value}
  {output : SignatureCompleteTerms.OutputReader environment Value}
  (initial : State.{u} Value)
  {written : List (SignatureLargeFormations.Raw (SignatureCompleteTerms.Raw Registry))}
  (locations : Index → Location current (registry := Registry) written)

set_option hygiene false in
local notation "Reached" => Located (environment := environment) (external := external) (full := full)
  (supplier := supplier) (output := output) current initial locations

variable (requests : ∀ position (located : Reached position), Request sorts current.carrier VarLabel located.val.1 located.val.2)
  (profiles : Profiles current initial locations requests) (child : Index)

set_option hygiene false in
local notation "Expanded" => withCompanions (sites current initial locations requests profiles)

set_option hygiene false in
local notation "Joined" => Allocated.appendedHeader (Token := Token) Expanded current.stage.compiled.headers

set_option hygiene false in
local notation "Reference" => Allocated.appended_reference (Token := Token) Expanded current.stage.compiled.headers (.inl child)

set_option hygiene false in
local notation "Inputs" => ((Joined).signature.head (Reference).val).inputs.scope

set_option hygiene false in
local notation "Origin" slot:arg => SignatureGeneratedBasedMethods.sourceIndex current printing initial locations requests profiles child slot

variable {scope : DemandScope.{m,m,m} J} {names : Names VarLabel scope.Variable}
  (locals : List (Option (Local (Joined) names)))

/-- A residual operand is read at the index inferred in that actual
    child state, from the symbolic locals active at the deep path. -/
structure ScopedOperand (slot : (Inputs).Variable) where
  body : Symbolic (Joined) names ((Inputs).sort slot) ((Inputs).cube slot)
  found : locals[Origin slot]? = some (some ⟨_, _, body⟩)

theorem ScopedOperand.unique {slot : (Inputs).Variable}
    (first next : ScopedOperand current printing initial locations requests profiles child locals slot) : first = next := by
  rcases first with ⟨left, leftFound⟩
  rcases next with ⟨right, rightFound⟩
  have same := Option.some.inj (Option.some.inj (leftFound.symm.trans rightFound))
  have tails := eq_of_heq (Sigma.mk.inj same).2
  have exactBody := eq_of_heq (Sigma.mk.inj tails).2
  cases exactBody
  rfl

abbrev ScopedOperands := ∀ slot, ScopedOperand current printing initial locations requests profiles child locals slot

def readScopedOperands : Option (ScopedOperands current printing initial locations requests profiles child locals) := by
  classical
  exact if matched : ∀ slot, Nonempty (ScopedOperand current printing initial locations requests profiles child locals slot) then
    some (fun slot => Classical.choice (matched slot)) else none

theorem readScopedOperands_iff : (readScopedOperands current printing initial locations requests profiles child locals).isSome ↔
    ∀ slot, Nonempty (ScopedOperand current printing initial locations requests profiles child locals slot) := by
  classical
  unfold readScopedOperands
  split <;> simp_all

variable (operands : ScopedOperands current printing initial locations requests profiles child locals)

theorem readScopedOperands_replay : readScopedOperands current printing initial locations requests profiles child locals =
    some operands := by
  classical
  unfold readScopedOperands
  rw [dite_eq_left (fun slot => ⟨operands slot⟩)]
  exact congrArg some (funext fun slot => ScopedOperand.unique current printing initial locations requests profiles child locals _ _)

theorem operand_origin_exact (provided : (requests child (profiles child).1).ProvidesInputs) (slot : (Inputs).Variable) :
    let selected := SignatureGeneratedBasedMethods.inferredChildSlot current printing initial locations requests profiles child slot
    let retained := (profiles child).2.inputOrigin selected
    (profiles child).1.val.1.locals[Origin slot]? = some retained.value ∧ retained.value.eraseCore = some retained.core ∧
      (environment.host (profiles child).1.val.1.context).operand retained.core ((profiles child).2.operandTuple provided selected) :=
  (profiles child).2.operand_exact provided _

def scopedCall : Symbolic (Joined) names ((Joined).signature.head (Reference).val).sort ((Joined).signature.head (Reference).val).cube :=
  SignatureNestedBasedMethod.callAt (Joined) (Reference) (fun slot => (operands slot).body)

end Captures

end

end NatCubical.Glue.Sections.SignatureLocatedBasedMethod
