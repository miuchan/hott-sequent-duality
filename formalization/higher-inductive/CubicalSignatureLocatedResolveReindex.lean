import CubicalSignatureLocatedMethodReindex

namespace NatCubical.Glue.Sections.SignatureLocatedResolveReindex

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open DeclarativeRaw.Named (Names)
open LedgerIteration
open SignatureGeneratedComputations
open SignatureLocatedMethodReindex (moveSlot)
open SignatureOutputSiteAllocationReindex (CheckedTable checked_eq address_original appendedOp_exact)
open SignatureIntrinsicBoundaries (Local Symbolic)
open SignatureSymbolicClosures (Closure visible)

universe m u

noncomputable section

variable {J : SortCategory.{m,m}} {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} (before : Table.Checked sorts table)

/-- The actual target variables of a symbolic reading, with the scope
needed to type its names and dependent operands. -/
abbrev NamedScope (J : SortCategory.{m,m}) (VarLabel : Type m) :=
  Σ scope : DemandScope.{m,m,m} J, Names VarLabel scope.Variable

set_option hygiene false in
local notation "Header" data:arg => Table.appendChecked table data.1.2 sorts before data.2

set_option hygiene false in
local notation "NamedLocal" header:arg scope:arg => Local header scope.2

set_option hygiene false in
local notation "NamedSymbol" header:arg scope:arg => Symbolic header scope.2

section Transport

variable {firstFresh nextFresh : CheckedTable (Token := Token) (VarLabel := VarLabel) sorts}
  {firstScope nextScope : NamedScope J VarLabel}
  (fresh : firstFresh = nextFresh) (scopes : firstScope = nextScope)

include fresh scopes in
theorem visible_reindex
    {first : List (Option (Closure (Header firstFresh) firstScope.2))}
    {next : List (Option (Closure (Header nextFresh) nextScope.2))}
    (stack : HEq first next) :
    HEq (visible (Header firstFresh) firstScope.2 first) (visible (Header nextFresh) nextScope.2 next) := by
  cases fresh
  cases scopes
  cases eq_of_heq stack
  rfl

include fresh scopes in
theorem visibleAt_transport
    {first : List (Option (NamedLocal (Header firstFresh) firstScope))}
    {next : List (Option (NamedLocal (Header nextFresh) nextScope))}
    (stack : HEq first next) (index : Nat) (i : J.Obj) (d : Nat) :
    SignatureLocatedMethodReindex.visibleAt first index i d ↔
      SignatureLocatedMethodReindex.visibleAt next index i d := by
  cases fresh
  cases scopes
  cases eq_of_heq stack
  rfl

include fresh scopes in
private theorem noLocal_heq :
    HEq (none : Option (NamedLocal (Header firstFresh) firstScope))
      (none : Option (NamedLocal (Header nextFresh) nextScope)) := by
  cases fresh
  cases scopes
  rfl

private theorem some_heq {α β : Type m} {first : α} {next : β} (same : HEq first next) :
    HEq (some first) (some next) := by
  cases same
  rfl

include fresh scopes in
/-- Equality of the packed symbols identifies both the exact written
call and the typed application with its dependent operand codes. -/
theorem local_fields_heq
    {first : NamedLocal (Header firstFresh) firstScope} {next : NamedLocal (Header nextFresh) nextScope}
    (same : HEq first next) :
    HEq first.2.2.term next.2.2.term ∧ HEq first.2.2.code next.2.2.code := by
  cases fresh
  cases scopes
  cases eq_of_heq same
  exact ⟨HEq.rfl, HEq.rfl⟩

private theorem local_body_heq {header : Table.Checked sorts table} {scope : NamedScope J VarLabel}
    {i j : J.Obj} {d e : Nat} {first : (NamedSymbol header scope) i d} {next : (NamedSymbol header scope) j e}
    (same : (⟨i, d, first⟩ : NamedLocal header scope) = ⟨j, e, next⟩) : HEq first next := by
  have sort := congrArg Sigma.fst same
  cases sort
  exact (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj same).2)).2

include fresh scopes in
/-- Exact stack correspondence preserves the ordinary symbolic body
read at a retained lexical index, even when its dependent type moves. -/
theorem visible_operand_heq
    {first : List (Option (NamedLocal (Header firstFresh) firstScope))}
    {next : List (Option (NamedLocal (Header nextFresh) nextScope))}
    (stack : HEq first next) (index : Nat)
    {i j : J.Obj} {d e : Nat}
    {old : (NamedSymbol (Header firstFresh) firstScope) i d} {new : (NamedSymbol (Header nextFresh) nextScope) j e}
    (oldRead : first[index]? = some (some ⟨i, d, old⟩))
    (newRead : next[index]? = some (some ⟨j, e, new⟩)) :
    HEq old new := by
  cases fresh
  cases scopes
  cases eq_of_heq stack
  exact local_body_heq (Option.some.inj (Option.some.inj (oldRead.symm.trans newRead)))

open SignatureNestedBasedMethod (Operands callAt)

variable {firstName : Table.HeadName (RootLabel := Label ⊕ firstFresh.1.1) (Token := Token)}
  {nextName : Table.HeadName (RootLabel := Label ⊕ nextFresh.1.1) (Token := Token)}
  {firstRef : (Header firstFresh).names.Reference firstName} {nextRef : (Header nextFresh).names.Reference nextName}

set_option hygiene false in
local notation "ReferenceHead" data:arg reference:arg => (Header data).signature.head (reference).val

variable (first : Operands (names := firstScope.2) (Header firstFresh) firstRef)
  (next : Operands (names := nextScope.2) (Header nextFresh) nextRef)

include fresh scopes in
/-- The actual constructor combines the same named address and the
corresponding operand at every dependent slot. This identifies the
complete emitted symbol, including its raw term and typed code. -/
theorem callAt_heq
    (name : HEq firstName nextName) (operation : HEq firstRef.val nextRef.val)
    (profiles : (ReferenceHead firstFresh firstRef).inputs = (ReferenceHead nextFresh nextRef).inputs)
    (operands : ∀ slot, HEq (first slot) (next (moveSlot profiles slot))) :
    HEq (⟨_, _, callAt (Header firstFresh) firstRef first⟩ : NamedLocal (Header firstFresh) firstScope)
      (⟨_, _, callAt (Header nextFresh) nextRef next⟩ : NamedLocal (Header nextFresh) nextScope) := by
  cases fresh
  cases scopes
  cases eq_of_heq name
  have same : firstRef = nextRef := Subtype.ext (eq_of_heq operation)
  cases same
  have args : first = next := funext fun slot => eq_of_heq (operands slot)
  cases args
  rfl

end Transport

section Actual

open SignatureComputationScopes (State)
open SignatureComputationScopeReindex (ValueRelation)
open SignatureDeclarationInferenceReindex (SiteReplay)
open SignatureGeneratedBasedMethods (sourceIndex)
open SignatureGeneratedComputationGuards (NamesAtBeta)
open SignatureInferredComputationAssembly (BetaSites generatedPair)
open SignatureLexicalTypeClosure (Value)
open SignatureLocatedMethodReader (CallAt readCall resolve routedLocation)
open SignatureLocatedMethodReindex (childHead_exact childSourceIndex_reindex readCall_reindex_of_visible routedLocation_reindex)
open SignatureOutputDeclarationAppend (Location)
open SignatureOutputDeclarationAppend.Exact (Located Profiles sites)
open SignatureOutputInferredSites (Request)
open SignatureOutputInheritedMethodReader (Printing)

variable {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J} {sortEq : DecidableEq J.Obj}
  {Index : Type m} (current : SignatureDynamicComputationSource.State C sorts sortEq VarLabel Token)
  (printing : Printing current.stage)

set_option hygiene false in
local notation "Registry" => printing.registry current.stage
set_option hygiene false in
local notation "Prior" => current.stage.compiled.headers

variable {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} current.stage.written.domains current.rows}
  {external : SignatureExternalProducts.Host.{u}}
  {full : FullTarget current.rows (current.stage.written.domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier Registry environment Value}
  {output : SignatureCompleteTerms.OutputReader environment Value}
  {written : List (SignatureLargeFormations.Raw (SignatureCompleteTerms.Raw Registry))}
  (initial next : State.{u} Value) (locations : Index → Location current (registry := Registry) written)

set_option hygiene false in
local notation "Place" state:arg index:arg =>
  Located (environment := environment) (external := external) (full := full) (supplier := supplier)
    (output := output) current state locations index

variable (requests : ∀ index (located : Place initial index),
    Request sorts current.carrier VarLabel located.val.1 located.val.2)
  (nextRequests : ∀ index (located : Place next index),
    Request sorts current.carrier VarLabel located.val.1 located.val.2)
  (profiles : Profiles current initial locations requests)
  (nextProfiles : Profiles current next locations nextRequests)
  {agrees : ValueRelation.{u}}
  (compared : ∀ index, SiteReplay current environment external full supplier output agrees initial next
    locations requests nextRequests (profiles index) (nextProfiles index))

set_option hygiene false in
local notation "FirstSites" => sites current initial locations requests profiles
set_option hygiene false in
local notation "NextSites" => sites current next locations nextRequests nextProfiles
set_option hygiene false in
local notation "Joined" site:arg => Allocated.appendedHeader (Token := Token) (withCompanions site) (Prior)
set_option hygiene false in
local notation "Named" site:arg parent:arg spelling:arg =>
  SignatureAppendedComputationGuards.variables current.stage (withCompanions site) (generatedPair site parent) spelling
set_option hygiene false in
local notation "TargetNames" site:arg parent:arg spelling:arg =>
  (⟨_, Named site parent spelling⟩ : NamedScope J VarLabel)
set_option hygiene false in
local notation "ReferenceAt" site:arg child:arg =>
  Allocated.appended_reference (Token := Token) (withCompanions site) (Prior) (.inl child)
set_option hygiene false in
local notation "Alignment" => fun index => (compared index).allocation

variable (parent : BetaSites (FirstSites)) (nextParent : BetaSites (NextSites))
  (spelling : NamesAtBeta (Token := Token) (withCompanions (FirstSites)) (generatedPair (FirstSites) parent))
  (nextSpelling : NamesAtBeta (Token := Token) (withCompanions (NextSites)) (generatedPair (NextSites) nextParent))
  (entries : List (Option (Closure (Joined (FirstSites)) (Named (FirstSites) parent spelling))))
  (nextEntries : List (Option (Closure (Joined (NextSites)) (Named (NextSites) nextParent nextSpelling))))
  {occurrence : Occurrence Registry} (position : Position (generatedPair (FirstSites) parent).method occurrence.raw)
  (nextPosition : Position (generatedPair (NextSites) nextParent).method occurrence.raw)

set_option hygiene false in
local notation "FirstVisible" => visible (Joined (FirstSites)) (Named (FirstSites) parent spelling) entries
set_option hygiene false in
local notation "NextVisible" => visible (Joined (NextSites)) (Named (NextSites) nextParent nextSpelling) nextEntries

private theorem tagged_name_heq {first next : Type m} {left : first} {right : next} (same : HEq left right) :
    HEq (((Sum.inr left : Label ⊕ first), ([] : List Token)))
      (((Sum.inr right : Label ⊕ next), ([] : List Token))) := by
  cases same
  rfl

include compared in
private theorem child_address_heq (child : Index) :
    HEq ((.inl child : CompanionAddresses (FirstSites))) ((.inl child : CompanionAddresses (NextSites))) :=
  (cast_heq (SignatureOutputSiteAllocationReindex.addresses_eq (FirstSites) (NextSites) (Alignment))
    (Sum.inl child)).symm.trans (heq_of_eq (address_original (FirstSites) (NextSites) (Alignment) child))

include compared in
private theorem child_operation_heq (child : Index) :
    HEq (ReferenceAt (FirstSites) child).val (ReferenceAt (NextSites) child).val := by
  have exactOp := appendedOp_exact (FirstSites) (NextSites) (Alignment) (Prior) (.inl child)
  rw (config := { transparency := .default })
    [address_original (FirstSites) (NextSites) (Alignment) child] at exactOp
  exact (cast_heq _ _).symm.trans (heq_of_eq exactOp)

variable (names : (TargetNames (FirstSites) parent spelling) = (TargetNames (NextSites) nextParent nextSpelling))
  (stack : HEq (FirstVisible) (NextVisible))

include compared names stack in
/-- Every argument in the old packet and the new packet comes from
the same retained lexical index in the related active stacks. The
emitted native operation and its original raw name agree as well. -/
theorem callAt_symbolic_reindex (child : Index)
    (first : CallAt current printing initial locations requests profiles parent spelling entries child occurrence position)
    (later : CallAt current printing next locations nextRequests nextProfiles nextParent nextSpelling nextEntries child occurrence nextPosition) :
    HEq (⟨_, _, first.symbolic current printing initial locations requests profiles parent spelling entries child occurrence position⟩ :
        Local (Joined (FirstSites)) (Named (FirstSites) parent spelling))
      (⟨_, _, later.symbolic current printing next locations nextRequests nextProfiles nextParent nextSpelling nextEntries child occurrence nextPosition⟩ :
        Local (Joined (NextSites)) (Named (NextSites) nextParent nextSpelling)) := by
  let allocations := checked_eq (Token := Token) (FirstSites) (NextSites) (Alignment)
  let childHead := childHead_exact current printing initial locations requests profiles next nextRequests nextProfiles compared child
  let arity := congrArg Head.inputs childHead
  refine callAt_heq (Prior) allocations names
    (firstRef := ReferenceAt (FirstSites) child) (nextRef := ReferenceAt (NextSites) child)
    (fun slot => (first.arguments slot).body) (fun slot => (later.arguments slot).body)
    (tagged_name_heq (child_address_heq current printing initial next locations requests nextRequests profiles nextProfiles compared child))
    (child_operation_heq current printing initial next locations requests nextRequests profiles nextProfiles compared child)
    arity ?_
  intro slot
  have origin := childSourceIndex_reindex current printing initial locations requests profiles next
    nextRequests nextProfiles compared child slot
  have newRead := (later.arguments (moveSlot arity slot)).found
  rw [origin] at newRead
  exact visible_operand_heq (Prior) allocations names stack
    (sourceIndex current printing initial locations requests profiles child slot) (first.arguments slot).found newRead

include compared names stack in
theorem callAt_raw_code_reindex (child : Index)
    (first : CallAt current printing initial locations requests profiles parent spelling entries child occurrence position)
    (later : CallAt current printing next locations nextRequests nextProfiles nextParent nextSpelling nextEntries child occurrence nextPosition) :
    let oldBody := first.symbolic current printing initial locations requests profiles parent spelling entries child occurrence position
    let newBody := later.symbolic current printing next locations nextRequests nextProfiles nextParent nextSpelling nextEntries
      child occurrence nextPosition
    HEq oldBody.term newBody.term ∧ HEq oldBody.code newBody.code :=
  local_fields_heq (Prior) (checked_eq (Token := Token) (FirstSites) (NextSites) (Alignment)) names
    (callAt_symbolic_reindex current printing initial next locations requests nextRequests profiles nextProfiles
      compared parent nextParent spelling nextSpelling entries nextEntries position nextPosition names stack child first later)

include compared names stack in
/-- The actual resolver preserves its returned symbolic call. Both
runs search the typed selected locations and read operands from the
visible stack at that occurrence. -/
theorem resolve_reindex
    (route : routedLocation current printing initial locations requests profiles parent occurrence position =
      routedLocation current printing next locations nextRequests nextProfiles nextParent occurrence nextPosition) :
    HEq (resolve current printing initial locations requests profiles parent spelling occurrence position entries)
      (resolve current printing next locations nextRequests nextProfiles nextParent nextSpelling occurrence nextPosition nextEntries) := by
  let allocations := checked_eq (Token := Token) (FirstSites) (NextSites) (Alignment)
  have visible := visibleAt_transport (Prior) allocations names stack
  have child := readCall_reindex_of_visible current printing initial locations requests profiles parent spelling entries position
    next nextRequests nextProfiles nextParent nextSpelling nextEntries nextPosition compared route visible
  unfold resolve
  cases first : readCall current printing initial locations requests profiles parent spelling occurrence position entries with
  | none =>
    rw [first] at child
    cases later : readCall current printing next locations nextRequests nextProfiles nextParent nextSpelling occurrence nextPosition nextEntries with
    | none => exact noLocal_heq (Prior) allocations names
    | some _ =>
      rw [later] at child
      cases child
  | some firstPacket =>
    rw [first] at child
    cases later : readCall current printing next locations nextRequests nextProfiles nextParent nextSpelling occurrence nextPosition nextEntries with
    | none =>
      rw [later] at child
      cases child
    | some nextPacket =>
      rw [later] at child
      rcases firstPacket with ⟨firstIndex, firstCall⟩
      rcases nextPacket with ⟨nextIndex, nextCall⟩
      have same : firstIndex = nextIndex := Option.some.inj child
      subst nextIndex
      exact some_heq (callAt_symbolic_reindex current printing initial next locations requests nextRequests profiles nextProfiles
        compared parent nextParent spelling nextSpelling entries nextEntries position nextPosition names stack firstIndex firstCall nextCall)

include compared names stack in
theorem resolve_reindex_at_position (parentIndex : parent.val = nextParent.val)
    (samePosition : HEq position nextPosition) :
    HEq (resolve current printing initial locations requests profiles parent spelling occurrence position entries)
      (resolve current printing next locations nextRequests nextProfiles nextParent nextSpelling occurrence nextPosition nextEntries) :=
  resolve_reindex current printing initial next locations requests nextRequests profiles nextProfiles
    compared parent nextParent spelling nextSpelling entries nextEntries position nextPosition names stack
    (routedLocation_reindex current printing initial locations requests profiles parent position
      next nextRequests nextProfiles nextParent nextPosition parentIndex samePosition)

include compared names in
/-- Compare the actual leaf callback at the corresponding position
with the whole scoped closure stack already aligned. -/
theorem resolve_reindex_of_stack (parentIndex : parent.val = nextParent.val)
    (samePosition : HEq position nextPosition) (stackAt : HEq entries nextEntries) :
    HEq (resolve current printing initial locations requests profiles parent spelling occurrence position entries)
      (resolve current printing next locations nextRequests nextProfiles nextParent nextSpelling occurrence nextPosition nextEntries) :=
  resolve_reindex_at_position current printing initial next locations requests nextRequests profiles nextProfiles
    compared parent nextParent spelling nextSpelling entries nextEntries position nextPosition names
    (visible_reindex (Prior) (checked_eq (Token := Token) (FirstSites) (NextSites) (Alignment)) names stackAt)
    parentIndex samePosition

end Actual

end
end NatCubical.Glue.Sections.SignatureLocatedResolveReindex
