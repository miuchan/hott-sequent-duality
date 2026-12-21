import CubicalSignatureRetainedMethodReindex
import CubicalSignatureLocatedResolveReindex

namespace NatCubical.Glue.Sections.SignatureDirectBasedMethodReindex

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open DeclarativeRaw.Named (Names)
open LedgerIteration
open SignatureGeneratedComputations
open SignatureComputationScopes (State)
open SignatureComputationScopeReindex (ValueRelation)
open SignatureDeclarationInferenceReindex (SiteReplay)
open SignatureLexicalTypeClosure (Value)
open SignatureOutputDeclarationAppend (Location)
open SignatureOutputDeclarationAppend.Exact (Located Profiles sites)
open SignatureOutputInferredSites (Request)
open SignatureOutputInheritedMethodReader (Printing)
open SignatureInferredComputationAssembly (BetaSites generatedPair)
open SignatureOutputInheritedMethod (OperandFit operandFit operandFit_replay capture Captured)
open SignatureOutputRetainedMethod (slotProfile)
open SignatureGeneratedBasedMethods (ReadAt Reading sourceIndex slotGrade childLocation readAt readAt_replay read)
open SignatureSignedGuardReindex (betaAddress betaAddress_val)
open SignatureLocatedMethodReindex (moveSlot childHead_exact childSourceIndex_reindex)
open SignatureIntrinsicBoundaries (Local Symbolic)

universe m u v w x

noncomputable section

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Index : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  (current : SignatureDynamicComputationSource.State C sorts sortEq VarLabel Token)
  (printing : Printing current.stage)

set_option hygiene false in
local notation "Registry" => printing.registry current.stage
set_option hygiene false in
local notation "Before" => current.stage.compiled.headers

variable {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} current.stage.written.domains current.rows}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget current.rows (current.stage.written.domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier Registry environment Value}
  {output : SignatureCompleteTerms.OutputReader environment Value}
  {written : List (SignatureLargeFormations.Raw (SignatureCompleteTerms.Raw Registry))}
  (old next : State.{u} Value) (locations : Index → Location current (registry := Registry) written)

set_option hygiene false in
local notation "Reached" state:arg pos:arg => Located (environment := environment) (external := external) (full := full)
  (supplier := supplier) (output := output) current state locations pos

variable (oldRequests : ∀ position (found : Reached old position), Request sorts current.carrier VarLabel found.val.1 found.val.2)
  (nextRequests : ∀ position (found : Reached next position), Request sorts current.carrier VarLabel found.val.1 found.val.2)
  (original : Profiles current old locations oldRequests) (shifted : Profiles current next locations nextRequests)
  {agrees : ValueRelation.{u}}
  (compared : ∀ position, SiteReplay current environment external full supplier output agrees old next locations
    oldRequests nextRequests (original position) (shifted position))

set_option hygiene false in
local notation "OldSites" => sites current old locations oldRequests original
set_option hygiene false in
local notation "NextSites" => sites current next locations nextRequests shifted
set_option hygiene false in
local notation "Agreement" => fun i => (compared i).allocation
set_option hygiene false in
local notation "Route" => betaAddress (OldSites) (NextSites) (Agreement)
set_option hygiene false in
local notation "Joined" family:arg => Allocated.appendedHeader (Token := Token) (withCompanions family) (Before)
set_option hygiene false in
local notation "Ref" family:arg child:arg =>
  Allocated.appended_reference (Token := Token) (withCompanions family) (Before) (.inl child)
set_option hygiene false in
local notation "HeadAt" family:arg child:arg => (Joined family).signature.head (Ref family child).val
set_option hygiene false in
local notation "Forwards" child:arg =>
  childHead_exact current printing old locations oldRequests original next nextRequests shifted compared child
set_option hygiene false in
local notation "OldAt" parent:arg child:arg => readAt current printing old locations oldRequests original parent child
set_option hygiene false in
local notation "NextAt" parent:arg child:arg => readAt current printing next locations nextRequests shifted parent child
set_option hygiene false in
local notation "OldOrigin" child:arg => sourceIndex current printing old locations oldRequests original child
set_option hygiene false in
local notation "NextOrigin" child:arg => sourceIndex current printing next locations nextRequests shifted child
set_option hygiene false in
local notation "OldGrade" child:arg => slotGrade current printing old locations oldRequests original child
set_option hygiene false in
local notation "NextGrade" child:arg => slotGrade current printing next locations nextRequests shifted child

private theorem slot_grade {first next : Arity J} (same : first = next) (slot : first.scope.Variable) :
    (first.scope.sort slot, first.scope.cube slot) =
      (next.scope.sort (moveSlot same slot), next.scope.cube (moveSlot same slot)) := by
  cases same
  rfl

private theorem slot_inverse {first next : Arity J} (same : first = next) (slot : next.scope.Variable) :
    moveSlot same (moveSlot same.symm slot) = slot := by
  cases same
  rfl

set_option hygiene false in
local notation "ProfileArity" i:arg =>
  SignatureRetainedMethodReindex.arity_eq current printing old next locations oldRequests nextRequests original shifted compared i

/-- Transport a fit at its original lexical position and at any
checked grade, including the grades read by an actual generated child. -/
def moveFit (position : Index) {index : Nat} {grade : J.Obj × Nat}
    (fit : OperandFit printing.oldRoot printing.token (original position).2 index grade) :
    OperandFit printing.oldRoot printing.token (shifted position).2 index grade :=
  ⟨moveSlot (ProfileArity position) fit.typed,
    (SignatureRetainedMethodReindex.origin_eq current printing old next locations oldRequests nextRequests
      original shifted compared position fit.typed).trans fit.origin,
    (slot_grade (ProfileArity position) fit.typed).symm.trans fit.profile⟩

def reflectFit (position : Index) {index : Nat} {grade : J.Obj × Nat}
    (fit : OperandFit printing.oldRoot printing.token (shifted position).2 index grade) :
    OperandFit printing.oldRoot printing.token (original position).2 index grade := by
  let previous := moveSlot (ProfileArity position).symm fit.typed
  have origin := SignatureRetainedMethodReindex.origin_eq current printing old next locations oldRequests nextRequests
    original shifted compared position previous
  change (shifted position).2.trace.final.origin ((shifted position).2.trace.rawSlot
    (moveSlot (ProfileArity position) previous)) = _ at origin
  have exactMove : moveSlot (ProfileArity position) previous = fit.typed :=
    slot_inverse (ProfileArity position) fit.typed
  have seen := (congrArg (fun slot => (shifted position).2.trace.final.origin
    ((shifted position).2.trace.rawSlot slot)) exactMove).symm.trans origin
  exact ⟨previous, seen.symm.trans fit.origin, (slot_grade (ProfileArity position).symm fit.typed).symm.trans fit.profile⟩

theorem readAt_available (position : BetaSites (OldSites)) (child : Index) :
    (OldAt position child).isSome ↔
      childLocation current printing (locations position.val) = some (locations child) ∧
      ((HeadAt (OldSites) child).sort, (HeadAt (OldSites) child).cube) =
        ((generatedPair (OldSites) position).sort, (generatedPair (OldSites) position).degree) ∧
      ∀ slot, Nonempty (OperandFit printing.oldRoot printing.token (original position.val).2
        ((OldOrigin child) slot) ((OldGrade child) slot)) := by
  constructor
  · intro found
    let packet := (OldAt position child).get found
    exact ⟨packet.routed, packet.grade, fun slot => ⟨packet.operands slot⟩⟩
  · rintro ⟨route, grade, fits⟩
    exact Option.isSome_of_eq_some (readAt_replay current printing old locations oldRequests original position child
      ⟨route, grade, fun slot => Classical.choice (fits slot)⟩)

include compared in
theorem fits_available (position : Index) (child : Index) :
    (∀ slot, Nonempty (OperandFit printing.oldRoot printing.token (original position).2
      ((OldOrigin child) slot) ((OldGrade child) slot))) ↔
    (∀ slot, Nonempty (OperandFit printing.oldRoot printing.token (shifted position).2
      ((NextOrigin child) slot) ((NextGrade child) slot))) := by
  let arity := congrArg Head.inputs (Forwards child)
  have origins (slot : (HeadAt (OldSites) child).inputs.scope.Variable) :
      (NextOrigin child) (moveSlot arity slot) = (OldOrigin child) slot :=
    childSourceIndex_reindex current printing old locations oldRequests original next nextRequests shifted compared child slot
  have grades (slot : (HeadAt (OldSites) child).inputs.scope.Variable) :
      (OldGrade child) slot = (NextGrade child) (moveSlot arity slot) :=
    slot_grade arity slot
  constructor
  · intro all newSlot
    let previous := moveSlot arity.symm newSlot
    have back : moveSlot arity previous = newSlot := slot_inverse arity newSlot
    obtain ⟨fit⟩ := all previous
    have sameIndex := (origins previous).symm.trans (congrArg (NextOrigin child) back)
    have sameGrade := (grades previous).trans (congrArg (NextGrade child) back)
    exact sameIndex ▸ sameGrade ▸ ⟨moveFit current printing old next locations oldRequests nextRequests
      original shifted compared position fit⟩
  · intro all slot
    obtain ⟨fit⟩ := all (moveSlot arity slot)
    exact (origins slot) ▸ (grades slot).symm ▸ ⟨reflectFit current printing old next locations oldRequests nextRequests
      original shifted compared position fit⟩

theorem readAt_reindex (position : BetaSites (OldSites)) (child : Index) :
    (OldAt position child).isSome ↔ (NextAt ((Route) position) child).isSome := by
  rw [readAt_available, readAt_available]
  have sameIndex := betaAddress_val (OldSites) (NextSites) (Agreement) position
  have route := congrArg (fun parent => childLocation current printing (locations parent)) sameIndex
  have grade := SignatureLocatedFrameReindex.parent_grade_eq (OldSites) (NextSites) (Agreement) position
  have head := congrArg (fun h : Head J => (h.sort, h.cube)) (Forwards child)
  have sameGrade : ((HeadAt (OldSites) child).sort, (HeadAt (OldSites) child).cube) =
      ((generatedPair (OldSites) position).sort, (generatedPair (OldSites) position).degree) ↔ _ :=
    Iff.intro (fun equal => head.symm.trans (equal.trans grade)) (fun equal => head.trans (equal.trans grade.symm))
  have fits := fits_available current printing old next locations oldRequests nextRequests original shifted compared position.val child
  have newFits := congrArg (fun parent => ∀ slot, Nonempty (OperandFit printing.oldRoot printing.token (shifted parent).2
    ((NextOrigin child) slot) ((NextGrade child) slot))) sameIndex
  exact and_congr (Iff.intro (fun same => route.trans same) (fun same => route.symm.trans same))
    (and_congr sameGrade (fits.trans newFits.to_iff.symm))

private theorem choose_same {p q : Index → Prop} (same : ∀ i, p i ↔ q i)
    (first : ∃ i, p i) (next : ∃ i, q i) : Classical.choose first = Classical.choose next := by
  have equal := funext fun i => propext (same i)
  cases equal
  rfl

/-- Compare the actual selected child, preserving rejection even when
there are several eligible indices with the same declaration address. -/
theorem selected_child_exact (position : BetaSites (OldSites)) :
    (SignatureGeneratedBasedMethods.read current printing old locations oldRequests original position).map Sigma.fst =
      (SignatureGeneratedBasedMethods.read current printing next locations nextRequests shifted ((Route) position)).map Sigma.fst := by
  classical
  let p := fun child => (OldAt position child).isSome
  let q := fun child => (NextAt ((Route) position) child).isSome
  have each := readAt_reindex current printing old next locations oldRequests nextRequests original shifted compared position
  unfold SignatureGeneratedBasedMethods.read
  dsimp only
  by_cases before : ∃ child, p child
  · have after : ∃ child, q child := ⟨Classical.choose before, (each _).mp (Classical.choose_spec before)⟩
    rw [dite_eq_left before, dite_eq_left after]
    exact congrArg some (choose_same each before after)
  · have noAfter : ¬ ∃ child, q child := fun ⟨child, accepted⟩ => before ⟨child, (each _).mpr accepted⟩
    rw [dite_eq_right before, dite_eq_right noAfter]
    rfl

section Emitted

open SignatureOutputGuardAssembly (spellings)
open SignatureLocatedFrameReindex (Frame profileFrame profileFrame_eq)
open SignatureLocatedResolveReindex (NamedScope callAt_heq local_fields_heq)

set_option hygiene false in
local notation "OldSpelling" => spellings (Token := Token)
  (fun index => (original index).1.val.1) (fun index => (original index).1.val.2)
  (fun index => oldRequests index (original index).1) (fun index => (original index).2)
set_option hygiene false in
local notation "NextSpelling" => spellings (Token := Token)
  (fun index => (shifted index).1.val.1) (fun index => (shifted index).1.val.2)
  (fun index => nextRequests index (shifted index).1) (fun index => (shifted index).2)

private theorem print_agrees {A B : Type m} {first : A → VarLabel} {next : B → VarLabel}
    (tokens : HEq first next) {old : A} {new : B} (slot : HEq old new) : first old = next new := by
  cases slot
  exact congrFun (eq_of_heq tokens) old

private theorem captured_symbolic_heq
    {first next : Frame current.stage Registry} (frame : first = next)
    {oldGrade newGrade : J.Obj × Nat} (grade : oldGrade = newGrade)
    (old : Captured first.names oldGrade) (new : Captured next.names newGrade)
    (slot : HEq old.slot new.slot) (name : old.token = new.token) :
    HEq (old.symbolic current.stage.compiled.headers first.fresh.2)
      (new.symbolic current.stage.compiled.headers next.fresh.2) := by
  cases frame
  cases grade
  rcases old with ⟨oldSlot, oldName, oldRead, oldGrade⟩
  rcases new with ⟨newSlot, newName, newRead, newGrade⟩
  cases eq_of_heq slot
  cases name
  rfl

private theorem fitted_slot_heq (first : BetaSites (OldSites)) (last : BetaSites (NextSites))
    (atIndex : last.val = first.val) (child : Index)
    (oldRead : ReadAt current printing old locations oldRequests original first child)
    (newRead : ReadAt current printing next locations nextRequests shifted last child)
    (slot : (HeadAt (OldSites) child).inputs.scope.Variable) :
    HEq (oldRead.operands slot).typed (newRead.operands (moveSlot (congrArg Head.inputs (Forwards child)) slot)).typed := by
  rcases first with ⟨index, oldBeta⟩
  rcases last with ⟨newIndex, newBeta⟩
  change newIndex = index at atIndex
  subst newIndex
  let first := oldRead.operands slot
  let last := newRead.operands (moveSlot (congrArg Head.inputs (Forwards child)) slot)
  let moved := moveSlot (ProfileArity index) first.typed
  let trace := (shifted index).2.trace
  have origin := SignatureRetainedMethodReindex.origin_eq current printing old next locations oldRequests nextRequests
    original shifted compared index first.typed
  have sameSource := childSourceIndex_reindex current printing old locations oldRequests original next nextRequests
    shifted compared child slot
  have sameOrigin : trace.final.origin (trace.rawSlot moved) = trace.final.origin (trace.rawSlot last.typed) :=
    origin.trans (first.origin.trans (sameSource.symm.trans last.origin.symm))
  have sameRaw := trace.inferred_origin_injective sameOrigin
  have sameSlot : moved = last.typed :=
    (trace.typed_raw moved).symm.trans ((congrArg trace.typedSlot sameRaw).trans (trace.typed_raw last.typed))
  exact (cast_heq _ first.typed).symm.trans (heq_of_eq sameSlot)

theorem operandsCode_exact (position : BetaSites (OldSites)) (child : Index)
    (oldRead : ReadAt current printing old locations oldRequests original position child)
    (newRead : ReadAt current printing next locations nextRequests shifted ((Route) position) child)
    (slot : (HeadAt (OldSites) child).inputs.scope.Variable) :
    HEq (oldRead.operandsCode current printing old locations oldRequests original position (OldSpelling position) child slot)
      (newRead.operandsCode current printing next locations nextRequests shifted ((Route) position)
        (NextSpelling ((Route) position)) child (moveSlot (congrArg Head.inputs (Forwards child)) slot)) := by
  let moved := (Route) position
  let nextSlot := moveSlot (congrArg Head.inputs (Forwards child)) slot
  let oldFit := oldRead.operands slot
  let nextFit := newRead.operands nextSlot
  let oldCapture := capture printing.oldRoot printing.token (original position.val).2 (OldSites) position rfl
    (OldSpelling position) oldFit
  let newCapture := capture printing.oldRoot printing.token (shifted moved.val).2 (NextSites) moved rfl
    (NextSpelling moved) nextFit
  have firstSlot : HEq oldCapture.slot oldFit.typed := cast_heq _ _
  have lastSlot : HEq newCapture.slot nextFit.typed := cast_heq _ _
  have fitSlot := fitted_slot_heq current printing old next locations oldRequests nextRequests original shifted compared
    position moved (betaAddress_val (OldSites) (NextSites) (Agreement) position) child oldRead newRead slot
  have exactSlot := firstSlot.trans (fitSlot.trans lastSlot.symm)
  have tokens := (SignatureMethodCaptureReindex.variables_exact current printing old next locations oldRequests nextRequests
    original shifted compared position).2
  have exactName : oldCapture.token = newCapture.token := print_agrees tokens exactSlot
  have frame := profileFrame_eq current printing old next locations oldRequests nextRequests original shifted compared position
  exact captured_symbolic_heq current printing frame (slot_grade (congrArg Head.inputs (Forwards child)) slot)
    oldCapture newCapture exactSlot exactName

private theorem tagged_name_heq {A B : Type m} {a : A} {b : B} (same : HEq a b) :
    HEq ((Sum.inr a : current.stage.Label ⊕ A), ([] : List Token))
      ((Sum.inr b : current.stage.Label ⊕ B), ([] : List Token)) := by
  cases same
  rfl

include compared in
private theorem child_address_heq (child : Index) :
    HEq (Sum.inl child : CompanionAddresses (OldSites)) (Sum.inl child : CompanionAddresses (NextSites)) :=
  (cast_heq (SignatureOutputSiteAllocationReindex.addresses_eq (OldSites) (NextSites) (Agreement))
    (Sum.inl child)).symm.trans
      (heq_of_eq (SignatureOutputSiteAllocationReindex.address_original (OldSites) (NextSites) (Agreement) child))

include compared in
private theorem child_operation_heq (child : Index) :
    HEq (Ref (OldSites) child).val (Ref (NextSites) child).val := by
  have actual := SignatureOutputSiteAllocationReindex.appendedOp_exact (OldSites) (NextSites) (Agreement) (Before) (.inl child)
  rw (config := {transparency := .default})
    [SignatureOutputSiteAllocationReindex.address_original (OldSites) (NextSites) (Agreement) child] at actual
  exact (cast_heq _ _).symm.trans (heq_of_eq actual)

set_option hygiene false in
local notation "OldFrame" pos:arg => profileFrame current printing old locations oldRequests original pos
set_option hygiene false in
local notation "NextFrame" pos:arg => profileFrame current printing next locations nextRequests shifted pos

/-- The actual call selects the same fresh operation and the same
typed operands. Compare it at its full original result grade. -/
theorem namedCall_exact (position : BetaSites (OldSites)) (child : Index)
    (oldRead : ReadAt current printing old locations oldRequests original position child)
    (newRead : ReadAt current printing next locations nextRequests shifted ((Route) position) child) :
    HEq (⟨_, _, oldRead.namedCall current printing old locations oldRequests original position (OldSpelling position) child⟩ :
        Local (Joined (OldSites)) (OldFrame position).names)
      (⟨_, _, newRead.namedCall current printing next locations nextRequests shifted ((Route) position)
        (NextSpelling ((Route) position)) child⟩ : Local (Joined (NextSites)) (NextFrame ((Route) position)).names) := by
  let frame := profileFrame_eq current printing old next locations oldRequests nextRequests original shifted compared position
  let scopes := congrArg (fun view : Frame current.stage Registry => (⟨view.scope, view.names⟩ : NamedScope J VarLabel)) frame
  let fresh := SignatureOutputSiteAllocationReindex.checked_eq (Token := Token) (OldSites) (NextSites) (Agreement)
  exact callAt_heq (Before) fresh scopes
    (firstRef := Ref (OldSites) child) (nextRef := Ref (NextSites) child)
    (oldRead.operandsCode current printing old locations oldRequests original position (OldSpelling position) child)
    (newRead.operandsCode current printing next locations nextRequests shifted ((Route) position)
      (NextSpelling ((Route) position)) child)
    (tagged_name_heq current (child_address_heq current printing old next locations oldRequests nextRequests
      original shifted compared child))
    (child_operation_heq current printing old next locations oldRequests nextRequests original shifted compared child)
    (congrArg Head.inputs (Forwards child))
    (operandsCode_exact current printing old next locations oldRequests nextRequests original shifted compared position child oldRead newRead)

private theorem cast_symbolic_heq {first next : Frame current.stage Registry} (frame : first = next)
    {oldGrade newGrade : J.Obj × Nat}
    (oldGradeAt : oldGrade = (first.sort, first.degree)) (newGradeAt : newGrade = (next.sort, next.degree))
    (oldBody : Symbolic first.joinedHeader first.names oldGrade.1 oldGrade.2)
    (newBody : Symbolic next.joinedHeader next.names newGrade.1 newGrade.2)
    (same : HEq (⟨oldGrade.1, oldGrade.2, oldBody⟩ : Local first.joinedHeader first.names)
      (⟨newGrade.1, newGrade.2, newBody⟩ : Local next.joinedHeader next.names)) :
    HEq (cast (congrArg (fun grade : J.Obj × Nat => Symbolic first.joinedHeader first.names grade.1 grade.2)
      oldGradeAt) oldBody)
      (cast (congrArg (fun grade : J.Obj × Nat => Symbolic next.joinedHeader next.names grade.1 grade.2)
        newGradeAt) newBody) := by
  cases frame
  subst oldGrade newGrade
  have tails := eq_of_heq (Sigma.mk.inj (eq_of_heq same)).2
  obtain rfl := eq_of_heq (Sigma.mk.inj tails).2
  rfl

theorem symbolic_exact (position : BetaSites (OldSites)) (child : Index)
    (oldRead : ReadAt current printing old locations oldRequests original position child)
    (newRead : ReadAt current printing next locations nextRequests shifted ((Route) position) child) :
    HEq (oldRead.symbolic current printing old locations oldRequests original position (OldSpelling position) child)
      (newRead.symbolic current printing next locations nextRequests shifted ((Route) position)
        (NextSpelling ((Route) position)) child) :=
  cast_symbolic_heq current printing
    (profileFrame_eq current printing old next locations oldRequests nextRequests original shifted compared position)
    oldRead.grade newRead.grade _ _
    (namedCall_exact current printing old next locations oldRequests nextRequests original shifted compared position child oldRead newRead)

private theorem body_fields {first next : Frame current.stage Registry} (frame : first = next)
    {old : first.Body} {new : next.Body} (same : HEq old new) :
    HEq old.term new.term ∧ HEq old.code new.code := by
  cases frame
  cases eq_of_heq same
  exact ⟨HEq.rfl, HEq.rfl⟩

theorem raw_code_exact (position : BetaSites (OldSites)) (child : Index)
    (oldRead : ReadAt current printing old locations oldRequests original position child)
    (newRead : ReadAt current printing next locations nextRequests shifted ((Route) position) child) :
    let originalBody := oldRead.symbolic current printing old locations oldRequests original position (OldSpelling position) child
    let shiftedBody := newRead.symbolic current printing next locations nextRequests shifted ((Route) position)
      (NextSpelling ((Route) position)) child
    HEq originalBody.term shiftedBody.term ∧ HEq originalBody.code shiftedBody.code :=
  body_fields current printing
    (profileFrame_eq current printing old next locations oldRequests nextRequests original shifted compared position)
    (symbolic_exact current printing old next locations oldRequests nextRequests original shifted compared position child oldRead newRead)

end Emitted

section Legacy

open SignatureLocatedReaderReplay (RawReplay)
open SignatureMethodFamilyReplay (ReadReplay)
open SignatureOutputSiteAllocationReindex (RawTable raw_eq)

private theorem projected_of_index {P : Index → Type v} {Q : Index → Type w} {A B : Type x}
    {oldRead : Option (Σ index, P index)} {nextRead : Option (Σ index, Q index)}
    {oldTerm : (Σ index, P index) → A} {nextTerm : (Σ index, Q index) → B}
    (types : A = B) (selected : oldRead.map Sigma.fst = nextRead.map Sigma.fst)
    (same : ∀ index (first : P index) (next : Q index), HEq (oldTerm ⟨index, first⟩) (nextTerm ⟨index, next⟩)) :
    HEq (oldRead.map oldTerm) (nextRead.map nextTerm) := by
  cases types
  cases oldRead with
  | none =>
    cases nextRead with
    | none => rfl
    | some _ => cases selected
  | some old =>
    cases nextRead with
    | none => cases selected
    | some next =>
      rcases old with ⟨index, old⟩
      rcases next with ⟨newIndex, next⟩
      have atIndex : index = newIndex := Option.some.inj selected
      subst newIndex
      exact heq_of_eq (congrArg some (eq_of_heq (same index old next)))

set_option hygiene false in
local notation "OldReader" =>
  SignatureOutputGeneratedGuardDriver.basedMethodReader current old locations oldRequests original printing rfl
set_option hygiene false in
local notation "NextReader" =>
  SignatureOutputGeneratedGuardDriver.basedMethodReader current next locations nextRequests shifted printing rfl

/-- Replay the actual direct legacy reader, preserving its selected
generated child, written guard term, and rejection behaviour. -/
def basedMethodReader_reindex : RawReplay (OldReader) (NextReader) (Route) := by
  intro position
  let types := congrArg (fun allocated : RawTable SortLabel VarLabel Token =>
    Independent.Term (J := J) (Table.append current.stage.table allocated.2))
    (raw_eq (Token := Token) (OldSites) (NextSites) (Agreement))
  apply ReadReplay.ofProjected types
  exact projected_of_index types
    (selected_child_exact current printing old next locations oldRequests nextRequests original shifted compared position)
    (fun index firstPacket nextPacket => (raw_code_exact current printing old next locations oldRequests nextRequests
      original shifted compared position index firstPacket nextPacket).1)

end Legacy

end
end NatCubical.Glue.Sections.SignatureDirectBasedMethodReindex
