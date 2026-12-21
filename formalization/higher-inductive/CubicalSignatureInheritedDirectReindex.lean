import CubicalSignatureDirectBasedMethodReindex

namespace NatCubical.Glue.Sections.SignatureInheritedDirectReindex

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
open SignatureDirectBasedMethodReindex (moveFit reflectFit)
open SignatureOutputInheritedMethod (OperandFit Captured operandGrade prepareUpper prepareUpper_iff inheritedResultGrade
  capturedOperands symbolicCallBeforeAppend)
open SignatureLocatedFrameReindex (Frame atBeta profileFrame profileFrame_eq)
open SignatureAppendedComputationGuards (variableNamed)
open SignatureOutputInheritedMethodReader (originalCall readCall readCall_inherited_iff Policy ReadCall)
open SignatureNestedInfinitary (Resolved)
open InfinitaryOperands (Slot)
open SignatureCompleteTerms (Raw)
open SignatureLocatedReaderReplay (RawReplay)
open SignatureMethodFamilyReplay (ReadReplay)
open SignatureBasedJReplay (CheckedBetaWithOutput)
open SignatureSignedGuardReindex (Spellings betaAddress betaAddress_val)
open SignatureLocatedMethodReindex (moveSlot)
open SignatureIntrinsicBoundaries (Symbolic)

universe m u v w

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
local notation "Adapter" => SignatureCompleteSignature.termAdapter environment.localCompiler.identity external

set_option hygiene false in
local notation "TokensFor" family:arg pos:arg spelling:arg =>
  fun slot => (variableNamed current.stage (withCompanions family) (generatedPair family pos) spelling slot).val

private theorem captured_heq {first next : Frame current.stage Registry} (frame : first = next)
    {oldGrade nextGrade : J.Obj × Nat} (grade : oldGrade = nextGrade)
    (a : Captured first.names oldGrade) (b : Captured next.names nextGrade)
    (slots : HEq a.slot b.slot) (tokens : a.token = b.token) : HEq a b := by
  cases frame
  cases grade
  rcases a with ⟨aSlot, aToken, aReads, aGrade⟩
  rcases b with ⟨bSlot, bToken, bReads, bGrade⟩
  cases eq_of_heq slots
  cases tokens
  rfl

private theorem printed_token {A B : Type m} {f : A → VarLabel} {g : B → VarLabel}
    (tokens : HEq f g) {a : A} {b : B} (slot : HEq a b) : f a = g b := by
  cases slot
  exact congrFun (eq_of_heq tokens) a

private def emitted {head : Nat} {labels : List Nat} (frame : Frame current.stage Registry)
    (branch : Resolved Registry head labels) (selected : (Registry).check head labels = some branch)
    (captured : ∀ slot : Slot branch.val, Captured frame.names (operandGrade printing.oldRoot printing.token branch slot))
    (grade : inheritedResultGrade printing.oldRoot printing.token branch = (frame.sort, frame.degree))
    (spelled : {n : Nat // printing.oldRoot n = printing.oldRoot head}) : frame.Body :=
  cast (congrArg (fun rank : J.Obj × Nat => Symbolic frame.joinedHeader frame.names rank.1 rank.2) grade)
    (symbolicCallBeforeAppend (Before) frame.fresh.2 printing.oldRoot
      (fun n => Sum.inl (printing.oldRoot n)) printing.token (congrArg Sum.inl spelled.property) branch selected
      frame.names captured)

private theorem emitted_heq {head : Nat} {labels : List Nat} {first next : Frame current.stage Registry}
    (frame : first = next) {oldBranch nextBranch : Resolved Registry head labels}
    (branch : oldBranch = nextBranch)
    (oldSelected : (Registry).check head labels = some oldBranch)
    (nextSelected : (Registry).check head labels = some nextBranch)
    (oldCaptures : ∀ slot : Slot oldBranch.val, Captured first.names (operandGrade printing.oldRoot printing.token oldBranch slot))
    (nextCaptures : ∀ slot : Slot nextBranch.val, Captured next.names (operandGrade printing.oldRoot printing.token nextBranch slot))
    (oldGrade : inheritedResultGrade printing.oldRoot printing.token oldBranch = (first.sort, first.degree))
    (nextGrade : inheritedResultGrade printing.oldRoot printing.token nextBranch = (next.sort, next.degree))
    (oldSpelling nextSpelling : {n : Nat // printing.oldRoot n = printing.oldRoot head})
    (number : oldSpelling.val = nextSpelling.val)
    (captures : HEq oldCaptures nextCaptures) :
    HEq (emitted current printing first oldBranch oldSelected oldCaptures oldGrade oldSpelling)
      (emitted current printing next nextBranch nextSelected nextCaptures nextGrade nextSpelling) := by
  cases frame
  cases branch
  cases Subtype.ext number
  cases eq_of_heq captures
  rfl

private theorem captures_heq {head : Nat} {labels : List Nat} {first next : Frame current.stage Registry}
    (frame : first = next) {oldBranch nextBranch : Resolved Registry head labels}
    (branch : oldBranch = nextBranch)
    (a : ∀ slot : Slot oldBranch.val, Captured first.names (operandGrade printing.oldRoot printing.token oldBranch slot))
    (b : ∀ slot : Slot nextBranch.val, Captured next.names (operandGrade printing.oldRoot printing.token nextBranch slot))
    (same : ∀ slot : Slot oldBranch.val, HEq (a slot)
      (b (cast (congrArg (fun resolved : Resolved Registry head labels => Slot resolved.val) branch) slot))) :
    HEq a b := by
  cases frame
  cases branch
  exact heq_of_eq (funext fun slot => eq_of_heq (same slot))

private theorem branch_value {head : Nat} {labels : List Nat} {A : Sort _}
    (f : ∀ branch : Resolved Registry head labels, Slot branch.val → A)
    {a b : Resolved Registry head labels} (branch : a = b) (slot : Slot a.val) :
    f a slot = f b (cast (congrArg (fun resolved : Resolved Registry head labels => Slot resolved.val) branch) slot) := by
  cases branch
  rfl

section SingleRead

variable {oldState nextState : State.{u} Value}
  {firstSites laterSites : Index → Site.{m,u} (VarLabel := VarLabel) sorts Registry}
  {first : BetaSites firstSites} {later : BetaSites laterSites}
  {point motive : Raw Registry} {head : Nat} {labels : List Nat}
  {operands : ∀ branch : Resolved Registry head labels, Slot branch.val → Raw Registry}
  {oldResult : Value oldState.context} {nextResult : Value nextState.context}
  {oldBeta : CheckedBetaWithOutput Registry environment external full supplier Adapter output oldState.locals
    point motive (.call head labels operands) oldResult}
  {nextBeta : CheckedBetaWithOutput Registry environment external full supplier Adapter output nextState.locals
    point motive (.call head labels operands) nextResult}
  {oldRequest : Request sorts current.carrier VarLabel oldState (.computation oldBeta)}
  {nextRequest : Request sorts current.carrier VarLabel nextState (.computation nextBeta)}
  (oldChecked : oldRequest.Checked) (nextChecked : nextRequest.Checked)

private theorem prepare_agrees (branch : Resolved Registry head labels)
    (move : ∀ {i g}, OperandFit printing.oldRoot printing.token oldChecked i g →
      OperandFit printing.oldRoot printing.token nextChecked i g)
    (reflect : ∀ {i g}, OperandFit printing.oldRoot printing.token nextChecked i g →
      OperandFit printing.oldRoot printing.token oldChecked i g)
    (grade : ((generatedPair firstSites first).sort, (generatedPair firstSites first).degree) =
      ((generatedPair laterSites later).sort, (generatedPair laterSites later).degree)) :
    (prepareUpper printing.oldRoot printing.token oldChecked branch operands firstSites first).isSome ↔
      (prepareUpper printing.oldRoot printing.token nextChecked branch operands laterSites later).isSome := by
  rw (config := {transparency := .default}) [prepareUpper_iff, prepareUpper_iff]
  constructor
  · rintro ⟨args, result⟩
    exact ⟨fun slot => (args slot).elim fun actual => ⟨⟨actual.index, actual.written, move actual.fit⟩⟩,
      result.trans grade⟩
  · rintro ⟨args, result⟩
    exact ⟨fun slot => (args slot).elim fun actual => ⟨⟨actual.index, actual.written, reflect actual.fit⟩⟩,
      result.trans grade.symm⟩

/-- The actual legacy read on a checked constructor call fits all
    the same retained origins and keeps the result grade. -/
theorem readCall_available
    (move : ∀ {i g}, OperandFit printing.oldRoot printing.token oldChecked i g →
      OperandFit printing.oldRoot printing.token nextChecked i g)
    (reflect : ∀ {i g}, OperandFit printing.oldRoot printing.token nextChecked i g →
      OperandFit printing.oldRoot printing.token oldChecked i g)
    (grade : ((generatedPair firstSites first).sort, (generatedPair firstSites first).degree) =
      ((generatedPair laterSites later).sort, (generatedPair laterSites later).degree)) :
    (readCall printing firstSites (Policy.inherited printing firstSites) operands oldBeta oldChecked first).isSome ↔
      (readCall printing laterSites (Policy.inherited printing laterSites) operands nextBeta nextChecked later).isSome := by
  have branch := Option.some.inj
    ((originalCall printing operands oldBeta).resolved.symm.trans (originalCall printing operands nextBeta).resolved)
  rw [readCall_inherited_iff, readCall_inherited_iff]
  have replay := prepare_agrees current printing (first := first) (later := later) oldChecked nextChecked
    (originalCall printing operands oldBeta).selected move reflect grade
  have equality := congrArg
    (fun selected => (prepareUpper printing.oldRoot printing.token nextChecked selected operands laterSites later).isSome)
    branch
  exact replay.trans (Iff.intro (fun h => equality.symm.trans h) (fun h => equality.trans h))

set_option hygiene false in
local notation "ReadAtCall" siteFamily:arg pointAt:arg kernel:arg checked:arg =>
  ReadCall printing siteFamily (Policy.inherited printing siteFamily) operands kernel checked pointAt

/-- Compare the actual symbolic call even when the native supplier
    certificates have different contexts and checked children. -/
theorem readCall_symbolic
    (oldAt : firstSites first.val = oldChecked.site) (newAt : laterSites later.val = nextChecked.site)
    (oldSpelling : Spellings (Token := Token) firstSites first) (nextSpelling : Spellings (Token := Token) laterSites later)
    (frame : atBeta current.stage firstSites first oldSpelling = atBeta current.stage laterSites later nextSpelling)
    (tokens : HEq (TokensFor firstSites first oldSpelling) (TokensFor laterSites later nextSpelling))
    (slots : ∀ {i g} {j h},
      (a : OperandFit printing.oldRoot printing.token oldChecked i g) →
      (b : OperandFit printing.oldRoot printing.token nextChecked j h) → i = j → HEq a.typed b.typed)
    (oldCall : ReadAtCall firstSites first oldBeta oldChecked)
    (nextCall : ReadAtCall laterSites later nextBeta nextChecked) :
    HEq (oldCall.symbolic printing firstSites (Policy.inherited printing firstSites) operands oldBeta oldChecked first oldAt oldSpelling)
      (nextCall.symbolic printing laterSites (Policy.inherited printing laterSites) operands nextBeta nextChecked later newAt nextSpelling) := by
  let a := originalCall printing operands oldBeta
  let b := originalCall printing operands nextBeta
  have branch : a.selected = b.selected := Option.some.inj (a.resolved.symm.trans b.resolved)
  let before := atBeta current.stage firstSites first oldSpelling
  let after := atBeta current.stage laterSites later nextSpelling
  let oldCaptures := capturedOperands printing.oldRoot printing.token oldChecked a.selected operands
    firstSites first oldAt oldSpelling oldCall.prepared
  let nextCaptures := capturedOperands printing.oldRoot printing.token nextChecked b.selected operands
    laterSites later newAt nextSpelling nextCall.prepared
  let slotType := congrArg (fun resolved : Resolved Registry head labels => Slot resolved.val) branch
  have same (slot : Slot a.selected.val) : HEq (oldCaptures slot) (nextCaptures (cast slotType slot)) := by
    let moved := cast slotType slot
    let p := oldCall.prepared.locals slot
    let q := nextCall.prepared.locals moved
    have written : operands a.selected slot = operands b.selected moved :=
      branch_value current printing operands branch slot
    have index := Raw.localVar.inj (p.written.symm.trans (written.trans q.written))
    have oldSlot : HEq (oldCaptures slot).slot p.fit.typed := cast_heq _ _
    have newSlot : HEq (nextCaptures moved).slot q.fit.typed := cast_heq _ _
    have exactSlot := oldSlot.trans ((slots p.fit q.fit index).trans newSlot.symm)
    have grade : operandGrade printing.oldRoot printing.token a.selected slot =
        operandGrade printing.oldRoot printing.token b.selected moved :=
      branch_value current printing (operandGrade printing.oldRoot printing.token) branch slot
    exact captured_heq current printing frame grade (oldCaptures slot) (nextCaptures moved) exactSlot
      (printed_token tokens exactSlot)
  have oldHead : oldCall.target.val = head :=
    congrArg Subtype.val (Option.some.inj oldCall.targetRead.symm)
  have nextHead : nextCall.target.val = head :=
    congrArg Subtype.val (Option.some.inj nextCall.targetRead.symm)
  let name₁ : {n : Nat // printing.oldRoot n = printing.oldRoot head} :=
    ⟨oldCall.target.val, Sum.inl.inj oldCall.target.property⟩
  let name₂ : {n : Nat // printing.oldRoot n = printing.oldRoot head} :=
    ⟨nextCall.target.val, Sum.inl.inj nextCall.target.property⟩
  exact emitted_heq current printing (first := before) (next := after) frame branch a.resolved b.resolved oldCaptures nextCaptures
    oldCall.prepared.grade nextCall.prepared.grade name₁ name₂ (oldHead.trans nextHead.symm)
    (captures_heq current printing frame branch oldCaptures nextCaptures same)

end SingleRead

section SourceReading

open SignatureOutputInheritedMethodReader (Read read read_inherited)

variable {oldState nextState : State.{u} Value}
  {firstSites laterSites : Index → Site.{m,u} (VarLabel := VarLabel) sorts Registry}
  {first : BetaSites firstSites} {later : BetaSites laterSites}
  {occurrence : Occurrence Registry}
  (firstRead : ReadingWithOutput environment external full supplier Adapter output oldState.locals occurrence)
  (nextRead : ReadingWithOutput environment external full supplier Adapter output nextState.locals occurrence)
  {oldRequest : Request sorts current.carrier VarLabel oldState firstRead}
  {nextRequest : Request sorts current.carrier VarLabel nextState nextRead}
  (oldChecked : oldRequest.Checked) (nextChecked : nextRequest.Checked)

set_option hygiene false in
local notation "ReadFor" family:arg pos:arg reading:arg checked:arg =>
  read printing family (Policy.inherited printing family) pos reading checked
set_option hygiene false in
local notation "WrittenFor" family:arg pos:arg reading:arg checked:arg atSite:arg spelling:arg =>
  fun witness => (Read.symbolic printing family (Policy.inherited printing family) pos reading checked witness atSite spelling).term

private theorem map_options {P : Type v} {Q : Type w} {A B : Type m}
    {left : Option P} {right : Option Q} {f : P → A} {g : Q → B}
    (types : A = B) (accepted : left.isSome ↔ right.isSome)
    (values : ∀ a b, left = some a → right = some b → HEq (f a) (g b)) :
    HEq (left.map f) (right.map g) := by
  cases types
  cases left with
  | none =>
    cases right with
    | none => rfl
    | some _ => cases accepted.mpr rfl
  | some a =>
    cases right with
    | none => cases accepted.mp rfl
    | some b => exact heq_of_eq (congrArg some (eq_of_heq (values a b rfl rfl)))

private theorem raw_of_symbolic {first next : Frame current.stage Registry} (frame : first = next)
    {oldBody : first.Body} {newBody : next.Body} (same : HEq oldBody newBody) :
    HEq oldBody.term newBody.term := by
  cases frame
  cases eq_of_heq same
  rfl

/-- Recheck the actual method branches at one source occurrence.
    Every unsupported source still fails at the ordinary reader. -/
theorem read_projected
    (oldAt : firstSites first.val = oldChecked.site) (newAt : laterSites later.val = nextChecked.site)
    (oldSpelling : Spellings (Token := Token) firstSites first) (nextSpelling : Spellings (Token := Token) laterSites later)
    (frame : atBeta current.stage firstSites first oldSpelling = atBeta current.stage laterSites later nextSpelling)
    (tokens : HEq (TokensFor firstSites first oldSpelling) (TokensFor laterSites later nextSpelling))
    (move : ∀ {i g}, OperandFit printing.oldRoot printing.token oldChecked i g →
      OperandFit printing.oldRoot printing.token nextChecked i g)
    (reflect : ∀ {i g}, OperandFit printing.oldRoot printing.token nextChecked i g →
      OperandFit printing.oldRoot printing.token oldChecked i g)
    (slots : ∀ {i g} {j h},
      (a : OperandFit printing.oldRoot printing.token oldChecked i g) →
      (b : OperandFit printing.oldRoot printing.token nextChecked j h) → i = j → HEq a.typed b.typed) :
    HEq ((ReadFor firstSites first firstRead oldChecked).map
      (WrittenFor firstSites first firstRead oldChecked oldAt oldSpelling))
      ((ReadFor laterSites later nextRead nextChecked).map
        (WrittenFor laterSites later nextRead nextChecked newAt nextSpelling)) := by
  have types := congrArg (fun f : Frame current.stage Registry =>
    Independent.Term (J := J) (Table.append current.stage.table f.fresh.1.2)) frame
  apply map_options types
  · cases firstRead with
    | elimination _ => cases nextRead; exact Iff.rfl
    | @computation point motive method value beta =>
      cases nextRead with
      | computation nextBeta =>
        cases method with
        | call head labels operands =>
          rw [read_inherited, read_inherited, Option.isSome_map, Option.isSome_map]
          exact readCall_available current printing oldChecked nextChecked move reflect
            (congrArg (fun f : Frame current.stage Registry => (f.sort, f.degree)) frame)
        | _ => exact Iff.rfl
  · intro oldFound newFound _ _
    cases oldFound with
    | inherited oldCall =>
      cases newFound with
      | inherited nextCall =>
        exact raw_of_symbolic current printing frame
          (readCall_symbolic current printing _ _ oldAt newAt oldSpelling nextSpelling
            frame tokens slots oldCall nextCall)

end SourceReading

section Driver

open SignatureOutputGeneratedGuardDriver (inheritedMethodReader)
open SignatureOutputGuardAssembly (spellings)
open SignatureOutputSiteAllocationReindex (RawTable raw_eq)

set_option hygiene false in
local notation "OldSpelling" => spellings (Token := Token)
  (fun index => (original index).1.val.1) (fun index => (original index).1.val.2)
  (fun index => oldRequests index (original index).1) (fun index => (original index).2)
set_option hygiene false in
local notation "NextSpelling" => spellings (Token := Token)
  (fun index => (shifted index).1.val.1) (fun index => (shifted index).1.val.2)
  (fun index => nextRequests index (shifted index).1) (fun index => (shifted index).2)

include compared in

private theorem retained_slot_exact (index : Index) {i j : Nat} {g h : J.Obj × Nat}
    (a : OperandFit printing.oldRoot printing.token (original index).2 i g)
    (b : OperandFit printing.oldRoot printing.token (shifted index).2 j h) (known : i = j) :
    HEq a.typed b.typed := by
  let arity := SignatureRetainedMethodReindex.arity_eq current printing old next locations oldRequests nextRequests
    original shifted compared index
  let moved := moveSlot arity a.typed
  let trace := (shifted index).2.trace
  have origin := SignatureRetainedMethodReindex.origin_eq current printing old next locations oldRequests nextRequests
    original shifted compared index a.typed
  have sameOrigin : trace.final.origin (trace.rawSlot moved) = trace.final.origin (trace.rawSlot b.typed) :=
    origin.trans (a.origin.trans (known.trans b.origin.symm))
  have sameRaw := trace.inferred_origin_injective sameOrigin
  have sameSlot : moved = b.typed :=
    (trace.typed_raw moved).symm.trans ((congrArg trace.typedSlot sameRaw).trans (trace.typed_raw b.typed))
  exact (cast_heq _ a.typed).symm.trans (heq_of_eq sameSlot)

set_option hygiene false in
local notation "OldReader" => inheritedMethodReader current old locations oldRequests original printing rfl
set_option hygiene false in
local notation "NextReader" => inheritedMethodReader current next locations nextRequests shifted printing rfl

private theorem replay_at (prior : BetaSites (OldSites)) (after : BetaSites (NextSites))
    (position : after = (Route) prior) :
    HEq (((OldReader).read prior).map (fun selected => ((OldReader).symbolic prior selected).term))
      (((NextReader).read after).map (fun selected => ((NextReader).symbolic after selected).term)) := by
  have frame := profileFrame_eq current printing old next locations oldRequests nextRequests original shifted compared prior
  have tokens := (SignatureMethodCaptureReindex.variables_exact current printing old next locations oldRequests nextRequests
    original shifted compared prior).2
  have atIndex : after.val = prior.val := (congrArg Subtype.val position).trans
    (betaAddress_val (OldSites) (NextSites) (Agreement) prior)
  rw [← position] at frame tokens
  rcases prior with ⟨index, firstBeta⟩
  rcases after with ⟨nextIndex, nextBeta⟩
  change nextIndex = index at atIndex
  subst nextIndex
  exact read_projected current printing (original index).1.val.2 (shifted index).1.val.2
    (original index).2 (shifted index).2 rfl rfl (OldSpelling ⟨index, firstBeta⟩) (NextSpelling ⟨index, nextBeta⟩)
    frame tokens
    (moveFit current printing old next locations oldRequests nextRequests original shifted compared index)
    (reflectFit current printing old next locations oldRequests nextRequests original shifted compared index)
    (retained_slot_exact current printing old next locations oldRequests nextRequests original shifted compared index)

/-- The production direct inherited reader keeps its success, failure,
    and exact emitted upper guard after replaying the actual sites. -/
def inheritedMethodReader_reindex : RawReplay (OldReader) (NextReader) (Route) := by
  intro position
  let types := congrArg (fun allocated : RawTable SortLabel VarLabel Token =>
    Independent.Term (J := J) (Table.append current.stage.table allocated.2))
    (raw_eq (Token := Token) (OldSites) (NextSites) (Agreement))
  exact ReadReplay.ofProjected types
    (replay_at current printing old next locations oldRequests nextRequests original shifted compared position ((Route) position) rfl)

end Driver

end
end NatCubical.Glue.Sections.SignatureInheritedDirectReindex
