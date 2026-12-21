import CubicalSignatureLocatedReaderReplay
import CubicalSignatureLocatedFrameReindex
import CubicalSignatureOutputOperandTupleReindex

namespace NatCubical.Glue.Sections.SignatureRetainedMethodReindex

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
open SignatureInferredComputationAssembly (BetaSites generatedPair generated_beta)
open SignatureAppendedComputationGuards (variableNamed)
open SignatureOutputGeneratedGuardDriver (UpperMethod inferUpper localMethodReader)
open SignatureOutputRetainedMethod (Fit findFit_replay slotProfile upperProfile targetSlot)
open SignatureLocatedReaderReplay (RawReplay)
open SignatureMethodFamilyReplay (ReadReplay)
open SignatureSignedGuardReindex (Spellings betaAddress betaAddress_val)
open SignatureOutputSiteAllocationReindex (RawTable rawAllocation raw_eq)
open SignatureIntrinsicBoundaries (Symbolic)

universe m u

noncomputable section

section Local

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {signature : InterleavedSignature J} {registry : HeadResolution.Registry signature}
  {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains rows}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget rows (domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier registry environment Value}
  {output : SignatureCompleteTerms.OutputReader environment Value}
  {SortLabel VarLabel Token Index : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  (earlier : AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq)
  (sites : Index → Site.{m,u} (VarLabel := VarLabel) sorts registry) (position : BetaSites sites)
  (spelling : Spellings (Token := Token) sites position)

set_option hygiene false in
local notation "Pair" => generatedPair sites position
set_option hygiene false in
local notation "Joined" => Allocated.appendedHeader (Token := Token) (withCompanions sites) earlier.compiled.headers
set_option hygiene false in
local notation "ParentOp" => Allocated.appendedOp (Token := Token) (withCompanions sites) earlier.compiled.headers (Pair).beta
set_option hygiene false in
local notation "Adapter" => SignatureCompleteSignature.termAdapter environment.localCompiler.identity external

variable {state : State.{u} Value} {source : Occurrence registry}
  {reading : ReadingWithOutput environment external full supplier Adapter output state.locals source}
  {request : Request sorts Y VarLabel state reading} (checked : request.Checked)
  (atSite : sites position.val = checked.site)

include atSite in
private theorem headed : ((Joined).signature.head (ParentOp)).inputs = checked.site.parameters.inputs := by
  have head := Allocated.appended_head_exact (Token := Token) (withCompanions sites) earlier.compiled.headers (Pair).beta
  rw [generated_beta] at head ⊢
  exact (congrArg Head.inputs head).trans (congrArg (fun site => site.parameters.inputs) atSite)

/-- Transport a retained typed variable into the actual joined caller. -/
def joinedSlot (slot : checked.site.parameters.inputs.scope.Variable) :
    ((Joined).signature.head (ParentOp)).inputs.scope.Variable :=
  cast (congrArg (fun arity : Arity J => arity.scope.Variable) (headed earlier sites position checked atSite).symm) slot

include atSite in
private theorem actual_method {center motive method : SignatureCompleteTerms.Raw registry}
    (checkedSource : source = .jBeta center motive method) : (Pair).method = method := by
  have original := (Pair).source
  rw [generated_beta] at original
  have atSource := (congrArg Site.source atSite).trans checkedSource
  exact (Occurrence.jBeta.inj (original.symm.trans atSource)).2.2

private theorem cast_term {Root Label : Type m} {table : Table SortLabel VarLabel Token Root Label}
    {header : Table.Checked sorts table} {scope : DemandScope.{m,m,m} J} {names : Names VarLabel scope.Variable}
    {before after : J.Obj × Nat} (same : before = after) (body : Symbolic header names before.1 before.2) :
    (cast (congrArg (fun grade : J.Obj × Nat => Symbolic header names grade.1 grade.2) same) body).term = body.term := by
  cases same
  rfl

private theorem upper_term {center motive : SignatureCompleteTerms.Raw registry} {index : Nat}
    {result : Value state.context}
    (beta : SignatureBasedJReplay.CheckedBetaWithOutput registry environment external full supplier Adapter output
      state.locals center motive (.localVar index) result)
    {ownRequest : Request sorts Y VarLabel state (.computation beta)} (checked : ownRequest.Checked)
    (atSite : sites position.val = checked.site) (fit : Fit checked index) :
    (SignatureOutputRetainedMethod.upperWithSpelling beta checked fit earlier sites position.val atSite spelling).term =
      .var (variableNamed earlier (withCompanions sites) (Pair) spelling
        (joinedSlot earlier sites position checked atSite fit.slot)).val := by
  let slot := targetSlot beta checked fit earlier sites position.val atSite
  let printed := variableNamed earlier (withCompanions sites) (Pair) spelling slot
  exact cast_term (SignatureOutputRetainedMethod.targetProfile beta checked fit earlier sites position.val atSite)
    (Symbolic.ofVariable printed.val slot printed.property)

/-- An actual reply identifies the original local and the exact
    printable name of its retained typed slot. -/
theorem inferUpper_exact {witness : UpperMethod earlier sites position spelling}
    (found : inferUpper earlier sites position spelling checked atSite = some witness) :
    ∃ index, (Pair).method = .localVar index ∧ ∃ fit : Fit checked index,
      witness.symbolic.term = .var (variableNamed earlier (withCompanions sites) (Pair) spelling
        (joinedSlot earlier sites position checked atSite fit.slot)).val := by
  cases reading with
  | elimination eliminated =>
      have impossible : (sites position.val).source.IsBeta := position.property
      rw [atSite] at impossible
      exact False.elim impossible
  | @computation center motive method result beta =>
      cases method <;> try solve
        | change none = some witness at found
          cases found
      rename_i index
      change (SignatureOutputRetainedMethod.inferUpperWithSpelling beta checked earlier sites position.val atSite spelling).attach.map
        (fun entry => (⟨entry.val, SignatureOutputRetainedMethod.inferUpperWithSpelling_licensed
          beta checked earlier sites position.val atSite spelling entry.property⟩ : UpperMethod earlier sites position spelling)) =
        some witness at found
      obtain ⟨entry, _, rfl⟩ := Option.map_eq_some_iff.mp found
      obtain ⟨fit, matched⟩ := (SignatureOutputRetainedMethod.inferUpperWithSpelling_eq_some_iff
        beta checked earlier sites position.val atSite spelling entry.val).mp entry.property
      refine ⟨index, actual_method sites position checked atSite rfl, fit, ?_⟩
      change entry.val.term = _
      rw [← matched]
      exact upper_term earlier sites position spelling beta checked atSite fit

theorem inferUpper_available : (inferUpper earlier sites position spelling checked atSite).isSome ↔
    ∃ index, (Pair).method = .localVar index ∧ Nonempty (Fit checked index) := by
  constructor
  · intro found
    obtain ⟨witness, exactRead⟩ := Option.isSome_iff_exists.mp found
    obtain ⟨index, method, fit, _⟩ := inferUpper_exact earlier sites position spelling checked atSite exactRead
    exact ⟨index, method, ⟨fit⟩⟩
  · rintro ⟨index, methodAt, ⟨fit⟩⟩
    cases reading with
    | elimination eliminated =>
        have impossible : (sites position.val).source.IsBeta := position.property
        rw [atSite] at impossible
        exact False.elim impossible
    | @computation center motive method result beta =>
        have shape := (actual_method sites position checked atSite
          (show Occurrence.jBeta center motive method = .jBeta center motive method from rfl)).symm.trans methodAt
        subst method
        exact (SignatureOutputGeneratedGuardDriver.inferUpper_retained_iff earlier sites position spelling beta checked atSite).mpr ⟨fit⟩

end Local

section Paired

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Index : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  (current : SignatureDynamicComputationSource.State C sorts sortEq VarLabel Token)
  (printing : Printing current.stage)

set_option hygiene false in
local notation "Registry" => printing.registry current.stage

variable {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} current.stage.written.domains current.rows}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget current.rows (current.stage.written.domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier Registry environment Value}
  {output : SignatureCompleteTerms.OutputReader environment Value} {agrees : ValueRelation.{u}}
  {written : List (SignatureLargeFormations.Raw (SignatureCompleteTerms.Raw Registry))}
  (old next : State.{u} Value) (locations : Index → Location current (registry := Registry) written)

set_option hygiene false in
local notation "Reached" initial:arg position:arg => Located (environment := environment) (external := external)
  (full := full) (supplier := supplier) (output := output) current initial locations position

variable (oldRequests : ∀ position (located : Reached old position),
    Request sorts current.carrier VarLabel located.val.1 located.val.2)
  (nextRequests : ∀ position (located : Reached next position),
    Request sorts current.carrier VarLabel located.val.1 located.val.2)
  (original : Profiles current old locations oldRequests)
  (shifted : Profiles current next locations nextRequests)
  (compared : ∀ position, SiteReplay current environment external full supplier output agrees
    old next locations oldRequests nextRequests (original position) (shifted position))

set_option hygiene false in
local notation "OldSites" => sites current old locations oldRequests original
set_option hygiene false in
local notation "NextSites" => sites current next locations nextRequests shifted
set_option hygiene false in
local notation "Agreement" => fun index => (compared index).allocation
set_option hygiene false in
local notation "Route" => betaAddress (OldSites) (NextSites) (Agreement)
set_option hygiene false in
local notation "OldReader" => localMethodReader current old locations oldRequests original
set_option hygiene false in
local notation "NextReader" => localMethodReader current next locations nextRequests shifted
set_option hygiene false in
local notation "OldSpelling" => SignatureOutputGuardAssembly.spellings (Token := Token)
  (fun index => (original index).1.val.1) (fun index => (original index).1.val.2)
  (fun index => oldRequests index (original index).1) (fun index => (original index).2)
set_option hygiene false in
local notation "NextSpelling" => SignatureOutputGuardAssembly.spellings (Token := Token)
  (fun index => (shifted index).1.val.1) (fun index => (shifted index).1.val.2)
  (fun index => nextRequests index (shifted index).1) (fun index => (shifted index).2)

private def moveSlot {first next : Arity J} (same : first = next) (slot : first.scope.Variable) : next.scope.Variable :=
  cast (congrArg (fun arity : Arity J => arity.scope.Variable) same) slot

private theorem moveSlot_profile {first next : Arity J} (same : first = next) (slot : first.scope.Variable) :
    (first.scope.sort slot, first.scope.cube slot) =
      (next.scope.sort (moveSlot same slot), next.scope.cube (moveSlot same slot)) := by
  cases same
  rfl

private theorem moveSlot_inverse {first next : Arity J} (same : first = next) (slot : next.scope.Variable) :
    moveSlot same (moveSlot same.symm slot) = slot := by
  cases same
  rfl

private theorem cast_slots {a b c d : Arity J} (ac : a = c) (bd : b = d) (ab : a = b)
    (slot : a.scope.Variable) : HEq (moveSlot ac slot) (moveSlot bd (moveSlot ab slot)) := by
  cases ac
  cases bd
  cases ab
  rfl

private theorem apply_print {A B Label : Type m} {f : A → Label} {g : B → Label}
    (names : HEq f g) {a : A} {b : B} (slots : HEq a b) : f a = g b := by
  cases slots
  exact congrFun (eq_of_heq names) a

include compared in
theorem arity_eq (position : Index) :
    (original position).2.site.parameters.inputs = (shifted position).2.site.parameters.inputs :=
  congrArg Parameters.inputs ((Agreement) position).parameters

theorem origin_eq (position : Index) (slot : (original position).2.site.parameters.inputs.scope.Variable) :
    let moved := moveSlot (arity_eq current printing old next locations oldRequests nextRequests original shifted compared position) slot
    (shifted position).2.trace.final.origin ((shifted position).2.trace.rawSlot moved) =
      (original position).2.trace.final.origin ((original position).2.trace.rawSlot slot) := by
  let replay := compared position
  have exactAt {accepted : (nextRequests position (shifted position).1).Checked}
      (same : replay.data.checked = accepted) :
      let arity := replay.data.arity_exact.trans (congrArg (fun check => check.site.parameters.inputs) same)
      accepted.trace.final.origin (accepted.trace.rawSlot (moveSlot arity slot)) =
        (original position).2.trace.final.origin ((original position).2.trace.rawSlot slot) := by
    cases same
    exact replay.data.targetSlot_origin slot
  exact exactAt replay.selected

include compared in
private theorem grade_eq (position : Index) :
    upperProfile (original position).2 = upperProfile (shifted position).2 :=
  Prod.ext ((Agreement) position).resultSort ((Agreement) position).parameterGrade

def moveFit (position : Index) {index : Nat} (fit : Fit (original position).2 index) : Fit (shifted position).2 index where
  slot := moveSlot (arity_eq current printing old next locations oldRequests nextRequests original shifted compared position) fit.slot
  origin := (origin_eq current printing old next locations oldRequests nextRequests original shifted compared position fit.slot).trans fit.origin
  profile := (moveSlot_profile _ fit.slot).symm.trans
    (fit.profile.trans (grade_eq current printing old next locations oldRequests nextRequests original shifted compared position))

def reflectFit (position : Index) {index : Nat} (fit : Fit (shifted position).2 index) : Fit (original position).2 index := by
  let same := arity_eq current printing old next locations oldRequests nextRequests original shifted compared position
  let previous := moveSlot same.symm fit.slot
  have back := moveSlot_inverse same fit.slot
  have origin := origin_eq current printing old next locations oldRequests nextRequests original shifted compared position previous
  change (shifted position).2.trace.final.origin ((shifted position).2.trace.rawSlot (moveSlot same previous)) = _ at origin
  have preserved :=
    (congrArg (fun slot => (shifted position).2.trace.final.origin ((shifted position).2.trace.rawSlot slot)) back).symm.trans origin
  have grade := moveSlot_profile same.symm fit.slot
  exact ⟨previous, preserved.symm.trans fit.origin,
    grade.symm.trans (fit.profile.trans (grade_eq current printing old next locations oldRequests nextRequests original shifted compared position).symm)⟩

private theorem transfer_var {first last : RawTable SortLabel VarLabel Token} (same : first = last)
    (label : VarLabel) :
    HEq (show Independent.Term (J := J) (Table.append current.stage.table first.2) from .var label)
      (show Independent.Term (J := J) (Table.append current.stage.table last.2) from .var label) := by
  cases same
  rfl

set_option hygiene false in
local notation "OldPrint" p:arg =>
  variableNamed current.stage (withCompanions (OldSites)) (generatedPair (OldSites) p) ((OldSpelling) p)
set_option hygiene false in
local notation "NextPrint" p:arg =>
  variableNamed current.stage (withCompanions (NextSites)) (generatedPair (NextSites) p) ((NextSpelling) p)

include compared in
set_option maxHeartbeats 1300000 in
private def replay_at (prior : BetaSites (OldSites)) (after : BetaSites (NextSites))
    (indexEq : after.val = prior.val)
    (methodEq : (generatedPair (OldSites) prior).method = (generatedPair (NextSites) after).method)
    (names : HEq (fun slot => ((OldPrint prior) slot).val) (fun slot => ((NextPrint after) slot).val)) :
    ReadReplay ((OldReader).read prior) ((NextReader).read after)
      (fun witness => ((OldReader).symbolic prior witness).term)
      (fun witness => ((NextReader).symbolic after witness).term) := by
  rcases prior with ⟨position, prior⟩
  rcases after with ⟨shift, after⟩
  change shift = position at indexEq
  subst shift
  let first : BetaSites (OldSites) := ⟨position, prior⟩
  let last : BetaSites (NextSites) := ⟨position, after⟩
  let originalRead := inferUpper current.stage (OldSites) first ((OldSpelling) first) (original position).2 rfl
  let shiftedRead := inferUpper current.stage (NextSites) last ((NextSpelling) last) (shifted position).2 rfl
  change ReadReplay originalRead shiftedRead (fun w => w.symbolic.term) (fun w => w.symbolic.term)
  have oldAvailable := inferUpper_available current.stage (OldSites) first ((OldSpelling) first) (original position).2 rfl
  have nextAvailable := inferUpper_available current.stage (NextSites) last ((NextSpelling) last) (shifted position).2 rfl
  have status : originalRead.isSome ↔ shiftedRead.isSome := by
    rw [oldAvailable, nextAvailable]
    constructor
    · rintro ⟨index, method, ⟨fit⟩⟩
      exact ⟨index, methodEq.symm.trans method, ⟨moveFit current printing old next locations oldRequests nextRequests
        original shifted compared position fit⟩⟩
    · rintro ⟨index, method, ⟨fit⟩⟩
      exact ⟨index, methodEq.trans method, ⟨reflectFit current printing old next locations oldRequests nextRequests
        original shifted compared position fit⟩⟩
  let move := fun witness (accepted : originalRead = some witness) =>
    shiftedRead.get (status.mp (Option.isSome_of_eq_some accepted))
  refine ⟨move, fun _ found => (Option.some_get (status.mp (Option.isSome_of_eq_some found))).symm, ?_, ?_⟩
  · intro witness found
    have future : shiftedRead = some (move witness found) :=
      (Option.some_get (status.mp (Option.isSome_of_eq_some found))).symm
    obtain ⟨index, method, fit, term⟩ :=
      inferUpper_exact current.stage (OldSites) first ((OldSpelling) first) (original position).2 rfl found
    obtain ⟨other, otherMethod, otherFit, otherTerm⟩ :=
      inferUpper_exact current.stage (NextSites) last ((NextSpelling) last) (shifted position).2 rfl future
    have sameIndex := SignatureCompleteTerms.Raw.localVar.inj (method.symm.trans (methodEq.trans otherMethod))
    subst other
    let destination := moveFit current printing old next locations oldRequests nextRequests original shifted compared position fit
    have unique := Option.some.inj ((findFit_replay (shifted position).2 otherFit).symm.trans
      (findFit_replay (shifted position).2 destination))
    subst otherFit
    have slots : HEq (joinedSlot current.stage (OldSites) first (original position).2 rfl fit.slot)
        (joinedSlot current.stage (NextSites) last (shifted position).2 rfl destination.slot) :=
      cast_slots (headed current.stage (OldSites) first (original position).2 rfl).symm
        (headed current.stage (NextSites) last (shifted position).2 rfl).symm
        (arity_eq current printing old next locations oldRequests nextRequests original shifted compared position) fit.slot
    have exactName := apply_print names slots
    change HEq witness.symbolic.term (move witness found).symbolic.term
    rw [term, otherTerm, exactName]
    exact transfer_var current (raw_eq (Token := Token) (OldSites) (NextSites) (Agreement)) _
  · intro absent
    cases afterRead : shiftedRead with
    | none => rfl
    | some witness =>
        have beforeRead := status.mpr (Option.isSome_of_eq_some afterRead)
        rw [absent] at beforeRead
        cases beforeRead

/-- Replay the actual first represented branch at every beta site.
    This preserves rejection and the emitted name of the selected slot. -/
def localMethodReader_reindex : RawReplay (OldReader) (NextReader) (Route) := by
  intro position
  exact replay_at current printing old next locations oldRequests nextRequests original shifted compared position
    ((Route) position) (betaAddress_val (OldSites) (NextSites) (Agreement) position)
    (SignatureLocatedFrameReindex.parent_method_eq (OldSites) (NextSites) (Agreement) position)
    (SignatureMethodCaptureReindex.variables_exact current printing old next locations oldRequests nextRequests
      original shifted compared position).2

section PublicFirst

open SignatureOutputRepresentedMethodDriver (CapturesFor)
open SignatureLocatedClosureDispatch (FiniteNumberingReader)

variable (provides : ∀ position (located : Reached old position), (oldRequests position located).ProvidesInputs)
  (captures : ∀ position, Option
    (CapturesFor current old locations oldRequests provides printing rfl original position))
  (numbering : FiniteNumberingReader Registry)

set_option hygiene false in
local notation "PublicReader" => SignatureOutputLocatedMethodDriver.methodReader current old locations oldRequests provides
  printing rfl original captures numbering

private theorem local_has_no_child {root target : SignatureCompleteTerms.Raw Registry} (path : Position root target)
    {index : Nat} (source : root = .localVar index) : target = .localVar index := by
  induction path with
  | here => exact source
  | descend prior edge ih =>
      rw [ih] at edge
      cases edge

private theorem local_no_finite (index : Nat) : NoFiniteCall (SignatureCompleteTerms.Raw.localVar (registry := Registry) index) := by
  rintro ⟨head, labels, count, args, ⟨path⟩⟩
  cases local_has_no_child current printing path rfl

/-- The first branch of the public driver retains its original witness
    through all of the later priority levels. -/
def publicLocalWitness (position : BetaSites (OldSites)) (witness : (OldReader).Read position) :
    (PublicReader).Read position :=
  .inl (.inl (.inl (.inl (.inl witness))))

set_option maxHeartbeats 800000 in
theorem public_local_replays (position : BetaSites (OldSites)) (witness : (OldReader).Read position)
    (found : (OldReader).read position = some witness) :
    (PublicReader).read position =
      some (publicLocalWitness current printing old locations oldRequests original provides captures numbering position witness) := by
  obtain ⟨index, source, _, _⟩ := inferUpper_exact current.stage (OldSites) position ((OldSpelling) position)
    (original position.val).2 rfl found
  have clean : NoFiniteCall (generatedPair (OldSites) position).method := source.symm ▸ local_no_finite current printing index
  simp only [publicLocalWitness, SignatureOutputLocatedMethodDriver.methodReader,
    SignatureOutputRepresentedMethodDriver.methodReader, SignatureOutputGeneratedGuardDriver.basedReaders,
    SignatureOutputGeneratedGuardDriver.inheritedReaders, SignatureOutputGeneratedGuardDriver.localOrInheritedReader,
    SignatureOutputGeneratedGuardDriver.MethodReader.onlyWhen, SignatureOutputGeneratedGuardDriver.MethodReader.orElse,
    ite_eq_left clean, found]

theorem public_local_term (position : BetaSites (OldSites)) (witness : (OldReader).Read position) :
    ((PublicReader).symbolic position
      (publicLocalWitness current printing old locations oldRequests original provides captures numbering position witness)).term =
      ((OldReader).symbolic position witness).term := rfl

end PublicFirst

end Paired

end

end NatCubical.Glue.Sections.SignatureRetainedMethodReindex
