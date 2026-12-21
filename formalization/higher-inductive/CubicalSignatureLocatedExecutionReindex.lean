import CubicalSignatureLocatedFrameReindex
import CubicalSignatureLocatedMethodReindex
import CubicalSignatureMethodFamilyReplay
import CubicalSignatureLocatedResolveReindex
import CubicalSignatureLocatedReaderReplay
import CubicalSignatureRetainedMethodReindex
import CubicalSignatureRepresentedClosureReindex
import CubicalSignatureDirectBasedMethodReindex
import CubicalSignatureInheritedDirectReindex
import CubicalSignatureInheritedNestedReindex

namespace NatCubical.Glue.Sections.SignatureLocatedExecutionReindex

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open DeclarativeRaw.Named (Names)
open SignatureGeneratedComputations (Occurrence Position)
open SignatureIntrinsicBoundaries (Local Symbolic)
open SignatureLocatedClosureDispatch (BaseReader LeafReader CallReader FiniteNumberingReader SupportedBy compile)
open SignatureLocatedMethodReader (unchangedNode)
open SignatureLocatedMethodReindex (CallbackReplay NumberingReplay compile_body_reindex_numbered)
open SignatureLocatedFrameReindex (Frame taggedCalls)
open SignatureMethodFamilyReplay (ReadReplay)

universe m u

noncomputable section

section Run

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {earlier : AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq}
  (printing : SignatureOutputInheritedMethodReader.Printing earlier)

set_option hygiene false in
local notation "Registry" => printing.registry earlier
set_option hygiene false in
local notation "NativeFrame" => Frame earlier (Registry)

variable (frame : NativeFrame)

abbrev Leaf := LeafReader frame.joinedHeader frame.names Registry frame.root

def reused : BaseReader frame.joinedHeader frame.names Registry frame.root :=
  fun {node} _ entries => unchangedNode printing frame.fresh.2 frame.names node entries

abbrev inherited : CallReader frame.joinedHeader Registry := taggedCalls earlier printing frame.fresh

def run (resolve : Leaf printing frame) (captured : frame.OldStack) (finite : FiniteNumberingReader Registry) :=
  compile frame.joinedHeader frame.names Registry frame.root (reused printing frame) resolve
    (Position.here : Position frame.root frame.root) (SignatureClosureWidening.stack frame.fresh.2 captured)
    frame.sort frame.degree (inherited printing frame) finite

/-- Every successful numbered query at an actual finite-call path
returns the same registered slot layout in both directions. -/
def NumberingsAgree (first next : FiniteNumberingReader Registry) : Prop :=
  NumberingReplay (inherited printing frame) first next frame.root ∧
    NumberingReplay (inherited printing frame) next first frame.root

theorem NumberingsAgree.refl (finite : FiniteNumberingReader Registry) : NumberingsAgree printing frame finite finite :=
  ⟨NumberingReplay.refl (inherited printing frame) finite frame.root,
    NumberingReplay.refl (inherited printing frame) finite frame.root⟩

variable {firstFrame nextFrame : NativeFrame} (same : firstFrame = nextFrame)

def movePath {occurrence : Occurrence Registry} (path : Position firstFrame.root occurrence.raw) :
    Position nextFrame.root occurrence.raw :=
  cast (congrArg (fun frame : NativeFrame => Position frame.root occurrence.raw) same) path

def moveStack (entries : firstFrame.Stack) : nextFrame.Stack :=
  cast (congrArg Frame.Stack same) entries

/-- Compare the actual generated callback at corresponding typed paths
and complete symbolic stacks, including a declined child query. -/
def LeavesAgree (first : Leaf printing firstFrame) (next : Leaf printing nextFrame) : Prop :=
  ∀ occurrence (path : Position firstFrame.root occurrence.raw) (entries : firstFrame.Stack),
    HEq (first occurrence path entries) (next occurrence (movePath printing same path) (moveStack printing same entries))

set_option maxHeartbeats 1000000 in
/-- Runs at the same allocated frame with corresponding actual
captures and queries produce the same selected written method. -/
theorem run_terms_reindex (firstResolve : Leaf printing firstFrame) (nextResolve : Leaf printing nextFrame)
    (firstEntries : firstFrame.OldStack) (nextEntries : nextFrame.OldStack)
    (stacks : HEq firstEntries nextEntries) (firstFinite nextFinite : FiniteNumberingReader Registry)
    (numbers : NumberingsAgree printing firstFrame firstFinite nextFinite)
    (leaves : LeavesAgree printing same firstResolve nextResolve) :
    HEq ((run printing firstFrame firstResolve firstEntries firstFinite).map (fun result => result.body.term))
      ((run printing nextFrame nextResolve nextEntries nextFinite).map (fun result => result.body.term)) := by
  cases same
  obtain rfl := eq_of_heq stacks
  have exactLeaf (occurrence : Occurrence Registry) (path : Position firstFrame.root occurrence.raw)
      (entries : firstFrame.Stack) : firstResolve occurrence path entries = nextResolve occurrence path entries :=
    eq_of_heq (leaves occurrence path entries)
  let old : BaseReader firstFrame.joinedHeader firstFrame.names Registry firstFrame.root := reused printing firstFrame
  have forward : CallbackReplay firstFrame.joinedHeader firstFrame.names Registry firstFrame.root
      old old firstResolve nextResolve := by
    constructor
    · intro node path entries closure clean found
      exact found
    · intro occurrence path entries settled found
      exact (exactLeaf occurrence path entries).symm.trans found
  have backward : CallbackReplay firstFrame.joinedHeader firstFrame.names Registry firstFrame.root
      old old nextResolve firstResolve := by
    constructor
    · intro node path entries closure clean found
      exact found
    · intro occurrence path entries settled found
      exact (exactLeaf occurrence path entries).trans found
  have body := compile_body_reindex_numbered (position := Position.here)
    (entries := SignatureClosureWidening.stack firstFrame.fresh.2 firstEntries)
    (i := firstFrame.sort) (d := firstFrame.degree) forward backward numbers.1 numbers.2
  have term := congrArg (Option.map (fun body : firstFrame.Body => body.term)) body
  exact heq_of_eq (by simpa only [Option.map_map, Function.comp_def, run, old, inherited] using term)

end Run

section PublicReader

open LedgerIteration
open SignatureComputationScopes (State)
open SignatureLexicalTypeClosure (Value)
open SignatureComputationScopeReindex (ValueRelation)
open SignatureOutputDeclarationAppend (Location)
open SignatureOutputDeclarationAppend.Exact (Located Profiles sites)
open SignatureOutputInferredSites (Request)
open SignatureDeclarationInferenceReindex (SiteReplay)
open SignatureOutputInheritedMethodReader (Printing)
open SignatureOutputRepresentedMethodDriver (CapturesFor)
open SignatureInferredComputationAssembly (BetaSites)
open SignatureSignedGuardReindex (betaAddress betaAddress_val)
open SignatureLocatedFrameReindex (profileFrame profileFrame_eq)
open SignatureLocatedResolveReindex (NamedScope resolve_reindex_of_stack)
open SignatureLocatedReaderReplay (RawReply RawReplay)
open SignatureMethodCaptureReindex (CapturesAgree capturesAgree_none entriesFamily_exact)

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Index : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  (current : SignatureDynamicComputationSource.State C sorts sortEq VarLabel Token) (printing : Printing current.stage)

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

variable (oldRequests : ∀ position (located : Reached old position), Request sorts current.carrier VarLabel located.val.1 located.val.2)
  (nextRequests : ∀ position (located : Reached next position), Request sorts current.carrier VarLabel located.val.1 located.val.2)
  (original : Profiles current old locations oldRequests) (shifted : Profiles current next locations nextRequests)
  (compared : ∀ position, SiteReplay current environment external full supplier output agrees
    old next locations oldRequests nextRequests (original position) (shifted position))

set_option hygiene false in
local notation "FirstSites" => sites current old locations oldRequests original
set_option hygiene false in
local notation "NextSites" => sites current next locations nextRequests shifted
set_option hygiene false in
local notation "Aligned" => fun position => (compared position).allocation
set_option hygiene false in
local notation "Route" => betaAddress (FirstSites) (NextSites) (Aligned)
set_option hygiene false in
local notation "FirstFrame" => profileFrame current printing old locations oldRequests original
set_option hygiene false in
local notation "NextFrame" => profileFrame current printing next locations nextRequests shifted
set_option hygiene false in
local notation "FirstSpelling" => SignatureOutputGuardAssembly.spellings (Token := Token)
  (fun index => (original index).1.val.1) (fun index => (original index).1.val.2)
  (fun index => oldRequests index (original index).1) (fun index => (original index).2)
set_option hygiene false in
local notation "NextSpelling" => SignatureOutputGuardAssembly.spellings (Token := Token)
  (fun index => (shifted index).1.val.1) (fun index => (shifted index).1.val.2)
  (fun index => nextRequests index (shifted index).1) (fun index => (shifted index).2)

variable (oldProvides : ∀ position (located : Reached old position), (oldRequests position located).ProvidesInputs)
  (nextProvides : ∀ position (located : Reached next position), (nextRequests position located).ProvidesInputs)
  (oldCaptures : ∀ position, Option (CapturesFor current old locations oldRequests oldProvides printing rfl original position))
  (nextCaptures : ∀ position, Option (CapturesFor current next locations nextRequests nextProvides printing rfl shifted position))
  (oldFinite nextFinite : FiniteNumberingReader Registry)

set_option hygiene false in
local notation "FirstEntries" position:arg => SignatureOutputClosureMethods.entriesAt printing (FirstSites) position
  ((FirstSpelling) position) (original (position).val).1.val.2 (original (position).val).2 rfl
  (oldProvides (position).val (original (position).val).1) (oldCaptures position)
set_option hygiene false in
local notation "NextEntries" position:arg => SignatureOutputClosureMethods.entriesAt printing (NextSites) position
  ((NextSpelling) position) (shifted (position).val).1.val.2 (shifted (position).val).2 rfl
  (nextProvides (position).val (shifted (position).val).1) (nextCaptures position)
set_option hygiene false in
local notation "FirstReader" => SignatureOutputLocatedMethodDriver.locatedReader current old locations oldRequests
  oldProvides printing rfl original oldCaptures oldFinite
set_option hygiene false in
local notation "NextReader" => SignatureOutputLocatedMethodDriver.locatedReader current next locations nextRequests
  nextProvides printing rfl shifted nextCaptures nextFinite

set_option maxHeartbeats 1200000 in
/-- Re-run the public located reader. The common frame determines the
inherited callback, and the retained lexical positions determine the
generated callback at every stack reached by dispatch. -/
def locatedReader_reply_of_entries (position : BetaSites (FirstSites))
    (sameEntries : HEq (FirstEntries position) (NextEntries ((Route) position)))
    (finite : NumberingsAgree printing ((FirstFrame) position) oldFinite nextFinite) :
    RawReply (FirstReader) (NextReader) (Route) position := by
  let target := (Route) position
  let first := (FirstFrame) position
  let nextFrame := (NextFrame) target
  have frame : first = nextFrame := profileFrame_eq current printing old next locations oldRequests nextRequests
    original shifted compared position
  let originalResolve := SignatureLocatedMethodReader.resolve current printing old locations oldRequests original
    position ((FirstSpelling) position)
  let shiftedResolve := SignatureLocatedMethodReader.resolve current printing next locations nextRequests shifted
    target ((NextSpelling) target)
  have leaves : LeavesAgree printing frame originalResolve shiftedResolve := by
    intro occurrence path entries
    have named := congrArg (fun caller : Frame current.stage Registry => (⟨caller.scope, caller.names⟩ : NamedScope J VarLabel)) frame
    exact resolve_reindex_of_stack current printing old next locations oldRequests nextRequests original shifted
      compared position target ((FirstSpelling) position) ((NextSpelling) target) entries (moveStack printing frame entries)
      path (movePath printing frame path) named (betaAddress_val (FirstSites) (NextSites) (Aligned) position).symm
      (cast_heq _ path).symm (cast_heq _ entries).symm
  have outputTypes := congrArg (fun caller : Frame current.stage Registry =>
    Independent.Term (J := J) (Table.append current.stage.table caller.fresh.1.2)) frame
  have exact := run_terms_reindex printing frame originalResolve shiftedResolve (FirstEntries position) (NextEntries target)
    sameEntries oldFinite nextFinite finite leaves
  exact ReadReplay.ofProjected outputTypes exact

def locatedReader_replay_of_entries
    (sameEntries : ∀ position, HEq (FirstEntries position) (NextEntries ((Route) position)))
    (finite : ∀ position, NumberingsAgree printing ((FirstFrame) position) oldFinite nextFinite) :
    RawReplay (FirstReader) (NextReader) (Route) :=
  fun position => locatedReader_reply_of_entries current printing old next locations oldRequests nextRequests original shifted compared
    oldProvides nextProvides oldCaptures nextCaptures oldFinite nextFinite position (sameEntries position) (finite position)

/-- Captures need to agree at the omitted lexical slots that are
actually used to extend the first-order stack. -/
def locatedReader_replay
    (captures : CapturesAgree current printing old next locations oldRequests nextRequests original shifted compared
      oldProvides nextProvides oldCaptures nextCaptures)
    (finite : ∀ position, NumberingsAgree printing ((FirstFrame) position) oldFinite nextFinite) :
    RawReplay (FirstReader) (NextReader) (Route) :=
  locatedReader_replay_of_entries current printing old next locations oldRequests nextRequests original shifted compared
    oldProvides nextProvides oldCaptures nextCaptures oldFinite nextFinite
    (entriesFamily_exact current printing old next locations oldRequests nextRequests original shifted compared
      oldProvides nextProvides oldCaptures nextCaptures captures) finite

set_option maxHeartbeats 800000 in
/-- With the default capture policy and a shared registered-numbering
reader, site replay alone gives exact public located replies. -/
def locatedReader_default_replay (finite : FiniteNumberingReader Registry) :
    RawReplay
      (SignatureOutputLocatedMethodDriver.locatedReader current old locations oldRequests oldProvides
        printing rfl original (fun _ => none) finite)
      (SignatureOutputLocatedMethodDriver.locatedReader current next locations nextRequests nextProvides
        printing rfl shifted (fun _ => none) finite) (Route) :=
  locatedReader_replay current printing old next locations oldRequests nextRequests original shifted compared
    oldProvides nextProvides (fun _ => none) (fun _ => none) finite finite
    (capturesAgree_none current printing old next locations oldRequests nextRequests original shifted compared
      oldProvides nextProvides)
    (fun position => NumberingsAgree.refl printing ((FirstFrame) position) finite)

set_option maxHeartbeats 1000000 in
/-- Combine the existing represented reader replay with the actual
located fallback. Its original finite gate and priority are retained. -/
def methodReader_replay_of_queries
    (represented : RawReplay
      (SignatureOutputRepresentedMethodDriver.methodReader current old locations oldRequests oldProvides
        printing rfl original oldCaptures)
      (SignatureOutputRepresentedMethodDriver.methodReader current next locations nextRequests nextProvides
        printing rfl shifted nextCaptures) (Route))
    (captures : CapturesAgree current printing old next locations oldRequests nextRequests original shifted compared
      oldProvides nextProvides oldCaptures nextCaptures)
    (finite : ∀ position, NumberingsAgree printing ((FirstFrame) position) oldFinite nextFinite) :
    RawReplay
      (SignatureOutputLocatedMethodDriver.methodReader current old locations oldRequests oldProvides
        printing rfl original oldCaptures oldFinite)
      (SignatureOutputLocatedMethodDriver.methodReader current next locations nextRequests nextProvides
        printing rfl shifted nextCaptures nextFinite) (Route) :=
  SignatureLocatedReaderReplay.methodReader_replay current old next locations oldRequests nextRequests original shifted
    oldProvides nextProvides printing rfl oldCaptures nextCaptures oldFinite nextFinite (Aligned) represented
    (locatedReader_replay current printing old next locations oldRequests nextRequests original shifted compared
      oldProvides nextProvides oldCaptures nextCaptures oldFinite nextFinite captures finite)

set_option maxHeartbeats 1200000 in
/-- Re-run the public driver with its original reader priorities.
The local, represented closure, and located branches follow from the
actual inferred frames and capture comparisons. -/
def methodReader_replay_of_branches
    (inheritedCalls : RawReplay
      (SignatureOutputGeneratedGuardDriver.inheritedMethodReader current old locations oldRequests original printing rfl)
      (SignatureOutputGeneratedGuardDriver.inheritedMethodReader current next locations nextRequests shifted printing rfl) (Route))
    (nestedCalls : RawReplay
      (SignatureOutputGeneratedGuardDriver.nestedMethodReader current old locations oldRequests original printing rfl)
      (SignatureOutputGeneratedGuardDriver.nestedMethodReader current next locations nextRequests shifted printing rfl) (Route))
    (available : ∀ position, (oldCaptures position).isSome = (nextCaptures ((Route) position)).isSome)
    (captures : CapturesAgree current printing old next locations oldRequests nextRequests original shifted compared
      oldProvides nextProvides oldCaptures nextCaptures)
    (finite : ∀ position, NumberingsAgree printing ((FirstFrame) position) oldFinite nextFinite) :
    RawReplay
      (SignatureOutputLocatedMethodDriver.methodReader current old locations oldRequests oldProvides
        printing rfl original oldCaptures oldFinite)
      (SignatureOutputLocatedMethodDriver.methodReader current next locations nextRequests nextProvides
        printing rfl shifted nextCaptures nextFinite) (Route) := by
  let locals := SignatureRetainedMethodReindex.localMethodReader_reindex current printing old next locations
    oldRequests nextRequests original shifted compared
  let directBased := SignatureDirectBasedMethodReindex.basedMethodReader_reindex current printing old next locations
    oldRequests nextRequests original shifted compared
  let closures := SignatureRepresentedClosureReindex.closureMethodReader_replay current printing old next locations
    oldRequests nextRequests original shifted oldProvides nextProvides oldCaptures nextCaptures compared available captures
  exact methodReader_replay_of_queries current printing old next locations oldRequests nextRequests original shifted compared
    oldProvides nextProvides oldCaptures nextCaptures oldFinite nextFinite
    ((((locals.orElse inheritedCalls).orElse nestedCalls).orElse directBased).orElse closures) captures finite

set_option maxHeartbeats 1200000 in
/-- Re-run the full public method reader from the compared inference,
with local conditions on the optional captures and reached numberings. -/
def methodReader_replay_from_sites
    (available : ∀ position, (oldCaptures position).isSome = (nextCaptures ((Route) position)).isSome)
    (captures : CapturesAgree current printing old next locations oldRequests nextRequests original shifted compared
      oldProvides nextProvides oldCaptures nextCaptures)
    (finite : ∀ position, NumberingsAgree printing ((FirstFrame) position) oldFinite nextFinite) :
    RawReplay
      (SignatureOutputLocatedMethodDriver.methodReader current old locations oldRequests oldProvides
        printing rfl original oldCaptures oldFinite)
      (SignatureOutputLocatedMethodDriver.methodReader current next locations nextRequests nextProvides
        printing rfl shifted nextCaptures nextFinite) (Route) :=
  methodReader_replay_of_branches current printing old next locations oldRequests nextRequests original shifted compared
    oldProvides nextProvides oldCaptures nextCaptures oldFinite nextFinite
    (SignatureInheritedDirectReindex.inheritedMethodReader_reindex current printing old next locations
      oldRequests nextRequests original shifted compared)
    (SignatureInheritedNestedReindex.nestedMethodReader_replay current printing old next locations
      oldRequests nextRequests original shifted compared) available captures finite

end PublicReader

end

end NatCubical.Glue.Sections.SignatureLocatedExecutionReindex
