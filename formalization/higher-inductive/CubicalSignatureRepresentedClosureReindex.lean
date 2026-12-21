import CubicalSignatureLocatedFrameReindex
import CubicalSignatureLocatedReaderReplay
import CubicalSignatureMethodCaptureReindex

namespace NatCubical.Glue.Sections.SignatureRepresentedClosureReindex

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open DeclarativeRaw.Named (Names)
open LedgerIteration
open SignatureComputationScopes (State)
open SignatureComputationScopeReindex (ValueRelation)
open SignatureDeclarationInferenceReindex (SiteReplay)
open SignatureGeneratedComputations
open SignatureGeneratedComputationGuards (NamesAtBeta)
open SignatureInferredComputationAssembly (BetaSites generatedPair)
open SignatureLexicalTypeClosure (Value)
open SignatureMethodFamilyReplay (ReadReplay)
open SignatureLocatedFrameReindex (Frame atBeta profileFrame profileFrame_eq)
open SignatureLocatedReaderReplay (RawReply RawReplay)
open SignatureMethodCaptureReindex (CapturesAgree capturesAgree_none entriesFamily_exact)
open SignatureNestedInheritedOperands (widen)
open SignatureOutputClosureMethods (CapturesAt ReadAt entriesAt readAt readBody read_terms)
open SignatureOutputDeclarationAppend (Location)
open SignatureOutputDeclarationAppend.Exact (Located Profiles sites)
open SignatureOutputInferredSites (Request)
open SignatureOutputInheritedMethodReader (Printing)
open SignatureOutputRepresentedMethodDriver (CapturesFor closureMethodReader)
open SignatureSignedGuardReindex (betaAddress)

universe m u

noncomputable section

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Index : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}

section Framed

variable {earlier : AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq}
  (printing : Printing earlier)

set_option hygiene false in
local notation "Registry" => printing.registry earlier
set_option hygiene false in
local notation "Caller" => Frame earlier (Registry)

/-- The previous closure branch selects and widens a body using the
allocated frame and the original symbolic stack. -/
def termsAtFrame (frame : Caller) (entries : frame.OldStack) :
    Option (Independent.Term (J := J) (Table.append earlier.table frame.fresh.1.2)) :=
  (readBody printing frame.names entries frame.root frame.sort frame.degree).map
    (fun body => (widen frame.fresh.2 body.val).term)

theorem termsAtFrame_reindex {first next : Caller} (same : first = next)
    {entries : first.OldStack} {nextEntries : next.OldStack} (stack : HEq entries nextEntries) :
    HEq (termsAtFrame printing first entries) (termsAtFrame printing next nextEntries) := by
  cases same
  cases eq_of_heq stack
  rfl

variable {Y X : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (earlier.compiled.headers.signature.profile C) Y}
  {domains : Signature.Domains earlier.compiled.headers.signature}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains rows}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget rows (domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier Registry environment Value}
  {output : SignatureCompleteTerms.OutputReader environment Value}
  {state : State.{u} Value} {source : Occurrence Registry}
  (reading : ReadingWithOutput environment external full supplier
    (SignatureCompleteSignature.termAdapter environment.localCompiler.identity external) output state.locals source)
  {inference : Request sorts X VarLabel state reading} (inferred : inference.Checked)

variable (sites : Index → Site.{m,u} (VarLabel := VarLabel) sorts Registry)
  (position : BetaSites sites) (siteAt : sites position.val = inferred.site)

set_option hygiene false in
local notation "Pair" => generatedPair sites position

variable (spelling : NamesAtBeta (Token := Token) (withCompanions sites) (Pair))
  (tuple : inference.ProvidesInputs) (captures : CapturesAt printing sites position spelling reading inferred siteAt tuple)

set_option hygiene false in
local notation "Entries" => entriesAt printing sites position spelling reading inferred siteAt tuple (some captures)

-- The per-occurrence checker and the static frame read the same
-- written method in the same captured environment.
theorem occurrence_terms :
    (readAt printing sites position spelling reading inferred siteAt tuple captures).map
      (fun result => (ReadAt.symbolic printing sites position spelling reading inferred siteAt tuple captures result).term) =
    termsAtFrame printing (atBeta earlier sites position spelling) (Entries) := by
  cases reading with
  | elimination checked =>
    have isBeta := position.property
    rw [siteAt] at isBeta
    exact False.elim isBeta
  | @computation center motive method result beta =>
    have methodExact := SignatureOutputClosureMethods.actual_source printing beta inferred sites position siteAt
    let stack := SignatureOutputClosureMethods.capturedEntries printing beta inferred sites position siteAt spelling tuple captures
    change (SignatureOutputClosureMethods.read (method := method) printing sites position spelling stack).map
      (fun accepted => accepted.symbolic.term) = _
    rw [read_terms]
    let emitted (source : SignatureCompleteTerms.Raw Registry) :=
      (readBody printing (SignatureAppendedComputationGuards.variables earlier (withCompanions sites) (Pair) spelling)
        stack source (Pair).sort (Pair).degree).map
          (fun body => (widen (Allocated.checked (withCompanions sites)) body.val).term)
    exact congrArg emitted methodExact.symm

end Framed

section ActualReader

variable {Index : Type m} (current : SignatureDynamicComputationSource.State C sorts sortEq VarLabel Token)
  (printing : Printing current.stage)

set_option hygiene false in
local notation "Registry" => printing.registry current.stage

variable {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} current.stage.written.domains current.rows}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget current.rows (current.stage.written.domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier Registry environment Value}
  {output : SignatureCompleteTerms.OutputReader environment Value}
  {written : List (SignatureLargeFormations.Raw (SignatureCompleteTerms.Raw Registry))}
  (old next : State.{u} Value) (locations : Index → Location current (registry := Registry) written)

set_option hygiene false in
local notation "Reached" state:arg position:arg => Located (environment := environment) (external := external)
  (full := full) (supplier := supplier) (output := output) current state locations position

variable (oldRequests : ∀ position (located : Reached old position),
    Request sorts current.carrier VarLabel located.val.1 located.val.2)
  (nextRequests : ∀ position (located : Reached next position),
    Request sorts current.carrier VarLabel located.val.1 located.val.2)
  (original : Profiles current old locations oldRequests)
  (shifted : Profiles current next locations nextRequests)

set_option hygiene false in
local notation "OldSites" => sites current old locations oldRequests original
set_option hygiene false in
local notation "NextSites" => sites current next locations nextRequests shifted
set_option hygiene false in
local notation "Spelling" req:arg prof:arg position:arg =>
  SignatureOutputGuardAssembly.spellings (Token := Token)
    (fun index => (prof index).1.val.1) (fun index => (prof index).1.val.2)
    (fun index => req index (prof index).1) (fun index => (prof index).2) position

variable (oldProvides : ∀ position (located : Reached old position), (oldRequests position located).ProvidesInputs)
  (nextProvides : ∀ position (located : Reached next position), (nextRequests position located).ProvidesInputs)
  (oldCaptures : ∀ position, Option (CapturesFor current old locations oldRequests oldProvides printing rfl original position))
  (nextCaptures : ∀ position, Option (CapturesFor current next locations nextRequests nextProvides printing rfl shifted position))

set_option hygiene false in
local notation "OldEntries" pos:arg =>
  entriesAt printing (OldSites) pos (Spelling oldRequests original pos) (original (pos).val).1.val.2
    (original (pos).val).2 rfl (oldProvides (pos).val (original (pos).val).1) (oldCaptures pos)
set_option hygiene false in
local notation "NextEntries" pos:arg =>
  entriesAt printing (NextSites) pos (Spelling nextRequests shifted pos) (shifted (pos).val).1.val.2
    (shifted (pos).val).2 rfl (nextProvides (pos).val (shifted (pos).val).1) (nextCaptures pos)
set_option hygiene false in
local notation "OldReader" => closureMethodReader current old locations oldRequests oldProvides printing rfl original oldCaptures
set_option hygiene false in
local notation "NextReader" => closureMethodReader current next locations nextRequests nextProvides printing rfl shifted nextCaptures

/-- The actual previous reader declines when there are no supplied
captures. Otherwise it emits the widened body from the static frame. -/
theorem closureMethodReader_terms (position : BetaSites (OldSites)) :
    ((OldReader).read position).map (fun witness => ((OldReader).symbolic position witness).term) =
      if (oldCaptures position).isSome then
        termsAtFrame printing (profileFrame current printing old locations oldRequests original position) (OldEntries position)
      else none := by
  cases found : oldCaptures position with
  | none =>
    simp only [closureMethodReader, found, Option.isSome_none, Option.map_none, Bool.false_eq_true, ↓reduceIte]
    rfl
  | some captured =>
    simp only [closureMethodReader, found, Option.isSome_some, ↓reduceIte, Option.map_map, Function.comp_def]
    exact occurrence_terms printing (original position.val).1.val.2 (original position.val).2
      (OldSites) position rfl (Spelling oldRequests original position)
      (oldProvides position.val (original position.val).1) captured

variable {agrees : ValueRelation.{u}}
  (compared : ∀ position, SiteReplay current environment external full supplier output agrees old next locations
    oldRequests nextRequests (original position) (shifted position))

set_option hygiene false in
local notation "Route" => betaAddress (OldSites) (NextSites) (fun position => (compared position).allocation)

private theorem none_heq {A B : Type m} (same : A = B) :
    HEq (none : Option A) (none : Option B) := by
  cases same
  rfl

/-- Matching capture availability and the actual aligned closure stack
replay the previous reader, including its exact choice of raw body. -/
def closureMethodReader_reply_of_entries (position : BetaSites (OldSites))
    (availability : (oldCaptures position).isSome = (nextCaptures (Route position)).isSome)
    (entries : HEq (OldEntries position) (NextEntries (Route position))) :
    RawReply (OldReader) (NextReader) (Route) position := by
  let destination := (Route) position
  have frame := profileFrame_eq current printing old next locations oldRequests nextRequests original shifted compared position
  have outputTypes := congrArg (fun caller : Frame current.stage Registry =>
    Independent.Term (J := J) (Table.append current.stage.table caller.fresh.1.2)) frame
  apply ReadReplay.ofProjected outputTypes
  rw (config := { transparency := .default })
    [closureMethodReader_terms current printing old locations oldRequests original oldProvides oldCaptures position,
    closureMethodReader_terms current printing next locations nextRequests shifted nextProvides nextCaptures destination]
  rw (config := { transparency := .default }) [availability]
  split
  · exact termsAtFrame_reindex printing frame entries
  · exact none_heq outputTypes

def closureMethodReader_replay_of_entries
    (availability : ∀ position, (oldCaptures position).isSome = (nextCaptures (Route position)).isSome)
    (entries : ∀ position, HEq (OldEntries position) (NextEntries (Route position))) :
    RawReplay (OldReader) (NextReader) (Route) :=
  fun position => closureMethodReader_reply_of_entries current printing old next locations oldRequests nextRequests original shifted
    oldProvides nextProvides oldCaptures nextCaptures compared position (availability position) (entries position)

/-- The exact captured stack may be recovered from compatibility of
the closures supplied at the actual holes in the lexical table. -/
def closureMethodReader_replay
    (availability : ∀ position, (oldCaptures position).isSome = (nextCaptures (Route position)).isSome)
    (captures : CapturesAgree current printing old next locations oldRequests nextRequests original shifted compared
      oldProvides nextProvides oldCaptures nextCaptures) :
    RawReplay (OldReader) (NextReader) (Route) :=
  closureMethodReader_replay_of_entries current printing old next locations oldRequests nextRequests original shifted
    oldProvides nextProvides oldCaptures nextCaptures compared availability
    (entriesFamily_exact current printing old next locations oldRequests nextRequests original shifted compared
      oldProvides nextProvides oldCaptures nextCaptures captures)

def closureMethodReader_replay_none :
    RawReplay (closureMethodReader current old locations oldRequests oldProvides printing rfl original (fun _ => none))
      (closureMethodReader current next locations nextRequests nextProvides printing rfl shifted (fun _ => none))
      (Route) :=
  closureMethodReader_replay current printing old next locations oldRequests nextRequests original shifted
    oldProvides nextProvides (fun _ => none) (fun _ => none) compared (fun _ => rfl)
    (capturesAgree_none current printing old next locations oldRequests nextRequests original shifted compared
      oldProvides nextProvides)

end ActualReader

end
end NatCubical.Glue.Sections.SignatureRepresentedClosureReindex
