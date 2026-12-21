import CubicalSignatureMethodCaptureReindex
import CubicalSignatureDeclarationInferenceReindex

namespace NatCubical.Glue.Sections.SignatureRepresentedMethodCapturePolicy

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open DeclarativeRaw.Named (Names)
open LedgerIteration
open SignatureGeneratedComputations
open SignatureComputationScopes (State)
open SignatureComputationScopeReindex (ValueRelation)
open SignatureDeclarationInferenceReindex (SiteReplay)
open SignatureInferredComputationAssembly (BetaSites generatedPair)
open SignatureGeneratedComputationGuards (NamesAtBeta)
open SignatureOutputClosureMethods (CapturesAt entriesAt)
open SignatureLexicalTypeClosure (Value)
open SignatureMethodCaptureReindex (CapturesAgree CaptureAgreement captureAgreement_none functionsAt)
open SignatureOutputDeclarationAppend (Location)
open SignatureOutputDeclarationAppend.Exact (Located Profiles sites)
open SignatureOutputInferredSites (Request)
open SignatureOutputInheritedMethodReader (Printing)
open SignatureOutputRepresentedMethodDriver (CapturesFor)
open SignatureSignedGuardReindex (betaAddress betaAddress_val)

universe m u a b

noncomputable section

/-- A capture tag retains the exact written declaration and term
position at its table index. -/
structure Entry {Index : Type m} {Address : Type a} (addresses : Index → Address) (Tag : Type b) where
  index : Index
  written : Address
  exactAddress : written = addresses index
  tag : Tag

section Lookup

variable {Index : Type m} {Address : Type a} {Tag : Type b} {addresses : Index → Address}
  [DecidableEq Index] (policy : List (Entry addresses Tag))

def lookup (index : Index) : Option (Entry addresses Tag) :=
  policy.find? fun packet => decide (packet.index = index)

theorem lookup_exact {index : Index} {chosen : Entry addresses Tag} (found : lookup policy index = some chosen) :
    chosen ∈ policy ∧ chosen.index = index ∧ chosen.written = addresses index := by
  have indexEq := of_decide_eq_true (List.find?_some (p := fun entry : Entry addresses Tag => decide (entry.index = index)) found)
  exact ⟨List.mem_of_find?_eq_some found, indexEq, chosen.exactAddress.trans (congrArg addresses indexEq)⟩

theorem lookup_present (index : Index) :
    (lookup policy index).isSome ↔ ∃ chosen ∈ policy, (chosen : Entry addresses Tag).index = index := by
  simp [lookup, List.find?_isSome]

end Lookup

section Empty

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Index : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {earlier : AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq}
  (printing : Printing earlier)

set_option hygiene false in
local notation "Registry" => printing.registry earlier
set_option hygiene false in
local notation "Before" => earlier.compiled.headers

variable {Y X : Diagram.{m,m,m} J} {domains : Signature.Domains (Before).signature}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} ((Before).signature.profile C) Y}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains rows}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget rows (domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier Registry environment Value}
  {output : SignatureCompleteTerms.OutputReader environment Value}
  {state : State.{u} Value} {occurrence : Occurrence Registry}

set_option hygiene false in
local notation "Adapter" => SignatureCompleteSignature.termAdapter environment.localCompiler.identity external

variable (reading : ReadingWithOutput environment external full supplier Adapter output state.locals occurrence)
  {request : Request sorts X VarLabel state reading} (checked : request.Checked)
  (sites : Index → Site.{m,u} (VarLabel := VarLabel) sorts Registry) (position : BetaSites sites)
  (siteAt : sites position.val = checked.site)
  (spelling : NamesAtBeta (Token := Token) (withCompanions sites) (generatedPair sites position))
  (provided : request.ProvidesInputs)

/-- An enabled represented branch may supply an empty native function
table. Every place in it genuinely declines. -/
def emptyCaptures : CapturesAt printing sites position spelling reading checked siteAt provided := by
  cases reading with
  | elimination => exact PUnit.unit
  | computation =>
    refine ⟨fun _ => none, ?_, ?_⟩
    · intro index closure impossible
      cases impossible
    · intro index closure hole impossible
      cases impossible

theorem empty_functions (index : Nat) :
    functionsAt printing reading checked sites position siteAt spelling provided
      (some (emptyCaptures printing reading checked sites position siteAt spelling provided)) index =
      functionsAt printing reading checked sites position siteAt spelling provided none index := by
  cases reading <;> rfl

theorem empty_entries :
    entriesAt printing sites position spelling reading checked siteAt provided
      (some (emptyCaptures printing reading checked sites position siteAt spelling provided)) =
      entriesAt printing sites position spelling reading checked siteAt provided none := by
  cases reading <;> rfl

end Empty

section Profiles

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
  {written : List (SignatureLargeFormations.Raw (SignatureCompleteTerms.Raw Registry))}
  (initial : State.{u} Value) (locations : Index → Location current (registry := Registry) written)

set_option hygiene false in
local notation "Reached" state:arg position:arg => Located (environment := environment) (external := external)
  (full := full) (supplier := supplier) (output := output) current state locations position

variable (requests : ∀ position (located : Reached initial position),
    Request sorts current.carrier VarLabel located.val.1 located.val.2)
  (provides : ∀ position (located : Reached initial position), (requests position located).ProvidesInputs)
  (profiles : Profiles current initial locations requests)

set_option hygiene false in
local notation "Sites" => sites current initial locations requests profiles
set_option hygiene false in
local notation "Captures" position:arg => CapturesFor current initial locations requests provides printing rfl profiles position

variable {Tag : Type b} [DecidableEq Index] (policy : List (Entry locations Tag))

/-- A selected tag is decoded in the actual checked beta scope and
may supply only its native typed representation. -/
abbrev Materializer := ∀ (position : BetaSites (Sites)) (entry : Entry locations Tag),
  lookup policy position.val = some entry → Option (Captures position)

variable (materialize : Materializer current printing initial locations requests provides profiles policy)

def resolve (position : BetaSites (Sites)) : Option (Captures position) :=
  (lookup policy position.val).attach.bind fun hit => materialize position hit.val hit.property

theorem resolve_hit (position : BetaSites (Sites)) {entry : Entry locations Tag}
    (found : lookup policy position.val = some entry) :
    resolve current printing initial locations requests provides profiles policy materialize position =
      materialize position entry found := by
  unfold resolve
  rw [Option.attach_eq_some _ ⟨entry, found⟩]
  rfl

theorem resolve_origin (position : BetaSites (Sites)) {captures : Captures position}
    (found : resolve current printing initial locations requests provides profiles policy materialize position = some captures) :
    ∃ (entry : Entry locations Tag) (selected : lookup policy position.val = some entry),
      entry.written = locations position.val ∧ materialize position entry selected = some captures := by
  obtain ⟨hit, _, replayed⟩ := Option.bind_eq_some_iff.mp found
  exact ⟨hit.val, hit.property, (lookup_exact policy hit.property).2.2, replayed⟩

theorem resolve_declines (position : BetaSites (Sites)) (missing : lookup policy position.val = none) :
    resolve current printing initial locations requests provides profiles policy materialize position = none := by
  unfold resolve
  rw [Option.attach_eq_none_iff.mpr missing]
  rfl

def CoversAt (position : BetaSites (Sites)) : Prop :=
  ∀ (entry : Entry locations Tag) (found : lookup policy position.val = some entry),
    (materialize position entry found).isSome

def Covers : Prop :=
  ∀ position, CoversAt current printing initial locations requests provides profiles policy materialize position

theorem resolve_present_at (position : BetaSites (Sites))
    (covers : CoversAt current printing initial locations requests provides profiles policy materialize position) :
    (resolve current printing initial locations requests provides profiles policy materialize position).isSome =
      (lookup policy position.val).isSome := by
  cases found : lookup policy position.val with
  | none =>
    rw [resolve_declines current printing initial locations requests provides profiles policy materialize position found]
    rfl
  | some entry =>
    rw [resolve_hit current printing initial locations requests provides profiles policy materialize position found]
    exact covers entry found

theorem resolve_present (covers : Covers current printing initial locations requests provides profiles policy materialize)
    (position : BetaSites (Sites)) :
    (resolve current printing initial locations requests provides profiles policy materialize position).isSome =
      (lookup policy position.val).isSome :=
  resolve_present_at current printing initial locations requests provides profiles policy materialize position (covers position)

section Reindex

variable (next : State.{u} Value)
  (nextRequests : ∀ position (located : Reached next position),
    Request sorts current.carrier VarLabel located.val.1 located.val.2)
  (nextProvides : ∀ position (located : Reached next position), (nextRequests position located).ProvidesInputs)
  (nextProfiles : Profiles current next locations nextRequests)
  (nextMaterialize : Materializer current printing next locations nextRequests nextProvides nextProfiles policy)
  {agrees : ValueRelation.{u}}
  (compared : ∀ index, SiteReplay current environment external full supplier output agrees initial next
    locations requests nextRequests (profiles index) (nextProfiles index))

set_option hygiene false in
local notation "NextSites" => sites current next locations nextRequests nextProfiles
set_option hygiene false in
local notation "Alignment" => fun index => (compared index).allocation
set_option hygiene false in
local notation "Moved" => betaAddress (Sites) (NextSites) (Alignment)

/-- Both visits select the same entry, including its verified written
address and tag. Its two typed payloads can be different terms. -/
theorem lookup_moved (position : BetaSites (Sites)) :
    lookup policy ((Moved) position).val = lookup policy position.val :=
  congrArg (lookup policy) (betaAddress_val (Sites) (NextSites) (Alignment) position)

theorem availability_at (position : BetaSites (Sites))
    (covers : CoversAt current printing initial locations requests provides profiles policy materialize position)
    (nextCovers : CoversAt current printing next locations nextRequests nextProvides nextProfiles policy nextMaterialize ((Moved) position)) :
    (resolve current printing initial locations requests provides profiles policy materialize position).isSome =
      (resolve current printing next locations nextRequests nextProvides nextProfiles policy nextMaterialize
        ((Moved) position)).isSome :=
  (resolve_present_at current printing initial locations requests provides profiles policy materialize position covers).trans
    ((congrArg Option.isSome (lookup_moved current printing initial locations requests profiles policy next nextRequests
      nextProfiles compared position)).symm.trans
      (resolve_present_at current printing next locations nextRequests nextProvides nextProfiles policy nextMaterialize
        ((Moved) position) nextCovers).symm)

theorem availability
    (covers : Covers current printing initial locations requests provides profiles policy materialize)
    (nextCovers : Covers current printing next locations nextRequests nextProvides nextProfiles policy nextMaterialize)
    (position : BetaSites (Sites)) :
    (resolve current printing initial locations requests provides profiles policy materialize position).isSome =
      (resolve current printing next locations nextRequests nextProvides nextProfiles policy nextMaterialize
        ((Moved) position)).isSome :=
  availability_at current printing initial locations requests provides profiles policy materialize next nextRequests nextProvides
    nextProfiles nextMaterialize compared position (covers position) (nextCovers ((Moved) position))

/-- Only the actual selected tags require a native capture comparison.
Sites missed by the shared policy use the existing empty comparison. -/
theorem captureAgreement_of_hits_at (position : BetaSites (Sites))
    (replays : ∀ (entry : Entry locations Tag)
      (found : lookup policy position.val = some entry) (nextFound : lookup policy ((Moved) position).val = some entry),
      CaptureAgreement current printing initial next locations requests nextRequests profiles nextProfiles compared
        provides nextProvides position (materialize position entry found) (nextMaterialize ((Moved) position) entry nextFound)) :
    CaptureAgreement current printing initial next locations requests nextRequests profiles nextProfiles compared
      provides nextProvides position (resolve current printing initial locations requests provides profiles policy materialize position)
      (resolve current printing next locations nextRequests nextProvides nextProfiles policy nextMaterialize ((Moved) position)) := by
  let moved := (Moved) position
  have agrees := lookup_moved current printing initial locations requests profiles policy next nextRequests nextProfiles compared position
  cases found : lookup policy position.val with
  | none =>
    have nextFound : lookup policy moved.val = none := agrees.trans found
    rw [resolve_declines current printing initial locations requests provides profiles policy materialize position found,
      resolve_declines current printing next locations nextRequests nextProvides nextProfiles policy nextMaterialize moved nextFound]
    exact captureAgreement_none current printing initial next locations requests nextRequests profiles nextProfiles
      compared provides nextProvides position
  | some entry =>
    have nextFound : lookup policy moved.val = some entry := agrees.trans found
    rw [resolve_hit current printing initial locations requests provides profiles policy materialize position found,
      resolve_hit current printing next locations nextRequests nextProvides nextProfiles policy nextMaterialize moved nextFound]
    exact replays entry found nextFound

theorem capturesAgree_of_hits
    (replays : ∀ (position : BetaSites (Sites)) (entry : Entry locations Tag)
      (found : lookup policy position.val = some entry) (nextFound : lookup policy ((Moved) position).val = some entry),
      CaptureAgreement current printing initial next locations requests nextRequests profiles nextProfiles compared
        provides nextProvides position (materialize position entry found) (nextMaterialize ((Moved) position) entry nextFound)) :
    CapturesAgree current printing initial next locations requests nextRequests profiles nextProfiles compared provides nextProvides
      (resolve current printing initial locations requests provides profiles policy materialize)
      (resolve current printing next locations nextRequests nextProvides nextProfiles policy nextMaterialize) :=
  fun position => captureAgreement_of_hits_at current printing initial locations requests provides profiles policy materialize
    next nextRequests nextProvides nextProfiles nextMaterialize compared position (replays position)

set_option hygiene false in
local notation "NextSpelling" pos:arg => SignatureOutputGuardAssembly.spellings (Token := Token)
  (fun i => (nextProfiles i).1.val.1) (fun i => (nextProfiles i).1.val.2)
  (fun i => nextRequests i (nextProfiles i).1) (fun i => (nextProfiles i).2) pos

def withoutFunctions (position : BetaSites (NextSites)) :
    CapturesFor current next locations nextRequests nextProvides printing rfl nextProfiles position :=
  emptyCaptures printing (nextProfiles position.val).1.val.2 (nextProfiles position.val).2
    (NextSites) position rfl (NextSpelling position) (nextProvides position.val (nextProfiles position.val).1)

set_option hygiene false in
local notation "PresentEmpty" pos:arg =>
  some (withoutFunctions current printing locations next nextRequests nextProvides nextProfiles pos)

omit [DecidableEq Index] in
/-- Even with actual transport of the symbolic captures, enabling a
represented read is additional source policy. Decline and a supplied
empty branch satisfy the same reached capture comparison. -/
theorem presence_not_from_capture_agreement (position : BetaSites (Sites)) :
    CaptureAgreement current printing initial next locations requests nextRequests profiles nextProfiles compared
      provides nextProvides position none (PresentEmpty ((Moved) position)) ∧
    (none : Option (Captures position)).isSome ≠ (PresentEmpty ((Moved) position)).isSome := by
  let moved := (Moved) position
  refine ⟨⟨?_⟩, by intro impossible; cases impossible⟩
  intro index ignored
  have replay := captureAgreement_none current printing initial next locations requests nextRequests profiles nextProfiles
    compared provides nextProvides position
  have empty := empty_functions printing (nextProfiles moved.val).1.val.2 (nextProfiles moved.val).2
    (NextSites) moved rfl (NextSpelling moved) (nextProvides moved.val (nextProfiles moved.val).1) index
  exact (replay.atHole index ignored).trans (heq_of_eq empty.symm)

end Reindex

end Profiles

end
end NatCubical.Glue.Sections.SignatureRepresentedMethodCapturePolicy
