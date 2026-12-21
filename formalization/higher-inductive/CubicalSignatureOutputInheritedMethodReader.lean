import CubicalSignatureOutputInheritedMethod

namespace NatCubical.Glue.Sections.SignatureOutputInheritedMethodReader

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open LedgerIteration
open DeclarativeRaw.Named (Names)
open SignatureComputationScopes (State)
open SignatureLexicalTypeClosure (Value)
open SignatureGeneratedComputations
open SignatureGeneratedComputationGuards (Embeds NamesAtBeta)
open SignatureAppendedComputationGuards (variables)
open SignatureInferredComputationAssembly (BetaSites generatedPair)
open SignatureOutputInferredSites (Request)
open SignatureOutputInheritedMethod (PreparedUpper prepareUpper prepareUpper_iff beta_method_call_read emitUpper taggedSource written_method_embeds)
open SignatureIntrinsicBoundaries (Symbolic)
open SignatureNestedInfinitary (Resolved NodeCertificate)
open SignatureBasedJReplay (CheckedBetaWithOutput coreReadWithOutput)
open SignatureCompleteTerms (Raw)
open InfinitaryOperands (Slot)

universe m u

noncomputable section

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  (earlier : AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq)

/-- The numerical names of the actual old registry, before adding
    names for the generated beta and companion operations. -/
structure Printing where
  oldRoot : Nat → earlier.Label
  token : Nat → Token

def Printing.registry (printing : Printing earlier) :=
  earlier.compiled.headers.numericRegistry printing.oldRoot printing.token

variable {earlier} (printing : Printing earlier)
  {Index : Type m} (sites : Index → Site.{m,u} (VarLabel := VarLabel) sorts (printing.registry earlier))

set_option hygiene false in
local notation "Registry" => printing.registry earlier
set_option hygiene false in
local notation "Expanded" => withCompanions sites
set_option hygiene false in
local notation "Joined" => Allocated.appendedHeader (Token := Token) Expanded earlier.compiled.headers

/-- Host naming data for the joined header. Forwarding depends on
    the actual resolved old operation. It makes no guard judgement. -/
structure Policy where
  joinedRoot : Nat → earlier.Label ⊕ CompanionAddresses sites
  forward : ∀ (head : Nat) (labels : List Nat), Resolved Registry head labels →
    Option {next : Nat // joinedRoot next = Sum.inl (printing.oldRoot head)}


/-- The ordinary numeric spelling extends by tagging every old
    numeral in place. The guard body uses named fresh references. -/
def Policy.inherited : Policy printing sites where
  joinedRoot numeral := Sum.inl (printing.oldRoot numeral)
  forward head _ _ := some ⟨head, rfl⟩

variable (policy : Policy printing sites)

def Policy.registry (policy : Policy printing sites) :=
  (Joined).numericRegistry policy.joinedRoot printing.token

variable {Y X : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (earlier.compiled.headers.signature.profile C) Y}
  {domains : Signature.Domains earlier.compiled.headers.signature}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains rows}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget rows (domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier Registry environment Value}
  {output : SignatureCompleteTerms.OutputReader environment Value}
  {state : State.{u} Value}

set_option hygiene false in
local notation "Adapter" => SignatureCompleteSignature.termAdapter environment.localCompiler.identity external

section Call

variable {head : Nat} {labels : List Nat}
  (operands : ∀ branch : Resolved Registry head labels, Slot branch.val → Raw Registry)

private abbrev children (selected : Resolved Registry head labels) :=
  fun slot => coreReadWithOutput Registry environment external full supplier Adapter output
    state.context state.locals (operands selected slot)

set_option hygiene false in
local notation "OperandReads" => children (external := external) (full := full) (supplier := supplier) (state := state) (output := output) printing operands

/-- Retain the old checker result and the actual supplier decision
    for all recursively checked operand slots. -/
structure OriginalCall where
  selected : Resolved Registry head labels
  resolved : (Registry).check head labels = some selected
  certificate : NodeCertificate environment (OperandReads selected)
  supplied : supplier.node state.context state.locals head labels selected (operands selected)
    (OperandReads selected) = some certificate


set_option hygiene false in
local notation "OldCall" => OriginalCall (external := external) (full := full) (supplier := supplier) (state := state) (output := output) printing operands

def readOriginal : Option (OldCall) :=
  ((Registry).check head labels).attach.bind fun chosen =>
    (supplier.node state.context state.locals head labels chosen.val (operands chosen.val)
      (OperandReads chosen.val)).attach.map fun found =>
        ⟨chosen.val, chosen.property, found.val, found.property⟩


set_option hygiene false in
local notation "OriginalRead" => readOriginal (external := external) (full := full) (supplier := supplier) (state := state) (output := output) printing operands

theorem readOriginal_replay (ready : OldCall) :
    OriginalRead = some ready := by
  rcases ready with ⟨selected, resolved, certificate, supplied⟩
  unfold readOriginal
  rw [Option.attach_eq_some _ ⟨selected, resolved⟩, Option.bind_some]
  rw [Option.attach_eq_some _ ⟨certificate, supplied⟩]
  rfl

variable {point motive : Raw Registry} {result : Value state.context}
  (beta : CheckedBetaWithOutput Registry environment external full supplier Adapter output state.locals point motive (.call head labels operands) result)

include beta in
private theorem original_exists :
    (OriginalRead).isSome := by
  obtain ⟨selected, resolved, certificate, supplied⟩ :=
    beta_method_call_read printing.oldRoot printing.token operands beta
  exact Option.isSome_of_eq_some (readOriginal_replay (external := external) (full := full) (supplier := supplier) (state := state) (output := output) printing operands ⟨selected, resolved, certificate, supplied⟩)

def originalCall : OldCall :=
  (OriginalRead).get (original_exists printing operands beta)

theorem originalCall_exact :
    OriginalRead = some (originalCall printing operands beta) :=
  (Option.some_get _).symm

variable {request : Request sorts X VarLabel state (.computation beta)} (checked : request.Checked)
  (position : BetaSites sites)

set_option hygiene false in
local notation "Pair" => generatedPair sites position
set_option hygiene false in
local notation "Original" => originalCall printing operands beta

/-- The inferred method records its exact original branch, the host's
    target name, and the successful retained-variable and profile checks. -/
structure ReadCall where
  target : {next : Nat // policy.joinedRoot next = Sum.inl (printing.oldRoot head)}
  targetRead : policy.forward head labels (Original).selected = some target
  prepared : PreparedUpper printing.oldRoot printing.token checked (Original).selected operands sites position
  preparedRead : prepareUpper printing.oldRoot printing.token checked (Original).selected operands sites position = some prepared

def readCall : Option (ReadCall printing sites policy operands beta checked position) :=
  (policy.forward head labels (Original).selected).attach.bind fun target =>
    (prepareUpper printing.oldRoot printing.token checked (Original).selected operands sites position).attach.map
      fun prepared => ⟨target.val, target.property, prepared.val, prepared.property⟩

theorem readCall_replay (found : ReadCall printing sites policy operands beta checked position) :
    readCall printing sites policy operands beta checked position = some found := by
  rcases found with ⟨target, targetRead, prepared, preparedRead⟩
  unfold readCall
  rw [Option.attach_eq_some _ ⟨target, targetRead⟩, Option.bind_some]
  rw [Option.attach_eq_some _ ⟨prepared, preparedRead⟩]
  rfl


/-- This reader asks for a target spelling and a supported method
    syntax at the actual inferred profile. Admission is a later check. -/
theorem readCall_iff :
    (readCall printing sites policy operands beta checked position).isSome ↔
      (policy.forward head labels (Original).selected).isSome ∧
      (prepareUpper printing.oldRoot printing.token checked (Original).selected operands sites position).isSome := by
  constructor
  · intro accepted
    let actual := (readCall printing sites policy operands beta checked position).get accepted
    exact ⟨Option.isSome_of_eq_some actual.targetRead, Option.isSome_of_eq_some actual.preparedRead⟩
  · rintro ⟨target, prepared⟩
    obtain ⟨nextHead, nextRead⟩ := Option.isSome_iff_exists.mp target
    obtain ⟨captures, capturesRead⟩ := Option.isSome_iff_exists.mp prepared
    exact Option.isSome_of_eq_some (readCall_replay printing sites policy operands beta checked position
      ⟨nextHead, nextRead, captures, capturesRead⟩)


theorem readCall_inherited_iff :
    (readCall printing sites (Policy.inherited printing sites) operands beta checked position).isSome ↔
      (prepareUpper printing.oldRoot printing.token checked (Original).selected operands sites position).isSome := by
  rw [readCall_iff]
  exact ⟨And.right, fun ready => ⟨rfl, ready⟩⟩

theorem readCall_inherited_replay
    (prepared : PreparedUpper printing.oldRoot printing.token checked (Original).selected operands sites position)
    (found : prepareUpper printing.oldRoot printing.token checked (Original).selected operands sites position = some prepared) :
    readCall printing sites (Policy.inherited printing sites) operands beta checked position =
      some ⟨⟨head, rfl⟩, rfl, prepared, found⟩ :=
  readCall_replay printing sites (Policy.inherited printing sites) operands beta checked position _

variable (ready : ReadCall printing sites policy operands beta checked position)

namespace ReadCall

def source : Raw (policy.registry printing sites) :=
  taggedSource printing.oldRoot printing.token checked (Original).selected operands sites position
    ready.target.val policy.joinedRoot ready.target.property (Original).resolved ready.prepared

theorem embeds (atSite : sites position.val = checked.site) :
    Embeds (Pair).method (ready.source printing sites policy operands beta checked position) :=
  written_method_embeds printing.oldRoot printing.token checked (Original).selected operands sites position
    atSite ready.target.val policy.joinedRoot ready.target.property (Original).resolved ready.prepared rfl

variable (atSite : sites position.val = checked.site) (spelling : NamesAtBeta (Token := Token) Expanded Pair)

def symbolic :
    Symbolic (Joined) (variables earlier Expanded Pair spelling) (Pair).sort (Pair).degree :=
  emitUpper printing.oldRoot printing.token checked (Original).selected operands sites position
    atSite spelling ready.target.val policy.joinedRoot ready.target.property (Original).resolved ready.prepared

end ReadCall
end Call

section SelectedSite

variable (position : BetaSites sites)

set_option hygiene false in
local notation "Pair" => generatedPair sites position
set_option hygiene false in
local notation "Reading" => ReadingWithOutput environment external full supplier Adapter output state.locals

/-- A supported arbitrary selected occurrence keeps the precise
    inherited-call witness, including the original certificate. -/
inductive Read : ∀ {source : Occurrence Registry} (reading : Reading source),
    {request : Request sorts X VarLabel state reading} → request.Checked → Type (max (m+1) (u+2)) where
  | inherited {point motive : Raw Registry} {head : Nat} {labels : List Nat}
      {operands : ∀ branch : Resolved Registry head labels, Slot branch.val → Raw Registry}
      {result : Value state.context}
      {beta : CheckedBetaWithOutput Registry environment external full supplier Adapter output state.locals point motive
        (.call head labels operands) result}
      {request : Request sorts X VarLabel state (.computation beta)} {checked : request.Checked}
      (call : ReadCall printing sites policy operands beta checked position) :
      Read (.computation beta) checked

variable {occurrence : Occurrence Registry} (reading : Reading occurrence)
  {request : Request sorts X VarLabel state reading} (checked : request.Checked)

/-- Dispatch on the native checked method, retaining its type
    throughout the successful inherited-constructor case. -/
def read : Option (Read printing sites policy position reading checked) := by
  cases reading with
  | elimination _ => exact none
  | @computation point motive method result beta =>
    cases method with
    | call head labels operands =>
      exact (readCall printing sites policy operands beta checked position).map Read.inherited
    | _ => exact none

variable (ready : Read printing sites policy position reading checked)

namespace Read

def source : Raw (policy.registry printing sites) := by
  cases ready with
  | @inherited point motive head labels operands result beta request checked call =>
    exact call.source printing sites policy operands beta checked position

theorem embeds (atSite : sites position.val = checked.site) :
    Embeds (Pair).method (ready.source printing sites policy position reading checked) := by
  cases ready with
  | @inherited point motive head labels operands result beta request checked call =>
    exact call.embeds printing sites policy operands beta checked position atSite

def symbolic (atSite : sites position.val = checked.site) (spelling : NamesAtBeta (Token := Token) Expanded Pair) :
    Symbolic (Joined) (variables earlier Expanded Pair spelling) (Pair).sort (Pair).degree := by
  cases ready with
  | @inherited point motive head labels operands result beta request checked call =>
    exact call.symbolic printing sites policy operands beta checked position atSite spelling

end Read

section ExactCall

variable {point motive : Raw Registry} {head : Nat} {labels : List Nat}
  (operands : ∀ branch : Resolved Registry head labels, Slot branch.val → Raw Registry)
  {result : Value state.context}
  (beta : CheckedBetaWithOutput Registry environment external full supplier Adapter output state.locals point motive
    (.call head labels operands) result)
  {selectedRequest : Request sorts X VarLabel state (.computation beta)} (inferred : selectedRequest.Checked)

theorem read_inherited :
    read printing sites policy position (.computation beta) inferred =
      (readCall printing sites policy operands beta inferred position).map Read.inherited := rfl

end ExactCall

end SelectedSite

end
end NatCubical.Glue.Sections.SignatureOutputInheritedMethodReader
