import CubicalSignatureOutputInferredSites
import CubicalSignatureAppendedComputationAssembly

namespace NatCubical.Glue.Sections.SignatureOutputGuardAssembly

open SignatureIdentityCompiler (Context)
open SignatureLexicalTypeClosure (Value)
open SignatureComputationScopes (State)
open SignatureGeneratedComputations
open SignatureOutputInferredSites (Request)
open SignatureInferredComputationAssembly (BetaSites generatedPair generated_beta)
open SignatureInferredDomainGuards (Plan Reifies)
open SignatureAppendedDomainAssembly (DomainPlan JoinedTable JoinedHeader companionPlans)
open SignatureGeneratedComputationGuards (NamesAtBeta)
open SignatureIntrinsicBoundaries (Symbolic)
open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)
open LedgerIteration

universe m u

noncomputable section

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Index : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {signature : InterleavedSignature J} {registry : HeadResolution.Registry signature}
  {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains rows}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget rows (domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier registry environment Value}
  {output : SignatureCompleteTerms.OutputReader environment Value}
  (earlier : AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq)
  (scope : Index → State.{u} Value) {source : Index → Occurrence registry}

set_option hygiene false in
local notation "Adapter" => SignatureCompleteSignature.termAdapter environment.localCompiler.identity external

variable (readings : ∀ position, ReadingWithOutput environment external full supplier Adapter output
    (scope position).locals (source position))
  (requests : ∀ position, Request sorts Y VarLabel (scope position) (readings position))
  (checked : ∀ position, (requests position).Checked)

abbrev sites : Index → Site.{m,u} (VarLabel := VarLabel) sorts registry := fun position => (checked position).site

/-- Companion sites retain the actual parameter, result sort, and input
    profile of their original beta site. -/
abbrev expanded := withCompanions (sites scope readings requests checked)

set_option hygiene false in
local notation "Sites" => sites scope readings requests checked

set_option hygiene false in
local notation "Expanded" => expanded scope readings requests checked

set_option hygiene false in
local notation "Joined" => JoinedHeader earlier Expanded

set_option hygiene false in
local notation "Fresh" => Allocated.checked (Token := Token) Expanded

set_option hygiene false in
local notation "Pairs" => generatedPair Sites

private theorem rawSlots_exact (position : BetaSites Sites) :
    ((Allocated.table (Token := Token) Expanded).rawLayout (Allocated.rawOp Expanded (Pairs position).beta)).Slot =
      (((checked position.val).trace.parameters.emit (Token := Token) (Sites position.val).resultToken
          (Sites position.val).degree).layout .empty
        ((checked position.val).trace.parameters.rawChoice (Token := Token) (Sites position.val).resultToken
          (Sites position.val).degree)).Slot := by
  rw [generated_beta]
  rfl

private def transportNames {A B : Type m} (same : A = B) (names : Names VarLabel B)
    (token : ∀ slot, {name : VarLabel // names.denotes name slot}) :
    (nameTable : Names VarLabel A) × (∀ slot, {name : VarLabel // nameTable.denotes name slot}) := by
  subst B
  exact ⟨names, token⟩

/-- Each variable of the actual beta raw layout has the original
    spelling produced by the profile's retained-slot trace. -/
def spellings (position : BetaSites Sites) : NamesAtBeta (Token := Token) Expanded (Pairs position) :=
  let site := Sites position.val
  let trace := (checked position.val).trace
  let names := trace.emittedNames (Token := Token) site.resultToken site.degree
  let rendered := transportNames (rawSlots_exact (Token := Token) scope readings requests checked position) names
    (fun slot => ⟨(requests position.val).labels.print (trace.emittedOrigin site.resultToken site.degree slot),
      (trace.emitted_name_exact site.resultToken site.degree _ slot).mpr rfl⟩)
  ⟨rendered.1, rendered.2⟩

abbrev Reification := ∀ position,
  Reifies (J := J) (JoinedTable earlier Expanded) (scope position).context

variable (reifies : Reification earlier scope readings requests checked)

abbrev Plans := ∀ position, Plan (reifies position) (checked position).trace

/-- Infer domain fields only from the genuinely retained locals of the
    original occurrence, in the widened namespace. -/
def inferPlans : Option (Plans earlier scope readings requests checked reifies) := by
  classical
  let inferAt := fun position => SignatureInferredDomainGuards.infer (reifies position) (checked position).trace
  exact if ready : ∀ position, (inferAt position).isSome then
    some (fun position => (inferAt position).get (ready position)) else none

theorem inferPlans_replay (plans : Plans earlier scope readings requests checked reifies) :
    inferPlans earlier scope readings requests checked reifies = some plans := by
  classical
  unfold inferPlans
  have selected position := SignatureInferredDomainGuards.infer_replay (reifies position) (plans position)
  rw [dite_eq_left (fun position => Option.isSome_of_eq_some (selected position))]
  exact congrArg some (funext fun position => Option.get_of_eq_some _ (selected position))

theorem inferPlans_iff : (inferPlans earlier scope readings requests checked reifies).isSome ↔
    ∀ position, Nonempty (Plan (reifies position) (checked position).trace) :=
  ⟨fun found position => ⟨(inferPlans earlier scope readings requests checked reifies).get found position⟩,
    fun each => Option.isSome_of_eq_some
      (inferPlans_replay earlier scope readings requests checked reifies fun position => Classical.choice (each position))⟩

variable (plans : Plans earlier scope readings requests checked reifies)

def domainPlans (position : Index) : DomainPlan (sorts := sorts) (JoinedTable earlier Expanded)
    (Sites position).context (Sites position).parameters :=
  ⟨(requests position).labels, (requests position).classes, (requests position).retain,
    (scope position).locals, SignatureInferredParameters.order (scope position),
    (checked position).trace, rfl, reifies position, plans position⟩

abbrev expandedPlans := companionPlans earlier Sites (domainPlans earlier scope readings requests checked reifies plans)

set_option hygiene false in
local notation "DomainPlans" => domainPlans earlier scope readings requests checked reifies plans

set_option hygiene false in
local notation "ExpandedPlans" => expandedPlans earlier scope readings requests checked reifies plans

set_option hygiene false in
local notation "Spellings" => spellings (Token := Token) scope readings requests checked

abbrev Method (position : BetaSites Sites) := Symbolic Joined
  (SignatureAppendedComputationGuards.variables earlier Expanded (Pairs position) (Spellings position))
  (Pairs position).sort (Pairs position).degree

variable (methods : ∀ position, Method earlier scope readings requests checked position)

/-- Build the raw append from the inferred table, domains and generated
    signed beta cells. Only the upper symbolic methods are supplied. -/
def additions : Additions (J := J) earlier.table (Allocated.table (Token := Token) Expanded) :=
  SignatureAppendedComputationAssembly.additions earlier Sites DomainPlans Spellings methods

abbrev request := Allocated.request Expanded earlier (additions earlier scope readings requests checked reifies plans methods)

abbrev NamedPlans := ∀ tag, ((ExpandedPlans tag).named Joined).Checked

def checkPlans : Option (NamedPlans earlier scope readings requests checked reifies plans) :=
  SignatureAppendedDomainAssembly.checkPlans earlier Expanded ExpandedPlans

theorem checkPlans_replay (named : NamedPlans earlier scope readings requests checked reifies plans) :
    checkPlans earlier scope readings requests checked reifies plans = some named :=
  SignatureAppendedDomainAssembly.checkPlans_replay earlier Expanded ExpandedPlans named

variable (named : NamedPlans earlier scope readings requests checked reifies plans)

abbrev domainsRead := SignatureAppendedComputationAssembly.domainsRead earlier Sites DomainPlans named Spellings methods

abbrev freshRead := SignatureAppendedComputationGuards.read earlier Expanded Pairs Spellings methods
  (SignatureAppendedDomainAssembly.rawDomains earlier Expanded ExpandedPlans)
  (domainsRead earlier scope readings requests checked reifies plans methods named)

abbrev joinedScope := (AdaptiveSequential.scopedAppend earlier Fresh
  (additions earlier scope readings requests checked reifies plans methods)
  (freshRead earlier scope readings requests checked reifies plans methods named)).scope

set_option hygiene false in
local notation "Scoped" => joinedScope earlier scope readings requests checked reifies plans methods named

set_option hygiene false in
local notation "DomainsRead" => domainsRead earlier scope readings requests checked reifies plans methods named

/-- The remaining obligations are only local licenses in the original
    widened scope. Copied companion and inherited tests are derived. -/
structure Licenses : Prop where
  prefixes : ∀ op : (Fresh).signature.Operation,
    AdaptiveGuards.PrefixReads (C := C) (Scoped).domains ((DomainsRead op).checked.context)
  upper : ∀ position, (methods position).code.Licensed (Scoped).domains C
    (AdaptiveGuards.Writer ((Scoped).domains.context (Allocated.appendedOp Expanded earlier.compiled.headers (Pairs position).beta)))

variable (licensed : Licenses earlier scope readings requests checked reifies plans methods named)

def admission : (request earlier scope readings requests checked reifies plans methods).Evidence :=
  SignatureAppendedComputationAssembly.admitted earlier Sites DomainPlans named Spellings methods
    licensed.prefixes licensed.upper

theorem admit_replay : (request earlier scope readings requests checked reifies plans methods).admit =
    some (admission earlier scope readings requests checked reifies plans methods named licensed) :=
  (request earlier scope readings requests checked reifies plans methods).admit_replay _

theorem admit_iff : (request earlier scope readings requests checked reifies plans methods).admit.isSome ↔
    Licenses earlier scope readings requests checked reifies plans methods named := by
  have fresh := SignatureAppendedComputationGuards.admit_iff earlier Expanded Pairs Spellings methods
    (SignatureAppendedDomainAssembly.rawDomains earlier Expanded ExpandedPlans) DomainsRead
    (SignatureAppendedComputationAssembly.copied earlier Sites DomainPlans named Spellings methods)
  exact fresh.trans ⟨fun found => ⟨found.1, found.2⟩, fun found => ⟨found.prefixes, found.upper⟩⟩

private theorem planInputs (op : (Fresh).signature.Operation) :
    (ExpandedPlans op.1).trace.parameters.inputs =
      ((Joined).signature.head (newTyped earlier.compiled.headers Fresh op)).inputs := by
  have chosen := Allocated.op_complete Expanded op
  have original := Allocated.appended_head_exact Expanded earlier.compiled.headers op.1
  have selected := (congrArg (fun value => (Joined).signature.head (newTyped earlier.compiled.headers Fresh value)) chosen).symm
  exact (congrArg (fun parameters => parameters.inputs) (ExpandedPlans op.1).exactParameters).trans
    ((congrArg Head.inputs (selected.trans original)).symm)

/-- A pointwise license is checked on the actual fresh operation's
    decoded context, transported back to the inferred parameter trace. -/
def PointwisePrefix (op : (Fresh).signature.Operation) : Prop :=
  (ExpandedPlans op.1).plan.Pointwise (C := C) Joined (Scoped).domains .empty
    ((planInputs earlier scope readings requests checked reifies plans op).symm ▸ (DomainsRead op).checked.context)

private theorem prefix_transport {sig : Signature J} (domains : Signature.Domains sig)
    {before after : Arity J} (same : before = after) (actual : Signature.Context sig after)
    (checked : AdaptiveGuards.PrefixReads (C := C) domains (same.symm ▸ actual : Signature.Context sig before)) :
    AdaptiveGuards.PrefixReads (C := C) domains actual := by
  cases same
  exact checked

theorem prefix_of_pointwise (op : (Fresh).signature.Operation)
    (accepted : PointwisePrefix earlier scope readings requests checked reifies plans methods named op) :
    AdaptiveGuards.PrefixReads (C := C) (Scoped).domains (DomainsRead op).checked.context := by
  let plan := (ExpandedPlans op.1).plan
  have pointwise := plan.pointwise_sound Joined (Scoped).domains .empty .empty _ .empty True.intro accepted
  exact prefix_transport (Scoped).domains (planInputs earlier scope readings requests checked reifies plans op) _ pointwise.2

private theorem prefix_of_copy {sig : Signature J} (domains : Signature.Domains sig)
    {first next : Arity J} (same : first = next) {source : Signature.Context sig first} {target : Signature.Context sig next}
    (copied : (same ▸ source : Signature.Context sig next) = target)
    (licensed : AdaptiveGuards.PrefixReads (C := C) domains target) :
    AdaptiveGuards.PrefixReads (C := C) domains source := by
  cases same
  change source = target at copied
  exact copied.symm ▸ licensed

/-- Each companion's prefix license follows from the original beta's
    pointwise field proofs, using equality of their full decoded contexts. -/
theorem prefixes_of_original
    (original : ∀ position : Index, PointwisePrefix earlier scope readings requests checked reifies plans methods named
      (Allocated.op Expanded (.inl position))) :
    ∀ op : (Fresh).signature.Operation,
      AdaptiveGuards.PrefixReads (C := C) (Scoped).domains (DomainsRead op).checked.context := by
  have each (tag : CompanionAddresses Sites) : AdaptiveGuards.PrefixReads (C := C) (Scoped).domains
      (DomainsRead (Allocated.op Expanded tag)).checked.context := by
    cases tag with
    | inl position =>
      exact prefix_of_pointwise earlier scope readings requests checked reifies plans methods named _ (original position)
    | inr beta =>
      exact prefix_of_copy (Scoped).domains (SignatureAppendedDomainAssembly.companion_inputs earlier Sites beta)
        (SignatureAppendedDomainAssembly.companion_context earlier Sites DomainPlans beta named)
        (prefix_of_pointwise earlier scope readings requests checked reifies plans methods named _ (original beta.val))
  intro op
  exact Allocated.op_complete Expanded op ▸ each op.1

/-- Field-by-field licenses suffice for admission. The original
    assembly supplies the lower beta and all inherited checks. -/
theorem admit_of_pointwise
    (prefixes : ∀ op, PointwisePrefix earlier scope readings requests checked reifies plans methods named op)
    (upper : ∀ position, (methods position).code.Licensed (Scoped).domains C
      (AdaptiveGuards.Writer ((Scoped).domains.context (Allocated.appendedOp Expanded earlier.compiled.headers (Pairs position).beta)))) :
    (request earlier scope readings requests checked reifies plans methods).admit.isSome :=
  (admit_iff earlier scope readings requests checked reifies plans methods named).mpr
    ⟨fun op => prefix_of_pointwise earlier scope readings requests checked reifies plans methods named op (prefixes op), upper⟩

theorem admit_of_original_pointwise
    (original : ∀ position : Index, PointwisePrefix earlier scope readings requests checked reifies plans methods named
      (Allocated.op Expanded (.inl position)))
    (upper : ∀ position, (methods position).code.Licensed (Scoped).domains C
      (AdaptiveGuards.Writer ((Scoped).domains.context (Allocated.appendedOp Expanded earlier.compiled.headers (Pairs position).beta)))) :
    (request earlier scope readings requests checked reifies plans methods).admit.isSome :=
  (admit_iff earlier scope readings requests checked reifies plans methods named).mpr
    ⟨prefixes_of_original earlier scope readings requests checked reifies plans methods named original, upper⟩

end

end NatCubical.Glue.Sections.SignatureOutputGuardAssembly
