import CubicalSignatureAppendedDomainAssembly
import CubicalSignatureAppendedComputationSemantics

namespace NatCubical.Glue.Sections.SignatureAppendedComputationAssembly

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction
open SignatureGeneratedComputations
open SignatureAppendedDomainAssembly (DomainPlan JoinedTable JoinedHeader)
open SignatureInferredComputationAssembly (BetaSites generatedPair generated_beta generated_companion)
open SignatureGeneratedComputationGuards (NamesAtBeta)
open SignatureIntrinsicBoundaries (Symbolic)
open DeclarativeRaw.Named (Names)
open LedgerIteration

universe m u

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {signature : InterleavedSignature J} {registry : HeadResolution.Registry signature}
  {SortLabel VarLabel Token Index : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  (earlier : AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq)
  (sites : Index → Site.{m,u} (VarLabel := VarLabel) sorts registry)

set_option hygiene false in
local notation "Expanded" => withCompanions sites
set_option hygiene false in
local notation "Joined" => JoinedHeader (Token := Token) earlier Expanded
set_option hygiene false in
local notation "Fresh" => Allocated.checked (Token := Token) Expanded
set_option hygiene false in
local notation "Pairs" => generatedPair sites

variable (plans : ∀ position : Index,
    DomainPlan (sorts := sorts) (JoinedTable (Token := Token) earlier Expanded)
      (sites position).context (sites position).parameters)

set_option hygiene false in
local notation "ExpandedPlans" => SignatureAppendedDomainAssembly.companionPlans earlier sites plans

variable (planRead : ∀ tag, (((ExpandedPlans) tag).named (Joined)).Checked)
  (spellings : ∀ position : BetaSites sites, NamesAtBeta (Token := Token) Expanded ((Pairs) position))
  (methods : ∀ position : BetaSites sites, Symbolic (Joined)
    (SignatureAppendedComputationGuards.variables earlier Expanded ((Pairs) position) (spellings position))
    ((Pairs) position).sort ((Pairs) position).degree)

noncomputable def clauses : SignatureAppendedDomainAssembly.Clauses earlier Expanded where
  IndexLaw _ _ := PEmpty
  index name := nomatch name
  Identity := BetaSites sites
  identity position := SignatureAppendedComputationGuards.signedCell earlier Expanded ((Pairs) position)
    (spellings position) (methods position)

set_option hygiene false in
local notation "RawDomains" => SignatureAppendedDomainAssembly.rawDomains earlier Expanded ExpandedPlans

/-- The actual raw append has inferred domains and generated signed
cells at the canonical tagged names of the companion family. -/
noncomputable def additions : Additions (J := J) earlier.table (Allocated.table (Token := Token) Expanded) :=
  SignatureAppendedComputationGuards.additions earlier Expanded Pairs spellings methods RawDomains

noncomputable def request : AdaptiveSequential.Request earlier :=
  Allocated.request Expanded earlier (additions earlier sites plans spellings methods)

noncomputable def domainsRead (op : (Fresh).signature.Operation) :
    NewRead.DomainResult earlier.compiled.headers (Fresh) (additions earlier sites plans spellings methods)
      sortEq DeclarativeRaw.Assembly.classical op :=
  SignatureAppendedDomainAssembly.domainResult earlier Expanded ExpandedPlans (clauses earlier sites spellings methods) planRead op

set_option hygiene false in
local notation "DomainsRead" => domainsRead earlier sites plans planRead spellings methods
set_option hygiene false in
local notation "Additions" => additions earlier sites plans spellings methods
set_option hygiene false in
local notation "Read" => SignatureAppendedComputationGuards.read earlier Expanded Pairs spellings methods RawDomains DomainsRead
set_option hygiene false in
local notation "Scope" => (AdaptiveSequential.scopedAppend earlier (Fresh) (Additions) (Read)).scope

theorem copied (position : BetaSites sites) :
    SignatureAppendedComputationGuards.Copied earlier Expanded Pairs spellings methods RawDomains DomainsRead position := by
  let move := fun (first next : CompanionAddresses sites)
      (equal : ((Joined).signature.head (Allocated.appendedOp Expanded earlier.compiled.headers first)).inputs =
        ((Joined).signature.head (Allocated.appendedOp Expanded earlier.compiled.headers next)).inputs) =>
    (equal ▸ ((DomainsRead) (Allocated.op Expanded first)).checked.context) =
      ((DomainsRead) (Allocated.op Expanded next)).checked.context
  have checkedCopy : ∀ (first next : CompanionAddresses sites),
      first = .inr position → next = .inl position.val →
      ∀ equal : ((Joined).signature.head (Allocated.appendedOp Expanded earlier.compiled.headers first)).inputs =
        ((Joined).signature.head (Allocated.appendedOp Expanded earlier.compiled.headers next)).inputs,
      move first next equal := by
    rintro first next rfl rfl equal
    exact SignatureAppendedDomainAssembly.companion_context earlier sites plans position planRead
  exact checkedCopy ((Pairs) position).companion ((Pairs) position).beta
    (generated_companion sites position) (generated_beta sites position) (((Pairs) position).inputEq (Token := Token))

variable (prefixes : ∀ op : (Fresh).signature.Operation,
    AdaptiveGuards.PrefixReads (C := C) (Scope).domains ((DomainsRead) op).checked.context)
  (upper : ∀ position, (methods position).code.Licensed (Scope).domains C
    (AdaptiveGuards.Writer ((Scope).domains.context (Allocated.appendedOp Expanded earlier.compiled.headers ((Pairs) position).beta))))

/-- The original inferred plans supply both copies of each dependent
domain. This evidence is consumed by the actual local append checker. -/
noncomputable def admitted :
    (request earlier sites plans spellings methods).Evidence :=
  SignatureAppendedComputationGuards.accepted earlier Expanded Pairs spellings methods RawDomains DomainsRead
    prefixes (copied earlier sites plans planRead spellings methods) upper

theorem admit_replay :
    (request earlier sites plans spellings methods).admit =
      some (admitted earlier sites plans planRead spellings methods prefixes upper) :=
  (request earlier sites plans spellings methods).admit_replay _

theorem append_replay :
    AdaptiveSequential.check (request earlier sites plans spellings methods).written C sorts sortEq =
      some ((request earlier sites plans spellings methods).next
        (admitted earlier sites plans planRead spellings methods prefixes upper)).compiled :=
  (request earlier sites plans spellings methods).whole_replay _

section Evaluation

open SignatureIdentityCompiler (Context)

variable {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  {records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains records}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget records (domains.templates C)}
  {Value : Context.{u} → Type (u+2)} {supplier : SignatureCompleteTerms.Supplier registry environment Value}
  {adapter : SignatureCompleteTerms.Adapter Value} {X : Diagram.{m,m,m} J}
  (runtime : Runtime sites environment external full supplier adapter X)
  (original : runtime.Readings)
  (reflexive : ∀ position (code : Map (sites position).context russellUniverse.{u}),
    environment.localCompiler.identity.converts code code)
  (reflects : ∀ position (core : SignatureSurface.Synthesized (sites position).context),
    adapter.eraseCore (adapter.reflect core) = some core)

set_option hygiene false in
local notation "Runtime" => SignatureInferredComputationAssembly.companionRuntime runtime original

include reflexive reflects prefixes upper in
/-- The actual append accepts the companion family and installs the
checked computation values at the generated operation addresses. -/
theorem compile_atChart :
    (SignatureAppendedComputationSemantics.compile (Runtime) (Additions)).isSome := by
  apply (SignatureAppendedComputationSemantics.compile_iff (Runtime) (Additions)).mpr
  exact ⟨Option.isSome_of_eq_some (admit_replay earlier sites plans planRead spellings methods prefixes upper),
    Option.isSome_of_eq_some (SignatureInferredComputationAssembly.companionRuntime_replay runtime original reflexive reflects)⟩

end Evaluation

end NatCubical.Glue.Sections.SignatureAppendedComputationAssembly
