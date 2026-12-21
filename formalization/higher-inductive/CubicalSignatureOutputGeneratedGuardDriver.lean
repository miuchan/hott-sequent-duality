import CubicalSignatureOutputRetainedMethod
import CubicalSignatureOutputDeclarationAppend
import CubicalSignatureOutputDomainLicensing
import CubicalSignatureOutputInheritedMethodReader
import CubicalSignatureNestedInheritedMethodReader
import CubicalSignatureGeneratedBasedMethods

namespace NatCubical.Glue.Sections.SignatureOutputGeneratedGuardDriver

open SignatureIdentityCompiler (Context)
open SignatureLexicalTypeClosure (Value)
open SignatureComputationScopes (State)
open SignatureGeneratedComputations
open SignatureInferredComputationAssembly (BetaSites generatedPair)
open SignatureGeneratedComputationGuards (NamesAtBeta)
open SignatureOutputInferredSites (Request)
open SignatureIntrinsicBoundaries (Symbolic)
open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open DeclarativeRaw.Named (Names)
open LedgerIteration

universe m u v w

noncomputable section

section Method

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
  (sites : Index → Site.{m,u} (VarLabel := VarLabel) sorts registry)
  (position : BetaSites sites)

set_option hygiene false in
local notation "Adapter" => SignatureCompleteSignature.termAdapter environment.localCompiler.identity external
set_option hygiene false in
local notation "Expanded" => withCompanions sites
set_option hygiene false in
local notation "Joined" => Allocated.appendedHeader (Token := Token) Expanded earlier.compiled.headers
set_option hygiene false in
local notation "Pair" => generatedPair sites position
set_option hygiene false in
local notation "Operation" => Allocated.appendedOp (Token := Token) Expanded earlier.compiled.headers (Pair).beta

variable (spelling : NamesAtBeta (Token := Token) Expanded (Pair))

set_option hygiene false in
local notation "Variables" => SignatureAppendedComputationGuards.variables earlier Expanded (Pair) spelling

/-- A generated upper method carries its own license in the joined
domain. The actual domain checker supplies the available tests. -/
structure UpperMethod where
  symbolic : Symbolic (Joined) Variables (Pair).sort (Pair).degree
  licensed : ∀ (domains : Signature.Domains (Joined).signature)
    (available : DemandTest ((Joined).signature.profile C) ((Joined).signature.head (Operation)).inputs.scope → Prop),
      symbolic.code.Licensed domains C available

variable {state : State.{u} Value} {source : Occurrence registry}
  {reading : ReadingWithOutput environment external full supplier Adapter output state.locals source}
  {request : Request sorts Y VarLabel state reading} (checked : request.Checked)
  (atSite : sites position.val = checked.site)

/-- Inspect the method of the actual checked beta occurrence. When it
is a local variable, recover its retained name and profile from the
inferred trace and generate the upper guard expression. -/
def inferUpper : Option (UpperMethod earlier sites position spelling) := by
  cases reading with
  | elimination eliminated =>
    have same : (sites position.val).source = _ := congrArg Site.source atSite
    have impossible : checked.site.source.IsBeta := same ▸ position.property
    exact False.elim impossible
  | @computation center motive method result beta =>
    cases method with
    | localVar index =>
      exact
        (SignatureOutputRetainedMethod.inferUpperWithSpelling beta checked earlier sites position.val atSite spelling).attach.map
          fun found => ⟨found.val, SignatureOutputRetainedMethod.inferUpperWithSpelling_licensed
            beta checked earlier sites position.val atSite spelling found.property⟩
    | _ => exact none

theorem inferUpper_retained_iff {center motive : SignatureCompleteTerms.Raw registry} {index : Nat}
    {result : Value state.context}
    (beta : SignatureBasedJReplay.CheckedBetaWithOutput registry environment external full supplier Adapter output
      state.locals center motive (.localVar index) result)
    {request : Request sorts Y VarLabel state (.computation beta)} (checked : request.Checked)
    (atSite : sites position.val = checked.site) :
    (inferUpper earlier sites position spelling checked atSite).isSome ↔
      Nonempty (SignatureOutputRetainedMethod.Fit checked index) := by
  change ((SignatureOutputRetainedMethod.inferUpperWithSpelling beta checked earlier sites position.val atSite spelling).attach.map
    (fun found => (⟨found.val, SignatureOutputRetainedMethod.inferUpperWithSpelling_licensed
      beta checked earlier sites position.val atSite spelling found.property⟩ : UpperMethod earlier sites position spelling))).isSome ↔ _
  rw [Option.isSome_map, Option.isSome_attach]
  unfold SignatureOutputRetainedMethod.inferUpperWithSpelling
  rw [Option.isSome_map]
  exact SignatureOutputRetainedMethod.findFit_iff checked index

end Method

section Declaration

open SignatureOutputDeclarationAppend (Location)
open SignatureOutputDeclarationAppend.Exact (Located Profiles inferAll sites runtime)
open SignatureOutputAwareDeclarations (fullHostWithOutput)

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Index : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  (current : SignatureDynamicComputationSource.State C sorts sortEq VarLabel Token)
  {registry : HeadResolution.Registry current.stage.compiled.headers.interleaved}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} current.stage.written.domains current.rows}
  {external : SignatureExternalProducts.Host.{u}}
  {full : FullTarget current.rows (current.stage.written.domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier registry environment Value}
  {output : SignatureCompleteTerms.OutputReader environment Value}

variable {written : List (SignatureLargeFormations.Raw (SignatureCompleteTerms.Raw registry))}
  (initial : State.{u} Value) (locations : Index → Location current (registry := registry) written)

set_option hygiene false in
local notation "Reached" => Located (environment := environment) (external := external)
  (full := full) (supplier := supplier) (output := output) current initial locations

variable (requests : ∀ position (located : Reached position),
  Request sorts current.carrier VarLabel located.val.1 located.val.2)

set_option hygiene false in
local notation "Inferred" => Profiles current initial locations requests
set_option hygiene false in
local notation "Sites" => sites current initial locations requests
set_option hygiene false in
local notation "Scopes" => fun profiles : Inferred => fun position => (profiles position).1.val.1
set_option hygiene false in
local notation "Readings" => fun profiles : Inferred => fun position => (profiles position).1.val.2
set_option hygiene false in
local notation "Requests" => fun profiles : Inferred => fun position => requests position (profiles position).1
set_option hygiene false in
local notation "Checks" => fun profiles : Inferred => fun position => (profiles position).2

variable (profiles : Inferred)

abbrev Reification :=
  SignatureOutputGuardAssembly.Reification current.stage ((Scopes) profiles) ((Readings) profiles) ((Requests) profiles) ((Checks) profiles)

set_option hygiene false in
local notation "Spelling" => SignatureOutputGuardAssembly.spellings (Token := Token)
  ((Scopes) profiles) ((Readings) profiles) ((Requests) profiles) ((Checks) profiles)

abbrev UpperMethods := ∀ position : BetaSites (Sites profiles),
  UpperMethod current.stage (Sites profiles) position (Spelling position)

def inferAt (position : BetaSites (Sites profiles)) :
    Option (UpperMethod current.stage (Sites profiles) position (Spelling position)) :=
  inferUpper current.stage (Sites profiles) position (Spelling position) (profiles position.val).2 rfl

/-- The method reader keeps the data recovered from each actual
source computation. The symbolic projection supplies the corresponding
term in the new guard table, where native admission checks its guards. -/
structure MethodReader where
  Read : BetaSites (Sites profiles) → Type v
  read : ∀ position, Option (Read position)
  symbolic : ∀ position, Read position →
    SignatureOutputGuardAssembly.Method current.stage
      ((Scopes) profiles) ((Readings) profiles) ((Requests) profiles) ((Checks) profiles) position

section MethodAlternatives

variable {current initial locations requests profiles}

/-- Read either supported source form at the same site, retaining the
witness returned by the reader that accepted that form. -/
def MethodReader.orElse
    (first : MethodReader.{m,u,v} current initial locations requests profiles)
    (next : MethodReader.{m,u,w} current initial locations requests profiles) :
    MethodReader.{m,u,max v w} current initial locations requests profiles where
  Read position := Sum (first.Read position) (next.Read position)
  read position :=
    match first.read position with
    | some found => some (.inl found)
    | none => (next.read position).map Sum.inr
  symbolic
    | position, .inl found => first.symbolic position found
    | position, .inr found => next.symbolic position found

theorem MethodReader.orElse_iff
    (first : MethodReader.{m,u,v} current initial locations requests profiles)
    (next : MethodReader.{m,u,w} current initial locations requests profiles)
    (position : BetaSites (Sites profiles)) :
    ((first.orElse next).read position).isSome ↔
      (first.read position).isSome ∨ (next.read position).isSome := by
  unfold MethodReader.orElse
  cases equation : first.read position <;> simp [equation]

theorem MethodReader.orElse_replay_first
    (first : MethodReader.{m,u,v} current initial locations requests profiles)
    (next : MethodReader.{m,u,w} current initial locations requests profiles)
    (position : BetaSites (Sites profiles)) (result : first.Read position)
    (found : first.read position = some result) :
    (first.orElse next).read position = some (.inl result) := by
  simp [MethodReader.orElse, found]

theorem MethodReader.orElse_replay_next
    (first : MethodReader.{m,u,v} current initial locations requests profiles)
    (next : MethodReader.{m,u,w} current initial locations requests profiles)
    (position : BetaSites (Sites profiles)) (result : next.Read position)
    (missing : first.read position = none) (found : next.read position = some result) :
    (first.orElse next).read position = some (.inr result) := by
  simp [MethodReader.orElse, missing, found]

end MethodAlternatives

def localMethodReader : MethodReader current initial locations requests profiles where
  Read position := UpperMethod current.stage (Sites profiles) position (Spelling position)
  read position := inferAt current initial locations requests profiles position
  symbolic _ result := result.symbolic

section InheritedReader

open SignatureOutputInheritedMethodReader (Printing Policy)

variable (printing : Printing current.stage) (registryExact : registry = printing.registry current.stage)

/-- Re-read the actual inherited method with its local operands and
the original external tape. The normal numeric spelling needs only
the existing registry's printing table. -/
def inheritedMethodReader : MethodReader current initial locations requests profiles := by
  subst registry
  let policy := Policy.inherited printing (Sites profiles)
  exact {
    Read := fun position => SignatureOutputInheritedMethodReader.Read printing (Sites profiles) policy
      position ((Readings) profiles position.val) ((Checks) profiles position.val)
    read := fun position => SignatureOutputInheritedMethodReader.read printing (Sites profiles) policy
      position ((Readings) profiles position.val) ((Checks) profiles position.val)
    symbolic := fun position found => SignatureOutputInheritedMethodReader.Read.symbolic printing (Sites profiles) policy
      position ((Readings) profiles position.val) ((Checks) profiles position.val) found rfl (Spelling position)
  }

/-- Recover the original supplier's call and compile its actual operand
trees at the declared slots. This reader uses the native structural
compiler in the old table and retags its checked result. -/
def nestedMethodReader : MethodReader current initial locations requests profiles := by
  subst registry
  exact {
    Read := fun position => SignatureNestedInheritedMethodReader.Read printing (Sites profiles) position
      (Spelling position) ((Readings) profiles position.val) ((Checks) profiles position.val) rfl
    read := fun position => SignatureNestedInheritedMethodReader.read printing (Sites profiles) position
      (Spelling position) ((Readings) profiles position.val) ((Checks) profiles position.val) rfl
    symbolic := fun position found => SignatureNestedInheritedMethodReader.Read.symbolic printing (Sites profiles) position
      (Spelling position) ((Readings) profiles position.val) ((Checks) profiles position.val) rfl found
  }

/-- A direct J or beta method can refer to its actual selected child.
The read uses the original source address and the child's inferred
retained slots before checking the assembled guard table. -/
def basedMethodReader : MethodReader current initial locations requests profiles := by
  subst registry
  exact {
    Read := fun position => SignatureGeneratedBasedMethods.Reading current printing initial locations requests profiles position
    read := fun position => SignatureGeneratedBasedMethods.read current printing initial locations requests profiles position
    symbolic := fun position found => SignatureGeneratedBasedMethods.Reading.symbolic current printing
      initial locations requests profiles position (Spelling position) found
  }

end InheritedReader

variable (reader : MethodReader current initial locations requests profiles)

abbrev MethodReadings := ∀ position, reader.Read position

def readMethods : Option (MethodReadings current initial locations requests profiles reader) := by
  classical
  exact if ready : ∀ position, (reader.read position).isSome then
    some (fun position => (reader.read position).get (ready position)) else none

theorem readMethods_exact {methods : MethodReadings current initial locations requests profiles reader}
    (found : readMethods current initial locations requests profiles reader = some methods)
    (position : BetaSites (Sites profiles)) :
    reader.read position = some (methods position) := by
  classical
  unfold readMethods at found
  split at found
  · obtain rfl := Option.some.inj found
    exact (Option.some_get _).symm
  · cases found

theorem readMethods_iff :
    (readMethods current initial locations requests profiles reader).isSome ↔
      ∀ position, (reader.read position).isSome := by
  classical
  unfold readMethods
  split <;> simp_all

def inferMethods : Option (UpperMethods current initial locations requests profiles) :=
  readMethods current initial locations requests profiles (localMethodReader current initial locations requests profiles)

theorem inferMethods_exact {methods : UpperMethods current initial locations requests profiles}
    (found : inferMethods current initial locations requests profiles = some methods) (position : BetaSites (Sites profiles)) :
    inferAt current initial locations requests profiles position = some (methods position) :=
  readMethods_exact current initial locations requests profiles (localMethodReader current initial locations requests profiles) found position

theorem inferMethods_iff :
    (inferMethods current initial locations requests profiles).isSome ↔
      ∀ position, (inferAt current initial locations requests profiles position).isSome :=
  readMethods_iff current initial locations requests profiles (localMethodReader current initial locations requests profiles)

variable (reifies : Reification current initial locations requests profiles)

set_option hygiene false in
local notation "DomainPlans" => SignatureOutputGuardAssembly.inferPlans current.stage
  ((Scopes) profiles) ((Readings) profiles) ((Requests) profiles) ((Checks) profiles) reifies

/-- The new domains and each upper guard are produced by their readers.
The lower guard is the canonical call to the generated companion. -/
structure PreparedWithMethod where
  plans : SignatureOutputGuardAssembly.Plans current.stage
    ((Scopes) profiles) ((Readings) profiles) ((Requests) profiles) ((Checks) profiles) reifies
  domainsRead : (DomainPlans) = some plans
  methods : MethodReadings current initial locations requests profiles reader
  methodsRead : readMethods current initial locations requests profiles reader = some methods

def prepareWithMethod : Option (PreparedWithMethod current initial locations requests profiles reader reifies) :=
  match (DomainPlans).attach with
  | none => none
  | some domains =>
    (readMethods current initial locations requests profiles reader).attach.map fun methods =>
      ⟨domains.val, domains.property, methods.val, methods.property⟩

theorem prepareWithMethod_replay (prepared : PreparedWithMethod current initial locations requests profiles reader reifies) :
    prepareWithMethod current initial locations requests profiles reader reifies = some prepared := by
  rcases prepared with ⟨plans, plansRead, methods, methodsRead⟩
  unfold prepareWithMethod
  rw [Option.attach_eq_some _ ⟨plans, plansRead⟩]
  dsimp only
  rw [Option.attach_eq_some _ ⟨methods, methodsRead⟩]
  rfl

theorem prepareWithMethod_iff :
    (prepareWithMethod current initial locations requests profiles reader reifies).isSome ↔
      (DomainPlans).isSome ∧ ∀ position, (reader.read position).isSome := by
  unfold prepareWithMethod
  cases found : (DomainPlans).attach with
  | none =>
    have absent := Option.attach_eq_none_iff.mp found
    simp [absent]
  | some plan =>
    have present := Option.isSome_of_eq_some plan.property
    rw [Option.isSome_map, Option.isSome_attach, readMethods_iff]
    exact ⟨fun methods => ⟨present, methods⟩, And.right⟩

namespace PreparedWithMethod

variable {current initial locations requests profiles reader reifies}
  (prepared : PreparedWithMethod current initial locations requests profiles reader reifies)

def additions : Additions (J := J) current.stage.table (Allocated.table (Token := Token) (withCompanions (Sites profiles))) :=
  SignatureOutputGuardAssembly.additions current.stage
    ((Scopes) profiles) ((Readings) profiles) ((Requests) profiles) ((Checks) profiles) reifies prepared.plans
    (fun position => reader.symbolic position (prepared.methods position))

theorem method_exact (position : BetaSites (Sites profiles)) :
    reader.read position = some (prepared.methods position) :=
  readMethods_exact current initial locations requests profiles reader prepared.methodsRead position

set_option hygiene false in
local notation "Upper" => fun position => reader.symbolic position (prepared.methods position)

abbrev NamedPlans := SignatureOutputGuardAssembly.NamedPlans current.stage
  ((Scopes) profiles) ((Readings) profiles) ((Requests) profiles) ((Checks) profiles) reifies prepared.plans

abbrev OriginalPrefixes (named : prepared.NamedPlans) := ∀ position : Index,
  SignatureOutputGuardAssembly.PointwisePrefix current.stage
    ((Scopes) profiles) ((Readings) profiles) ((Requests) profiles) ((Checks) profiles) reifies prepared.plans (Upper) named
    (Allocated.op (withCompanions (Sites profiles)) (.inl position))

abbrev UpperLicenses (named : prepared.NamedPlans) :=
  let joined := SignatureOutputGuardAssembly.joinedScope current.stage
    ((Scopes) profiles) ((Readings) profiles) ((Requests) profiles) ((Checks) profiles)
    reifies prepared.plans (Upper) named
  ∀ position : BetaSites (Sites profiles),
    (reader.symbolic position (prepared.methods position)).code.Licensed joined.domains C
      (AdaptiveGuards.Writer (joined.domains.context (Allocated.appendedOp (withCompanions (Sites profiles))
        current.stage.compiled.headers (generatedPair (Sites profiles) position).beta)))

/-- Both the carried method licenses and their reflection are computed
in the actual joined scope of the checked append. -/
theorem admits_iff (named : prepared.NamedPlans) :
    (Allocated.request (withCompanions (Sites profiles)) current.stage prepared.additions).admit.isSome ↔
      SignatureOutputGuardAssembly.Licenses current.stage
        ((Scopes) profiles) ((Readings) profiles) ((Requests) profiles) ((Checks) profiles)
        reifies prepared.plans (Upper) named :=
  SignatureOutputGuardAssembly.admit_iff current.stage
    ((Scopes) profiles) ((Readings) profiles) ((Requests) profiles) ((Checks) profiles)
    reifies prepared.plans (Upper) named

theorem admits_of_original (named : prepared.NamedPlans) (original : prepared.OriginalPrefixes named)
    (upper : prepared.UpperLicenses named) :
    (Allocated.request (withCompanions (Sites profiles)) current.stage prepared.additions).admit.isSome :=
  SignatureOutputGuardAssembly.admit_of_original_pointwise current.stage
    ((Scopes) profiles) ((Readings) profiles) ((Requests) profiles) ((Checks) profiles) reifies
    prepared.plans (Upper) named original upper

/-- Field licenses are generated when each reified field is unguarded
or a dependency read directly from an earlier retained slot. -/
abbrev FreeOrEarlier :=
  ∀ (position : Index) prior index value core profile field,
    reifies position prior index value core profile field → field.IsFreeOrEarlier prior

theorem originalPrefixes_of_freeOrEarlier (named : prepared.NamedPlans)
    (supported : FreeOrEarlier (reifies := reifies)) :
    prepared.OriginalPrefixes named := by
  intro position
  exact SignatureOutputGuardAssembly.pointwise_of_freeOrEarlier current.stage
    ((Scopes) profiles) ((Readings) profiles) ((Requests) profiles) ((Checks) profiles) reifies
    prepared.plans (Upper) named position (supported position)

end PreparedWithMethod

abbrev Prepared :=
  PreparedWithMethod current initial locations requests profiles
    (localMethodReader current initial locations requests profiles) reifies

abbrev prepare : Option (Prepared current initial locations requests profiles reifies) :=
  prepareWithMethod current initial locations requests profiles (localMethodReader current initial locations requests profiles) reifies

theorem prepare_replay (prepared : Prepared current initial locations requests profiles reifies) :
    prepare current initial locations requests profiles reifies = some prepared :=
  prepareWithMethod_replay current initial locations requests profiles (localMethodReader current initial locations requests profiles)
    reifies prepared

theorem prepare_iff :
    (prepare current initial locations requests profiles reifies).isSome ↔
      (DomainPlans).isSome ∧ ∀ position, (inferAt current initial locations requests profiles position).isSome :=
  prepareWithMethod_iff current initial locations requests profiles (localMethodReader current initial locations requests profiles) reifies

namespace Prepared

variable {current initial locations requests profiles reifies}
  (prepared : Prepared current initial locations requests profiles reifies)

theorem method_exact (position : BetaSites (Sites profiles)) :
    inferAt current initial locations requests profiles position = some (prepared.methods position) :=
  PreparedWithMethod.method_exact prepared position

abbrev additions := PreparedWithMethod.additions prepared
abbrev NamedPlans := PreparedWithMethod.NamedPlans prepared
abbrev OriginalPrefixes (named : prepared.NamedPlans) := PreparedWithMethod.OriginalPrefixes prepared named

abbrev FreeOrEarlier := PreparedWithMethod.FreeOrEarlier (reifies := reifies)

theorem originalPrefixes_of_freeOrEarlier (named : prepared.NamedPlans)
    (supported : FreeOrEarlier (reifies := reifies)) : prepared.OriginalPrefixes named :=
  PreparedWithMethod.originalPrefixes_of_freeOrEarlier prepared named supported

/-- The emitter derives the upper licenses from the checked local
methods, and obtains the companion's domain licenses from the original
decoded context. -/
theorem admits_of_original (named : prepared.NamedPlans) (original : prepared.OriginalPrefixes named) :
    (Allocated.request (withCompanions (Sites profiles)) current.stage prepared.additions).admit.isSome :=
  PreparedWithMethod.admits_of_original prepared named original (fun position => (prepared.methods position).licensed _ _)

theorem admits_of_freeOrEarlier (named : prepared.NamedPlans)
    (supported : FreeOrEarlier (reifies := reifies)) :
    (Allocated.request (withCompanions (Sites profiles)) current.stage prepared.additions).admit.isSome :=
  prepared.admits_of_original named (prepared.originalPrefixes_of_freeOrEarlier named supported)

end Prepared

variable (provides : ∀ position (located : Reached position),
  (requests position located).ProvidesInputs)

abbrev expandedRuntime :=
  SignatureOutputComputationAppend.companionRuntime
    (runtime current initial locations requests provides profiles) ((Readings) profiles)

variable (reifyFamily : ∀ profiles : Inferred, Reification current initial locations requests profiles)
  (readerFamily : ∀ profiles : Inferred, MethodReader current initial locations requests profiles)

set_option hygiene false in
local notation "Declare" => SignatureCompleteSignature.elaborate
  (fullHostWithOutput registry environment external full supplier output) initial.context initial.locals written

/-- The accepted result records all actual intermediate readings and
the installed rows of the native free construction. -/
structure AcceptedWithMethod where
  telescope : SignatureDeclarationTelescope.Telescope SignatureCompleteSignature.Locals initial.context
  declared : (Declare) = some telescope
  profiles : Inferred
  inferred : inferAll current initial locations requests = some profiles
  prepared : PreparedWithMethod current initial locations requests profiles (readerFamily profiles) (reifyFamily profiles)
  installed : SignatureOutputComputationAppend.Installed
    (expandedRuntime current initial locations requests profiles provides) prepared.additions

namespace AcceptedWithMethod

variable {current initial locations requests provides reifyFamily readerFamily}
  (accepted : AcceptedWithMethod current initial locations requests provides reifyFamily readerFamily)

theorem original_location (position : Index) :
    SignatureOutputDeclarationScope.locateComputation registry environment external full supplier output initial
      (locations position).declaration (locations position).position = some (accepted.profiles position).1.val :=
  (accepted.profiles position).1.property

theorem original_reading (position : Index) :
    accepted.installed.selected (.inl position) = (accepted.profiles position).1.val.2 :=
  (accepted.installed.selected (.inl position)).unique _

end AcceptedWithMethod

/-- Start with the entire written declaration, infer the actual
selected sites, generate their guards and run the native append. -/
def compileWithMethod : Option (AcceptedWithMethod current initial locations requests provides reifyFamily readerFamily) :=
  match (Declare).attach with
  | none => none
  | some declared =>
    match (inferAll current initial locations requests).attach with
    | none => none
    | some inferred =>
      match prepareWithMethod current initial locations requests inferred.val (readerFamily inferred.val) (reifyFamily inferred.val) with
      | none => none
      | some prepared =>
        (SignatureOutputComputationAppend.compile
          (expandedRuntime current initial locations requests inferred.val provides) prepared.additions).map
          (fun installed => ⟨declared.val, declared.property, inferred.val, inferred.property, prepared, installed⟩)

theorem compileWithMethod_replay (accepted : AcceptedWithMethod current initial locations requests provides reifyFamily readerFamily) :
    compileWithMethod current initial locations requests provides reifyFamily readerFamily = some accepted := by
  rcases accepted with ⟨telescope, declared, profiles, inferred, prepared, installed⟩
  unfold compileWithMethod
  rw [Option.attach_eq_some _ ⟨telescope, declared⟩]
  dsimp only
  rw [Option.attach_eq_some _ ⟨profiles, inferred⟩]
  dsimp only
  rw [prepareWithMethod_replay _ _ _ _ _ _ _ prepared]
  dsimp only
  rw [SignatureOutputComputationAppend.compile_replay _ _ installed]
  rfl

theorem compileWithMethod_iff :
    (compileWithMethod current initial locations requests provides reifyFamily readerFamily).isSome ↔
      (Declare).isSome ∧ ∃ profiles : Inferred,
        inferAll current initial locations requests = some profiles ∧
        ∃ prepared : PreparedWithMethod current initial locations requests profiles (readerFamily profiles) (reifyFamily profiles),
          (SignatureOutputComputationAppend.compile
            (expandedRuntime current initial locations requests profiles provides) prepared.additions).isSome := by
  constructor
  · intro found
    let accepted := (compileWithMethod current initial locations requests provides reifyFamily readerFamily).get found
    exact ⟨Option.isSome_of_eq_some accepted.declared, accepted.profiles, accepted.inferred, accepted.prepared,
      Option.isSome_of_eq_some (SignatureOutputComputationAppend.compile_replay _ _ accepted.installed)⟩
  · rintro ⟨declared, profiles, inferred, prepared, admitted⟩
    exact Option.isSome_of_eq_some (compileWithMethod_replay current initial locations requests provides reifyFamily readerFamily
      ⟨(Declare).get declared, (Option.some_get declared).symm, profiles, inferred, prepared, Option.get _ admitted⟩)

/-- If the generated domain and method readings succeed but the
native guard check rejects their table, the written compilation rejects. -/
theorem compileWithMethod_rejects_guard
    {telescope : SignatureDeclarationTelescope.Telescope SignatureCompleteSignature.Locals initial.context}
    (declared : (Declare) = some telescope)
    (profiles : Inferred) (inferred : inferAll current initial locations requests = some profiles)
    (prepared : PreparedWithMethod current initial locations requests profiles (readerFamily profiles) (reifyFamily profiles))
    (rejected : (Allocated.request (withCompanions (Sites profiles)) current.stage prepared.additions).admit = none) :
    compileWithMethod current initial locations requests provides reifyFamily readerFamily = none := by
  unfold compileWithMethod
  rw [Option.attach_eq_some _ ⟨telescope, declared⟩]
  dsimp only
  rw [Option.attach_eq_some _ ⟨profiles, inferred⟩]
  dsimp only
  rw [prepareWithMethod_replay _ _ _ _ _ _ _ prepared]
  dsimp only
  cases installed : SignatureOutputComputationAppend.compile
    (expandedRuntime current initial locations requests profiles provides) prepared.additions with
  | none => rfl
  | some complete =>
    have accepted := (SignatureOutputComputationAppend.compile_iff _ _).mp (Option.isSome_of_eq_some installed)
    have admitted : (Allocated.request (withCompanions (Sites profiles)) current.stage
        prepared.additions).admit.isSome := accepted.1
    rw [rejected] at admitted
    cases admitted

/-- After source inference, native admission uses the original prefix
licenses and the exact substituted guards of the selected methods. -/
theorem compileWithMethod_of_original_prefixes
    {telescope : SignatureDeclarationTelescope.Telescope SignatureCompleteSignature.Locals initial.context}
    (declared : (Declare) = some telescope)
    (profiles : Inferred) (inferred : inferAll current initial locations requests = some profiles)
    (prepared : PreparedWithMethod current initial locations requests profiles (readerFamily profiles) (reifyFamily profiles))
    (named : prepared.NamedPlans) (original : prepared.OriginalPrefixes named)
    (upper : prepared.UpperLicenses named)
    (reflexive : ∀ position code, environment.localCompiler.identity.converts
      (Γ := (Sites profiles position).context) code code) :
    (compileWithMethod current initial locations requests provides reifyFamily readerFamily).isSome := by
  apply (compileWithMethod_iff current initial locations requests provides reifyFamily readerFamily).mpr
  refine ⟨Option.isSome_of_eq_some declared, profiles, inferred, prepared, ?_⟩
  apply (SignatureOutputComputationAppend.compile_iff _ _).mpr
  exact ⟨prepared.admits_of_original named original upper, Option.isSome_of_eq_some
    (SignatureOutputComputationAppend.companionRuntime_replay
      (runtime current initial locations requests provides profiles) ((Readings) profiles) reflexive (fun _ _ => rfl))⟩

set_option hygiene false in
local notation "LocalReaders" => fun profiles => localMethodReader current initial locations requests profiles

abbrev Accepted :=
  AcceptedWithMethod current initial locations requests provides reifyFamily (LocalReaders)

abbrev compile : Option (Accepted current initial locations requests provides reifyFamily) :=
  compileWithMethod current initial locations requests provides reifyFamily (LocalReaders)

namespace Accepted

variable {current initial locations requests provides reifyFamily}
  (accepted : Accepted current initial locations requests provides reifyFamily)

theorem original_location (position : Index) :
    SignatureOutputDeclarationScope.locateComputation registry environment external full supplier output initial
      (locations position).declaration (locations position).position = some (accepted.profiles position).1.val :=
  AcceptedWithMethod.original_location accepted position

theorem original_reading (position : Index) :
    accepted.installed.selected (.inl position) = (accepted.profiles position).1.val.2 :=
  AcceptedWithMethod.original_reading accepted position

end Accepted

theorem compile_replay (accepted : Accepted current initial locations requests provides reifyFamily) :
    compile current initial locations requests provides reifyFamily = some accepted :=
  compileWithMethod_replay current initial locations requests provides reifyFamily (LocalReaders) accepted

theorem compile_iff :
    (compile current initial locations requests provides reifyFamily).isSome ↔
      (Declare).isSome ∧ ∃ profiles : Inferred,
        inferAll current initial locations requests = some profiles ∧
        ∃ prepared : Prepared current initial locations requests profiles (reifyFamily profiles),
          (SignatureOutputComputationAppend.compile
            (expandedRuntime current initial locations requests profiles provides) prepared.additions).isSome :=
  compileWithMethod_iff current initial locations requests provides reifyFamily (LocalReaders)

/-- A checked declaration and inferred sites need only the original
pointwise prefix licenses. The generated methods license themselves,
the companion uses the original prefix, and reflexivity supplies the
companion reading with the same opened motive. -/
theorem compile_of_original_prefixes {telescope : SignatureDeclarationTelescope.Telescope
    SignatureCompleteSignature.Locals initial.context} (declared : (Declare) = some telescope)
    (profiles : Inferred) (inferred : inferAll current initial locations requests = some profiles)
    (prepared : Prepared current initial locations requests profiles (reifyFamily profiles))
    (named : prepared.NamedPlans) (original : prepared.OriginalPrefixes named)
    (reflexive : ∀ position code, environment.localCompiler.identity.converts
      (Γ := (Sites profiles position).context) code code) :
    (compile current initial locations requests provides reifyFamily).isSome :=
  compileWithMethod_of_original_prefixes current initial locations requests provides reifyFamily (LocalReaders)
    declared profiles inferred prepared named original (fun position => (prepared.methods position).licensed _ _) reflexive

section InheritedMethods

open SignatureOutputInheritedMethodReader (Printing Policy Read)

variable (printing : Printing current.stage) (registryExact : registry = printing.registry current.stage)


def localOrInheritedReader :=
  (localMethodReader current initial locations requests profiles).orElse
    (inheritedMethodReader current initial locations requests profiles printing registryExact)


/-- Keep the original method when its direct reader succeeds. Otherwise
compile the actual tree of inherited constructor operands. -/
def inheritedReaders :=
  (localOrInheritedReader current initial locations requests profiles printing registryExact).orElse
    (nestedMethodReader current initial locations requests profiles printing registryExact)

set_option hygiene false in
local notation "Readers" => fun profiles => inheritedReaders current initial locations requests profiles printing registryExact

abbrev AcceptedWithInheritedMethods :=
  AcceptedWithMethod current initial locations requests provides reifyFamily (Readers)

/-- Compile actual declarations using both local methods and inherited
constructor calls. The latter's guards are checked in the joined table
after substituting the recursively compiled actual operands. -/
abbrev compileWithInheritedMethods : Option
    (AcceptedWithInheritedMethods current initial locations requests provides reifyFamily printing registryExact) :=
  compileWithMethod current initial locations requests provides reifyFamily (Readers)

theorem compileWithInheritedMethods_replay
    (accepted : AcceptedWithInheritedMethods current initial locations requests provides reifyFamily printing registryExact) :
    compileWithInheritedMethods current initial locations requests provides reifyFamily printing registryExact = some accepted :=
  compileWithMethod_replay current initial locations requests provides reifyFamily (Readers) accepted

def basedReaders :=
  (inheritedReaders current initial locations requests profiles printing registryExact).orElse
    (basedMethodReader current initial locations requests profiles printing registryExact)

set_option hygiene false in
local notation "BasedReaders" => fun profiles => basedReaders current initial locations requests profiles printing registryExact

abbrev AcceptedWithBasedMethods :=
  AcceptedWithMethod current initial locations requests provides reifyFamily (BasedReaders)

/-- Use the shared declaration compiler for inherited symbols and for
generated calls to selected, directly nested based computations. -/
abbrev compileWithBasedMethods : Option
    (AcceptedWithBasedMethods current initial locations requests provides reifyFamily printing registryExact) :=
  compileWithMethod current initial locations requests provides reifyFamily (BasedReaders)

theorem compileWithBasedMethods_replay
    (accepted : AcceptedWithBasedMethods current initial locations requests provides reifyFamily printing registryExact) :
    compileWithBasedMethods current initial locations requests provides reifyFamily printing registryExact = some accepted :=
  compileWithMethod_replay current initial locations requests provides reifyFamily (BasedReaders) accepted

end InheritedMethods

end Declaration

end
end NatCubical.Glue.Sections.SignatureOutputGeneratedGuardDriver
