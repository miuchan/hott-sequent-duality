import CubicalSignatureBasedSourceRecheck

namespace NatCubical.Glue.Sections.SignatureNativeOccurrenceChecks

open PrincipalMatching PrincipalMatching.DecodedConstructors
open LedgerIteration
open SignatureIdentityCompiler SignatureSurface SignatureBasedJReplay
open SignatureBasedInputCharts (InputChartReindex)
open SignatureBasedSourceRecheck (TargetRecheck recheckBeta recheckJ recheckReflexive)
open SignatureComputationScopes (State)
open SignatureGeneratedComputations (Occurrence ReadingWithOutput CompanionWithOutput)
open SignatureLexicalTypeClosure (Value)

universe m u

noncomputable section

section Kernel

variable {Γ : Context.{u}} {binder : Binder Γ}

/-- The native kernel succeeds exactly when the actual endpoint and
proof satisfy the host's member or code conversion premises. -/
theorem kernel_accepts_iff (host : Host.{u}) (start : Synthesized Γ)
    (formed : Binding.fromPoint start = some binder) (motive : MotiveJudgement binder)
    (body : Expr motive.code) (method : Expr motive.method) (reached proof : Synthesized Γ) :
    (kernelCheck host start formed motive body method reached proof).isSome ↔
      Binding.IdentityPremises host start reached proof := by
  rw [← Binding.eliminate_succeeds host start binder formed motive body method reached proof,
    ← kernel_check_exact, ← Option.isSome_iff_exists, Option.isSome_map]

section Member

variable {point : Synthesized Γ} {type : Map Γ russellUniverse.{u}}
  {start : MemberAt type} (formed : Binding.fromPoint point = some binder)
  (atStart : point = .member type start)
  (endpoint : MemberAt type) (proof : MemberAt (Binding.memberMeaning start endpoint).code)

/-- The converted member path supplies both arguments to the motive
in the actual binder selected by the starting point. -/
def memberArguments : Arguments binder := by
  subst point
  have selected : Binder.members type start.term.name start.atParameter = binder := Option.some.inj formed
  subst binder
  let meaning := Binding.memberMeaning start endpoint
  let converted := cast (congrArg SectionAt meaning.code_decodes) proof
  exact meaning.arguments converted.term.name converted.atParameter

variable (host : Host.{u}) {endCode proofCode : Map Γ russellUniverse.{u}}
  (writtenEnd : MemberAt endCode) (writtenProof : MemberAt proofCode)
  (endRead : host.member writtenEnd = some endpoint)
  (proofRead : host.member writtenProof = some proof)

include endRead proofRead in
theorem member_conversions :
    Binding.IdentityPremises host (.member type start) (.member endCode writtenEnd) (.member proofCode writtenProof) := by
  obtain ⟨fits, same⟩ := (host.member_eq_some writtenEnd endpoint).mp endRead
  change Binding.MemberPremises host start (.member endCode writtenEnd) (.member proofCode writtenProof)
  exact ⟨fits, same ▸ (host.member_exists writtenProof).mp ⟨proof, proofRead⟩⟩

include endRead proofRead in
/-- When the converted readings are known, the actual checked kernel
uses exactly the path chart they determine. -/
theorem kernel_member_selected (motive : MotiveJudgement binder)
    (body : Expr motive.code) (method : Expr motive.method) {kernel : KernelResult motive}
    (read : kernelCheck host point formed motive body method (.member endCode writtenEnd) (.member proofCode writtenProof) =
      some kernel) :
    kernel.arguments = memberArguments formed atStart endpoint proof := by
  subst point
  have selected : Binder.members type start.term.name start.atParameter = binder := Option.some.inj formed
  subst binder
  exact kernel_member_arguments host start motive body method writtenEnd writtenProof endpoint endRead proof proofRead read

end Member

end Kernel

variable {J : SortCategory.{m,m}} {signature : InterleavedSignature J}
  {registry : HeadResolution.Registry signature}
  {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains rows}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget rows (domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier registry environment Value}
  {output : SignatureCompleteTerms.OutputReader environment Value}

set_option hygiene false in
local notation "HostAt" => environment.localCompiler.identity
set_option hygiene false in
local notation "Adapter" => SignatureCompleteSignature.termAdapter HostAt external
set_option hygiene false in
local notation "Inputs" => InputsWithOutput registry environment external full supplier Adapter output
set_option hygiene false in
local notation "ReadAt" => ReadingWithOutput environment external full supplier Adapter output
set_option hygiene false in
local notation "CheckCore" => coreReadWithOutput registry environment external full supplier Adapter output
set_option hygiene false in
local notation "JAt" => CheckedJWithOutput registry environment external full supplier Adapter output
set_option hygiene false in
local notation "BetaAt" => CheckedBetaWithOutput registry environment external full supplier Adapter output

variable {before after : State.{u} Value}
  {point motive method endpoint proof : SignatureCompleteTerms.Raw registry}

section SelectedKernel

variable (target : Inputs after.context after.locals point motive method)
  (reached proofValue : Synthesized after.context)

set_option hygiene false in
local notation "CheckKernel" => kernelCheck HostAt target.start target.binderRead
  target.motiveJudgement target.bodyExpr target.methodExpr reached proofValue

/-- Read the kernel by its actual option, from a proof of the local
conversion premises. -/
def checkedKernel (conversions : Binding.IdentityPremises HostAt target.start reached proofValue) :
    KernelResult target.motiveJudgement :=
  (CheckKernel).get ((kernel_accepts_iff HostAt target.start target.binderRead target.motiveJudgement
    target.bodyExpr target.methodExpr reached proofValue).mpr conversions)

theorem checkedKernel_exact (conversions : Binding.IdentityPremises HostAt target.start reached proofValue) :
    CheckKernel = some (checkedKernel target reached proofValue conversions) :=
  (Option.some_get _).symm

end SelectedKernel

/-- The independently read target inputs come with their native
binder, motive and method chart comparison. -/
structure RecheckInputs (change : Map after.context before.context)
    (original : Inputs before.context before.locals point motive method) where
  target : Inputs after.context after.locals point motive method
  charts : InputChartReindex change original target

/-- The endpoint and proof are actual local reads. Their host
conversion premises ensure that the kernel option can be selected. -/
structure JChecks (change : Map after.context before.context) {value : Value before.context}
    (original : JAt before.locals point motive method endpoint proof value)
    (inputs : RecheckInputs change original.inputs) where
  reached : Synthesized after.context
  proofValue : Synthesized after.context
  reachedRead : CheckCore after.context after.locals endpoint = some reached
  proofRead : CheckCore after.context after.locals proof = some proofValue
  conversions : Binding.IdentityPremises HostAt inputs.target.start reached proofValue
  argumentSquare :
    (checkedKernel inputs.target reached proofValue conversions).arguments.identity.thenMap inputs.charts.base.basedMap =
      change.thenMap original.kernel.arguments.identity

namespace JChecks

/-- For member J the required argument square can be given directly
on the two converted readings, before selecting the target kernel. -/
def ofMember (change : Map after.context before.context) {value : Value before.context}
    (original : JAt before.locals point motive method endpoint proof value)
    (inputs : RecheckInputs change original.inputs)
    {type endCode proofCode : Map after.context russellUniverse.{u}} (start : MemberAt type)
    (atStart : inputs.target.start = .member type start)
    (writtenEnd : MemberAt endCode) (writtenProof : MemberAt proofCode)
    (reachedRead : CheckCore after.context after.locals endpoint = some (.member endCode writtenEnd))
    (proofRead : CheckCore after.context after.locals proof = some (.member proofCode writtenProof))
    (convertedEnd : MemberAt type) (convertedProof : MemberAt (Binding.memberMeaning start convertedEnd).code)
    (selectedEnd : (HostAt).member writtenEnd = some convertedEnd)
    (selectedProof : (HostAt).member writtenProof = some convertedProof)
    (square : (memberArguments inputs.target.binderRead atStart convertedEnd convertedProof).identity.thenMap
      inputs.charts.base.basedMap = change.thenMap original.kernel.arguments.identity) :
    JChecks change original inputs := by
  have conversions : Binding.IdentityPremises HostAt inputs.target.start
      (.member endCode writtenEnd) (.member proofCode writtenProof) :=
    atStart.symm ▸ member_conversions convertedEnd convertedProof HostAt writtenEnd writtenProof selectedEnd selectedProof
  refine ⟨_, _, reachedRead, proofRead, conversions, ?_⟩
  have selected := kernel_member_selected inputs.target.binderRead atStart convertedEnd convertedProof HostAt
    writtenEnd writtenProof selectedEnd selectedProof inputs.target.motiveJudgement inputs.target.bodyExpr inputs.target.methodExpr
    (checkedKernel_exact inputs.target (.member endCode writtenEnd) (.member proofCode writtenProof) conversions)
  rw [selected]
  exact square

end JChecks

/-- Local data at one selected native occurrence. Every constructor
supplies enough evidence to re-run the actual target checker. -/
inductive NativeChecks (change : Map after.context before.context) :
    ∀ {occurrence : Occurrence registry}, ReadAt before.locals occurrence → Type (max m (u+2)) where
  | computation {point motive method : SignatureCompleteTerms.Raw registry} {value : Value before.context}
      (original : BetaAt before.locals point motive method value)
      (inputs : RecheckInputs change original.inputs) :
      NativeChecks change (.computation original)
  | elimination {point motive method endpoint proof : SignatureCompleteTerms.Raw registry} {value : Value before.context}
      (original : JAt before.locals point motive method endpoint proof value)
      (inputs : RecheckInputs change original.inputs)
      (checks : JChecks change original inputs) :
      NativeChecks change (.elimination original)
  | reflexive {point motive method : SignatureCompleteTerms.Raw registry} {value : Value before.context}
      (original : JAt before.locals point motive method point (.refl point) value)
      (inputs : RecheckInputs change original.inputs)
      (reflexivity : ∀ code : Map after.context russellUniverse.{u}, (HostAt).converts code code) :
      NativeChecks change (.elimination original)

namespace NativeChecks

variable {change : Map after.context before.context} {occurrence : Occurrence registry}
  {original : ReadAt before.locals occurrence}

def recheck (native : NativeChecks change original) : TargetRecheck change original := by
  cases native with
  | computation old inputs => exact recheckBeta change old inputs.target inputs.charts
  | elimination old inputs checks =>
    exact recheckJ change old inputs.target inputs.charts checks.reachedRead checks.proofRead
      (checkedKernel inputs.target checks.reached checks.proofValue checks.conversions)
      (checkedKernel_exact inputs.target checks.reached checks.proofValue checks.conversions) checks.argumentSquare
  | reflexive old inputs reflexivity => exact recheckReflexive change old inputs.target inputs.charts reflexivity

/-- The generated companion has the same old opened inputs as the
beta occurrence used to synthesize it. -/
def companion {value : Value before.context} (original : BetaAt before.locals point motive method value)
    (chosen : CompanionWithOutput original) (inputs : RecheckInputs change original.inputs)
    (reflexivity : ∀ code : Map after.context russellUniverse.{u}, (HostAt).converts code code) :
    NativeChecks change chosen.reading :=
  .reflexive chosen.checked ⟨inputs.target, chosen.sameInputs.symm ▸ inputs.charts⟩ reflexivity

end NativeChecks

end
end NatCubical.Glue.Sections.SignatureNativeOccurrenceChecks
