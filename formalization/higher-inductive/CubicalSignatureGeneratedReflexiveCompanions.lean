import CubicalSignatureGeneratedComputations

namespace NatCubical.Glue.Sections.SignatureGeneratedReflexiveCompanions

open PrincipalMatching PrincipalMatching.DecodedConstructors
open PrincipalMatching.DecodedConstructors.ProfileCompiler
open SignatureIdentityCompiler SignatureSurface
open SignatureBasedJReplay
open SignatureGeneratedComputations (Occurrence Site Parameters)
open DeclarativeRaw.Named (Names)

universe m u

variable {J : SortCategory.{m,m}} {signature : InterleavedSignature J}
  {registry : HeadResolution.Registry signature}

set_option hygiene false in
local notation "LexRaw" => SignatureCompleteTerms.Raw registry

/-- The lower endpoint of the propositional computation compares its
method with exactly this reflexive occurrence of the eliminator. -/
def companion (point motive method : LexRaw) : Occurrence registry :=
  .j point motive method point (.refl point)

section Sites

variable {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj}

/-- For a written beta occurrence, keep its entire site and infer the
companion profile by taking the eliminator occurrence at the same site. -/
def companionSite (site : Site (VarLabel := VarLabel) sorts registry)
    {point motive method : LexRaw} (_beta : site.source = .jBeta point motive method) :
    Site (VarLabel := VarLabel) sorts registry :=
  {site with source := companion point motive method}

/-- Recognize beta sites and synthesize their companion without an
independently supplied eliminator occurrence. -/
def companionOf (site : Site (VarLabel := VarLabel) sorts registry) :
    Option (Site (VarLabel := VarLabel) sorts registry) :=
  match site.source with
  | .j .. => none
  | .jBeta point motive method => some {site with source := companion point motive method}

theorem companionOf_exact (site : Site (VarLabel := VarLabel) sorts registry)
    {point motive method : LexRaw} (beta : site.source = .jBeta point motive method) :
    companionOf site = some (companionSite site beta) := by
  unfold companionOf
  rw [beta]
  rfl

theorem companionSite_degree (site : Site (VarLabel := VarLabel) sorts registry)
    {point motive method : LexRaw} (beta : site.source = .jBeta point motive method) :
    (companionSite site beta).degree = site.degree - 1 := by
  change site.parameter.1 = site.source.degree site.parameter.1 - 1
  rw [beta, Occurrence.degree]
  exact (Nat.add_sub_cancel _ _).symm

theorem companionSite_head (site : Site (VarLabel := VarLabel) sorts registry)
    {point motive method : LexRaw} (beta : site.source = .jBeta point motive method) :
    let lower := companionSite site beta
    let original := (site.header (Token := Token)).telescope.head (site.branch (Token := Token))
    (lower.header (Token := Token)).telescope.head (lower.branch (Token := Token)) =
      ⟨original.inputs, original.sort, original.cube - 1⟩ := by
  dsimp only
  rw [Parameters.head_exact, Parameters.head_exact, companionSite_degree]
  rfl

end Sites

section Kernel

variable {Γ : Context.{u}} {binder : Binder Γ}

private theorem member_self (host : Host.{u}) {type : Map Γ russellUniverse.{u}}
    (reflexive : host.converts type type) (member : MemberAt type) :
    host.member (expected := type) member = some member :=
  (host.member_eq_some member member).mpr ⟨reflexive, rfl⟩

/-- Synthesize the reflected proof and check both conversions required
by the real eliminator. Success on codes and members uses only
reflexivity of the host's ordinary judgement. -/
theorem kernel_reflexive_exists (host : Host.{u})
    (reflexive : ∀ code : Map Γ russellUniverse.{u}, host.converts code code)
    (point : Synthesized Γ) (formed : Binding.fromPoint point = some binder)
    (motive : MotiveJudgement binder) (body : Expr motive.code) (method : Expr motive.method) :
    ∃ (proof : Synthesized Γ) (result : KernelResult motive),
      Binding.reflectReflexivity point = some proof ∧
      kernelCheck host point formed motive body method point proof = some result ∧
      result.arguments = Arguments.reflexivity binder := by
  suffices found : ∃ (proof : Synthesized Γ) (output : Synthesized Γ), Binding.reflectReflexivity point = some proof ∧
      Binding.eliminate host point binder formed motive body method point proof = some output by
    obtain ⟨proof, output, reflected, accepted⟩ := found
    rw [← kernel_check_exact] at accepted
    obtain ⟨result, checked, _⟩ := Option.map_eq_some_iff.mp accepted
    exact ⟨proof, result, reflected, checked,
      kernel_reflexivity host point formed motive body method reflected checked⟩
  cases point with
  | code start =>
    have chosen : Binder.codes start.name = binder := Option.some.inj formed
    subst binder
    let proof : Synthesized Γ := .codePath (CodeIdentity.reflexive start.name)
      ⟨Term.named (CodeIdentity.refl start.name), fun _ => rfl⟩
    obtain ⟨conversion, checked⟩ := (host.conversion_exists start.name start.name).mpr (reflexive start.name)
    refine ⟨proof, ?output, rfl, ?accepted⟩
    case accepted =>
      change Binding.applyCode host start motive body method (.code start) proof = some _
      simp only [proof, Binding.applyCode, CodeIdentity.reflexive, checked, Option.bind_eq_bind,
        Option.bind_some, Option.pure_def]
      rfl
  | member type start =>
    have chosen : Binder.members type start.term.name start.atParameter = binder := Option.some.inj formed
    subst binder
    let meaning := MemberIdentity.reflexive type start.term.name start.atParameter
    let written : MemberAt meaning.code :=
      cast (congrArg SectionAt meaning.code_decodes.symm)
        ⟨Term.named (MemberIdentity.refl type start.term.name start.atParameter), fun _ => rfl⟩
    refine ⟨.member meaning.code written, ?memberOutput, rfl, ?memberAccepted⟩
    case memberAccepted =>
      change Binding.applyMember host start motive body method (.member type start) (.member meaning.code written) = some _
      have endRead := member_self host (reflexive type) start
      have proofRead : host.member (expected := (Binding.memberMeaning start start).code) written = some written :=
        member_self host (reflexive meaning.code) written
      simp only [Binding.applyMember, endRead, proofRead, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      rfl
  | codePath _ _ => cases formed

end Kernel

section Source

variable {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  {records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  (environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains records)
  (external : SignatureExternalProducts.Host.{u})
  (full : LedgerIteration.FullTarget records (domains.templates C))
  {Value : Context.{u} → Type (u+2)} (supplier : SignatureCompleteTerms.Supplier registry environment Value)
  (adapter : SignatureCompleteTerms.Adapter Value)
  {Γ : Context.{u}} {locals : List (Value Γ)} {point motive method : LexRaw} {output : Value Γ}

set_option hygiene false in
local notation "Check" => SignatureCompleteTerms.elaborate registry environment external full supplier adapter

set_option hygiene false in
local notation "Read" => coreRead registry environment external full supplier adapter

set_option hygiene false in
local notation "host" => environment.localCompiler.identity

private theorem read_refl {point : LexRaw} {start : Synthesized Γ}
    (reflects : ∀ core : Synthesized Γ, adapter.eraseCore (adapter.reflect core) = some core)
    (found : Read Γ locals point = some start) :
    Read Γ locals (.refl point) = Binding.reflectReflexivity start := by
  unfold coreRead coreReadWithOutput
  rw [SignatureCompleteTerms.elaborateWithOutput]
  change ((Read Γ locals point).bind fun core => (Binding.reflectReflexivity core).map adapter.reflect).bind
    adapter.eraseCore = _
  rw [found]
  cases reflected : Binding.reflectReflexivity start <;>
    simp only [Option.bind_some, Option.bind_none, reflected, Option.map_none, Option.map_some, reflects]

/-- The synthesized companion reads the same point, motive and method
as the accepted beta occurrence. Its arguments are the canonical
reflexive substitution, while its result is obtained by elimination. -/
structure Companion (beta : CheckedBeta registry environment external full supplier adapter locals point motive method output) where
  result : Value Γ
  checked : CheckedJ registry environment external full supplier adapter locals point motive method point (.refl point) result
  sameInputs : checked.inputs = beta.inputs
  canonical : checked.kernel.arguments = Arguments.reflexivity checked.inputs.binder

namespace Companion

variable {environment external full supplier adapter}
  (beta : CheckedBeta registry environment external full supplier adapter locals point motive method output)

/-- Every accepted lexical beta occurrence has an accepted reflexive
companion. No additional reading of the method or motive is assumed. -/
theorem available (reflexive : ∀ code : Map Γ russellUniverse.{u}, (host).converts code code)
    (reflects : ∀ core : Synthesized Γ, adapter.eraseCore (adapter.reflect core) = some core) :
    Nonempty (Companion environment external full supplier adapter beta) := by
  let inputs := beta.inputs
  obtain ⟨proof, result, reflected, checked, canonical⟩ :=
    kernel_reflexive_exists host reflexive inputs.start inputs.binderRead inputs.motiveJudgement inputs.bodyExpr inputs.methodExpr
  have proofRead : Read Γ locals (.refl point) = some proof :=
    (read_refl environment external full supplier adapter reflects inputs.pointRead).trans reflected
  let output := adapter.reflect result.output
  let lexical : CheckedJ registry environment external full supplier adapter locals point motive method point (.refl point) output :=
    ⟨inputs, inputs.start, inputs.pointRead, proof, proofRead, result, checked, rfl⟩
  exact ⟨⟨output, lexical, rfl, canonical⟩⟩

theorem checked_exact (accepted : Companion environment external full supplier adapter beta) :
    Check Γ locals (companion point motive method).raw = some accepted.result :=
  (j_exact registry environment external full supplier adapter).mpr ⟨accepted.checked⟩

/-- Both faces of the actual propositional computation compare with
the synthesized dependent elimination and the checked method. -/
theorem faces (accepted : Companion environment external full supplier adapter beta)
    (reflects : ∀ core : Synthesized Γ, adapter.eraseCore (adapter.reflect core) = some core) :
    HEq (beta.line.endpoint false) accepted.checked.kernel.expression.compile.code.execute ∧
      beta.line.endpoint true = beta.inputs.motiveJudgement.method :=
  beta.compares_checked_j accepted.checked reflects

end Companion

/-- This implication starts with the user's actual successful lexical
check and runs the generated companion with the identical local context. -/
theorem companion_check_succeeds
    (reflexive : ∀ code : Map Γ russellUniverse.{u}, (host).converts code code)
    (reflects : ∀ core : Synthesized Γ, adapter.eraseCore (adapter.reflect core) = some core)
    (found : Check Γ locals (.jBeta point motive method) = some output) :
    ∃ (beta : CheckedBeta registry environment external full supplier adapter locals point motive method output)
      (accepted : Companion environment external full supplier adapter beta),
      Check Γ locals (companion point motive method).raw = some accepted.result := by
  obtain ⟨beta⟩ := (jBeta_exact registry environment external full supplier adapter).mp found
  obtain ⟨accepted⟩ := Companion.available beta reflexive reflects
  exact ⟨beta, accepted, accepted.checked_exact beta⟩

/-- With the actual full lexical adapter, a successful beta check
already supplies a successfully checked companion. -/
theorem fullHost_companion_succeeds
    (frontend : SignatureCompleteTerms.Supplier registry environment SignatureLexicalTypeClosure.Value)
    {lexical : SignatureCompleteSignature.Locals Γ} {result : SignatureLexicalTypeClosure.Value Γ}
    (reflexive : ∀ code : Map Γ russellUniverse.{u}, (host).converts code code)
    (found : (SignatureCompleteSignature.fullHost registry environment external full frontend).term Γ lexical
        (.jBeta point motive method) = some result) :
    ∃ value, (SignatureCompleteSignature.fullHost registry environment external full frontend).term Γ lexical
      (companion point motive method).raw = some value := by
  let concrete := SignatureCompleteSignature.termAdapter (host) external
  have reflects (core : Synthesized Γ) : concrete.eraseCore (concrete.reflect core) = some core := rfl
  obtain ⟨_, accepted, exactRead⟩ :=
    companion_check_succeeds environment external full frontend concrete reflexive reflects found
  exact ⟨accepted.result, exactRead⟩

end Source

end NatCubical.Glue.Sections.SignatureGeneratedReflexiveCompanions
