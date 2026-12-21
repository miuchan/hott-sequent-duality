import CubicalSignatureCompleteTerms
import CubicalConstructorIdentityIntegration

namespace NatCubical.Glue.Sections.SignatureBasedJReplay

open SignatureIdentityCompiler SignatureSurface ConstructorIdentityIntegration
open BasedIdentity
open PrincipalMatching PrincipalMatching.DecodedConstructors
open BoundSides (CubeSub)

universe u m

section Kernel

variable {Γ : Context.{u}} {binder : Binder Γ}

/-- The exact argument substitution and typed program used by the
    kernel eliminator. -/
structure KernelResult (motive : MotiveJudgement binder) where
  arguments : Arguments binder
  expression : Expr (motive.elimination arguments)

namespace KernelResult

variable {motive : MotiveJudgement binder} (result : KernelResult motive)

def sectionAt : SectionAt (motive.family.reindex result.arguments.identity) :=
  ⟨Term.named (Expr.execute_eliminate_section motive result.arguments result.expression), fun parameter =>
    (motive.family.family.reindexLift result.arguments.identity).lift_parameter parameter
      (result.expression.compile.code.execute.apply parameter)
      (Expr.execute_eliminate_at motive result.arguments result.expression parameter)⟩

def output : Synthesized Γ :=
  .member (motive.atArguments result.arguments.identity)
    (cast (congrArg SectionAt (Expr.result_type motive result.arguments)) result.sectionAt)

theorem section_projects (parameter : Γ.At d) :
    (motive.family.family.reindexFamilyMap result.arguments.identity).value.apply
        (result.sectionAt.term.name.apply parameter) = result.expression.compile.code.execute.apply parameter :=
  (motive.family.family.reindexLift result.arguments.identity).lift_value parameter _
    (Expr.execute_eliminate_at motive result.arguments result.expression parameter)

theorem reindexed_section {Δ : Context.{u}} {change : Map Δ Γ} (entries : Expr change) (parameter : Δ.At d) :
    let argument := result.arguments.identity.apply (change.apply parameter)
    let lifted := liftArgument change parameter argument (result.arguments.parameter_at (change.apply parameter))
    (motive.decoded.motive.reindexMap change).values.value.apply
        ((motive.decoded.motive.reindex change).eliminate lifted) =
      (Expr.substitute result.expression entries).compile.code.execute.apply parameter :=
  execute_eliminate_substituted motive result.arguments result.expression entries parameter

theorem reindexed_type {Δ : Context.{u}} (change : Map Δ Γ) :
    (motive.family.reindex result.arguments.identity).reindex change =
      Russell.decodeFibrant (change.thenMap (motive.atArguments result.arguments.identity)) :=
  resultType_substituted motive result.arguments change

theorem reindexed_restriction {Δ : Context.{u}} {change : Map Δ Γ} (entries : Expr change)
    (parameter : Δ.At d) (sub : CubeSub d e) :
    let argument := result.arguments.identity.apply (change.apply parameter)
    let lifted := liftArgument change parameter argument (result.arguments.parameter_at (change.apply parameter))
    let newMotive := motive.decoded.motive.reindex change
    (motive.decoded.motive.reindexMap change).values.value.apply (newMotive.total.restrict (newMotive.eliminate lifted) sub) =
      motive.family.family.total.restrict ((Expr.substitute result.expression entries).compile.code.execute.apply parameter) sub := by
  dsimp only
  exact ((motive.decoded.motive.reindexMap change).values.value.natural _ sub).symm.trans
    (congrArg (fun cube => motive.family.family.total.restrict cube sub) (result.reindexed_section entries parameter))

end KernelResult

private def memberKernel (host : Host.{u}) {type : Map Γ russellUniverse.{u}} (start : MemberAt type)
    (motive : MotiveJudgement (.members type start.term.name start.atParameter))
    (body : Expr motive.code) (method : Expr motive.method) (endpoint proof : Synthesized Γ) :
    Option (KernelResult motive) := do
  let .member _ endpoint := endpoint | none
  let endpoint : MemberAt type ← host.member endpoint
  let identity := Binding.memberMeaning start endpoint
  let .member _ proof := proof | none
  let proof : MemberAt identity.code ← host.member proof
  let decoded : SectionAt identity.family := cast (congrArg SectionAt identity.code_decodes) proof
  let arguments := identity.arguments decoded.term.name decoded.atParameter
  let expression := Expr.memberJ identity motive decoded.atParameter body method endpoint.term.expr decoded.term.expr
  return ⟨arguments, expression⟩

private theorem same_code_identity {first next : CodeIdentity Γ}
    (lower : first.first = next.first) (upper : first.next = next.next) : first = next := by
  cases first
  cases next
  cases lower
  cases upper
  rfl

private def codeKernel (host : Host.{u}) (start : Term Γ russellUniverse.{u})
    (motive : MotiveJudgement (.codes start.name))
    (body : Expr motive.code) (method : Expr motive.method) (endpoint proof : Synthesized Γ) :
    Option (KernelResult motive) := do
  let .code endpoint := endpoint | none
  let .codePath written proof := proof | none
  let meaning : CodeIdentity Γ := ⟨start.name, endpoint.name⟩
  let lower ← host.conversion written.first meaning.first
  let upper ← host.conversion written.next meaning.next
  let checked : LargePathAt meaning := (same_code_identity lower.equal upper.equal) ▸ proof
  let arguments := meaning.arguments checked.term.name checked.atParameter
  let expression := Expr.codeJ meaning motive checked.atParameter body method (.named meaning.endpoint) checked.term.expr
  return ⟨arguments, expression⟩

/-- The kernel reader exposes the dependent argument substitution
    before erasing it to the ordinary synthesized value. -/
def kernelCheck (host : Host.{u}) (point : Synthesized Γ)
    (formed : Binding.fromPoint point = some binder) (motive : MotiveJudgement binder)
    (body : Expr motive.code) (method : Expr motive.method) (endpoint proof : Synthesized Γ) :
    Option (KernelResult motive) :=
  match point with
  | .code start => by
    have same : Binder.codes start.name = binder := Option.some.inj formed
    subst binder
    exact codeKernel host start motive body method endpoint proof
  | .member type start => by
    have same : Binder.members type start.term.name start.atParameter = binder := Option.some.inj formed
    subst binder
    exact memberKernel host start motive body method endpoint proof
  | .codePath _ _ => by cases formed

private theorem member_kernel_exact (host : Host.{u}) {type : Map Γ russellUniverse.{u}} (start : MemberAt type)
    (motive : MotiveJudgement (.members type start.term.name start.atParameter))
    (body : Expr motive.code) (method : Expr motive.method) (endpoint proof : Synthesized Γ) :
    (memberKernel host start motive body method endpoint proof).map KernelResult.output =
      Binding.applyMember host start motive body method endpoint proof := by
  cases endpoint with
  | code _ => rfl
  | codePath _ _ => rfl
  | member _ endpoint =>
    cases endAt : host.member (expected := type) endpoint with
    | none => simp only [memberKernel, Binding.applyMember, endAt, Option.bind_eq_bind, Option.bind_none, Option.map_none]
    | some reached =>
      cases proof with
      | code _ => simp only [memberKernel, Binding.applyMember, endAt, Option.bind_eq_bind, Option.bind_some, Option.map_none]
      | codePath _ _ => simp only [memberKernel, Binding.applyMember, endAt, Option.bind_eq_bind, Option.bind_some, Option.map_none]
      | member _ path =>
        cases proofAt : host.member (expected := (Binding.memberMeaning start reached).code) path <;>
          simp only [memberKernel, Binding.applyMember, endAt, proofAt, Option.bind_eq_bind, Option.bind_some,
            Option.bind_none, Option.map_none, Option.pure_def, Option.map_some] <;> rfl

/-- The member kernel uses precisely the endpoint and proof selected
by the two host conversions. The checked small path determines the
whole simultaneous substitution for the motive. -/
theorem kernel_member_arguments (host : Host.{u}) {type : Map Γ russellUniverse.{u}} (start : MemberAt type)
    (motive : MotiveJudgement (.members type start.term.name start.atParameter))
    (body : Expr motive.code) (method : Expr motive.method)
    {endCode proofCode : Map Γ russellUniverse.{u}} (endpoint : MemberAt endCode) (proof : MemberAt proofCode)
    (endPoint : MemberAt type) (endRead : host.member endpoint = some endPoint)
    (checkedProof : MemberAt (Binding.memberMeaning start endPoint).code)
    (proofRead : host.member proof = some checkedProof) {result : KernelResult motive}
    (checked : kernelCheck host (.member type start) rfl motive body method
      (.member endCode endpoint) (.member proofCode proof) = some result) :
    let meaning := Binding.memberMeaning start endPoint
    let decoded := cast (congrArg SectionAt meaning.code_decodes) checkedProof
    result.arguments = meaning.arguments decoded.term.name decoded.atParameter := by
  simp only [kernelCheck, memberKernel, Option.bind_eq_bind, endRead, Option.bind_some, proofRead, Option.pure_def] at checked
  exact (congrArg KernelResult.arguments (Option.some.inj checked)).symm

private theorem code_kernel_exact (host : Host.{u}) (start : Term Γ russellUniverse.{u})
    (motive : MotiveJudgement (.codes start.name))
    (body : Expr motive.code) (method : Expr motive.method) (endpoint proof : Synthesized Γ) :
    (codeKernel host start motive body method endpoint proof).map KernelResult.output =
      Binding.applyCode host start motive body method endpoint proof := by
  cases endpoint with
  | member _ _ => rfl
  | codePath _ _ => rfl
  | code endpoint =>
    cases proof with
    | code _ => rfl
    | member _ _ => rfl
    | codePath written proof =>
      cases lower : host.conversion written.first start.name <;>
        cases upper : host.conversion written.next endpoint.name <;>
          simp only [codeKernel, Binding.applyCode, lower, upper, Option.bind_eq_bind, Option.bind_some,
            Option.bind_none, Option.map_none, Option.pure_def, Option.map_some] <;> rfl

theorem kernel_check_exact (host : Host.{u}) (point : Synthesized Γ)
    (formed : Binding.fromPoint point = some binder) (motive : MotiveJudgement binder)
    (body : Expr motive.code) (method : Expr motive.method) (endpoint proof : Synthesized Γ) :
    (kernelCheck host point formed motive body method endpoint proof).map KernelResult.output =
      Binding.eliminate host point binder formed motive body method endpoint proof := by
  cases point with
  | code start =>
    have same : Binder.codes start.name = binder := Option.some.inj formed
    subst binder
    exact code_kernel_exact host start motive body method endpoint proof
  | member type start =>
    have same : Binder.members type start.term.name start.atParameter = binder := Option.some.inj formed
    subst binder
    exact member_kernel_exact host start motive body method endpoint proof
  | codePath _ _ => cases formed

private theorem arguments_equal {first next : Arguments binder} (endpoint : first.endpoint = next.endpoint)
    (identity : first.identity = next.identity) : first = next := by
  cases first
  cases next
  cases endpoint
  cases identity
  rfl

private theorem member_refl_arguments {type : Map Γ russellUniverse.{u}} (point : MemberAt type) :
    let meaning := MemberIdentity.reflexive type point.term.name point.atParameter
    meaning.arguments (MemberIdentity.refl type point.term.name point.atParameter) (fun _ => rfl) =
      Arguments.reflexivity meaning.binder := by
  dsimp only
  apply arguments_equal
  · rfl
  apply Map.equal_of_apply_eq
  intro d parameter
  let meaning := MemberIdentity.reflexive type point.term.name point.atParameter
  exact PointedFamily.Based.equal rfl (congrArg PathLine.Member.value
    (SmallDisplayedPaths.Member.encode_decode (family := meaning.ambient)
      (meaning.binder.identityReflexivity.apply parameter).2))

private theorem code_refl_arguments (point : Term Γ russellUniverse.{u}) :
    (CodeIdentity.reflexive point.name).arguments (CodeIdentity.refl point.name) (fun _ => rfl) =
      Arguments.reflexivity (.codes point.name) := by
  apply arguments_equal
  · rfl
  apply Map.equal_of_apply_eq
  intro d parameter
  exact PointedFamily.Based.equal rfl rfl

private theorem member_self {type : Map Γ russellUniverse.{u}} (host : Host.{u})
    (first next : MemberAt type) (found : host.member first = some next) : next = first := by
  obtain ⟨_, same⟩ := (host.member_eq_some first next).mp found
  exact same

/-- A successful elimination at the checked reflexivity proof reads
    the canonical simultaneous substitution, for members and for codes. -/
theorem kernel_reflexivity (host : Host.{u}) (point : Synthesized Γ)
    (formed : Binding.fromPoint point = some binder) (motive : MotiveJudgement binder)
    (body : Expr motive.code) (method : Expr motive.method) {proof : Synthesized Γ} {result : KernelResult motive}
    (reflected : Binding.reflectReflexivity point = some proof)
    (checked : kernelCheck host point formed motive body method point proof = some result) :
    result.arguments = Arguments.reflexivity binder := by
  cases point with
  | code start =>
    have same : Binder.codes start.name = binder := Option.some.inj formed
    subst binder
    have proofExact := Option.some.inj reflected
    subst proof
    rw [kernelCheck] at checked
    simp only [codeKernel, Option.bind_eq_bind] at checked
    obtain ⟨lower, _, tail⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨upper, _, found⟩ := Option.bind_eq_some_iff.mp tail
    exact (congrArg KernelResult.arguments (Option.some.inj found)).symm.trans (code_refl_arguments start)
  | member type start =>
    have same : Binder.members type start.term.name start.atParameter = binder := Option.some.inj formed
    subst binder
    let meaning := MemberIdentity.reflexive type start.term.name start.atParameter
    let straight : SectionAt meaning.family :=
      ⟨Term.named (MemberIdentity.refl type start.term.name start.atParameter), fun _ => rfl⟩
    let written : MemberAt meaning.code := cast (congrArg SectionAt meaning.code_decodes.symm) straight
    change some (.member meaning.code written) = some proof at reflected
    obtain rfl := Option.some.inj reflected
    rw [kernelCheck] at checked
    simp only [memberKernel, Option.bind_eq_bind] at checked
    obtain ⟨reached, endAt, tail⟩ := Option.bind_eq_some_iff.mp checked
    have atStart := member_self host start reached endAt
    subst reached
    obtain ⟨proof, proofAt, found⟩ := Option.bind_eq_some_iff.mp tail
    have atRefl := member_self host written proof proofAt
    subst proof
    have decodes : cast (congrArg SectionAt meaning.code_decodes) written = straight := by
      dsimp only [written]
      exact cast_cast _ _ _
    have actual := (congrArg KernelResult.arguments (Option.some.inj found)).symm
    refine actual.trans ?_
    change meaning.arguments (cast (congrArg SectionAt meaning.code_decodes) written).term.name
      (cast (congrArg SectionAt meaning.code_decodes) written).atParameter = _
    simp only [decodes]
    exact member_refl_arguments start
  | codePath _ _ => cases formed


end Kernel

section Lexical

variable {J : SortCategory.{m,m}} {signature : InterleavedSignature J}
  (registry : HeadResolution.Registry signature)
  {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  {records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  (environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains records)
  (external : SignatureExternalProducts.Host.{u}) (full : LedgerIteration.FullTarget records (domains.templates C))
  {Value : Context.{u} → Type (u+2)} (supplier : SignatureCompleteTerms.Supplier registry environment Value)
  (adapter : SignatureCompleteTerms.Adapter Value)

variable (reader : SignatureCompleteTerms.OutputReader environment Value)

set_option hygiene false in
local notation "checkTerm" => SignatureCompleteTerms.elaborateWithOutput registry environment external full supplier adapter reader

set_option hygiene false in
local notation "host" => environment.localCompiler.identity

def coreReadWithOutput (Γ : Context.{u}) (locals : List (Value Γ)) (source : SignatureCompleteTerms.Raw registry) :
    Option (Synthesized Γ) := (checkTerm Γ locals source).bind adapter.eraseCore

set_option hygiene false in
local notation "checkCore" => coreReadWithOutput registry environment external full supplier adapter reader

theorem coreReadWithOutput_iff {Γ : Context.{u}} {locals : List (Value Γ)} {source : SignatureCompleteTerms.Raw registry}
    {core : Synthesized Γ} :
    checkCore Γ locals source = some core ↔
      ∃ localValue, checkTerm Γ locals source = some localValue ∧ adapter.eraseCore localValue = some core :=
  Option.bind_eq_some_iff

/-- The actual readings of the starting point, the local motive in the
    binder's total context, and the method after host conversion. -/
structure InputsWithOutput (Γ : Context.{u}) (locals : List (Value Γ))
    (point motive method : SignatureCompleteTerms.Raw registry) where
  start : Synthesized Γ
  pointRead : checkCore Γ locals point = some start
  binder : Binder Γ
  binderRead : Binding.fromPoint start = some binder
  type : Term binder.scope russellUniverse.{u}
  motiveRead : checkCore binder.scope (adapter.extendBinder binder locals) motive = some (.code type)
  methodValue : Synthesized Γ
  methodRead : checkCore Γ locals method = some methodValue
  motiveJudgement : MotiveJudgement binder
  bodyExpr : Expr motiveJudgement.code
  methodExpr : Expr motiveJudgement.method
  preparedRead : Binding.motive host binder type methodValue = some ⟨motiveJudgement, bodyExpr, methodExpr⟩

variable {Γ : Context.{u}} {locals : List (Value Γ)}
  {point motive method endpoint proof : SignatureCompleteTerms.Raw registry} {output : Value Γ}

structure CheckedJWithOutput (locals : List (Value Γ)) (point motive method endpoint proof : SignatureCompleteTerms.Raw registry)
    (output : Value Γ) where
  inputs : InputsWithOutput registry environment external full supplier adapter reader Γ locals point motive method
  reached : Synthesized Γ
  reachedRead : checkCore Γ locals endpoint = some reached
  proofValue : Synthesized Γ
  proofRead : checkCore Γ locals proof = some proofValue
  kernel : KernelResult inputs.motiveJudgement
  kernelRead : kernelCheck host inputs.start inputs.binderRead inputs.motiveJudgement
    inputs.bodyExpr inputs.methodExpr reached proofValue = some kernel
  exactOutput : adapter.reflect kernel.output = output

structure CheckedBetaWithOutput (locals : List (Value Γ)) (point motive method : SignatureCompleteTerms.Raw registry)
    (output : Value Γ) where
  inputs : InputsWithOutput registry environment external full supplier adapter reader Γ locals point motive method
  exactOutput : adapter.reflect (Binding.beta inputs.motiveJudgement inputs.bodyExpr inputs.methodExpr) = output

theorem j_exactWithOutput :
    checkTerm Γ locals (.j point motive method endpoint proof) = some output ↔
      Nonempty (CheckedJWithOutput registry environment external full supplier adapter reader locals point motive method endpoint proof output) := by
  rw [SignatureCompleteTerms.elaborateWithOutput]
  simp only [Option.bind_eq_bind]
  rw [Option.bind_eq_some_iff]
  simp only [Option.map_eq_some_iff]
  unfold SignatureNestedInfinitary.checkJ
  constructor
  · rintro ⟨start, startRead, compiledOutput, found, result⟩
    obtain ⟨⟨binder, binderRead⟩, _, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨typed, checkedMotive, found⟩ := Option.bind_eq_some_iff.mp found
    cases typed with
    | member _ _ => cases found
    | codePath _ _ => cases found
    | code body =>
      obtain ⟨methodValue, methodRead, found⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨⟨prepared, bodyExpr, methodExpr⟩, preparedRead, found⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨reached, reachedRead, found⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨proofValue, proofRead, applied⟩ := Option.bind_eq_some_iff.mp found
      rw [← kernel_check_exact] at applied
      obtain ⟨kernel, kernelRead, same⟩ := Option.map_eq_some_iff.mp applied
      exact ⟨⟨⟨start, startRead, binder, binderRead, body, checkedMotive, methodValue, methodRead,
          prepared, bodyExpr, methodExpr, preparedRead⟩,
        reached, reachedRead, proofValue, proofRead, kernel, kernelRead, (congrArg adapter.reflect same).trans result⟩⟩
  · rintro ⟨accepted⟩
    let inputs := accepted.inputs
    have applied : Binding.eliminate host inputs.start inputs.binder inputs.binderRead inputs.motiveJudgement
        inputs.bodyExpr inputs.methodExpr accepted.reached accepted.proofValue = some accepted.kernel.output := by
      rw [← kernel_check_exact, accepted.kernelRead]
      rfl
    exact ⟨inputs.start, inputs.pointRead, accepted.kernel.output,
      Option.bind_eq_some_iff.mpr ⟨⟨inputs.binder, inputs.binderRead⟩,
        Binding.binderView_found _ _ inputs.binderRead,
        Option.bind_eq_some_iff.mpr ⟨.code inputs.type, inputs.motiveRead,
          Option.bind_eq_some_iff.mpr ⟨inputs.methodValue, inputs.methodRead,
            Option.bind_eq_some_iff.mpr ⟨⟨inputs.motiveJudgement, inputs.bodyExpr, inputs.methodExpr⟩,
              inputs.preparedRead, Option.bind_eq_some_iff.mpr ⟨accepted.reached, accepted.reachedRead,
                Option.bind_eq_some_iff.mpr ⟨accepted.proofValue, accepted.proofRead, applied⟩⟩⟩⟩⟩⟩,
      accepted.exactOutput⟩

theorem jBeta_exactWithOutput :
    checkTerm Γ locals (.jBeta point motive method) = some output ↔
      Nonempty (CheckedBetaWithOutput registry environment external full supplier adapter reader locals point motive method output) := by
  rw [SignatureCompleteTerms.elaborateWithOutput]
  simp only [Option.bind_eq_bind]
  rw [Option.bind_eq_some_iff]
  simp only [Option.map_eq_some_iff]
  unfold SignatureNestedInfinitary.checkJBeta
  constructor
  · rintro ⟨start, startRead, compiledOutput, found, result⟩
    obtain ⟨binder, binderRead, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨typed, checkedMotive, found⟩ := Option.bind_eq_some_iff.mp found
    cases typed with
    | member _ _ => cases found
    | codePath _ _ => cases found
    | code body =>
      obtain ⟨methodValue, methodRead, found⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨⟨prepared, bodyExpr, methodExpr⟩, preparedRead, found⟩ := Option.bind_eq_some_iff.mp found
      exact ⟨⟨⟨start, startRead, binder, binderRead, body, checkedMotive, methodValue, methodRead,
          prepared, bodyExpr, methodExpr, preparedRead⟩, (congrArg adapter.reflect (Option.some.inj found)).trans result⟩⟩
  · rintro ⟨accepted⟩
    let inputs := accepted.inputs
    exact ⟨inputs.start, inputs.pointRead, Binding.beta inputs.motiveJudgement inputs.bodyExpr inputs.methodExpr,
      Option.bind_eq_some_iff.mpr ⟨inputs.binder, inputs.binderRead,
        Option.bind_eq_some_iff.mpr ⟨.code inputs.type, inputs.motiveRead,
          Option.bind_eq_some_iff.mpr ⟨inputs.methodValue, inputs.methodRead,
            Option.bind_eq_some_iff.mpr ⟨⟨inputs.motiveJudgement, inputs.bodyExpr, inputs.methodExpr⟩,
              inputs.preparedRead, rfl⟩⟩⟩⟩, accepted.exactOutput⟩

theorem InputsWithOutput.unique (first next : InputsWithOutput registry environment external full supplier adapter reader Γ locals point motive method) :
    first = next := by
  rcases first with ⟨start, pointRead, binder, binderRead, type, motiveRead, methodValue, methodRead,
    prepared, bodyExpr, methodExpr, preparedRead⟩
  rcases next with ⟨nextStart, nextPointRead, nextBinder, nextBinderRead, nextType, nextMotiveRead,
    nextMethod, nextMethodRead, nextPrepared, nextBodyExpr, nextMethodExpr, nextPreparedRead⟩
  obtain rfl := Option.some.inj (pointRead.symm.trans nextPointRead)
  obtain rfl := Option.some.inj (binderRead.symm.trans nextBinderRead)
  have sameType := Option.some.inj (motiveRead.symm.trans nextMotiveRead)
  cases sameType
  obtain rfl := Option.some.inj (methodRead.symm.trans nextMethodRead)
  have same := Option.some.inj (preparedRead.symm.trans nextPreparedRead)
  obtain ⟨rfl, expressions⟩ := Sigma.mk.inj same
  have equal := eq_of_heq expressions
  cases equal
  rfl

private theorem core_refl_with_output {term : SignatureCompleteTerms.Raw registry} {start : Synthesized Γ}
    (reflects : ∀ core : Synthesized Γ, adapter.eraseCore (adapter.reflect core) = some core)
    (found : checkCore Γ locals term = some start) :
    checkCore Γ locals (.refl term) = Binding.reflectReflexivity start := by
  unfold coreReadWithOutput
  rw [SignatureCompleteTerms.elaborateWithOutput]
  change ((checkCore Γ locals term).bind fun core => (Binding.reflectReflexivity core).map adapter.reflect).bind
      adapter.eraseCore = _
  rw [found]
  cases reflected : Binding.reflectReflexivity start <;>
    simp only [Option.bind_some, Option.bind_none, reflected, Option.map_none, Option.map_some, reflects]

namespace CheckedJWithOutput

variable {registry environment external full supplier adapter reader}

theorem reflexive_arguments
    (accepted : CheckedJWithOutput registry environment external full supplier adapter reader locals point motive method point (.refl point) output)
    (reflects : ∀ core : Synthesized Γ, adapter.eraseCore (adapter.reflect core) = some core) :
    accepted.kernel.arguments = Arguments.reflexivity accepted.inputs.binder := by
  have endpoints := Option.some.inj (accepted.reachedRead.symm.trans accepted.inputs.pointRead)
  have reflected := (core_refl_with_output registry environment external full supplier adapter reader reflects accepted.inputs.pointRead).symm.trans
    accepted.proofRead
  apply kernel_reflexivity environment.localCompiler.identity accepted.inputs.start accepted.inputs.binderRead
    accepted.inputs.motiveJudgement accepted.inputs.bodyExpr accepted.inputs.methodExpr reflected
  exact (congrArg (fun endpoint => kernelCheck environment.localCompiler.identity accepted.inputs.start
    accepted.inputs.binderRead accepted.inputs.motiveJudgement accepted.inputs.bodyExpr accepted.inputs.methodExpr
    endpoint accepted.proofValue) endpoints).symm.trans accepted.kernelRead

end CheckedJWithOutput

/-- The original lexical readings specialize the shared witnesses. -/
abbrev coreRead := coreReadWithOutput registry environment external full supplier adapter (SignatureCompleteTerms.ordinaryOutput environment full adapter)
abbrev Inputs := InputsWithOutput registry environment external full supplier adapter (SignatureCompleteTerms.ordinaryOutput environment full adapter)
abbrev CheckedJ {Γ : Context.{u}} := CheckedJWithOutput registry environment external full supplier adapter (SignatureCompleteTerms.ordinaryOutput environment full adapter) (Γ := Γ)
abbrev CheckedBeta {Γ : Context.{u}} := CheckedBetaWithOutput registry environment external full supplier adapter (SignatureCompleteTerms.ordinaryOutput environment full adapter) (Γ := Γ)

theorem coreRead_iff {source : SignatureCompleteTerms.Raw registry} {core : Synthesized Γ} :
    coreRead registry environment external full supplier adapter Γ locals source = some core ↔
      ∃ localValue, SignatureCompleteTerms.elaborate registry environment external full supplier adapter Γ locals source = some localValue ∧
        adapter.eraseCore localValue = some core :=
  coreReadWithOutput_iff registry environment external full supplier adapter (SignatureCompleteTerms.ordinaryOutput environment full adapter)

theorem j_exact :
    SignatureCompleteTerms.elaborate registry environment external full supplier adapter Γ locals (.j point motive method endpoint proof) = some output ↔
      Nonempty (CheckedJ registry environment external full supplier adapter locals point motive method endpoint proof output) :=
  j_exactWithOutput registry environment external full supplier adapter (SignatureCompleteTerms.ordinaryOutput environment full adapter)

theorem jBeta_exact :
    SignatureCompleteTerms.elaborate registry environment external full supplier adapter Γ locals (.jBeta point motive method) = some output ↔
      Nonempty (CheckedBeta registry environment external full supplier adapter locals point motive method output) :=
  jBeta_exactWithOutput registry environment external full supplier adapter (SignatureCompleteTerms.ordinaryOutput environment full adapter)

theorem Inputs.unique (first next : Inputs registry environment external full supplier adapter Γ locals point motive method) : first = next :=
  InputsWithOutput.unique registry environment external full supplier adapter (SignatureCompleteTerms.ordinaryOutput environment full adapter) first next

namespace CheckedJ

variable {registry environment external full supplier adapter}

theorem reflexive_arguments
    (accepted : CheckedJ registry environment external full supplier adapter locals point motive method point (.refl point) output)
    (reflects : ∀ core : Synthesized Γ, adapter.eraseCore (adapter.reflect core) = some core) :
    accepted.kernel.arguments = Arguments.reflexivity accepted.inputs.binder :=
  CheckedJWithOutput.reflexive_arguments accepted reflects

end CheckedJ

end Lexical

section ComputationLine

variable {Γ Δ : Context.{u}} {binder : Binder Γ} (motive : MotiveJudgement binder)

private theorem line_ext {A B : Context.{u}} {first last : NamedLine A B}
    (value : ∀ {d} (parameter : A.At d), first.value parameter = last.value parameter) : first = last := by
  have valueEq : @first.value = @last.value := funext fun _ => funext value
  have endpointEq : first.endpoint = last.endpoint := funext fun side => by
    apply Map.equal_of_apply_eq
    intro d parameter
    exact (first.end_at parameter side).symm.trans
      ((congrArg (fun line => B.restrict line (CubeSub.close side)) (value parameter)).trans (last.end_at parameter side))
  cases first
  cases last
  cases valueEq
  cases endpointEq
  rfl

/-- Recompute the propositional beta in the pulled-back chosen motive,
    with its actual input and both of its natural endpoint maps. -/
def pulledBeta (change : Map Δ Γ) : NamedLine Δ (motive.decoded.motive.reindex change).total where
  value := (motive.decoded.motive.reindex change).beta
  natural parameter sub := (motive.decoded.motive.reindex change).beta_natural parameter sub
  endpoint := (motive.decoded.motive.reindex change).betaLine.endpoint
  end_at parameter side := by
    cases side
    · exact (motive.decoded.motive.reindex change).beta_lower parameter
    · exact (motive.decoded.motive.reindex change).beta_upper parameter

theorem beta_reindexed_line (body : Expr motive.code) (method : Expr motive.method) (change : Map Δ Γ) :
    (pulledBeta motive change).map (motive.decoded.motive.reindexMap change).values.value =
      (betaBoundary motive body method).substitute change := by
  apply line_ext
  intro d parameter
  exact (motive.decoded.motive.beta_reindex change parameter).trans
     ((motive.computation_line (change.apply parameter)).symm.trans
        (congrArg (fun term => motive.betaLineValue (term.apply (change.apply parameter)))
          (Expr.computation motive body method).compile.exactName).symm)

theorem beta_reindexed_face (body : Expr motive.code) (method : Expr motive.method) (change : Map Δ Γ)
    (parameter : Δ.At d) (side : Bool) :
    (motive.decoded.motive.reindexMap change).values.value.apply (((pulledBeta motive change).endpoint side).apply parameter) =
      ((betaBoundary motive body method).endpoint side).apply (change.apply parameter) :=
  congrArg (fun line : NamedLine Δ motive.family.family.total => (line.endpoint side).apply parameter)
    (beta_reindexed_line motive body method change)

/-- Compatibility with an arbitrary restriction of the full proof cube.
    The substitution may mix the path variable with context coordinates. -/
theorem beta_reindexed_mixed (body : Expr motive.code) (method : Expr motive.method) (change : Map Δ Γ)
    (parameter : Δ.At d) (sub : CubeSub (d + 1) e) :
    (motive.decoded.motive.reindexMap change).values.value.apply
      ((motive.decoded.motive.reindex change).total.restrict ((pulledBeta motive change).value parameter) sub) =
    motive.family.family.total.restrict ((betaBoundary motive body method).value (change.apply parameter)) sub := by
  exact ((motive.decoded.motive.reindexMap change).values.value.natural _ sub).symm.trans
    (congrArg (fun cube => motive.family.family.total.restrict cube sub)
      (congrArg (fun line : NamedLine Δ motive.family.family.total => line.value parameter)
        (beta_reindexed_line motive body method change)))

end ComputationLine

section CheckedComputation

variable {J : SortCategory.{m,m}} {signature : InterleavedSignature J}
  {registry : HeadResolution.Registry signature}
  {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  {records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains records}
  {external : SignatureExternalProducts.Host.{u}} {full : LedgerIteration.FullTarget records (domains.templates C)}
  {Value : Context.{u} → Type (u+2)} {supplier : SignatureCompleteTerms.Supplier registry environment Value}
  {adapter : SignatureCompleteTerms.Adapter Value}
  {Γ Δ : Context.{u}} {locals : List (Value Γ)}
  {point motive method : SignatureCompleteTerms.Raw registry} {output result : Value Γ}

namespace CheckedBetaWithOutput

variable {reader : SignatureCompleteTerms.OutputReader environment Value}

variable (checked : CheckedBetaWithOutput registry environment external full supplier adapter reader locals point motive method output)

def line : NamedLine Γ checked.inputs.motiveJudgement.family.family.total :=
  betaBoundary checked.inputs.motiveJudgement checked.inputs.bodyExpr checked.inputs.methodExpr

theorem reindexed_line (change : Map Δ Γ) :
    (pulledBeta checked.inputs.motiveJudgement change).map
      (checked.inputs.motiveJudgement.decoded.motive.reindexMap change).values.value =
        checked.line.substitute change :=
  beta_reindexed_line checked.inputs.motiveJudgement checked.inputs.bodyExpr checked.inputs.methodExpr change

private theorem same_lower
    {first next : InputsWithOutput registry environment external full supplier adapter reader Γ locals point motive method}
    (same : first = next) :
    HEq ((betaBoundary first.motiveJudgement first.bodyExpr first.methodExpr).endpoint false)
      ((betaBoundary next.motiveJudgement next.bodyExpr next.methodExpr).endpoint false) := by
  cases same
  rfl

/-- For successful readings of both source terms, the lower endpoint of
    the actual compiled beta lies at the actual compiled J on reflexivity.
    The upper endpoint is the converted method in the same motive. -/
theorem compares_checked_j
    (eliminated : CheckedJWithOutput registry environment external full supplier adapter reader locals point motive method point (.refl point) result)
    (reflects : ∀ core : Synthesized Γ, adapter.eraseCore (adapter.reflect core) = some core) :
    HEq (checked.line.endpoint false) eliminated.kernel.expression.compile.code.execute ∧
      checked.line.endpoint true = checked.inputs.motiveJudgement.method := by
  have sameInputs := InputsWithOutput.unique registry environment external full supplier adapter reader checked.inputs eliminated.inputs
  have arguments := eliminated.reflexive_arguments reflects
  have lower : (betaBoundary eliminated.inputs.motiveJudgement eliminated.inputs.bodyExpr eliminated.inputs.methodExpr).endpoint false =
      eliminated.kernel.expression.compile.code.execute :=
    (congrArg eliminated.inputs.motiveJudgement.elimination arguments).symm.trans
      eliminated.kernel.expression.compile.exactName.symm
  exact ⟨(same_lower sameInputs).trans (heq_of_eq lower), rfl⟩

end CheckedBetaWithOutput

namespace CheckedBeta

variable (checked : CheckedBeta registry environment external full supplier adapter locals point motive method output)

abbrev line : NamedLine Γ checked.inputs.motiveJudgement.family.family.total :=
  CheckedBetaWithOutput.line checked

theorem reindexed_line (change : Map Δ Γ) :
    (pulledBeta checked.inputs.motiveJudgement change).map
      (checked.inputs.motiveJudgement.decoded.motive.reindexMap change).values.value =
        checked.line.substitute change :=
  CheckedBetaWithOutput.reindexed_line checked change

theorem compares_checked_j
    (eliminated : CheckedJ registry environment external full supplier adapter locals point motive method point (.refl point) result)
    (reflects : ∀ core : Synthesized Γ, adapter.eraseCore (adapter.reflect core) = some core) :
    HEq (checked.line.endpoint false) eliminated.kernel.expression.compile.code.execute ∧
      checked.line.endpoint true = checked.inputs.motiveJudgement.method :=
  CheckedBetaWithOutput.compares_checked_j checked eliminated reflects

end CheckedBeta

end CheckedComputation

end NatCubical.Glue.Sections.SignatureBasedJReplay
