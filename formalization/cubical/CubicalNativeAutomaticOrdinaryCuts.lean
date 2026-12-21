import CubicalNativeAutomaticSigmaExposure
import CubicalNativeOrdinarySpecializationReplay

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.AutomaticOrdinaryCuts

open FormationCompiler (Derivation)
open GeneratedFormation (Names Resolver Certificate certify certify_complete)
open FormationCertificates (OrdinaryHead)
open NativeCutProof (OrdinaryBeta lambdaRedex lambdaCut firstRedex secondRedex ordinaryPackedRoots
  OrdinarySpecializationReplay ordinarySpecializationReplayPackedRoots Step ContextualComputation)
open RecursiveSystemTerms (pack)
open ScheduledRussellProducts (Small)
open WrittenNat (Recognizer)
open SimpleFunctions (ReductionPath)

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n}
  {domain : Small c} {family : Small domain.family.total}

/-- Retain the chosen ordinary β reduct and the literal proof from
    which the native rule contracts. -/
structure Receipt (source : NativeCutProof s) where
  target : NativeCutProof s
  beta : OrdinaryBeta source target

private def lambdaReceipt (head : Derivation c domain) (selected : Derivation _ family)
    {body : Section family} {argument : Section domain}
    (premise : NativeJudgement false (.term s domain) body) (operand : NativeJudgement false s argument)
    (same : premise.formation = selected) :
    Receipt (pack (.apply selected (.lambda head premise.allowCuts) operand.allowCuts)) := by
  subst selected
  let cut := MixedSubstitution.Code.factor (.term s domain) argument.member
  exact ⟨lambdaCut premise cut, .lambda head premise operand cut⟩

private def firstReceipt (head : Derivation c domain) (tail : Derivation _ family)
    {left : Section domain} {right : Section (family.reindex left.member)}
    (lhs : NativeJudgement false s left) (rhs : NativeJudgement false s right)
    (same : lhs.formation = head) : Receipt (pack (.first head (.pair tail lhs.allowCuts rhs.allowCuts))) := by
  subst head
  exact ⟨pack lhs.allowCuts, .first tail lhs rhs⟩

private def secondReceipt (tail : Derivation _ family)
    {left : Section domain} {right : Section (family.reindex left.member)}
    (lhs : NativeJudgement false s left) (rhs : NativeJudgement false s right)
    (same : rhs.formation = .pull tail left.member) :
    Receipt (pack (.second tail (.pair tail lhs.allowCuts rhs.allowCuts))) :=
  ⟨pack rhs.allowCuts, .second tail lhs rhs same⟩

private def headReceipt {names : Names} (resolve : Resolver names)
    {A : Small c} {a : Section A} {proof : NativeJudgement true s a}
    (head : OrdinaryHead proof) : Option (Receipt (pack proof)) :=
  match head with
  | .lambda domain tail premise operand => do
    let actual ← certify resolve premise.formation
    let chosen ← certify resolve tail
    match actual.decideFormation chosen with
    | isTrue same => some (lambdaReceipt domain tail premise operand same)
    | isFalse _ => none
  | .first domain tail lhs rhs => do
    let actual ← certify resolve lhs.formation
    let chosen ← certify resolve domain
    match actual.decideFormation chosen with
    | isTrue same => some (firstReceipt domain tail lhs rhs same)
    | isFalse _ => none
  | .second tail lhs rhs => do
    let actual ← certify resolve rhs.formation
    let chosen ← certify resolve (.pull tail _)
    match actual.decideFormation chosen with
    | isTrue same => some (secondReceipt tail lhs rhs same)
    | isFalse _ => none

/-- Read a positive ordinary computation from the actual exposed proof.
    Both native cut-free premise evidence and descriptor tests are reused. -/
def readReceipt {names : Names} (resolve : Resolver names) (proof : NativeCutProof s) : Option (Receipt proof) :=
  ((AutomaticOrdinary.expose resolve proof.proof).orElse fun _ => AutomaticSigma.expose resolve proof.proof).bind
    (headReceipt resolve)

private def ready {A : Small c} {a : Section A} {proof : NativeJudgement true s a} :
    OrdinaryHead proof → Prop
  | .lambda _ tail premise _ => premise.formation = tail
  | .first head _ lhs _ => lhs.formation = head
  | .second tail (left := left) _ rhs => rhs.formation = .pull tail left.member

private theorem headReceipt_available {names : Names} (resolve : Resolver names) (complete : resolve.Complete)
    {A : Small c} {a : Section A} {proof : NativeJudgement true s a} (head : OrdinaryHead proof)
    (registered : head.Registered names) (aligned : ready head) :
    ∃ receipt, headReceipt resolve head = some receipt := by
  cases head <;>
    obtain ⟨⟨actual⟩, ⟨chosen⟩⟩ := registered <;>
    obtain ⟨_, actualAt⟩ := Option.isSome_iff_exists.mp (certify_complete resolve complete actual) <;>
    obtain ⟨_, chosenAt⟩ := Option.isSome_iff_exists.mp (certify_complete resolve complete chosen)
  all_goals
    simp only [headReceipt, actualAt, chosenAt, Option.bind_eq_bind, Option.bind_some]
    split <;> rename_i same
    · exact ⟨_, rfl⟩
    · exfalso
      simp_all [ready]

section Returns

variable {names : Names} (resolve : Resolver names)

theorem lambda_receipt (complete : resolve.Complete) (head : Derivation c domain) (selected : Derivation _ family)
    {body : Section family} {arg : Section domain} (premise : NativeJudgement false (.term s domain) body)
    (operand : NativeJudgement false s arg)
    (domainNamed : Certificate names head) (selectedNamed : Certificate names selected)
    (domainExact : operand.formation = head) (selectedExact : premise.formation = selected) :
    ∃ receipt, readReceipt resolve (pack (.apply selected (.lambda head premise.allowCuts) operand.allowCuts)) = some receipt := by
  let typed := OrdinaryHead.lambda head selected premise operand
  have exposed := AutomaticOrdinary.lambda_replays resolve head selected premise operand complete
    domainNamed selectedNamed domainExact selectedExact
  change ∃ receipt, ((AutomaticOrdinary.expose resolve _).orElse fun _ =>
    AutomaticSigma.expose resolve _).bind (headReceipt resolve) = some receipt
  rw [exposed, Option.orElse_some, Option.bind_some]
  exact headReceipt_available resolve complete typed ⟨⟨selectedExact.symm ▸ selectedNamed⟩, ⟨selectedNamed⟩⟩ selectedExact

theorem first_receipt (complete : resolve.Complete) (head : Derivation c domain) (tail : Derivation _ family)
    {left : Section domain} {right : Section (family.reindex left.member)}
    (lhs : NativeJudgement false s left) (rhs : NativeJudgement false s right)
    (domainNamed : Certificate names head) (familyNamed : Certificate names (.given family))
    (domainExact : lhs.formation = head) :
    ∃ receipt, readReceipt resolve (pack (.first head (.pair tail lhs.allowCuts rhs.allowCuts))) = some receipt := by
  let typed := OrdinaryHead.first head tail lhs rhs
  change ∃ receipt, (AutomaticSigma.expose resolve (.first head (.pair tail lhs.allowCuts rhs.allowCuts))).bind
    (headReceipt resolve) = some receipt
  rw [AutomaticSigma.first_replays resolve head tail lhs rhs complete domainNamed familyNamed domainExact, Option.bind_some]
  exact headReceipt_available resolve complete typed ⟨⟨domainExact.symm ▸ domainNamed⟩, ⟨domainNamed⟩⟩ domainExact

theorem second_receipt (complete : resolve.Complete) (tail : Derivation _ family)
    {left : Section domain} {right : Section (family.reindex left.member)}
    (lhs : NativeJudgement false s left) (rhs : NativeJudgement false s right)
    (domainNamed : Certificate names (.given domain)) (tailNamed : Certificate names tail)
    (fibreNamed : Certificate names (.pull tail left.member)) (fibreExact : rhs.formation = .pull tail left.member) :
    ∃ receipt, readReceipt resolve (pack (.second tail (.pair tail lhs.allowCuts rhs.allowCuts))) = some receipt := by
  let typed := OrdinaryHead.second tail lhs rhs
  change ∃ receipt, (AutomaticSigma.expose resolve (.second tail (.pair tail lhs.allowCuts rhs.allowCuts))).bind
    (headReceipt resolve) = some receipt
  rw [AutomaticSigma.second_replays resolve tail lhs rhs complete domainNamed tailNamed, Option.bind_some]
  exact headReceipt_available resolve complete typed ⟨⟨fibreExact.symm ▸ fibreNamed⟩, ⟨fibreNamed⟩⟩ fibreExact

end Returns

private theorem cast_principal {type : Small c} {first next : Section type}
    (same : first = next) (proof : NativeJudgement false s first) :
    NativeCutProof.NatNormalization.principalHead ((same ▸ proof : NativeJudgement false s next).allowCuts) =
      NativeCutProof.NatNormalization.principalHead proof.allowCuts := by
  cases same
  rfl

set_option maxHeartbeats 1800000 in
/-- The structural cut really changes all three ordinary proof heads.
    The specialization replay applies to that converted proof and
    therefore is distinct from a fresh literal principal contraction. -/
theorem specialized_noHead {first next : NativeCutProof s} (beta : OrdinaryBeta first next)
    {new : Presheaf.{0}} {k : Nat} (target : Telescope new k) (change : Map new c) :
    NativeCutProof.NatNormalization.principalHead (first.structuralSpecialization target change).proof = false := by
  cases beta with
  | lambda head premise operand code =>
    change NativeCutProof.NatNormalization.principalHead
      ((((NativeJudgement.apply premise.formation (.lambda head premise) operand).allowCuts.normalizeCuts).eliminateAlong target change).allowCuts) = false
    rw [NativeJudgement.normalizeCuts_allowCuts]
    simp only [NativeJudgement.eliminateAlong]
    unfold NativeJudgement.finish
    rw [cast_principal]
    rfl
  | first tail lhs rhs =>
    change NativeCutProof.NatNormalization.principalHead
      ((((NativeJudgement.first lhs.formation (.pair tail lhs rhs)).allowCuts.normalizeCuts).eliminateAlong target change).allowCuts) = false
    rw [NativeJudgement.normalizeCuts_allowCuts]
    simp only [NativeJudgement.eliminateAlong]
    unfold NativeJudgement.finish
    rw [cast_principal]
    rfl
  | second tail lhs rhs selected =>
    change NativeCutProof.NatNormalization.principalHead
      ((((NativeJudgement.second tail (.pair tail lhs rhs)).allowCuts.normalizeCuts).eliminateAlong target change).allowCuts) = false
    rw [NativeJudgement.normalizeCuts_allowCuts]
    simp only [NativeJudgement.eliminateAlong]
    unfold NativeJudgement.finish
    rw [cast_principal]
    rfl


/-- Keep the original checked computation before specialization rebuilds
    its literal λ or pair head as a converted proof. -/
structure CutPlan (ctx : Lexical.SubstitutionContext) where
  original : NativeCutProof ctx.source
  chosen : Receipt original

namespace CutPlan

variable {ctx : Lexical.SubstitutionContext} (plan : CutPlan ctx)

def source : NativeCutProof ctx.target := plan.original.underSubstitution ctx.target ctx.geometry.code

def afterCut : NativeCutProof ctx.target := plan.original.structuralSpecialization ctx.target ctx.geometry.map

def reduct : NativeCutProof ctx.target := plan.chosen.target.structuralSpecialization ctx.target ctx.geometry.map

theorem originalCut : Step plan.source plan.afterCut :=
  (plan.chosen.beta.structural_fork ctx.target ctx.geometry.code).1

theorem afterCut_noHead : NativeCutProof.NatNormalization.principalHead plan.afterCut.proof = false :=
  specialized_noHead plan.chosen.beta ctx.target ctx.geometry.map

/-- The real structural contraction is followed by the admitted
    specialization replay. The converted head is retained verbatim. -/
theorem replay : OrdinarySpecializationReplay plan.afterCut plan.reduct :=
  .afterCut ctx.geometry.code plan.chosen.beta

theorem structural_schedule :
    ReductionPath (ContextualComputation (ordinaryPackedRoots.align.union ordinarySpecializationReplayPackedRoots.align))
      plan.source plan.reduct :=
  .more (.inl plan.originalCut) (.single plan.replay.repaired)

theorem original_schedule :
    ReductionPath (ContextualComputation ordinaryPackedRoots.align) plan.source plan.reduct := by
  obtain ⟨_, principal, cleanup⟩ := plan.chosen.beta.structural_fork ctx.target ctx.geometry.code
  exact .more (.inr principal) (cleanup.lift id (fun step => .single (.inl step)))

theorem exact_reads : plan.source.inferredMember = plan.reduct.inferredMember := by
  unfold source reduct
  rw [NativeCutProof.underSubstitution_inferred_exact, NativeCutProof.structuralSpecialization_inferred]
  exact congrArg (fun read => read.onPullback ctx.geometry.map) plan.chosen.beta.preserves_inferredMember

end CutPlan

/-- Run ordinary exposure at the actual written body of the mixed cut,
    while its source proof still contains its visible introduction. -/
noncomputable def readCutPlan {names : Names} (resolve : Resolver names) (host : Host) (recognizer : Recognizer)
    (ctx : Lexical.SubstitutionContext) (body : Written ctx.source ctx.sourceDecls .synth) : Option (CutPlan ctx) := do
  let original ← NativeTerms.compile host recognizer body
  let chosen ← readReceipt resolve original
  return ⟨original, chosen⟩

theorem readCutPlan_compiles {names : Names} (resolve : Resolver names) (host : Host) (recognizer : Recognizer)
    (ctx : Lexical.SubstitutionContext) (body : Written ctx.source ctx.sourceDecls .synth) {plan : CutPlan ctx}
    (actual : readCutPlan resolve host recognizer ctx body = some plan) :
    NativeTerms.compile host recognizer (.cut ctx body) = some plan.source := by
  unfold readCutPlan at actual
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at actual
  obtain ⟨original, reads, chosen, _, rfl⟩ := actual
  simp only [NativeTerms.compile, reads, Option.map_some, CutPlan.source]

theorem readCutPlan_of_compiled {names : Names} (resolve : Resolver names) (host : Host) (recognizer : Recognizer)
    (ctx : Lexical.SubstitutionContext) (body : Written ctx.source ctx.sourceDecls .synth)
    {original : NativeCutProof ctx.source} (compiled : NativeTerms.compile host recognizer body = some original)
    (available : ∃ receipt, readReceipt resolve original = some receipt) :
    ∃ plan, readCutPlan resolve host recognizer ctx body = some plan ∧ plan.original = original := by
  obtain ⟨receipt, chose⟩ := available
  exact ⟨⟨original, receipt⟩, by
    simp only [readCutPlan, compiled, chose, Option.bind_eq_bind, Option.bind_some, Option.pure_def], rfl⟩

section WrittenApplications

variable (host : Host) (recognizer : Recognizer) {names : Names} (resolve : Resolver names)
  (ctx : Lexical.SubstitutionContext)
  {domain : Small ctx.old} {family : Small domain.family.total}
  (head : Derivation ctx.old domain) (tail : Derivation domain.family.total family)
  (type : Source (.russell .formation) ctx.n ctx.source.dimensionCount)

/-- The real unified written λ application supplies the principal
    computation inside a literal mixed cut, without an exposure premise. -/
theorem written_lambda_cut
    (body : Source .check (ctx.n + 1) ctx.source.dimensionCount) (arg : Source .check ctx.n ctx.source.dimensionCount)
    (inside : SurfaceAt (.term ctx.source domain) tail) (argument : SurfaceAt ctx.source head)
    (formed : Derives host recognizer (_decls := ctx.sourceDecls) type (.russell .formation)
      ⟨⟨domain.pi family, .pi head tail⟩, none⟩)
    (bodyAt : Derives host recognizer (_decls := ctx.sourceDecls.termExtension head) body (.check ⟨⟨_, tail⟩, none⟩) inside)
    (argAt : Derives host recognizer (_decls := ctx.sourceDecls) arg (.check ⟨⟨_, head⟩, none⟩) argument)
    (complete : resolve.Complete) (domainNamed : Certificate names head) (tailNamed : Certificate names tail) :
    ∃ plan, readCutPlan resolve host recognizer ctx (.raw (.apply (.ascribe type (.lambda body)) arg)) = some plan ∧
      NativeTerms.compile host recognizer (.cut ctx (.raw (goal := .synth) (.apply (.ascribe type (.lambda body)) arg))) =
        some plan.source := by
  obtain ⟨plan, chosen, _⟩ := readCutPlan_of_compiled resolve host recognizer ctx _
    (AutomaticOrdinary.compile_lambda_application head tail inside argument host recognizer type body arg formed bodyAt argAt)
    (lambda_receipt resolve complete head tail inside.term.read argument.term.read domainNamed tailNamed argument.formation inside.formation)
  exact ⟨plan, chosen, readCutPlan_compiles resolve host recognizer ctx _ chosen⟩

variable (lhs rhs : Source .check ctx.n ctx.source.dimensionCount)
  (left : SurfaceAt ctx.source head) (right : SurfaceAt ctx.source (.pull tail left.member.member))

theorem written_first_cut
    (formed : Derives host recognizer (_decls := ctx.sourceDecls) type (.russell .formation)
      ⟨⟨domain.sigma family, .sigma head tail⟩, none⟩)
    (leftAt : Derives host recognizer (_decls := ctx.sourceDecls) lhs (.check ⟨⟨_, head⟩, none⟩) left)
    (rightAt : Derives host recognizer (_decls := ctx.sourceDecls) rhs
      (.check ⟨⟨_, .pull tail left.member.member⟩, none⟩) right)
    (complete : resolve.Complete) (domainNamed : Certificate names head) (familyNamed : Certificate names (.given family)) :
    ∃ plan, readCutPlan resolve host recognizer ctx (.raw (.first (.ascribe type (.pair lhs rhs)))) = some plan ∧
      NativeTerms.compile host recognizer (.cut ctx (.raw (goal := .synth) (.first (.ascribe type (.pair lhs rhs))))) = some plan.source := by
  obtain ⟨plan, chosen, _⟩ := readCutPlan_of_compiled resolve host recognizer ctx _
    (AutomaticSigma.compile_first_projection head tail left right host recognizer type lhs rhs formed leftAt rightAt)
    (first_receipt resolve complete head tail left.term.read right.term.read domainNamed familyNamed left.formation)
  exact ⟨plan, chosen, readCutPlan_compiles resolve host recognizer ctx _ chosen⟩

/-- The second dependent projection uses the native selected fibre
    before introducing the actual mixed substitution. -/
theorem written_second_cut
    (formed : Derives host recognizer (_decls := ctx.sourceDecls) type (.russell .formation)
      ⟨⟨domain.sigma family, .sigma head tail⟩, none⟩)
    (leftAt : Derives host recognizer (_decls := ctx.sourceDecls) lhs (.check ⟨⟨_, head⟩, none⟩) left)
    (rightAt : Derives host recognizer (_decls := ctx.sourceDecls) rhs
      (.check ⟨⟨_, .pull tail left.member.member⟩, none⟩) right)
    (complete : resolve.Complete) (domainNamed : Certificate names (.given domain)) (tailNamed : Certificate names tail)
    (fibreNamed : Certificate names (.pull tail left.member.member)) :
    ∃ plan, readCutPlan resolve host recognizer ctx (.raw (.second (.ascribe type (.pair lhs rhs)))) = some plan ∧
      NativeTerms.compile host recognizer (.cut ctx (.raw (goal := .synth) (.second (.ascribe type (.pair lhs rhs))))) = some plan.source := by
  obtain ⟨plan, chosen, _⟩ := readCutPlan_of_compiled resolve host recognizer ctx _
    (AutomaticSigma.compile_second_projection head tail left right host recognizer type lhs rhs formed leftAt rightAt)
    (second_receipt resolve complete tail left.term.read right.term.read domainNamed tailNamed fibreNamed right.formation)
  exact ⟨plan, chosen, readCutPlan_compiles resolve host recognizer ctx _ chosen⟩

end WrittenApplications

section CodeAnnotation

variable (reading : Reading c) (body : SurfaceAt s reading.formed.expected.form)

private def codeAnnotated : SurfaceReading s :=
  .ofDecorated (reading.atDecodedFormation body).term

/-- A bare code ascription exposes the native universe-term formation.
    It does not select a product or sum head by inspecting its semantic family. -/
theorem code_annotation_heads :
    (codeAnnotated reading body).productHead = none ∧ (codeAnnotated reading body).sumHead = none :=
  ⟨rfl, rfl⟩

theorem checked_code_annotation_heads (host : Host) (recognizer : Recognizer) {decls : VariableDeclarations s}
    {code : Source (.russell .code) n s.dimensionCount} {term : Source .check n s.dimensionCount}
    (codeAt : Derives host recognizer (_decls := decls) code (.russell .code) reading)
    (termAt : Derives host recognizer (_decls := decls) term (.check reading.formed) body) :
    ∃ output, run host recognizer s decls (.ascribeCode code term) .synth = some output ∧
      output.productHead = none ∧ output.sumHead = none :=
  ⟨codeAnnotated reading body, (run_iff host recognizer _ _ _).mpr (.ascribeCode codeAt termAt),
    code_annotation_heads reading body⟩

/-- The native checker retains an actual formation conversion around an
    introduction. Such a head cannot be passed to the literal λ query. -/
theorem converted_lambda_head {nextDomain : Small c} {nextFamily : Small nextDomain.family.total}
    {value : Section family} {arg : Section nextDomain}
    (head : Derivation c domain) (premise : NativeJudgement true (.term s domain) value)
    (form : Derivation c (nextDomain.pi nextFamily)) (iso : FibrantIso (domain.pi family) (nextDomain.pi nextFamily))
    (tail : Derivation _ nextFamily) (operand : NativeJudgement true s arg) :
    NativeCutProof.NatNormalization.principalHead (.apply tail (.convert form iso (.lambda head premise)) operand) = false :=
  rfl

theorem converted_pair_heads {nextDomain : Small c} {nextFamily : Small nextDomain.family.total}
    {left : Section domain} {right : Section (family.reindex left.member)}
    (tail : Derivation _ family) (lhs : NativeJudgement true s left) (rhs : NativeJudgement true s right)
    (form : Derivation c (nextDomain.sigma nextFamily)) (iso : FibrantIso (domain.sigma family) (nextDomain.sigma nextFamily))
    (targetHead : Derivation c nextDomain) (targetTail : Derivation _ nextFamily) :
    NativeCutProof.NatNormalization.principalHead (.first targetHead (.convert form iso (.pair tail lhs rhs))) = false ∧
      NativeCutProof.NatNormalization.principalHead (.second targetTail (.convert form iso (.pair tail lhs rhs))) = false :=
  ⟨rfl, rfl⟩

end CodeAnnotation

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.AutomaticOrdinaryCuts
