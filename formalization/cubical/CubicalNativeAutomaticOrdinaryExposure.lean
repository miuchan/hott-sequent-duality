import CubicalNativeUnifiedFormationCertificates
import CubicalNativeUnifiedCCHMNormalization

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.AutomaticOrdinary

open FormationCompiler (Derivation)
open GeneratedFormation (Names Resolver Certificate certify certify_complete)
open FormationCertificates (OrdinaryHead ExposeOrdinary)
open NativeJudgement (InnermostCut allowCuts_count normalizeCuts_allowCuts)
open NativeCutProof.NatNormalization.PartialPrincipalSearch (Query)
open RecursiveSystemTerms (pack)
open ScheduledRussellProducts (Small)
open WrittenNat (Recognizer)

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {type : Small c} {value : Section type}

private abbrev WithoutCuts (proof : NativeJudgement true scope value) :=
  {clean : NativeJudgement false scope value // clean.allowCuts = proof}

-- This test only reads the recursive syntactic cut count.
def cutFree (proof : NativeJudgement true scope value) :
    Option (WithoutCuts proof) :=
  if noCuts : proof.explicitCuts = 0 then
    some ⟨proof.normalizeCuts, (InnermostCut.eq_normal_of_terminal proof ((InnermostCut.terminal_iff proof).mpr noCuts)).symm⟩
  else none

theorem cutFree_replays (proof : NativeJudgement false scope value) :
    cutFree proof.allowCuts = some ⟨proof, rfl⟩ := by
  unfold cutFree
  rw [dite_eq_left (allowCuts_count proof)]
  exact congrArg some (Subtype.ext (normalizeCuts_allowCuts proof))

/-- A native lambda is first read at its own type. This read does not
    infer its domain and codomain from equality of semantic Π types. -/
structure LambdaView (proof : NativeJudgement true scope value) where
  domain : Small c
  family : Small domain.family.total
  form : Derivation c domain
  body : Section family
  premise : NativeJudgement true (.term scope domain) body
  reads : pack proof = pack (.lambda form premise)

def lambdaView : {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} → {type : Small c} → {value : Section type} →
    (proof : NativeJudgement true scope value) → Option (LambdaView proof)
  | _, _, _, _, _, .lambda form premise => some ⟨_, _, form, _, premise, rfl⟩
  | _, _, _, _, _, _ => none

private theorem type_of_generated_equality {old new : Presheaf.{0}} {first : Small old} {next : Small new}
    {source : Derivation old first} {target : Derivation new next}
    (same : GeneratedFormation.pack source = GeneratedFormation.pack target) : HEq first next := by
  let fields := Sigma.mk.inj same
  have contexts : old = new := fields.1
  cases contexts
  exact heq_of_eq (congrArg ExpectedType.type (eq_of_heq fields.2))

section Application

variable {domain : Small c} {family : Small domain.family.total}
  {fn : Section (domain.pi family)} {arg : Section domain}
  (selected : Derivation domain.family.total family)
  (function : NativeJudgement true scope fn) (argument : NativeJudgement true scope arg)

private def directLambda (head : Derivation c domain) (selected : Derivation domain.family.total family)
    {body : Section family} {arg : Section domain}
    {premise : NativeJudgement true (.term scope domain) body} {argument : NativeJudgement true scope arg}
    (clean : WithoutCuts premise) (operand : WithoutCuts argument) :
    OrdinaryHead (.apply selected (.lambda head premise) argument) :=
  let typed := OrdinaryHead.lambda head selected clean.val operand.val
  let preserveBody := congrArg (fun proof => NativeJudgement.apply selected (.lambda head proof) operand.val.allowCuts) clean.property
  let preserveArg := congrArg (NativeJudgement.apply selected (.lambda head premise)) operand.property
  (preserveBody.trans preserveArg) ▸ typed

/-- The descriptor comparisons supply the exact two type alignments
    before reconstructing an ordinary root from cut-free premises. -/
private def alignedLambda (view : LambdaView function)
    (bodyClean : WithoutCuts view.premise) (argClean : WithoutCuts argument)
    (sameDomain : view.domain = domain) (sameFamily : HEq view.family family) :
    OrdinaryHead (.apply selected function argument) := by
  obtain ⟨D, E, head, body, premise, reads⟩ := view
  change D = domain at sameDomain
  subst D
  change HEq E family at sameFamily
  have aligned : E = family := eq_of_heq sameFamily
  subst E
  have fields := NativeCutProof.mk.inj reads
  have sameValue : fn = DependentPiSigma.lambda body := eq_of_heq fields.2.1
  subst fn
  have sameFunction : function = .lambda head premise := eq_of_heq fields.2.2
  subst function
  exact directLambda head selected bodyClean argClean

variable {names : Names}

/-- The formation certificates align the actual native lambda with
    the argument and the application’s selected codomain. A missing
    comparison remains pending. -/
def exposeLambda (resolve : Resolver names) : Option (OrdinaryHead (.apply selected function argument)) := do
  let view ← lambdaView function
  let bodyClean ← cutFree view.premise
  let argClean ← cutFree argument
  let domainActual ← certify resolve view.form
  let domainRequired ← certify resolve argClean.val.formation
  let bodyActual ← certify resolve bodyClean.val.formation
  let bodyRequired ← certify resolve selected
  if sameDomain : domainActual.compare domainRequired = true then
    if sameFamily : bodyActual.compare bodyRequired = true then
      some (alignedLambda selected function argument view bodyClean argClean
        (eq_of_heq (type_of_generated_equality ((domainActual.compare_iff domainRequired).mp sameDomain)))
        (type_of_generated_equality ((bodyActual.compare_iff bodyRequired).mp sameFamily)))
    else none
  else none

end Application

/-- The caller supplies only the global primitive registration table.
    The typed ordinary exposure is computed from the actual term proof. -/
def expose {names : Names} (resolve : Resolver names) : ExposeOrdinary
  | _, _, _, _, _, .apply selected fn arg => exposeLambda selected fn arg resolve
  | _, _, _, _, _, _ => none

def query {names : Names} (resolve : Resolver names) : Query :=
  FormationCertificates.query resolve (expose resolve)

section Replay

variable {names : Names} {domain : Small c} {family : Small domain.family.total}
  (resolve : Resolver names) (head : Derivation c domain) (selected : Derivation domain.family.total family)
  {body : Section family} {arg : Section domain}
  (premise : NativeJudgement false (.term scope domain) body) (operand : NativeJudgement false scope arg)

private theorem aligned_replays :
    alignedLambda selected (.lambda head premise.allowCuts) operand.allowCuts
        ⟨domain, family, head, body, premise.allowCuts, rfl⟩ ⟨premise, rfl⟩ ⟨operand, rfl⟩ rfl HEq.rfl =
      OrdinaryHead.lambda head selected premise operand := rfl

/-- For a literally typed application the primitive registrations of
    its domain and selected codomain suffice. No exposure oracle is used. -/
theorem lambda_replays (complete : resolve.Complete)
    (domainNamed : Certificate names head) (selectedNamed : Certificate names selected)
    (domainExact : operand.formation = head) (selectedExact : premise.formation = selected) :
    expose resolve (.apply selected (.lambda head premise.allowCuts) operand.allowCuts) =
      some (OrdinaryHead.lambda head selected premise operand) := by
  obtain ⟨domainCert, domainAt⟩ := Option.isSome_iff_exists.mp (certify_complete resolve complete domainNamed)
  obtain ⟨selectedCert, selectedAt⟩ := Option.isSome_iff_exists.mp (certify_complete resolve complete selectedNamed)
  subst head
  subst selected
  have domainSame := (domainCert.compare_iff domainCert).mpr rfl
  have bodySame := (selectedCert.compare_iff selectedCert).mpr rfl
  simp only [expose, exposeLambda, lambdaView, cutFree_replays, domainAt, selectedAt, Option.bind_eq_bind, Option.bind_some,
    dite_eq_left domainSame, dite_eq_left bodySame]
  exact congrArg some (aligned_replays operand.formation premise.formation premise operand)


theorem lambda_query_replays (complete : resolve.Complete)
    (domainNamed : Certificate names head) (selectedNamed : Certificate names selected)
    (domainExact : operand.formation = head) (selectedExact : premise.formation = selected) :
    query resolve (.apply selected (.lambda head premise.allowCuts) operand.allowCuts) rfl =
      (OrdinaryHead.lambda head selected premise operand).answer resolve := by
  change (expose resolve (.apply selected (.lambda head premise.allowCuts) operand.allowCuts)).bind
    (OrdinaryHead.answer resolve) = _
  rw [lambda_replays resolve head selected premise operand complete domainNamed selectedNamed domainExact selectedExact]
  rfl

/-- Successful literal λ inference produces a real principal reduction,
    rather than merely a registered positive head shape. -/
theorem lambda_contracts (complete : resolve.Complete)
    (domainNamed : Certificate names head) (selectedNamed : Certificate names selected)
    (domainExact : operand.formation = head) (selectedExact : premise.formation = selected) :
    ∃ step, query resolve (.apply selected (.lambda head premise.allowCuts) operand.allowCuts) rfl = some (.found step) := by
  rw [lambda_query_replays resolve head selected premise operand complete domainNamed selectedNamed domainExact selectedExact]
  obtain ⟨actual, actualAt⟩ := Option.isSome_iff_exists.mp (certify_complete resolve complete selectedNamed)
  subst selected
  simp only [OrdinaryHead.answer, actualAt, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  unfold GeneratedFormation.lambdaByDescriptor
  cases Certificate.decideFormation actual actual with
  | isTrue same =>
    cases same
    exact ⟨_, rfl⟩
  | isFalse invalid => exact (invalid rfl).elim

end Replay

section Written

variable {domain : Small c} {family : Small domain.family.total}
  (head : Derivation c domain) (tail : Derivation domain.family.total family)
  (inside : SurfaceAt (.term scope domain) tail) (argument : SurfaceAt scope head)

private def directProduct : SurfaceReading.ProductHead scope :=
  ⟨domain, family, head, tail, DependentPiSigma.lambda inside.member, .lambda head inside.term,
    congrArg (Derivation.pi head) inside.formation⟩

private theorem selectsProduct :
    (SurfaceReading.ofDecorated (.lambda head inside.term)).productHead = some (directProduct head tail inside) := by
  cases inside with
  | mk member term formed =>
    cases formed
    rfl

variable (host : Host) (recognizer : Recognizer) {decls : VariableDeclarations scope}
  (type : Source (.russell .formation) n scope.dimensionCount) (body : Source .check (n + 1) scope.dimensionCount)
  (arg : Source .check n scope.dimensionCount)

private abbrev writtenApplication : Written scope decls .synth := .raw (.apply (.ascribe type (.lambda body)) arg)

/-- A native redex is emitted by the actual unified inference of a
    written ascribed lambda application. The arguments are recursively
    checked unified source, so they may themselves include Nat, Kan,
    systems and recursively formed Russell types. -/
theorem compile_lambda_application
    (formed : Derives host recognizer (_decls := decls) type (.russell .formation) ⟨⟨domain.pi family, .pi head tail⟩, none⟩)
    (bodyAt : Derives host recognizer (_decls := decls.termExtension head) body (.check ⟨⟨_, tail⟩, none⟩) inside)
    (argAt : Derives host recognizer (_decls := decls) arg (.check ⟨⟨_, head⟩, none⟩) argument) :
    NativeTerms.compile host recognizer (writtenApplication (decls := decls) type body arg) =
      some (pack (.apply tail (.lambda head inside.term.read.allowCuts) argument.term.read.allowCuts)) := by
  let expected : Lexical.TypeReading c := ⟨⟨domain.pi family, .pi head tail⟩, none⟩
  have lambdaAt : Derives host recognizer (_decls := decls) (.lambda body) (.check expected)
      (ExpectedType.lambdaResult head inside) :=
    Derives.lambda (goal := expected) (site := Lexical.IntroductionSite.direct) rfl bodyAt
  have functionAt : Derives host recognizer (_decls := decls) (.ascribe type (.lambda body)) .synth
      (.ofDecorated (.lambda head inside.term)) :=
    Derives.ascribe formed lambdaAt
  have inferred := Derives.apply functionAt (selectsProduct head tail inside) argAt
  rw [NativeTerms.compile, (run_iff host recognizer _ _ _).mpr inferred]
  rfl

variable {names : Names} (resolve : Resolver names)

/-- The exact proof compiled by the unified written checker produces
    an ordinary beta step without a supplied head exposure. -/
theorem written_lambda_contracts
    (formed : Derives host recognizer (_decls := decls) type (.russell .formation) ⟨⟨domain.pi family, .pi head tail⟩, none⟩)
    (bodyAt : Derives host recognizer (_decls := decls.termExtension head) body (.check ⟨⟨_, tail⟩, none⟩) inside)
    (argAt : Derives host recognizer (_decls := decls) arg (.check ⟨⟨_, head⟩, none⟩) argument)
    (complete : resolve.Complete) (domainNamed : Certificate names head) (selectedNamed : Certificate names tail) :
    ∃ proof, NativeTerms.compile host recognizer (writtenApplication (decls := decls) type body arg) = some proof ∧
      ∃ step, NativeCutProof.NatNormalization.PartialPrincipalSearch.inspectHead (query resolve) proof.proof =
        some (.found step) := by
  refine ⟨pack (.apply tail (.lambda head inside.term.read.allowCuts) argument.term.read.allowCuts),
    compile_lambda_application head tail inside argument host recognizer type body arg formed bodyAt argAt, ?_⟩
  change ∃ step, query resolve (.apply tail (.lambda head inside.term.read.allowCuts)
    argument.term.read.allowCuts) rfl = some (.found step)
  exact lambda_contracts resolve head tail inside.term.read argument.term.read complete domainNamed selectedNamed
    argument.formation inside.formation

/-- Run the native partial principal scheduler on actual written
    inference, with the ordinary lambda query derived internally. -/
noncomputable def normalize {mode : Judgement} {goal : Goal c mode}
    (written : Written scope decls goal) :=
  NativeTerms.normalize host recognizer (query resolve) written

end Written


end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.AutomaticOrdinary
