import CubicalSignatureOutputInferredSites
import CubicalSignatureInferredResultRealization
import CubicalSignatureDependentResultRealization
import CubicalSignatureConstructorObservation

namespace NatCubical.Glue.Sections.SignatureNativeResultCatalogue

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler
open DeclarativeRaw.Named (Names)
open LedgerIteration
open SignatureIdentityCompiler (Context)
open SignatureSurface (Host MemberAt Synthesized Term)
open SignatureInferredResultSorts (Candidate Match resolve)

universe m

noncomputable section

variable {J : SortCategory.{m,m}} {model : Diagram.{m,m,m} J} {Γ : Context.{m}}

/-- A native result is named by the chosen carrier composition, or by
the chosen relative composition of an actual diagram arrow at its
evaluated index. Neither representation supplies a code candidate. -/
inductive Realization (model : Diagram.{m,m,m} J) (Γ : Context.{m}) (sort : J.Obj) where
  | constant (kan : Kan Cofibrations.original (SignatureInferredResultRealization.terminal (model.carrier sort)))
  | indexed (base : J.Obj) (arrow : J.Hom sort base)
      (kan : Kan Cofibrations.original (model.arrow arrow)) (index : Map Γ (model.carrier base))

namespace Realization

variable {sort : J.Obj}

def ofChart : SignatureConstructorObservation.Chart (model.carrier sort) → Option (Realization model Γ sort)
  | .member kan => some (.constant kan)
  | .code _ _ => none

def code : Realization model Γ sort → Map Γ russellUniverse.{m}
  | .constant kan => SignatureInferredResultRealization.code kan Γ
  | .indexed _ _ kan index => SignatureDependentResultRealization.code kan index

def project : (realization : Realization model Γ sort) →
    Map (Russell.decodeFibrant realization.code).family.total (model.carrier sort)
  | .constant kan => SignatureInferredResultRealization.projection kan Γ
  | .indexed _ _ kan index => (SignatureDependentResultRealization.projection kan index).value

/-- An indexed realization can name only sections above its actual
index. A constant realization names every carrier section. -/
def CanName (value : Map Γ (model.carrier sort)) : Realization model Γ sort → Prop
  | .constant _ => True
  | .indexed _ arrow _ index => value.thenMap (model.arrow arrow) = index

def name (value : Map Γ (model.carrier sort)) :
    (realization : Realization model Γ sort) → CanName value realization → MemberAt realization.code
  | .constant kan, _ => SignatureInferredResultRealization.name kan value
  | .indexed _ _ kan index, fits => SignatureDependentResultRealization.name kan index value fits

theorem name_projects (realization : Realization model Γ sort) (value : Map Γ (model.carrier sort))
    (fits : CanName value realization) :
    (realization.name value fits).term.name.thenMap realization.project = value := by
  cases realization with
  | constant kan => exact SignatureInferredResultRealization.forget_name kan value
  | indexed _ _ kan index => exact SignatureDependentResultRealization.read_name kan index value fits

variable {SortLabel : Type m} {sorts : Names SortLabel J.Obj} {token : SortLabel}
  (named : sorts.Reference token)

def candidate (realization : Realization model Γ named.val) : Candidate sorts model Γ :=
  ⟨token, named.val, named.property, realization.code, realization.project⟩

def atMotive (realization : Realization model Γ sort) {motive : Map Γ russellUniverse.{m}}
    (codeExact : motive = realization.code) :
    Map (Russell.decodeFibrant motive).family.total (model.carrier sort) :=
  cast (congrArg (fun code => Map (Russell.decodeFibrant code).family.total (model.carrier sort)) codeExact.symm)
    realization.project

/-- A genuine section can be named at the actual checked motive
after its exact conversion, with the original carrier read preserved. -/
def nameAtMotive (realization : Realization model Γ sort) {motive : Map Γ russellUniverse.{m}}
    (codeExact : motive = realization.code) (value : Map Γ (model.carrier sort))
    (fits : CanName value realization) : MemberAt motive :=
  codeExact.symm ▸ realization.name value fits

theorem nameAtMotive_projects (realization : Realization model Γ sort) {motive : Map Γ russellUniverse.{m}}
    (codeExact : motive = realization.code) (value : Map Γ (model.carrier sort))
    (fits : CanName value realization) :
    (realization.nameAtMotive codeExact value fits).term.name.thenMap (realization.atMotive codeExact) = value := by
  subst motive
  exact realization.name_projects value fits

theorem match_interpret (realization : Realization model Γ named.val) {host : Host.{m}}
    {motive : Map Γ russellUniverse.{m}} (accepted : host.converts motive realization.code) :
    (⟨realization.candidate named, accepted⟩ : Match host motive sorts model).interpret =
      realization.atMotive (host.sound accepted) := rfl

end Realization

section Catalogue

variable {SortLabel : Type m} (sorts : Names SortLabel J.Obj)
  (model : Diagram.{m,m,m} J) (Γ : Context.{m}) (token : SortLabel)

/-- Different native presentations of the one written result name
are allowed. The actual declared sort fixes their carrier. -/
abbrev Alternatives :=
  (named : sorts.Reference token) → List (Realization model Γ named.val)

variable (alternatives : Alternatives sorts model Γ token)

def catalog : List (Candidate sorts model Γ) :=
  match sorts.read token with
  | none => []
  | some named => (alternatives named).map (Realization.candidate named)

theorem catalog_exact (candidate : Candidate sorts model Γ) :
    candidate ∈ catalog sorts model Γ token alternatives ↔
      ∃ (named : sorts.Reference token) (realization : Realization model Γ named.val),
        realization ∈ alternatives named ∧ candidate = realization.candidate named := by
  unfold catalog
  cases chosen : sorts.read token with
  | none =>
    constructor
    · intro impossible
      cases impossible
    · rintro ⟨named, _, _, _⟩
      have seen := sorts.read_exact named
      rw [chosen] at seen
      cases seen
  | some selected =>
    rw [List.mem_map]
    constructor
    · rintro ⟨realization, listed, rfl⟩
      exact ⟨selected, realization, listed, rfl⟩
    · rintro ⟨named, realization, listed, rfl⟩
      have selectedByNames := Option.some.inj ((sorts.read_exact named).symm.trans chosen)
      cases selectedByNames
      exact ⟨realization, listed, rfl⟩

variable (host : Host.{m}) (motive : Map Γ russellUniverse.{m}) (sortEq : DecidableEq J.Obj)

/-- Select with the actual motive conversion test. All matches to the
fixed written name have the same sort, even if several native
realizations of that name are listed. -/
theorem resolve_iff :
    (resolve host motive sortEq (catalog sorts model Γ token alternatives)).isSome ↔
      ∃ (named : sorts.Reference token) (realization : Realization model Γ named.val),
        realization ∈ alternatives named ∧ host.converts motive realization.code := by
  rw [SignatureInferredResultSorts.resolve_iff]
  constructor
  · rintro ⟨candidate, listed, accepted, _⟩
    obtain ⟨named, realization, appears, rfl⟩ := (catalog_exact sorts model Γ token alternatives candidate).mp listed
    exact ⟨named, realization, appears, accepted⟩
  · rintro ⟨named, realization, appears, accepted⟩
    refine ⟨realization.candidate named,
      (catalog_exact sorts model Γ token alternatives _).mpr ⟨named, realization, appears, rfl⟩, accepted, ?_⟩
    intro other listed _
    obtain ⟨reference, family, _, rfl⟩ := (catalog_exact sorts model Γ token alternatives other).mp listed
    exact congrArg Subtype.val (Option.some.inj ((sorts.read_exact reference).symm.trans (sorts.read_exact named)))

/-- An exact checked motive code with a reflexive native conversion
gives a successful actual result read. -/
theorem resolves_exact_code (named : sorts.Reference token)
    (realization : Realization model Γ named.val) (listed : realization ∈ alternatives named)
    (which : motive = realization.code) (reflexive : host.converts realization.code realization.code) :
    (resolve host motive sortEq (catalog sorts model Γ token alternatives)).isSome :=
  (resolve_iff sorts model Γ token alternatives host motive sortEq).mpr
    ⟨named, realization, listed, which.symm ▸ reflexive⟩

/-- Invert a successful native selection to a realization on the
written list. Its exact conversion and projector are those used
by the returned match. -/
theorem resolved_exact {chosen : Match host motive sorts model}
    (found : resolve host motive sortEq (catalog sorts model Γ token alternatives) = some chosen) :
    ∃ (named : sorts.Reference token) (realization : Realization model Γ named.val)
      (accepted : host.converts motive realization.code),
      realization ∈ alternatives named ∧ chosen = ⟨realization.candidate named, accepted⟩ := by
  have listed := (SignatureInferredResultSorts.output_exact host motive sortEq _ found).1
  obtain ⟨named, realization, appears, same⟩ :=
    (catalog_exact sorts model Γ token alternatives chosen.candidate).mp listed
  cases chosen with
  | mk selected accepted =>
    change selected = realization.candidate named at same
    cases same
    exact ⟨named, realization, accepted, appears, rfl⟩

end Catalogue

section NativeRequest

open BoundSides (CubeSub)
open SignatureGeneratedComputations (Occurrence ReadingWithOutput)
open SignatureComputationScopes (State)
open SignatureLexicalTypeClosure (Value)
open SignatureOutputInferredSites (Request)

variable {signature : InterleavedSignature J} {registry : HeadResolution.Registry signature}
  {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,m} domains rows}
  {external : SignatureExternalProducts.Host.{m}} {full : FullTarget rows (domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier registry environment Value}
  {output : SignatureCompleteTerms.OutputReader environment Value}
  {state : State.{m} Value} {source : Occurrence registry}

set_option hygiene false in
local notation "Adapter" => SignatureCompleteSignature.termAdapter environment.localCompiler.identity external

variable (reading : ReadingWithOutput environment external full supplier Adapter output state.locals source)

/-- The native cube of the actual selection. For beta this is its
entire chosen computation cube in the originally decoded motive. -/
def nativeCube {d : Nat} (point : state.context.At d) : reading.target.At (source.degree d) :=
  match reading with
  | .elimination checked => (checked.inputs.motiveJudgement.elimination checked.kernel.arguments).apply point
  | .computation checked => checked.inputs.motiveJudgement.decoded.motive.beta point

theorem evaluate_projects {A : Presheaf.{m}} (project : Map reading.target A)
    {d : Nat} (point : state.context.At d) :
    reading.evaluate project point = project.apply (nativeCube reading point) := by
  cases reading with
  | elimination checked =>
    exact SignatureComputedBasedRows.elimination_exact checked.inputs.motiveJudgement project
      checked.kernel.arguments checked.kernel.expression point
  | computation checked =>
    exact SignatureComputedBasedRows.computation_exact checked.inputs.motiveJudgement project
      (.computation checked.inputs.motiveJudgement checked.inputs.bodyExpr checked.inputs.methodExpr) point

theorem evaluate_restriction_projects {A : Presheaf.{m}} (project : Map reading.target A)
    {d e : Nat} (point : state.context.At d) (sub : CubeSub (source.degree d) e) :
    A.restrict (reading.evaluate project point) sub =
      project.apply (reading.target.restrict (nativeCube reading point) sub) :=
  (congrArg (fun cube => A.restrict cube sub) (evaluate_projects reading project point)).trans
    (project.natural (nativeCube reading point) sub)

variable {SortLabel VarLabel : Type m} (sorts : Names SortLabel J.Obj) (model : Diagram.{m,m,m} J)
  (token : SortLabel) (alternatives : Alternatives sorts model reading.binder.scope token)
  (parameter : (degree : Nat) × state.context.At degree)
  (labels : SignatureInferredParameters.Labels VarLabel)
  (classes : SignatureInferredParameters.Classifies (J := J) (SortLabel := SortLabel) (VarLabel := VarLabel) state.context)
  (retain : Nat → Synthesized state.context → Bool) (sortEq : DecidableEq J.Obj)

set_option hygiene false in
local notation "NativeHost" => environment.localCompiler.identity

/-- Feed the actual output-aware inferred-site checker its result
catalogue from original written metadata and chosen native families. -/
def request : Request sorts model VarLabel state reading :=
  ⟨parameter, labels, classes, retain, sortEq, catalog sorts model reading.binder.scope token alternatives⟩

set_option hygiene false in
local notation "Request" => request reading sorts model token alternatives parameter labels classes retain sortEq

theorem request_readSort_iff :
    (Request).readSort.isSome ↔
      ∃ (named : sorts.Reference token) (realization : Realization model reading.binder.scope named.val),
        realization ∈ alternatives named ∧ (NativeHost).converts reading.motive.code realization.code :=
  resolve_iff sorts model reading.binder.scope token alternatives (NativeHost) reading.motive.code sortEq

/-- Actual inference needs the independent retained parameter trace
and a matching realization of the one written result name. -/
theorem request_infer_iff :
    (Request).infer.isSome ↔ Nonempty (Request).Trace ∧
      ∃ (named : sorts.Reference token) (realization : Realization model reading.binder.scope named.val),
        realization ∈ alternatives named ∧ (NativeHost).converts reading.motive.code realization.code := by
  rw [SignatureOutputInferredSites.Request.infer_iff]
  apply and_congr_right
  intro _
  exact (SignatureInferredResultSorts.resolve_iff (NativeHost) reading.motive.code sortEq
    (catalog sorts model reading.binder.scope token alternatives)).symm.trans
    (request_readSort_iff reading sorts model token alternatives parameter labels classes retain sortEq)

private theorem interpretation_exact
    {selected : Match (NativeHost) reading.motive.code sorts model}
    {named : sorts.Reference token} (realization : Realization model reading.binder.scope named.val)
    (accepted : (NativeHost).converts reading.motive.code realization.code)
    (which : selected = ⟨realization.candidate named, accepted⟩) :
    HEq selected.interpret (realization.atMotive ((NativeHost).sound accepted)) := by
  cases which
  rfl

private theorem result_evaluate_at
    {selected : Match (NativeHost) reading.motive.code sorts model}
    {named : sorts.Reference token} (realization : Realization model reading.binder.scope named.val)
    (accepted : (NativeHost).converts reading.motive.code realization.code)
    (which : selected = ⟨realization.candidate named, accepted⟩)
    {d : Nat} (point : state.context.At d) :
    HEq (reading.evaluate selected.interpret point)
      ((realization.atMotive ((NativeHost).sound accepted)).apply (nativeCube reading point)) := by
  cases which
  exact heq_of_eq (evaluate_projects reading _ point)

private theorem result_restrict_at
    {selected : Match (NativeHost) reading.motive.code sorts model}
    {named : sorts.Reference token} (realization : Realization model reading.binder.scope named.val)
    (accepted : (NativeHost).converts reading.motive.code realization.code)
    (which : selected = ⟨realization.candidate named, accepted⟩)
    {d e : Nat} (point : state.context.At d) (sub : CubeSub (source.degree d) e) :
    HEq ((model.carrier selected.candidate.sort).restrict (reading.evaluate selected.interpret point) sub)
      ((realization.atMotive ((NativeHost).sound accepted)).apply (reading.target.restrict (nativeCube reading point) sub)) := by
  cases which
  exact heq_of_eq (evaluate_restriction_projects reading _ point sub)

/-- A checked request retains the written result token and the exact
native projector, including every mixed or signed restriction of
the evaluated result. -/
theorem checked_result (checked : (Request).Checked) :
    ∃ (named : sorts.Reference token) (realization : Realization model reading.binder.scope named.val)
      (accepted : (NativeHost).converts reading.motive.code realization.code),
      realization ∈ alternatives named ∧ checked.result = ⟨realization.candidate named, accepted⟩ ∧
      checked.site.resultToken = token ∧ checked.site.resultSort = named.val ∧
      HEq checked.interpretation (realization.atMotive ((NativeHost).sound accepted)) ∧
      (∀ {d : Nat} (point : state.context.At d),
        HEq (reading.evaluate checked.interpretation point)
          ((realization.atMotive ((NativeHost).sound accepted)).apply (nativeCube reading point))) ∧
      (∀ {d e : Nat} (point : state.context.At d) (sub : CubeSub (source.degree d) e),
        HEq ((model.carrier checked.site.resultSort).restrict (reading.evaluate checked.interpretation point) sub)
          ((realization.atMotive ((NativeHost).sound accepted)).apply (reading.target.restrict (nativeCube reading point) sub))) := by
  obtain ⟨named, realization, accepted, listed, actual⟩ :=
    resolved_exact sorts model reading.binder.scope token alternatives (NativeHost) reading.motive.code sortEq checked.resultRead
  refine ⟨named, realization, accepted, listed, actual, ?_, ?_,
    interpretation_exact reading (sorts := sorts) (model := model) (token := token) realization accepted actual, ?_, ?_⟩
  · exact congrArg (fun entry => entry.candidate.token) actual
  · exact congrArg (fun entry => entry.candidate.sort) actual
  · exact result_evaluate_at reading (sorts := sorts) (model := model) (token := token) realization accepted actual
  · exact result_restrict_at reading (sorts := sorts) (model := model) (token := token) realization accepted actual

end NativeRequest

end
end NatCubical.Glue.Sections.SignatureNativeResultCatalogue
