import CubicalSignatureNativeResultCatalogue
import CubicalSignatureResultCatalogueReindex
import CubicalSignatureMemberChartDescent

namespace NatCubical.Glue.Sections.SignatureNativeResultReindex

open PrincipalMatching PrincipalMatching.DecodedConstructors
open DeclarativeRaw.Named (Names)
open SignatureIdentityCompiler (Context)
open SignatureSurface (Host)
open SignatureInferredResultSorts (Candidate Match resolve output_exact)
open SignatureNativeResultCatalogue (Realization Alternatives catalog catalog_exact)
open ConstructorIdentityIntegration
open SignatureMemberChartDescent (DegreewiseSurjective precompose_injective)

universe m a b

noncomputable section

variable {J : SortCategory.{m,m}} {model : Diagram.{m,m,m} J} {Γ Δ : Context.{m}}

/-- The exact displayed comparison with a named pullback composes
through the two actual parameter substitutions. -/
private theorem realized_compose {Base : Presheaf.{a}}
    (ambient : Displayed.{a,m} Base) (prior : Map Γ Base) (next : Map Δ Base) (change : Map Δ Γ)
    (indices : next = change.thenMap prior)
    {first : Displayed.{m+1,m} Γ} {last : Displayed.{m+1,m} Δ}
    (namesFirst : ambient.reindex prior = first) (namesLast : ambient.reindex next = last)
    (pulled : first.reindex change = last) :
    (first.realizedMap change pulled).value.thenMap (ambient.realizedMap prior namesFirst).value =
      (ambient.realizedMap next namesLast).value := by
  apply Map.equal_of_apply_eq
  intro degree point
  let baseMap := first.realizedMap change pulled
  let firstMap := ambient.realizedMap prior namesFirst
  let nextMap := ambient.realizedMap next namesLast
  let atFirst := baseMap.value.apply point
  apply Sigma.ext
  · exact (firstMap.over atFirst).trans
      ((congrArg prior.apply (baseMap.over point)).trans
        ((congrArg (fun map => map.apply point.1) indices).symm.trans (nextMap.over point).symm))
  · exact (ambient.realizedMap_value prior namesFirst atFirst).trans
      ((first.realizedMap_value change pulled point).trans (ambient.realizedMap_value next namesLast point).symm)

namespace Realization

variable {sort : J.Obj} (realization : Realization model Γ sort)

/-- Move only the evaluated structural index. A constant realization
keeps its chosen carrier composition verbatim. -/
def reindex (change : Map Δ Γ) : Realization model Δ sort :=
  match realization with
  | .constant kan => .constant kan
  | .indexed base arrow kan index => .indexed base arrow kan (change.thenMap index)

theorem code_reindex (change : Map Δ Γ) :
    (reindex realization change).code = change.thenMap realization.code := by
  cases realization with
  | constant kan => exact (SignatureInferredResultRealization.code_reindex kan change).symm
  | indexed _ _ kan index => exact (SignatureDependentResultRealization.code_base_change kan index change).symm

private theorem decode_reindex (change : Map Δ Γ) :
    (Russell.decodeFibrant realization.code).reindex change = Russell.decodeFibrant (reindex realization change).code :=
  (Russell.decodeFibrant_reindex realization.code change).trans
    (congrArg Russell.decodeFibrant (code_reindex realization change).symm)

/-- The source of the map is its actual reclassified target code. -/
def comparison (change : Map Δ Γ) :
    FamilyMap (Russell.decodeFibrant (reindex realization change).code).family.projection
      (Russell.decodeFibrant realization.code).family.projection change :=
  (Russell.decodeFibrant realization.code).family.realizedMap change
    (congrArg Fibrant.family (decode_reindex realization change))

/-- The projector on the actual reclassified family reads the
original carrier cube through its exact decoded comparison. -/
theorem project_reindex (change : Map Δ Γ) :
    (comparison realization change).value.thenMap realization.project =
      (reindex realization change).project := by
  cases realization with
  | constant kan =>
    let ambient := SignatureInferredResultRealization.ambient (model.carrier sort) kan
    have exactName : MemberInput.terminalMap Δ = change.thenMap (MemberInput.terminalMap Γ) :=
      Map.equal_of_apply_eq fun _ => rfl
    have aligned := realized_compose ambient.family (MemberInput.terminalMap Γ) (MemberInput.terminalMap Δ)
      change exactName (MemberInput.local_agrees (Γ := Γ) ambient) (MemberInput.local_agrees (Γ := Δ) ambient)
      (congrArg Fibrant.family (decode_reindex (.constant kan : Realization model Γ sort) change))
    apply Map.equal_of_apply_eq
    intro degree point
    exact congrArg (SignatureInferredResultRealization.unpack (model.carrier sort)).apply
      (congrArg (fun map => map.apply point) aligned)
  | indexed base arrow kan index =>
    let ambient := SignatureDependentResultRealization.ambient (model.arrow arrow) kan
    have prior := (congrArg Fibrant.family (Russell.decodeFibrant_classify (ambient.reindex index)).symm)
    have next := (congrArg Fibrant.family (Russell.decodeFibrant_classify (ambient.reindex (change.thenMap index))).symm)
    have aligned := realized_compose ambient.family index (change.thenMap index) change rfl prior next
      (congrArg Fibrant.family (decode_reindex (.indexed base arrow kan index : Realization model Γ sort) change))
    apply Map.equal_of_apply_eq
    intro degree point
    exact congrArg (SignatureDependentResultRealization.unpack (model.arrow arrow)).apply
      (congrArg (fun map => map.apply point) aligned)

private theorem realized_cast {source : Fibrant.{m+1,m} Γ} {target : Fibrant.{m+1,m} Δ} {A : Presheaf.{b}}
    (change : Map Δ Γ) (agrees : source.reindex change = target) (value : Map source.family.total A) :
    cast (congrArg (fun family : Fibrant.{m+1,m} Δ => Map family.family.total A) agrees)
      ((source.family.reindexFamilyMap change).value.thenMap value) =
      (source.family.realizedMap change (congrArg Fibrant.family agrees)).value.thenMap value := by
  cases agrees
  rfl

private theorem candidate_eq {SortLabel : Type m} {sorts : Names SortLabel J.Obj} {token : SortLabel}
    (named : sorts.Reference token) {first next : Map Δ russellUniverse.{m}}
    (same : first = next)
    (projectFirst : Map (Russell.decodeFibrant first).family.total (model.carrier named.val))
    (projectNext : Map (Russell.decodeFibrant next).family.total (model.carrier named.val))
    (project : cast (congrArg (fun code => Map (Russell.decodeFibrant code).family.total (model.carrier named.val)) same)
      projectFirst = projectNext) :
    (⟨token, named.val, named.property, first, projectFirst⟩ : Candidate sorts model Δ) =
      ⟨token, named.val, named.property, next, projectNext⟩ := by
  cases same
  cases project
  rfl

/-- Literal candidate replay, including the source proof's actual
reindexed projector, follows from the native action on realizations. -/
theorem candidate_reindex {SortLabel : Type m} {sorts : Names SortLabel J.Obj} {token : SortLabel}
    (named : sorts.Reference token) (original : Realization model Γ named.val) (change : Map Δ Γ) :
    (reindex original change).candidate named = (original.candidate named).reindex change := by
  apply candidate_eq named (code_reindex original change)
  rw [← project_reindex original change]
  unfold comparison
  rw (config := {transparency := .default}) [← realized_cast change (decode_reindex original change) original.project, cast_cast]
  rfl

end Realization

section Catalogue

variable {SortLabel : Type m} (sorts : Names SortLabel J.Obj) (model : Diagram.{m,m,m} J)
  (token : SortLabel) (written : Alternatives sorts model Γ token) (change : Map Δ Γ)

/-- Keep the written order and use the same declaration lookup. -/
def reindexAlternatives : Alternatives sorts model Δ token :=
  fun named => (written named).map (fun realization => Realization.reindex realization change)

/-- The real target catalogue is literally the reindexed candidate list,
including all alternatives and their exact decoded projectors. -/
theorem catalog_reindex :
    catalog sorts model Δ token (reindexAlternatives sorts model token written change) =
      (catalog sorts model Γ token written).map (fun candidate => candidate.reindex change) := by
  unfold catalog reindexAlternatives
  cases sorts.read token with
  | none => rfl
  | some named =>
    simp only [List.map_map]
    exact congrArg (fun f => List.map f (written named))
      (funext fun realization => Realization.candidate_reindex named realization change)

variable (host : Host.{m}) (motive : Map Γ russellUniverse.{m})

/-- Exact replay of the selected alternative needs conversion
preservation and reflection only for the actual written entries. -/
def ConversionAt : Prop :=
  ∀ (named : sorts.Reference token) (realization : Realization model Γ named.val),
    realization ∈ written named →
      (host.converts (change.thenMap motive) (Realization.reindex realization change).code ↔
        host.converts motive realization.code)

theorem ConversionAt.of_surjective (onto : DegreewiseSurjective change)
    (priorReflexive : host.converts motive motive)
    (nextReflexive : host.converts (change.thenMap motive) (change.thenMap motive)) :
    ConversionAt sorts model token written change host motive := by
  intro named realization _
  rw [Realization.code_reindex realization change]
  constructor
  · intro found
    have exactName := precompose_injective change onto (host.sound found)
    exact exactName ▸ priorReflexive
  · intro found
    have exactName := congrArg change.thenMap (host.sound found)
    exact exactName ▸ nextReflexive

/-- Supply the catalogue conversion field of the actual request
pullback from the law over its written native realizations. -/
theorem candidateConversions (converts : ConversionAt sorts model token written change host motive) :
    ∀ candidate ∈ catalog sorts model Γ token written,
      host.converts (change.thenMap motive) (change.thenMap candidate.code) ↔ host.converts motive candidate.code := by
  intro candidate listed
  obtain ⟨named, realization, present, rfl⟩ := (catalog_exact sorts model Γ token written candidate).mp listed
  change host.converts (change.thenMap motive) (change.thenMap realization.code) ↔ host.converts motive realization.code
  rw [← Realization.code_reindex realization change]
  exact converts named realization present

variable (sortEq : DecidableEq J.Obj)

set_option hygiene false in
local notation "Original" => catalog sorts model Γ token written
set_option hygiene false in
local notation "Moved" => catalog sorts model Δ token (reindexAlternatives sorts model token written change)

/-- For success alone a fixed written sort only needs forward
conversion. Reflection controls the first selected alternative. -/
theorem resolve_present_of_forward
    (forward : ∀ (named : sorts.Reference token) (realization : Realization model Γ named.val),
      realization ∈ written named → host.converts motive realization.code →
        host.converts (change.thenMap motive) (Realization.reindex realization change).code)
    (found : (resolve host motive sortEq (Original)).isSome) :
    (resolve host (change.thenMap motive) sortEq (Moved)).isSome := by
  obtain ⟨named, realization, listed, accepted⟩ :=
    (SignatureNativeResultCatalogue.resolve_iff sorts model Γ token written host motive sortEq).mp found
  exact (SignatureNativeResultCatalogue.resolve_iff sorts model Δ token
    (reindexAlternatives sorts model token written change) host (change.thenMap motive) sortEq).mpr
      ⟨named, Realization.reindex realization change, List.mem_map.mpr ⟨realization, listed, rfl⟩,
        forward named realization listed accepted⟩

/-- The actual target resolver keeps the selected projected match
by replaying the ordered catalogue, including declined queries. -/
theorem resolve_reindex (converts : ConversionAt sorts model token written change host motive) :
    resolve host (change.thenMap motive) sortEq (Moved) =
      (resolve host motive sortEq (Original)).attach.map (fun selected =>
        SignatureInferredResultSorts.reindexListed host motive (Original) change
          (candidateConversions sorts model token written change host motive converts) selected.val
          ((output_exact host motive sortEq (Original) selected.property).1)) := by
  rw [catalog_reindex sorts model token written change]
  exact SignatureInferredResultSorts.resolve_map_exact host motive (Original) change
    (candidateConversions sorts model token written change host motive converts) sortEq

/-- If the native motive has its own checked target name, selection
still returns exactly the moved original candidate rather than a
newly chosen realization. -/
theorem resolve_rechecks_at {nextMotive : Map Δ russellUniverse.{m}}
    (motiveExact : change.thenMap motive = nextMotive)
    (converts : ConversionAt sorts model token written change host motive)
    {selected : Match host motive sorts model} (found : resolve host motive sortEq (Original) = some selected) :
    ∃ shifted : Match host nextMotive sorts model, resolve host nextMotive sortEq (Moved) = some shifted ∧
      shifted.candidate = selected.candidate.reindex change := by
  subst nextMotive
  rw [catalog_reindex sorts model token written change]
  let stable := candidateConversions sorts model token written change host motive converts
  let moved := SignatureInferredResultSorts.reindexListed host motive (Original) change stable selected
    ((output_exact host motive sortEq (Original) found).1)
  exact ⟨moved, SignatureInferredResultSorts.resolve_reindex_replay host motive (Original) change stable sortEq found, rfl⟩

end Catalogue

end
end NatCubical.Glue.Sections.SignatureNativeResultReindex
