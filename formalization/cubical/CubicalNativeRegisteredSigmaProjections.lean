import CubicalNativeDefinitiveOrdinaryHeads
import CubicalNativeSourceFormationRegistration
import CubicalNativeRegisteredRootResponses

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof.NatNormalization.RegisteredSigmaProjections

open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)
open GeneratedFormation (Certificate Payload)
open GeneratedFormation.SourceRegistration (Compare Table Registered buildProof proofFields headFields siteFields siteFields_listed headFields_listed)
open RecursiveSystemTerms (pack)
open RecursiveSystemTerms.DependentNat.Unified
open RecursiveSystemTerms.DependentNat.Unified.ResidualReceiptCatalogue (ScopedProof)
open NativeJudgement.StepSearch (Inspection)

set_option maxHeartbeats 1300000

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n}

/-- The root itself lists every primitive of its exact formation,
    independent of whether the principal rule contracts. -/
theorem rootFormation_listed (proof : NativeCutProof scope) {item : Payload}
    (listed : item ∈ GeneratedFormation.Inventory.fields proof.proof.formation) : item ∈ proofFields proof := by
  apply siteFields_listed proof (site := ScopedProof.ofProof proof)
  · rw [AdaptiveResidualDecisions.premises.eq_def]
    exact List.mem_cons_self
  · exact List.mem_append_left _ listed

private theorem allowCuts_formation {D : Small c} {datum : Section D} (proof : NativeJudgement false scope datum) :
    proof.allowCuts.formation = proof.formation := by
  rw [← proof.allowCuts.eliminate_formation, NativeJudgement.allowCuts_eliminate]

variable {D : Small c} {E : Small D.family.total}
  {left : Section D} {right : Section (E.reindex left.member)}
  (lhs : NativeJudgement false scope left) (rhs : NativeJudgement false scope right)
  (probe : Compare) (initial : Table)

section FirstProjection

variable (selected : Derivation c D) (tail : Derivation D.family.total E)

abbrev firstProof : NativeCutProof scope :=
  pack (.first selected (.pair tail lhs.allowCuts rhs.allowCuts))

private theorem first_pair_listed : ScopedProof.ofProof (pack (.pair tail lhs.allowCuts rhs.allowCuts)) ∈
    AdaptiveResidualDecisions.premises (firstProof lhs rhs selected tail).proof := by
  change _ ∈ AdaptiveResidualDecisions.premises (.first selected (.pair tail lhs.allowCuts rhs.allowCuts))
  rw [AdaptiveResidualDecisions.premises.eq_def]
  apply List.mem_cons_of_mem
  change _ ∈ AdaptiveResidualDecisions.premises (.pair tail lhs.allowCuts rhs.allowCuts)
  rw [AdaptiveResidualDecisions.premises.eq_def]
  exact List.mem_cons_self

/-- One inventory contains the requested first projection domain,
    the separately written domain of the actual pair, and its true
    codomain as a chosen small type. -/
theorem first_covered (registered : Registered probe initial (proofFields (firstProof lhs rhs selected tail))) :
    DefinitiveOrdinaryHeads.Covered registered.registry.table.names (firstProof lhs rhs selected tail).proof := by
  obtain ⟨selectedCert⟩ := registered.certificate selected fun item needed =>
    rootFormation_listed (firstProof lhs rhs selected tail) needed
  obtain ⟨familyCert⟩ := registered.certificate (.given E) fun item needed =>
    headFields_listed (firstProof lhs rhs selected tail) needed
  obtain ⟨actualCert⟩ := registered.certificate lhs.allowCuts.formation fun item needed => by
    apply siteFields_listed (firstProof lhs rhs selected tail)
      (site := ScopedProof.ofProof (pack (.pair tail lhs.allowCuts rhs.allowCuts)))
      (first_pair_listed lhs rhs selected tail)
    apply List.mem_append_left
    change item ∈ GeneratedFormation.Inventory.fields lhs.allowCuts.formation ++ GeneratedFormation.Inventory.fields tail
    exact List.mem_append_left _ needed
  by_cases same : lhs.formation = selected
  · exact .first selectedCert familyCert same
  · exact .firstMismatch selectedCert actualCert (fun equals => same ((allowCuts_formation lhs).symm.trans equals.symm))

end FirstProjection

section SecondProjection

variable (selected supplied : Derivation D.family.total E)

abbrev secondProof : NativeCutProof scope :=
  pack (.second selected (.pair supplied lhs.allowCuts rhs.allowCuts))

private theorem second_pair_listed : ScopedProof.ofProof (pack (.pair supplied lhs.allowCuts rhs.allowCuts)) ∈
    AdaptiveResidualDecisions.premises (secondProof lhs rhs selected supplied).proof := by
  change _ ∈ AdaptiveResidualDecisions.premises (.second selected (.pair supplied lhs.allowCuts rhs.allowCuts))
  rw [AdaptiveResidualDecisions.premises.eq_def]
  apply List.mem_cons_of_mem
  change _ ∈ AdaptiveResidualDecisions.premises (.pair supplied lhs.allowCuts rhs.allowCuts)
  rw [AdaptiveResidualDecisions.premises.eq_def]
  exact List.mem_cons_self

private theorem second_right_listed : ScopedProof.ofProof (pack rhs.allowCuts) ∈
    AdaptiveResidualDecisions.premises (secondProof lhs rhs selected supplied).proof := by
  change _ ∈ AdaptiveResidualDecisions.premises (.second selected (.pair supplied lhs.allowCuts rhs.allowCuts))
  rw [AdaptiveResidualDecisions.premises.eq_def]
  apply List.mem_cons_of_mem
  change _ ∈ AdaptiveResidualDecisions.premises (.pair supplied lhs.allowCuts rhs.allowCuts)
  rw [AdaptiveResidualDecisions.premises.eq_def]
  apply List.mem_cons_of_mem
  apply List.mem_append_right
  rw [AdaptiveResidualDecisions.premises.eq_def]
  exact List.mem_cons_self

/-- The dependent result formation required by the ordinary head
    is already listed by the root's computed first projection. -/
theorem second_pull_listed {item : Payload} (needed : item ∈ GeneratedFormation.Inventory.fields (.pull selected left.member)) :
    item ∈ proofFields (secondProof lhs rhs selected supplied) := by
  apply rootFormation_listed (secondProof lhs rhs selected supplied)
  change item ∈ GeneratedFormation.Inventory.fields (.pull selected (sigmaFirst (pairTerm left right)).member)
  simp only [GeneratedFormation.Inventory.fields, sigma_beta_first]
  simpa only [GeneratedFormation.Inventory.fields] using needed

/-- The exact expected pull and actual right formation are both
    certified from the same inventory when the selected tail agrees.
    If the tail is different, its genuine comparison is still available. -/
theorem second_covered (registered : Registered probe initial (proofFields (secondProof lhs rhs selected supplied))) :
    DefinitiveOrdinaryHeads.Covered registered.registry.table.names (secondProof lhs rhs selected supplied).proof := by
  obtain ⟨selectedCert⟩ := registered.certificate selected fun item needed =>
    headFields_listed (secondProof lhs rhs selected supplied) (List.mem_cons_of_mem _ needed)
  by_cases same : selected = supplied
  · subst supplied
    obtain ⟨domainCert⟩ := registered.certificate (.given D) fun item needed => by
      apply headFields_listed (secondProof lhs rhs selected selected)
      exact List.mem_singleton.mp needed ▸ List.mem_cons_self
    obtain ⟨rightCert⟩ := registered.certificate rhs.formation fun item needed => by
      apply siteFields_listed (secondProof lhs rhs selected selected)
        (site := ScopedProof.ofProof (pack rhs.allowCuts)) (second_right_listed lhs rhs selected selected)
      apply List.mem_append_left
      change item ∈ GeneratedFormation.Inventory.fields rhs.allowCuts.formation
      rwa [allowCuts_formation]
    obtain ⟨required⟩ := registered.certificate (.pull selected left.member) fun _ needed =>
      second_pull_listed lhs rhs selected selected needed
    exact .second domainCert selectedCert rightCert required
  · obtain ⟨suppliedCert⟩ := registered.certificate supplied fun item needed => by
      apply siteFields_listed (secondProof lhs rhs selected supplied)
        (site := ScopedProof.ofProof (pack (.pair supplied lhs.allowCuts rhs.allowCuts)))
        (second_pair_listed lhs rhs selected supplied)
      apply List.mem_append_left
      change item ∈ GeneratedFormation.Inventory.fields lhs.allowCuts.formation ++ GeneratedFormation.Inventory.fields supplied
      exact List.mem_append_right _ needed
    exact .secondMismatch selectedCert suppliedCert same

end SecondProjection

section Inspection

/-- Freshly resolve the finite inventory of the actual proof and run
    the original definitive ordinary query. -/
def inspect {A : Small c} {value : Section A} (proof : NativeJudgement true scope value) :
    Option (Inspection strategyRoots.moves proof) :=
  (buildProof probe initial (pack proof)).bind fun registered =>
    PartialPrincipalSearch.inspectHead (DefinitiveOrdinaryHeads.query registered.registry.resolve) proof

/-- Successful source registration suffices for the original solver
    on every first projection of a cut-free literal pair. -/
theorem first_available (selected : Derivation c D) (tail : Derivation D.family.total E)
    (ready : (buildProof probe initial (firstProof lhs rhs selected tail)).isSome = true) :
    (inspect probe initial (firstProof lhs rhs selected tail).proof).isSome = true := by
  obtain ⟨registered, found⟩ := Option.isSome_iff_exists.mp ready
  have reread : buildProof probe initial (pack (firstProof lhs rhs selected tail).proof) = some registered := found
  unfold inspect
  rw [reread]
  change (PartialPrincipalSearch.inspectHead (DefinitiveOrdinaryHeads.query registered.registry.resolve)
    (firstProof lhs rhs selected tail).proof).isSome = true
  unfold PartialPrincipalSearch.inspectHead
  rw [dite_eq_left (show principalHead (firstProof lhs rhs selected tail).proof = true from rfl)]
  exact DefinitiveOrdinaryHeads.covered_inspects registered.registry.resolve registered.registry.complete _
    (first_covered lhs rhs probe initial selected tail registered) rfl

/-- Successful source registration suffices for second projections
    too, including a mismatched tail or independently stored result. -/
theorem second_available (selected supplied : Derivation D.family.total E)
    (ready : (buildProof probe initial (secondProof lhs rhs selected supplied)).isSome = true) :
    (inspect probe initial (secondProof lhs rhs selected supplied).proof).isSome = true := by
  obtain ⟨registered, found⟩ := Option.isSome_iff_exists.mp ready
  have reread : buildProof probe initial (pack (secondProof lhs rhs selected supplied).proof) = some registered := found
  unfold inspect
  rw [reread]
  change (PartialPrincipalSearch.inspectHead (DefinitiveOrdinaryHeads.query registered.registry.resolve)
    (secondProof lhs rhs selected supplied).proof).isSome = true
  unfold PartialPrincipalSearch.inspectHead
  rw [dite_eq_left (show principalHead (secondProof lhs rhs selected supplied).proof = true from rfl)]
  exact DefinitiveOrdinaryHeads.covered_inspects registered.registry.resolve registered.registry.complete _
    (second_covered lhs rhs probe initial selected supplied registered) rfl


open PartialPrincipalSearch (Query)
open Integrated.Partial (LocalChecks)

private def projectedPair : {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} →
    {type : Small c} → {value : Section type} → NativeJudgement true scope value → Bool
  | _, _, _, _, _, .first _ operand | _, _, _, _, _, .second _ operand => (AutomaticSigma.pairView operand).isSome
  | _, _, _, _, _, _ => false

/-- Only a literal pair under a written projection requests a fresh
    Σ inspection in this ordinary solver extension. -/
def query : Query :=
  fun before _ => if projectedPair before then inspect probe initial before else none

/-- Preserve every answered old ordinary query and consult the fresh
    proof inventory only for an unanswered Σ projection. -/
def withSigma (checks : LocalChecks) : LocalChecks :=
  {checks with ordinary := fun before eligible =>
    (checks.ordinary before eligible).orElse fun _ => query probe initial before eligible }

theorem withSigma_retains {type : Small c} {value : Section type}
    (checks : LocalChecks) (proof : NativeJudgement true scope value)
    (eligible : principalHead proof = true) {result : Inspection strategyRoots.moves proof}
    (found : checks.ordinary proof eligible = some result) :
    (withSigma probe initial checks).ordinary proof eligible = some result := by
  simp only [withSigma, found, Option.orElse_some]

theorem withSigma_fallback {type : Small c} {value : Section type}
    (checks : LocalChecks) (proof : NativeJudgement true scope value)
    (eligible : principalHead proof = true) (missing : checks.ordinary proof eligible = none) :
    (withSigma probe initial checks).ordinary proof eligible = query probe initial proof eligible := by
  simp only [withSigma, missing, Option.orElse_none]

private theorem hasAvailableFallback {A : Type 1} (old fresh : Option A) (available : fresh.isSome = true) :
    (old.orElse fun _ => fresh).isSome = true := by
  cases old
  · exact available
  · rfl

theorem withSigma_first (checks : LocalChecks) (selected : Derivation c D) (tail : Derivation D.family.total E)
    (ready : (buildProof probe initial (firstProof lhs rhs selected tail)).isSome = true) :
    ((withSigma probe initial checks).ordinary (firstProof lhs rhs selected tail).proof rfl).isSome = true := by
  unfold withSigma
  exact hasAvailableFallback _ _ (first_available lhs rhs probe initial selected tail ready)

theorem withSigma_second (checks : LocalChecks) (selected supplied : Derivation D.family.total E)
    (ready : (buildProof probe initial (secondProof lhs rhs selected supplied)).isSome = true) :
    ((withSigma probe initial checks).ordinary (secondProof lhs rhs selected supplied).proof rfl).isSome = true := by
  unfold withSigma
  exact hasAvailableFallback _ _ (second_available lhs rhs probe initial selected supplied ready)

end Inspection

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof.NatNormalization.RegisteredSigmaProjections
