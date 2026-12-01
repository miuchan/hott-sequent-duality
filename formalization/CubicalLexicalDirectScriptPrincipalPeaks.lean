import CubicalLexicalDirectScriptCriticalPeaks
import CubicalLexicalDirectPrincipalOverlaps
import CubicalLexicalDirectPrincipalAnnotationPeaks

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open BoundSides (Dimension)
open SimpleFunctions (ReductionJoin ReductionPath)
open Lexical (SubstitutionContext)

variable {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}
variable {host : Host}

theorem scriptComputation_includesPrincipal (host : Host) : IncludesPrincipal (scriptComputationRules host) host :=
  fun move => .inl (.inl (.inl (.inl (.inl (.inl move)))))

theorem ScriptEquivalent.principalIntro_iff {first next : CutSource scope decls}
    (same : ScriptEquivalent first next) : PrincipalIntroSource first ↔ PrincipalIntroSource next := by
  induction same with
  | symm _ ih => exact ih.symm
  | trans _ _ first next => exact first.trans next
  | _ => rfl

/-- The administrative rules cannot change a visible principal
introduction shell, even when a repair is replayed from a different
script. The remaining shell move is the written Path annotation. -/
theorem scriptComputation_introRoot_is_annotation {first next : CutSource scope decls}
    (move : (scriptComputationRules host).moves first next) (shell : PrincipalIntroSource first) :
    AnnotationRoot first next := by
  rcases move with (((((principal | fusion) | repair) | erase) | bridge) | alias) | annotation
  · cases principal <;> exact shell.elim
  · cases fusion <;> exact shell.elim
  · obtain ⟨_, retained, reencoded⟩ := repair
    exact ((withEndpointRepair_excludesIntro host) (.inr retained) (reencoded.principalIntro_iff.mpr shell)).elim
  · cases erase
    exact shell.elim
  · cases bridge with
    | bridge erase fusion =>
      cases erase
      cases fusion
      exact shell.elim
  · cases alias
    exact shell.elim
  · exact annotation

def IntroRootIsAnnotation (rule : RootRelation) : Prop :=
  ∀ {localContext : Presheaf.{0}} {n : Nat} {localScope : Telescope localContext n}
    {localDecls : VariableDeclarations localScope} {first next : CutSource localScope localDecls},
    rule.moves first next → PrincipalIntroSource first → AnnotationRoot first next

theorem IntroRootIsAnnotation.excludesOrdinary {rule : RootRelation} (visible : IntroRootIsAnnotation rule) :
    ExcludesPrincipalIntroWithoutDeclaredPath rule := by
  intro _ _ _ _ first next move ordinary
  have isIntro : PrincipalIntroSource first := by
    cases first <;> first | exact ordinary | exact ordinary.elim
  have annotation := visible move isIntro
  cases annotation <;> exact ordinary

theorem scriptComputation_excludesOrdinaryIntro (host : Host) :
    ExcludesPrincipalIntroWithoutDeclaredPath (scriptComputationRules host) :=
  IntroRootIsAnnotation.excludesOrdinary (fun move shell => scriptComputation_introRoot_is_annotation move shell)

section Declared

variable {family : Expr .formation count (scope.dimensionCount + 1)}
variable {lower upper : CutSource scope decls}
variable {body : CutSource scope.dimension decls.dimensionExtension}

/-- A step at the declared Path introduction either changes one
of its checked endpoints or body, or changes the family annotation
at the visible shell. -/
private theorem pathAt_step_for_annotations {rule : RootRelation}
    (visible : IntroRootIsAnnotation rule) {target : CutSource scope decls}
    (step : ContextStep rule (.pathAt family lower upper body) target) :
    (∃ nextLower nextUpper nextBody, target = .pathAt family nextLower nextUpper nextBody ∧
      ContextSteps rule lower nextLower ∧ ContextSteps rule upper nextUpper ∧
      ContextSteps rule body nextBody) ∨
    (∃ nextFamily, UniverseReduction.Step family nextFamily ∧
      rule.moves (.pathAt family lower upper body) (.pathAt nextFamily lower upper body) ∧
      target = .pathAt nextFamily lower upper body) := by
  cases step with
  | root edge =>
    have changes := visible edge True.intro
    cases changes with
    | pathAt _ _ _ familyStep => exact .inr ⟨_, familyStep, edge, rfl⟩
  | pathLower _ _ _ inner => exact .inl ⟨_, _, _, rfl, .single inner, .refl _, .refl _⟩
  | pathUpper _ _ _ inner => exact .inl ⟨_, _, _, rfl, .refl _, .single inner, .refl _⟩
  | pathBody _ _ _ inner => exact .inl ⟨_, _, _, rfl, .refl _, .refl _, .single inner⟩

end Declared

def VisiblePathFamilyChange (source target : CutSource scope decls) : Prop :=
  match source with
  | .pathApply (.pathAt family lower upper body) position =>
    ∃ nextFamily, UniverseReduction.Step family nextFamily ∧
      target = .pathApply (.pathAt nextFamily lower upper body) position
  | _ => False

def VisiblePathFamilyRootChange (rule : RootRelation) (source target : CutSource scope decls) : Prop :=
  match source with
  | .pathApply (.pathAt family lower upper body) position =>
    ∃ nextFamily, UniverseReduction.Step family nextFamily ∧
      rule.moves (.pathAt family lower upper body) (.pathAt nextFamily lower upper body) ∧
      target = .pathApply (.pathAt nextFamily lower upper body) position
  | _ => False

theorem VisiblePathFamilyRootChange.forget {rule : RootRelation} {source next : CutSource scope decls}
    (change : VisiblePathFamilyRootChange rule source next) : VisiblePathFamilyChange source next := by
  cases source with
  | pathApply term position =>
    cases term with
    | pathAt family lower upper body =>
      obtain ⟨_, step, _, rfl⟩ := change
      exact ⟨_, step, rfl⟩
    | _ => simp [VisiblePathFamilyRootChange] at change
  | _ => simp [VisiblePathFamilyRootChange] at change

/-- For actual principal rules, every properly nested competitor is
resolved unless it changes the visible declared Path family.
An alternative rule at the very same root is recorded separately. -/
theorem PrincipalRoot.inner_join_cases_with_annotation_root {rule : RootRelation}
    (sound : RootSound rule host) (includes : IncludesPrincipal rule host)
    (visible : IntroRootIsAnnotation rule) {source first next : CutSource scope decls}
    (principal : PrincipalRoot host source first) (competing : ContextStep rule source next) :
    rule.moves source next ∨ ReductionJoin (ContextStep rule) first next ∨ VisiblePathFamilyRootChange rule source next := by
  have excludes : ExcludesPrincipalIntroWithoutDeclaredPath rule := visible.excludesOrdinary
  by_cases nonpath : NonPathPrincipalSource source
  · exact (principal.nonPath_inner_join_withoutDeclaredPath sound includes excludes nonpath competing).imp id Or.inl
  cases principal with
  | path bodyAt position =>
    cases competing with
    | root atRoot => exact .inl atRoot
    | pathApply _ inner =>
      cases inner with
      | root atRoot => exact (excludes atRoot True.intro).elim
      | pathAbstract step =>
        obtain ⟨checked, path⟩ := computedPath_beta_operand sound bodyAt position (.single step)
        exact .inr (.inl ⟨_, path, .single (.root (includes checked))⟩)
  | declaredPath familyAt lowerAt upperAt bodyAt checked position =>
    cases competing with
    | root atRoot => exact .inl atRoot
    | pathApply _ inner =>
      rcases pathAt_step_for_annotations visible inner with operands | annotation
      · obtain ⟨_, _, _, rfl, left, right, line⟩ := operands
        obtain ⟨moved, path⟩ := declaredPath_beta_operands sound familyAt lowerAt upperAt bodyAt checked position left right line
        exact .inr (.inl ⟨_, path, .single (.root (includes moved))⟩)
      · obtain ⟨_, changed, actual, rfl⟩ := annotation
        exact .inr (.inr ⟨_, changed, actual, rfl⟩)
  | endpoint familyAt lowerAt upperAt bodyAt checked position side atEnd endpointAt =>
    cases competing with
    | root atRoot => exact .inl atRoot
    | pathApply _ inner =>
      rcases pathAt_step_for_annotations visible inner with operands | annotation
      · obtain ⟨_, _, _, rfl, left, right, line⟩ := operands
        obtain ⟨moved, path⟩ := declaredPath_endpoint_operands sound familyAt lowerAt upperAt bodyAt checked
          position side atEnd endpointAt left right line
        exact .inr (.inl ⟨_, path, .single (.root (includes moved))⟩)
      · obtain ⟨_, changed, actual, rfl⟩ := annotation
        exact .inr (.inr ⟨_, changed, actual, rfl⟩)
  | _ => exact (nonpath True.intro).elim

theorem PrincipalRoot.inner_join_cases_for_annotation_rules {rule : RootRelation}
    (sound : RootSound rule host) (includes : IncludesPrincipal rule host)
    (visible : IntroRootIsAnnotation rule) {source first next : CutSource scope decls}
    (principal : PrincipalRoot host source first) (competing : ContextStep rule source next) :
    rule.moves source next ∨ ReductionJoin (ContextStep rule) first next ∨ VisiblePathFamilyChange source next :=
  (principal.inner_join_cases_with_annotation_root sound includes visible competing).imp id
    (fun cases => cases.imp id VisiblePathFamilyRootChange.forget)

theorem PrincipalRoot.scriptComputation_inner_join_cases {source first next : CutSource scope decls}
    (annotationSound : RootSound annotationRules host)
    (principal : PrincipalRoot host source first) (competing : ContextStep (scriptComputationRules host) source next) :
    (scriptComputationRules host).moves source next ∨
      ReductionJoin (ContextStep (scriptComputationRules host)) first next ∨ VisiblePathFamilyChange source next :=
  inner_join_cases_for_annotation_rules (scriptComputation_sound host annotationSound)
    (scriptComputation_includesPrincipal host) (fun move shell => scriptComputation_introRoot_is_annotation move shell)
    principal competing

def PrincipalRedexHead : {localContext : Presheaf.{0}} → {n : Nat} →
    {localScope : Telescope localContext n} → {localDecls : VariableDeclarations localScope} →
      CutSource localScope localDecls → Prop
  | _, _, _, _, .pathApply _ _ => True
  | _, _, _, _, written => NonPathPrincipalSource written

theorem ScriptEquivalent.principalRedexHead_iff {first next : CutSource scope decls}
    (same : ScriptEquivalent first next) : PrincipalRedexHead first ↔ PrincipalRedexHead next := by
  induction same with
  | symm _ ih => exact ih.symm
  | trans _ _ first next => exact first.trans next
  | _ => rfl

def VisibleKanFamilyChange (source target : CutSource scope decls) : Prop :=
  match source with
  | .compose family cap guards walls =>
    ∃ nextFamily, UniverseReduction.Step family nextFamily ∧ target = .compose nextFamily cap guards walls
  | _ => False

/-- At the source of a principal root, a competing root is either
another principal rule or a written family change at a Kan box. -/
theorem PrincipalRoot.scriptComputation_competing_root_cases {source first next : CutSource scope decls}
    (principal : PrincipalRoot host source first) (competing : (scriptComputationRules host).moves source next) :
    PrincipalRoot host source next ∨ VisibleKanFamilyChange source next := by
  have head : PrincipalRedexHead source := by
    cases principal <;> exact True.intro
  rcases competing with (((((actual | fusion) | repair) | erase) | bridge) | alias) | annotation
  · exact .inl actual
  · cases fusion <;> exact head.elim
  · obtain ⟨_, retained, reencoded⟩ := repair
    have prior := reencoded.principalRedexHead_iff.mpr head
    cases retained with
    | toEndpoint fork _ =>
      rw [fork.betaShape] at prior
      exact prior.elim
    | toBeta fork _ =>
      obtain ⟨_, _, exactSource⟩ := fork.endpointShape
      rw [exactSource] at prior
      exact prior.elim
  · cases erase
    exact head.elim
  · cases bridge with
    | bridge erase fusion =>
      cases erase
      cases fusion
      exact head.elim
  · cases alias
    exact head.elim
  · cases annotation
    case compose => exact .inr ⟨_, by assumption, rfl⟩
    all_goals exact head.elim

private theorem ContextSteps.canonical_to_scriptQuotient {first next : CutSource scope decls}
    (path : ContextSteps (canonicalSourceRules host) first next) :
    ReductionPath (QuotientScriptStep (scriptComputationRules host)) (scriptClass first) (scriptClass next) := by
  have oldQuotient : ReductionPath (QuotientScriptStep (mixedSourceRules (canonicalSourceWithFusionBridge host)))
      (scriptClass first) (scriptClass next) := by
    apply path.lift scriptClass
    intro start finish step
    have widened : ContextStep (mixedSourceRules (canonicalSourceWithFusionBridge host)) start finish :=
      step.weakenRoots (fun move => Or.inl (Or.inl move))
    exact .single ⟨start, finish, widened, rfl, rfl⟩
  obtain ⟨_, moved, reached⟩ := canonicalMixed_path_replays oldQuotient rfl
  exact reached ▸ moved.lift scriptClass (fun move => .single ⟨_, _, move, rfl, rfl⟩)

def OppositeDeclaredEndpointPair (source first next : CutSource scope decls) : Prop :=
  match source with
  | .pathApply (.pathAt _ lower upper _) position =>
    OppositeEndpointPeak scope position lower upper first next
  | _ => False

/-- For two principal roots the remaining comparisons are full
Kan walls and opposite Path endpoints over a pointwise empty face.
The other literal joins reflect in the strict script calculus. -/
theorem PrincipalRoot.scriptComputation_root_join_cases {source first next : CutSource scope decls}
    (left : PrincipalRoot host source first) (right : PrincipalRoot host source next) :
    ScriptJoin (scriptComputationRules host) first next ∨
      FullKanPrincipalPair host source first next ∨ OppositeDeclaredEndpointPair source first next := by
  rcases left.canonicalSource_sameRoot_cases right with joined | pending
  · obtain ⟨common, firstPath, nextPath⟩ := joined
    exact .inl ((ScriptJoin.iff_quotientJoin (scriptComputationReplay host) first next).mpr
      ⟨scriptClass common, ContextSteps.canonical_to_scriptQuotient firstPath,
        ContextSteps.canonical_to_scriptQuotient nextPath⟩)
  cases source with
  | compose family cap guards walls => exact .inr (.inl ⟨left, right⟩)
  | pathApply term position =>
    cases term with
    | pathAt family lower upper body => exact .inr (.inr pending)
    | _ => simp [PrincipalRootComparisonPending] at pending
  | _ => simp [PrincipalRootComparisonPending] at pending

theorem OppositeDeclaredEndpointPair.pointwiseEmpty {source first next : CutSource scope decls}
    (pair : OppositeDeclaredEndpointPair source first next) : EmptyCubeContext context := by
  cases source with
  | pathApply term position =>
    cases term with
    | pathAt family lower upper body => exact OppositeEndpointPeak.pointwiseEmpty pair
    | _ => simp [OppositeDeclaredEndpointPair] at pair
  | _ => simp [OppositeDeclaredEndpointPair] at pair

theorem PrincipalRoot.scriptComputation_pathFamily_join {source first next : CutSource scope decls}
    (annotationSound : RootSound annotationRules host)
    (firstRoot : PrincipalRoot host source first) (changed : VisiblePathFamilyChange source next) :
    ScriptJoin (scriptComputationRules host) first next := by
  cases source with
  | pathApply term position =>
    cases term with
    | pathAt family lower upper body =>
      obtain ⟨_, familyStep, rfl⟩ := changed
      obtain ⟨_, ⟨peak⟩⟩ := firstRoot.declaredFamilyAnnotationPeak position familyStep
        (annotationSound (.pathAt lower upper body familyStep))
      exact peak.scriptJoin
    | _ => simp [VisiblePathFamilyChange] at changed
  | _ => simp [VisiblePathFamilyChange] at changed

theorem PrincipalRoot.scriptComputation_kanFamily_join {source first next : CutSource scope decls}
    (annotationSound : RootSound annotationRules host)
    (firstRoot : PrincipalRoot host source first) (changed : VisibleKanFamilyChange source next) :
    ScriptJoin (scriptComputationRules host) first next := by
  cases source with
  | compose family cap guards walls =>
    obtain ⟨_, familyStep, rfl⟩ := changed
    obtain ⟨peak⟩ := firstRoot.kanFamilyAnnotationPeak familyStep
      (annotationSound (.compose cap guards walls familyStep))
    exact peak.scriptJoin
  | _ => simp [VisibleKanFamilyChange] at changed

/-- Remaining administrative comparisons, where the distinguished
root is not already one of the principal rules for that source and
target. The competing move may use any compatible position. -/
def ScriptAdministrativeRootPeaks (host : Host) : Prop :=
  ∀ {localContext : Presheaf.{0}} {n : Nat} {localScope : Telescope localContext n}
    {localDecls : VariableDeclarations localScope} {source first next : CutSource localScope localDecls},
    (scriptComputationRules host).moves source first →
    ¬ PrincipalRoot host source first →
    ContextStep (scriptComputationRules host) source next →
    ScriptJoin (scriptComputationRules host) first next

def ScriptOppositeEndpointPeaks (host : Host) : Prop :=
  ∀ {localContext : Presheaf.{0}} {n : Nat} {localScope : Telescope localContext n}
    {localDecls : VariableDeclarations localScope} {source first next : CutSource localScope localDecls},
    PrincipalRoot host source first → PrincipalRoot host source next →
    OppositeDeclaredEndpointPair source first next →
    ScriptJoin (scriptComputationRules host) first next

/-- All principal/compatible comparisons outside the full Kan case
are discharged except the opposite endpoints on an empty face. -/
theorem otherScriptRootPeaks_of_administration_and_endpoints (host : Host)
    (annotationSound : RootSound annotationRules host)
    (administrative : ScriptAdministrativeRootPeaks host) (opposite : ScriptOppositeEndpointPeaks host) :
    OtherScriptRootPeaks host := by
  classical
  intro _ _ _ _ source first next rooted other noFullKan
  by_cases principal : PrincipalRoot host source first
  · rcases principal.scriptComputation_inner_join_cases annotationSound other with sameRoot | inner | family
    · rcases principal.scriptComputation_competing_root_cases sameRoot with another | composition
      · rcases principal.scriptComputation_root_join_cases another with joined | fullKan | endpoints
        · exact joined
        · exact (noFullKan fullKan).elim
        · exact opposite principal another endpoints
      · exact principal.scriptComputation_kanFamily_join annotationSound composition
    · exact .ofJoin inner
    · exact principal.scriptComputation_pathFamily_join annotationSound family
  · exact administrative rooted principal other

theorem scriptComputation_conversion_iff_join_of_residual_peaks (host : Host)
    (annotationSound : RootSound annotationRules host)
    (administrative : ScriptAdministrativeRootPeaks host) (opposite : ScriptOppositeEndpointPeaks host)
    (overlaps : CheckedKanRootOverlaps host) (first next : ScriptClass scope decls) :
    ReductionPath (fun a b => QuotientScriptStep (scriptComputationRules host) a b ∨
      QuotientScriptStep (scriptComputationRules host) b a) first next ↔
    ReductionJoin (QuotientScriptStep (scriptComputationRules host)) first next :=
  scriptComputation_conversion_iff_join host annotationSound
    (otherScriptRootPeaks_of_administration_and_endpoints host annotationSound administrative opposite)
    overlaps first next

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
