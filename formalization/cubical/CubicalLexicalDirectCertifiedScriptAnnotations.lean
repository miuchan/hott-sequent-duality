import CubicalLexicalDirectRepairedConfluence

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open CutBoundary (PrincipalComputation)
open SimpleFunctions (ReductionPath)

variable {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}
variable {host : Host}

/-- A written annotation contraction at a checked occurrence. Its
certificate retains the two actual checked readings and their equality. -/
def certifiedAnnotationRules (host : Host) : RootRelation :=
  ⟨fun first next => AnnotationRoot first next ∧ Nonempty (PrincipalComputation host first next)⟩

theorem certifiedAnnotation_sound (host : Host) : RootSound (certifiedAnnotationRules host) host := by
  rintro _ _ _ _ _ _ ⟨_, ⟨checked⟩⟩
  exact .principal checked

theorem certifiedAnnotation_replay (host : Host) : RootScriptReplay (certifiedAnnotationRules host) := by
  rintro _ _ _ _ source target representative ⟨move, ⟨checked⟩⟩ scripts
  obtain ⟨reached, actual, ends⟩ := annotationRules_scriptReplay move scripts
  exact ⟨reached, ⟨actual, ⟨⟨checked.before, checked.after, scripts.recheck checked.sourceAt,
    ends.recheck checked.targetAt, checked.reads⟩⟩⟩, ends⟩

/-- On a checked source it suffices to compare the complete readings
at that occurrence. This also supplies an actual checked target. -/
theorem certifiedAnnotation_iff_observe {first next : CutSource scope decls} {reading : SurfaceReading scope}
    (accepted : Derives host first reading) :
    (certifiedAnnotationRules host).moves first next ↔
      AnnotationRoot first next ∧ observe host first = observe host next := by
  constructor
  · intro certified
    exact ⟨certified.1, (certifiedAnnotation_sound host certified).observe_eq⟩
  · rintro ⟨written, readings⟩
    rw [← observe_exact, ← observe_exact, accepted.accepts, Option.map_some] at readings
    obtain ⟨result, found, same⟩ := Option.map_eq_some_iff.mp readings.symm
    exact ⟨written, ⟨⟨reading, result, accepted, eliminate_reflects host next result found, same.symm⟩⟩⟩

/-- Test a proposed written annotation pair by running the ordinary
checker at both endpoints and supplying a comparison of their actual
inferred members. -/
def checkAnnotationComputation (host : Host) {first next : CutSource scope decls}
    (compare : (before after : SurfaceReading scope) → Decidable (before.inferredMember = after.inferredMember)) :
    Option (PrincipalComputation host first next) := do
  let before ← (eliminate host first).attach
  let after ← (eliminate host next).attach
  letI := compare before.val after.val
  if same : before.val.inferredMember = after.val.inferredMember then
    return ⟨before.val, after.val, eliminate_reflects host _ _ before.property,
      eliminate_reflects host _ _ after.property, same⟩
  else
    none

theorem checkAnnotationComputation_complete (host : Host) {first next : CutSource scope decls}
    (compare : (before after : SurfaceReading scope) → Decidable (before.inferredMember = after.inferredMember))
    (exact : PrincipalComputation host first next) : checkAnnotationComputation host compare = some exact := by
  unfold checkAnnotationComputation
  rw [Option.attach_eq_some _ ⟨exact.before, exact.sourceAt.accepts⟩]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [Option.attach_eq_some _ ⟨exact.after, exact.targetAt.accepts⟩]
  simp only [Option.bind_some]
  exact @dite_eq_left _ (compare exact.before exact.after) exact.reads _ _ _

theorem checkAnnotationComputation_iff (host : Host) {first next : CutSource scope decls}
    (compare : (before after : SurfaceReading scope) → Decidable (before.inferredMember = after.inferredMember))
    (written : AnnotationRoot first next) :
    (checkAnnotationComputation host (first := first) (next := next) compare).isSome = true ↔
      (certifiedAnnotationRules host).moves first next := by
  constructor
  · intro accepted
    obtain ⟨actual, _⟩ := Option.isSome_iff_exists.mp accepted
    exact ⟨written, ⟨actual⟩⟩
  · rintro ⟨_, ⟨actual⟩⟩
    rw [checkAnnotationComputation_complete host compare actual]
    rfl

/-- The repaired calculus with its annotation roots checked at
each occurrence. All non-annotation rules retain the same witnesses. -/
def checkedScriptComputations (host : Host) : RootRelation :=
  ⟨fun first next =>
    (withAscriptionAliases (withIdentityFusion
      (withIdentityAscriptions (coreWithEndpointAndFrameRepairs host) host) host)
      host writtenFormationRank).moves first next ∨
    (certifiedAnnotationRules host).moves first next⟩

theorem checkedScriptComputations_sound (host : Host) : RootSound (checkedScriptComputations host) host := by
  have core : RootSound (coreWithEndpointAndFrameRepairs host) host := by
    intro _ _ _ _ _ _ step
    exact step.elim (scriptCoreWithAscriptionRepair_sound host) (scriptFusionFrameRepair_sound host)
  rintro _ _ _ _ _ _ (ordinary | annotation)
  · exact withAscriptionAliases_sound writtenFormationRank
      (withIdentityFusion_sound (withIdentityAscriptions_sound core)) ordinary
  · exact certifiedAnnotation_sound host annotation

theorem checkedScriptComputations_replay (host : Host) : RootScriptReplay (checkedScriptComputations host) := by
  have core : RootScriptReplay (coreWithEndpointAndFrameRepairs host) := by
    rintro _ _ _ _ _ _ _ (prior | repair) scripts
    · obtain ⟨_, actual, ends⟩ := scriptCoreWithAscriptionRepair_replay host prior scripts
      exact ⟨_, .inl actual, ends⟩
    · obtain ⟨_, actual, ends⟩ := scriptFusionFrameRepair_scriptReplay host repair scripts
      exact ⟨_, .inr actual, ends⟩
  have base : RootScriptReplay (withAscriptionAliases (withIdentityFusion
      (withIdentityAscriptions (coreWithEndpointAndFrameRepairs host) host) host) host writtenFormationRank) :=
    RootScriptReplay.withAscriptionAliases (RootScriptReplay.withIdentityFusion
      (RootScriptReplay.withIdentityAscriptions core host) host) host writtenFormationRank
  rintro _ _ _ _ _ _ _ (ordinary | annotation) scripts
  · obtain ⟨_, actual, ends⟩ := base ordinary scripts
    exact ⟨_, .inl actual, ends⟩
  · obtain ⟨_, actual, ends⟩ := certifiedAnnotation_replay host annotation scripts
    exact ⟨_, .inr actual, ends⟩

theorem checkedScriptComputations_into_repaired {first next : CutSource scope decls}
    (move : (checkedScriptComputations host).moves first next) :
    (scriptComputationWithEndpointAndFrameRepairs host).moves first next :=
  move.imp id And.left

theorem checkedScriptComputations_stronglyNormalizing (host : Host) :
    WellFounded (fun next first : ScriptClass scope decls => QuotientScriptStep (checkedScriptComputations host) first next) :=
  Subrelation.wf (fun step => QuotientScriptStep.weakenRoots checkedScriptComputations_into_repaired step)
    (scriptComputationWithEndpointAndFrameRepairs_stronglyNormalizing host)

/-- Root entailment may inspect the actual derivation at the changed
occurrence. The enclosing derivation supplies exactly that premise
even under a dependent binder or an indexed Kan wall. -/
theorem ContextStep.weakenRootsOnChecked {old new : RootRelation}
    (inclusion : ∀ {localContext : Presheaf.{0}} {n : Nat} {localScope : Telescope localContext n}
      {localDecls : VariableDeclarations localScope} {before after : CutSource localScope localDecls}
      {reading : SurfaceReading localScope}, Derives host before reading → old.moves before after → new.moves before after)
    {first next : CutSource scope decls} (move : ContextStep old first next) :
    ∀ {reading}, Derives host first reading → ContextStep new first next := by
  induction move with
  | root edge => exact fun checked => .root (inclusion checked edge)
  | ascribeBuilt written _ ih =>
    intro _ checked
    cases checked with
    | ascribeBuilt _ actual _ => exact .ascribeBuilt written (ih actual)
  | ascribeBuiltCode code _ ih =>
    intro _ checked
    cases checked with
    | ascribeBuiltCode _ actual _ => exact .ascribeBuiltCode code (ih actual)
  | cut ctx _ ih =>
    intro _ checked
    have reading := checked.accepts
    rw [eliminate] at reading
    obtain ⟨_, success, _⟩ := Option.map_eq_some_iff.mp reading
    exact .cut ctx (ih (eliminate_reflects host _ _ success))
  | lambda head _ ih =>
    intro _ checked
    cases checked with
    | lambda actual => exact .lambda head (ih actual)
  | applyFn arg _ ih =>
    intro _ checked
    cases checked with
    | apply function _ _ _ => exact .applyFn arg (ih function)
  | applyArg fn _ ih =>
    intro _ checked
    cases checked with
    | apply _ _ argument _ => exact .applyArg fn (ih argument)
  | pairLeft head tail right _ ih =>
    intro _ checked
    cases checked with
    | pair leftAt _ _ _ => exact .pairLeft head tail right (ih leftAt)
  | pairRight head tail left _ ih =>
    intro _ checked
    cases checked with
    | pair _ _ rightAt _ => exact .pairRight head tail left (ih rightAt)
  | first _ ih =>
    intro _ checked
    cases checked with
    | first operand _ => exact .first (ih operand)
  | second _ ih =>
    intro _ checked
    cases checked with
    | second operand _ => exact .second (ih operand)
  | pathAbstract _ ih =>
    intro _ checked
    cases checked with
    | pathAbstract body => exact .pathAbstract (ih body)
  | pathLower family high body _ ih =>
    intro _ checked
    cases checked with
    | pathAt _ lowAt _ _ _ => exact .pathLower family high body (ih lowAt)
  | pathUpper family low body _ ih =>
    intro _ checked
    cases checked with
    | pathAt _ _ highAt _ _ => exact .pathUpper family low body (ih highAt)
  | pathBody family low high _ ih =>
    intro _ checked
    cases checked with
    | pathAt _ _ _ bodyAt _ => exact .pathBody family low high (ih bodyAt)
  | pathApply position _ ih =>
    intro _ checked
    cases checked with
    | pathApply path _ => exact .pathApply position (ih path)
  | glueBase formed part _ ih =>
    intro _ checked
    cases checked with
    | glue baseAt _ _ => exact .glueBase formed part (ih baseAt)
  | gluePart formed base _ ih =>
    intro _ checked
    cases checked with
    | glue _ partAt _ => exact .gluePart formed base (ih partAt)
  | unglue _ ih =>
    intro _ checked
    cases checked with
    | unglue operand _ => exact .unglue (ih operand)
  | composeCap family guards walls _ ih =>
    intro _ checked
    cases checked with
    | compose _ cap _ _ => exact .composeCap family guards walls (ih cap)
  | composeWall family cap guards row _ unchanged ih =>
    intro _ checked
    cases checked with
    | compose _ _ wallsAt _ => exact .composeWall family cap guards row (ih (wallsAt row)) unchanged

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
