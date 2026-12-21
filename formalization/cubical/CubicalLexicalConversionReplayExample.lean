import CubicalLexicalRegistryExtension
import CubicalLexicalDimensionAssignment

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical.ConversionReplayExample

open PresheafNat (terminal fibrantNat)
open FormationCompiler (Comparison)
open BoundSides (Dimension)

private abbrev ordinary := Telescope.term (.empty terminal) fibrantNat
private abbrev scope := Telescope.dimension ordinary

private def decls : VariableDeclarations scope :=
  (VariableDeclarations.termExtension (VariableDeclarations.default (.empty terminal)) (.given fibrantNat)).dimensionExtension

private def fixed : SubstitutionContext :=
  ⟨scope, scope, .identity, LexicalSubstitution.Geometry.identity scope, decls, decls⟩

private def negative : Dimension scope.dimensionCount := .literal (0 : Fin 1) false
private def ctx : SubstitutionContext := fixed.assignDimension negative

private def retained : RetainedVariables ctx :=
  (RetainedVariables.identity scope decls).assignDimension negative

private def reject : LexicalHost where
  conversions := ⟨fun _ _ => none⟩
  typeName _ _ := none
  termName _ _ := none
  pathHead _ := none
  pathBoundary _ := none
  glueBoundary _ := none
  kanBoundary _ _ := none

private def sourceName : ctx.SourceTerm := .variable (0 : Fin 1)
private def firstRead : SurfaceReading ctx.source := ctx.sourceDecls.readVariable (0 : Fin 1)
private def nextRead : RecheckedSynthesis reject ctx sourceName firstRead := retained.recheck reject (0 : Fin 1)

private def firstGoal : TypeReading ctx.old := ⟨⟨_, .given firstRead.type⟩, none⟩
private def nextGoal : TypeReading ctx.new := ⟨⟨_, .pull firstGoal.expected.form ctx.geometry.map⟩, none⟩

private def goalComparison : Comparison nextGoal.expected.type firstGoal.expected.type ctx.geometry.map :=
  Comparison.canonical firstGoal.expected.type ctx.geometry.map

private def firstRequirement : ConversionRequirement :=
  ⟨⟨ctx.old, _, _, firstRead.formation, firstGoal.expected.form⟩, FibrantIso.identity _⟩

private def nextRequirement : ConversionRequirement :=
  transportedRequirement nextRead firstGoal.expected nextGoal.expected goalComparison (FibrantIso.identity _)

private noncomputable def firstHost : LexicalHost :=
  { reject with conversions := ConversionRequirement.install (fun _ : Unit => firstRequirement) reject.conversions }

private noncomputable def nextHost : LexicalHost :=
  { reject with conversions := ConversionRequirement.install (fun _ : Unit => nextRequirement) reject.conversions }

theorem conversion_changes_scope : ctx.source.dimensionCount = 2 ∧ ctx.target.dimensionCount = 1 :=
  ⟨rfl, rfl⟩

/-- The source actually checks a retained variable at a distinct
formation of its type. After assigning the new dimension the negated
target coordinate, the generated target registry checks the same
variable at the literal pulled formation and reads the actual pull. -/
theorem checked_transported_conversion :
    ∃ (first : SurfaceAt ctx.source firstGoal.expected.form) (next : SurfaceAt ctx.target nextGoal.expected.form),
      checkWithDeclarations firstHost ctx.source ctx.sourceDecls sourceName firstGoal = some first ∧
      checkWithDeclarations nextHost ctx.target ctx.targetDecls (sourceName.subst ctx.written) nextGoal = some next ∧
      next.term.inferredMember =
        ⟨_, first.member.pull ctx.geometry.map, .pull firstGoal.expected.form ctx.geometry.map⟩ := by
  let moved := retained.recheck nextHost (0 : Fin 1)
  have initial : Synthesizes firstHost ctx.source ctx.sourceDecls sourceName firstRead :=
    .variable _ (0 : Fin 1)
  have oldQuery : firstHost.conversions.query firstRead.formation firstGoal.expected.form = some (FibrantIso.identity _) :=
    ConversionRequirement.install_satisfies _ _ (ConversionRequirement.singleton_coherent firstRequirement) ()
  have newQuery : nextHost.conversions.query moved.reading.formation nextGoal.expected.form =
      some (reindexCheckingIso ctx.geometry moved.comparison goalComparison (FibrantIso.identity _)) :=
    ConversionRequirement.install_satisfies _ _ (ConversionRequirement.singleton_coherent nextRequirement) ()
  obtain ⟨first, next, firstChecked, nextChecked, agrees⟩ := recheck_substitution_conversion ctx.geometry
    initial moved.synthesizes moved.comparison goalComparison moved.agrees _ oldQuery newQuery
  exact ⟨first, next, firstChecked, nextChecked,
    checked_pull_reading firstGoal.expected.form first ctx.geometry.map next agrees⟩

private def targetIsGiven (key : ConversionKey) : Bool :=
  match key.target with
  | .given _ => true
  | _ => false

private theorem original_misses_new_key (_ : Unit) : firstRequirement.key ≠ nextRequirement.key := by
  intro same
  have tag := congrArg targetIsGiven same
  change true = false at tag
  cases tag

private theorem old_lookup_none : firstHost.conversions.readKey nextRequirement.key = none :=
  ConversionRequirement.install_retains (fun _ : Unit => firstRequirement) reject.conversions
    nextRequirement.key original_misses_new_key

/-- The signed example genuinely needs a transported conversion entry.
The old registry accepts the source query but declines the actual
reindexed variable at its pulled goal. -/
theorem unchanged_registry_does_not_replay :
    checkWithDeclarations firstHost ctx.target ctx.targetDecls (sourceName.subst ctx.written) nextGoal = none := by
  let moved := retained.recheck firstHost (0 : Fin 1)
  have noQuery : firstHost.conversions.query moved.reading.formation nextGoal.expected.form = none :=
    old_lookup_none
  have variableSubstitution : sourceName.subst ctx.written = .variable (0 : Fin 1) := rfl
  rw [variableSubstitution, checkWithDeclarations]
  · have targetSynthesis : synthesizeWithDeclarations firstHost ctx.target ctx.targetDecls (.variable (0 : Fin 1)) =
        some moved.reading := variableSubstitution ▸ moved.accepts
    rw [targetSynthesis]
    change moved.reading.coerce firstHost.conversions nextGoal.expected.form = none
    rw [SurfaceReading.coerce, noQuery]
    rfl
  all_goals
    intros
    contradiction

private def nextObservation : ConversionObservation :=
  transportedObservation nextRead firstGoal.expected nextGoal.expected goalComparison (FibrantIso.identity _)

private theorem nextCompatible : ConversionObservation.Compatible (fun _ : Unit => nextObservation) :=
  ConversionObservation.singleton_compatible nextObservation nextRequirement.answer rfl

private theorem agreesWithOld : ConversionObservation.OldAnswersAgree (fun _ : Unit => nextObservation)
    firstHost.conversions := by
  intro key answer chosen _ atKey
  change nextRequirement.key = key at atKey
  subst key
  rw [old_lookup_none] at chosen
  contradiction

private noncomputable def augmentedHost : LexicalHost :=
  { firstHost with conversions :=
      ConversionObservation.augment (fun _ : Unit => nextObservation) firstHost.conversions nextCompatible }

/-- One enlarged registry serves both sides of the signed substitution.
The old successful checks retain their exact conversion entries. -/
theorem augmented_registry_replays :
    firstHost.conversions.Extends augmentedHost.conversions ∧
    ∃ (first : SurfaceAt ctx.source firstGoal.expected.form) (next : SurfaceAt ctx.target nextGoal.expected.form),
      checkWithDeclarations augmentedHost ctx.source ctx.sourceDecls sourceName firstGoal = some first ∧
      checkWithDeclarations augmentedHost ctx.target ctx.targetDecls (sourceName.subst ctx.written) nextGoal = some next ∧
      next.term.inferredMember =
        ⟨_, first.member.pull ctx.geometry.map, .pull firstGoal.expected.form ctx.geometry.map⟩ := by
  let moved := retained.recheck firstHost (0 : Fin 1)
  have sourceSynthesizes : Synthesizes firstHost ctx.source ctx.sourceDecls sourceName firstRead :=
    .variable _ (0 : Fin 1)
  have oldQuery : firstHost.conversions.readKey firstRequirement.key = some firstRequirement.answer :=
    ConversionRequirement.install_satisfies _ _ (ConversionRequirement.singleton_coherent firstRequirement) ()
  obtain ⟨keeps, first, next, sourceChecked, targetChecked, compares⟩ :=
    check_after_augmentation (fun _ : Unit => nextObservation) nextCompatible agreesWithOld moved
      (first := firstGoal) (goal := nextGoal) goalComparison (FibrantIso.identity _) () rfl sourceSynthesizes oldQuery
  exact ⟨ConversionObservation.augment_extends _ _ nextCompatible, first, next,
    keeps.check sourceChecked, targetChecked,
    checked_pull_reading firstGoal.expected.form first ctx.geometry.map next compares⟩

private def swapOneTwo : Nat → Nat
  | 1 => 2
  | 2 => 1
  | n => n

private theorem swapOneTwo_twice (value : Nat) : swapOneTwo (swapOneTwo value) = value := by
  cases value with
  | zero => rfl
  | succ value =>
    cases value with
    | zero => rfl
    | succ value =>
      cases value <;> rfl

private def swapNumerals :
    FamilyMap fibrantNat.family.projection fibrantNat.family.projection (Map.identityMap terminal) where
  value := ⟨fun value => ⟨value.1, swapOneTwo value.2⟩, fun _ _ => rfl⟩
  over _ := rfl

private def swapIso : FibrantIso fibrantNat fibrantNat where
  forward := swapNumerals
  backward := swapNumerals
  backward_forward value := Sigma.ext rfl (heq_of_eq (swapOneTwo_twice value.2))
  forward_backward value := Sigma.ext rfl (heq_of_eq (swapOneTwo_twice value.2))
  forward_preserves := by intro d box allowed; rfl
  backward_preserves := by intro d box allowed; rfl

private def natKey : ConversionKey :=
  ⟨terminal, fibrantNat, fibrantNat, .given fibrantNat, .given fibrantNat⟩

private def zeroSection : Section fibrantNat :=
  ⟨⟨fun site => ⟨site, (0 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

private def alternative (second : Bool) : ConversionRequirement :=
  ⟨natKey, if second then swapIso else FibrantIso.identity fibrantNat⟩

private def atZero (second : Bool) : ConversionObservation :=
  ⟨(alternative second).key, zeroSection, convert (alternative second).answer zeroSection⟩

/-- Two genuinely different native conversions can prescribe identical
output on the actual operand. One deterministic registry then serves both
uses although the proposed complete isomorphisms conflict. -/
theorem zero_observation_is_strictly_weaker :
    ConversionObservation.Compatible atZero ∧ ¬ ConversionRequirement.Coherent alternative := by
  constructor
  · intro key present
    obtain ⟨second, same⟩ := present
    change natKey = key at same
    subst key
    refine ⟨FibrantIso.identity fibrantNat, ?_⟩
    intro slot same
    cases slot
    · rfl
    · apply section_eq_of_member
      apply Map.equal_of_apply_eq
      intro d site
      rfl
  · intro exactAnswers
    have same := exactAnswers false true rfl
    have tested := congrArg
      (fun iso : FibrantIso fibrantNat fibrantNat => (iso.forward.value.apply (d := 0) ⟨(), (1 : Nat)⟩).2) same
    change (1 : Nat) = 2 at tested
    exact (by decide : (1 : Nat) ≠ 2) tested

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical.ConversionReplayExample
