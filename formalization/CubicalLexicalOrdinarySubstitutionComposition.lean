import CubicalLexicalOrdinarySubstitution

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical

open ScheduledRussellProducts (Small)
open FormationCompiler (Comparison)
open LexicalSubstitution (Geometry)

theorem containsPath_subst : ∀ {n d m e : Nat} (type : LexicalType n d)
    (sigma : LexicalSubstitution n d m e), containsPath (type.subst sigma) ↔ containsPath type
  | _, _, _, _, .name _, _ => Iff.rfl
  | _, _, _, _, .pi head tail, sigma
  | _, _, _, _, .sigma head tail, sigma =>
    or_congr (containsPath_subst head sigma) (containsPath_subst tail sigma.termBinder)
  | _, _, _, _, .path _ _ _, _ => Iff.rfl

theorem ordinaryTerm_rename : ∀ {n d m e : Nat} (term : LexicalTerm n d)
    (rho : LexicalRenaming n d m e), ordinaryTerm (term.rename rho) ↔ ordinaryTerm term
  | _, _, _, _, .name _, _ | _, _, _, _, .variable _, _ => Iff.rfl
  | _, _, _, _, .lambda body, rho => ordinaryTerm_rename body rho.termBinder
  | _, _, _, _, .first body, rho | _, _, _, _, .second body, rho => ordinaryTerm_rename body rho
  | _, _, _, _, .apply left right, rho | _, _, _, _, .pair left right, rho =>
    and_congr (ordinaryTerm_rename left rho) (ordinaryTerm_rename right rho)
  | _, _, _, _, .annotate type body, rho => by
    have types := containsPath_subst type (LexicalSubstitution.ofRenaming rho)
    rw [LexicalType.subst_renaming] at types
    exact and_congr (not_congr types) (ordinaryTerm_rename body rho)
  | _, _, _, _, .pathAbstract _, _ | _, _, _, _, .pathApply _ _, _
  | _, _, _, _, .glue _ _, _ | _, _, _, _, .unglue _, _ | _, _, _, _, .compose _ _ _, _ => Iff.rfl

private theorem ordinaryImages_underBinder {n d m e : Nat} (sigma : LexicalSubstitution n d m e)
    (images : ∀ index, ordinaryTerm (sigma.variable index)) :
    ∀ index, ordinaryTerm (sigma.termBinder.variable index) := by
  intro index
  refine Fin.cases True.intro (fun old => ?_) index
  exact (ordinaryTerm_rename _ LexicalSubstitution.termWeakening).mpr (images old)

/-- Ordinary syntax is closed under capture-avoiding substitutions
whose ordinary variable images are themselves ordinary. -/
theorem ordinaryTerm_subst : ∀ {n d m e : Nat} (term : LexicalTerm n d)
    (sigma : LexicalSubstitution n d m e), ordinaryTerm term →
    (∀ index, ordinaryTerm (sigma.variable index)) → ordinaryTerm (term.subst sigma)
  | _, _, _, _, .name _, _, _, _ => True.intro
  | _, _, _, _, .variable index, _, _, images => images index
  | _, _, _, _, .lambda body, sigma, ordinary, images =>
    ordinaryTerm_subst body sigma.termBinder ordinary (ordinaryImages_underBinder sigma images)
  | _, _, _, _, .first body, sigma, ordinary, images
  | _, _, _, _, .second body, sigma, ordinary, images => ordinaryTerm_subst body sigma ordinary images
  | _, _, _, _, .apply left right, sigma, ordinary, images
  | _, _, _, _, .pair left right, sigma, ordinary, images =>
    ⟨ordinaryTerm_subst left sigma ordinary.1 images, ordinaryTerm_subst right sigma ordinary.2 images⟩
  | _, _, _, _, .annotate type body, sigma, ordinary, images =>
    ⟨fun path => ordinary.1 ((containsPath_subst type sigma).mp path), ordinaryTerm_subst body sigma ordinary.2 images⟩
  | _, _, _, _, .pathAbstract _, _, impossible, _
  | _, _, _, _, .pathApply _ _, _, impossible, _
  | _, _, _, _, .glue _ _, _, impossible, _
  | _, _, _, _, .unglue _, _, impossible, _
  | _, _, _, _, .compose _ _ _, _, impossible, _ => impossible.elim

namespace SubstitutionContext

def next {new : Presheaf.{0}} {lastCount : Nat} (first : SubstitutionContext)
    (target : Telescope new lastCount) (declarations : VariableDeclarations target)
    {written : LexicalSubstitution first.m first.target.dimensionCount lastCount target.dimensionCount}
    (geometry : Geometry first.target target written) : SubstitutionContext :=
  ⟨first.target, target, written, geometry, first.targetDecls, declarations⟩

def thenDo {new : Presheaf.{0}} {lastCount : Nat} (first : SubstitutionContext)
    (target : Telescope new lastCount) (declarations : VariableDeclarations target)
    {written : LexicalSubstitution first.m first.target.dimensionCount lastCount target.dimensionCount}
    (geometry : Geometry first.target target written) : SubstitutionContext :=
  ⟨first.source, target, first.written.thenDo written, first.geometry.thenDo geometry, first.sourceDecls, declarations⟩

end SubstitutionContext

def substitutionComparisonThen {old middle new : Presheaf.{0}} {first : Map middle old} {next : Map new middle}
    {original : Small old} {intermediate : Small middle} {result : Small new}
    (before : Comparison intermediate original first) (after : Comparison result intermediate next) :
    Comparison result original (next.thenMap first) :=
  ⟨after.map.thenFamily before.map, after.lift.thenLift before.lift,
    FamilyMap.Preserves.thenFamily after.preserves before.preserves⟩

theorem substitutionSectionThen {old middle new : Presheaf.{0}} {first : Map middle old} {next : Map new middle}
    {original : Small old} {intermediate : Small middle} {result : Small new}
    {before : Comparison intermediate original first} {after : Comparison result intermediate next}
    {left : Section original} {center : Section intermediate} {right : Section result}
    (leftAgrees : Section.Compares before left center) (rightAgrees : Section.Compares after center right) :
    Section.Compares (substitutionComparisonThen before after) left right :=
  fun site => (congrArg before.map.value.apply (rightAgrees site)).trans (leftAgrees (next.apply site))

/-- Two independently available rechecking policies can be applied
in sequence. The type comparison and section comparison are over the
actual composite map, at the term produced by the composed written
substitution. -/
theorem recheckOrdinarySynthesisThen {sourceHost targetHost : LexicalHost}
    {ctx : SubstitutionContext} {written : ctx.SourceTerm} {original : SurfaceReading ctx.source}
    (moved : RecheckedSynthesis sourceHost ctx written original)
    (rules : OrdinaryReplayRules sourceHost targetHost)
    {new : Presheaf.{0}} (target : Telescope new m) (declarations : VariableDeclarations target)
    {replacement : LexicalSubstitution ctx.m ctx.target.dimensionCount m target.dimensionCount}
    (geometry : Geometry ctx.target target replacement)
    (allowed : rules.admissible (ctx.next target declarations geometry))
    (ordinary : ordinaryTerm written) (images : ∀ index, ordinaryTerm (ctx.written.variable index)) :
    Nonempty (RecheckedSynthesis targetHost (ctx.thenDo target declarations geometry) written original) := by
  obtain ⟨replayed⟩ := recheckOrdinarySynthesis rules (ctx.next target declarations geometry) allowed
    moved.synthesizes (ordinaryTerm_subst written ctx.written ordinary images)
  let combined : Comparison replayed.reading.type original.type (ctx.thenDo target declarations geometry).geometry.map :=
    substitutionComparisonThen moved.comparison replayed.comparison
  have accepted : Synthesizes targetHost target declarations (written.subst (ctx.written.thenDo replacement)) replayed.reading := by
    rw [← LexicalTerm.subst_compose]
    exact replayed.synthesizes
  exact ⟨⟨replayed.reading, accepted, combined, substitutionSectionThen moved.agrees replayed.agrees⟩⟩

/-- If a first ordinary check has been replayed at its selected
formation, the next replay checks exactly the composed written
substitution and compares its result at the composite map. -/
theorem recheckOrdinaryTermThen {middleHost finalHost : LexicalHost}
    {ctx : SubstitutionContext} {written : ctx.SourceTerm}
    {oldGoal : TypeReading ctx.old} {middleGoal : TypeReading ctx.new}
    {original : SurfaceAt ctx.source oldGoal.expected.form}
    {moved : SurfaceAt ctx.target middleGoal.expected.form}
    (middleAt : Checks middleHost ctx.target ctx.targetDecls (written.subst ctx.written) middleGoal moved)
    (before : Comparison middleGoal.expected.type oldGoal.expected.type ctx.geometry.map)
    (firstAgrees : Section.Compares before original.member moved.member)
    (rules : OrdinaryReplayRules middleHost finalHost)
    {new : Presheaf.{0}} (target : Telescope new m) (declarations : VariableDeclarations target)
    {replacement : LexicalSubstitution ctx.m ctx.target.dimensionCount m target.dimensionCount}
    (geometry : Geometry ctx.target target replacement)
    (allowed : rules.admissible (ctx.next target declarations geometry))
    (ordinary : ordinaryTerm written) (images : ∀ index, ordinaryTerm (ctx.written.variable index))
    {goal : TypeReading new} (after : Comparison goal.expected.type middleGoal.expected.type geometry.map)
    (aligned : rules.aligned (ctx.next target declarations geometry) middleGoal.expected goal.expected after) :
    ∃ result : SurfaceAt target goal.expected.form,
      checkWithDeclarations finalHost target declarations (written.subst (ctx.written.thenDo replacement)) goal =
        some result ∧
      Section.Compares (substitutionComparisonThen before after) original.member result.member := by
  obtain ⟨result, checked, agrees⟩ := recheckOrdinaryTerm rules (ctx.next target declarations geometry) allowed middleAt
    (ordinaryTerm_subst written ctx.written ordinary images) after aligned
  refine ⟨result, ?_, substitutionSectionThen firstAgrees agrees⟩
  rw [← LexicalTerm.subst_compose]
  exact checked

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical
