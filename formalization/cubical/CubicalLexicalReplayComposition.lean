import CubicalLexicalReplay
import CubicalLexicalOrdinarySubstitutionComposition

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical

open ScheduledRussellProducts (Small)
open FormationCompiler (Comparison)
open LexicalSubstitution (Geometry)

/-- Two formation rechecks compose over the actual composite map.
The target reading and its canonical Path metadata come from the
second recheck of the written type. -/
theorem recheckFormationThen {middleHost finalHost : LexicalHost}
    {ctx : SubstitutionContext} {written : LexicalType ctx.n ctx.source.dimensionCount} {original : Small ctx.old}
    (moved : RecheckedFormation middleHost ctx.target ctx.targetDecls
      (written.subst ctx.written) original ctx.geometry.map)
    (rules : CubicalReplayRules middleHost finalHost)
    {new : Presheaf.{0}} (target : Telescope new m) (declarations : VariableDeclarations target)
    {replacement : LexicalSubstitution ctx.m ctx.target.dimensionCount m target.dimensionCount}
    (geometry : Geometry ctx.target target replacement)
    (allowed : rules.admissible (ctx.next target declarations geometry)) :
    ∃ result : RecheckedFormation finalHost target declarations (written.subst (ctx.written.thenDo replacement))
        original (geometry.map.thenMap ctx.geometry.map),
      moved.reading.canonicalPath.isSome = result.reading.canonicalPath.isSome := by
  obtain ⟨result, _, canonical⟩ := recheckCubicalFormation rules (ctx.next target declarations geometry) allowed moved.formed
  have checked : Forms finalHost target declarations (written.subst (ctx.written.thenDo replacement)) result.reading := by
    rw [← LexicalType.subst_compose]
    exact result.formed
  exact ⟨⟨result.reading, checked, substitutionComparisonThen moved.comparison result.comparison⟩, canonical⟩

/-- Re-synthesis after two checked substitutions returns a certificate
at the syntax of their composition. The section is compared by the
composite of the two actual Cartesian maps. -/
theorem recheckSynthesisThen {middleHost finalHost : LexicalHost}
    {ctx : SubstitutionContext} {written : ctx.SourceTerm} {original : SurfaceReading ctx.source}
    (moved : RecheckedSynthesis middleHost ctx written original)
    (rules : CubicalReplayRules middleHost finalHost)
    {new : Presheaf.{0}} (target : Telescope new m) (declarations : VariableDeclarations target)
    {replacement : LexicalSubstitution ctx.m ctx.target.dimensionCount m target.dimensionCount}
    (geometry : Geometry ctx.target target replacement)
    (allowed : rules.admissible (ctx.next target declarations geometry)) :
    Nonempty (RecheckedSynthesis finalHost (ctx.thenDo target declarations geometry) written original) := by
  obtain ⟨replayed⟩ := recheckSynthesis rules (ctx.next target declarations geometry) allowed moved.synthesizes
  have accepted : Synthesizes finalHost target declarations (written.subst (ctx.written.thenDo replacement)) replayed.reading := by
    rw [← LexicalTerm.subst_compose]
    exact replayed.synthesizes
  exact ⟨⟨replayed.reading, accepted, substitutionComparisonThen moved.comparison replayed.comparison,
    substitutionSectionThen moved.agrees replayed.agrees⟩⟩

/-- The result of successive checking is compared at the actual
composite substitution and accepted at the final expected formation. -/
theorem recheckTermThen {middleHost finalHost : LexicalHost}
    {ctx : SubstitutionContext} {written : ctx.SourceTerm}
    {oldGoal : TypeReading ctx.old} {middleGoal : TypeReading ctx.new}
    {original : SurfaceAt ctx.source oldGoal.expected.form}
    {moved : SurfaceAt ctx.target middleGoal.expected.form}
    (middleAt : Checks middleHost ctx.target ctx.targetDecls (written.subst ctx.written) middleGoal moved)
    (before : Comparison middleGoal.expected.type oldGoal.expected.type ctx.geometry.map)
    (firstAgrees : Section.Compares before original.member moved.member)
    (rules : CubicalReplayRules middleHost finalHost)
    {new : Presheaf.{0}} (target : Telescope new m) (declarations : VariableDeclarations target)
    {replacement : LexicalSubstitution ctx.m ctx.target.dimensionCount m target.dimensionCount}
    (geometry : Geometry ctx.target target replacement)
    (allowed : rules.admissible (ctx.next target declarations geometry))
    {goal : TypeReading new} (after : Comparison goal.expected.type middleGoal.expected.type geometry.map)
    (aligned : rules.aligned (ctx.next target declarations geometry) middleGoal.expected goal.expected after)
    (metadata : middleGoal.canonicalPath.isSome = goal.canonicalPath.isSome) :
    ∃ result : SurfaceAt target goal.expected.form,
      checkWithDeclarations finalHost target declarations (written.subst (ctx.written.thenDo replacement)) goal =
        some result ∧
      Section.Compares (substitutionComparisonThen before after) original.member result.member := by
  obtain ⟨result, checked, agrees⟩ := recheckTerm rules (ctx.next target declarations geometry) allowed
    middleAt after aligned metadata
  refine ⟨result, ?_, substitutionSectionThen firstAgrees agrees⟩
  rw [← LexicalTerm.subst_compose]
  exact checked

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical
