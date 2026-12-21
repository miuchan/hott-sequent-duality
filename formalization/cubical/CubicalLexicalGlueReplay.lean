import CubicalLexicalReplayContext
import CubicalLexicalGlueSubstitution

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical

open ScheduledRussellProducts (Small)
open FormationCompiler (Comparison Derivation)

/-- The two matched Glue premises determine the target chosen
extension. The part is compared over the actual restricted context. -/
structure GlueFormationAcross (ctx : SubstitutionContext) (formed : DependentGlue.Formation ctx.old) where
  base : Small ctx.new
  part : Small (formed.input.face.pull ctx.geometry.map).context
  baseForm : Derivation ctx.new base
  partForm : Derivation _ part
  baseComparison : Comparison base formed.input.base ctx.geometry.map
  partComparison : Comparison part formed.input.part (formed.input.face.contextMap ctx.geometry.map)

namespace GlueFormationAcross

variable {ctx : SubstitutionContext} {formed : DependentGlue.Formation ctx.old}
variable (across : GlueFormationAcross ctx formed)

def target : DependentGlue.Formation ctx.new :=
  comparedGlueFormation formed across.baseForm across.partForm across.baseComparison across.partComparison

def comparison : Comparison across.target.type formed.type ctx.geometry.map :=
  comparedGlue formed across.baseForm across.partForm across.baseComparison across.partComparison

/-- The same restricted comparison, indexed by the literal
face-telescope map used when checking the written part. -/
def partOnFace : Comparison across.part formed.input.part (ctx.faceBinder formed.input.face).geometry.map :=
  (ctx.faceBinder_map formed.input.face).symm ▸ across.partComparison

theorem partOnFace_compares {first : Section formed.input.part} {next : Section across.part}
    (compared : Section.Compares across.partOnFace first next) :
    Section.Compares across.partComparison first next := by
  let actual := (ctx.faceBinder formed.input.face).geometry.map
  have relocate (map : Map (formed.input.face.pull ctx.geometry.map).context formed.input.face.context)
      (same : map = formed.input.face.contextMap ctx.geometry.map) :
      Section.Compares (same.symm ▸ across.partComparison : Comparison across.part formed.input.part map) first next →
        Section.Compares across.partComparison first next := by
    subst map
    exact id
  intro d site
  exact relocate actual (ctx.faceBinder_map formed.input.face) compared site

end GlueFormationAcross

structure GlueIntroductionAcross (host : LexicalHost) (ctx : SubstitutionContext)
    (aligned : ExpectedTypesAlong) {goal : ExpectedType ctx.old} {nextGoal : ExpectedType ctx.new}
    (goalComparison : Comparison nextGoal.type goal.type ctx.geometry.map)
    (formed : DependentGlue.Formation ctx.old) (site : IntroductionSite goal ⟨formed.type, formed.tree⟩) where
  formation : GlueFormationAcross ctx formed
  siteAt : IntroductionSite nextGoal ⟨formation.target.type, formation.target.tree⟩
  selected : chooseGlue nextGoal = some ⟨_, siteAt, .formed formation.target⟩
  baseAligned : aligned ctx ⟨_, formed.base⟩ ⟨_, formation.baseForm⟩ formation.baseComparison
  partAligned : aligned (ctx.faceBinder formed.input.face) ⟨_, formed.part⟩ ⟨_, formation.partForm⟩ formation.partOnFace
  finishSquare : IntroductionComparison ctx site siteAt formation.comparison goalComparison
  boundary : DependentGlue.BoundaryCheck formation.target.input
  offers : host.glueBoundary formation.target.input = some boundary

theorem GlueIntroductionAcross.rebuild {host : LexicalHost} {ctx : SubstitutionContext} {aligned : ExpectedTypesAlong}
    {goal : TypeReading ctx.old} {nextGoal : TypeReading ctx.new}
    {goalComparison : Comparison nextGoal.expected.type goal.expected.type ctx.geometry.map}
    {formed : DependentGlue.Formation ctx.old} {site : IntroductionSite goal.expected ⟨formed.type, formed.tree⟩}
    (across : GlueIntroductionAcross host ctx aligned goalComparison formed site)
    {base part : ctx.SourceTerm} {originalBase : SurfaceAt ctx.source formed.base}
    {originalPart : SurfaceAt (.face ctx.source formed.input.face) formed.part}
    {targetBase : SurfaceAt ctx.target across.formation.baseForm}
    {targetPart : SurfaceAt (.face ctx.target (formed.input.face.pull ctx.geometry.map)) across.formation.partForm}
    (baseAt : Checks host ctx.target ctx.targetDecls (base.subst ctx.written) ⟨⟨_, across.formation.baseForm⟩, none⟩ targetBase)
    (partAt : Checks host (ctx.faceBinder formed.input.face).target (ctx.faceBinder formed.input.face).targetDecls
      (part.subst ctx.written) ⟨⟨_, across.formation.partForm⟩, none⟩ targetPart)
    (baseAgrees : Section.Compares across.formation.baseComparison originalBase.member targetBase.member)
    (partAgrees : Section.Compares across.formation.partOnFace originalPart.member targetPart.member)
    (originalFits : DependentGlue.Compatible formed.input originalBase.member originalPart.member) :
    ∃ result : SurfaceAt ctx.target nextGoal.expected.form,
      Checks host ctx.target ctx.targetDecls ((LexicalTerm.glue base part).subst ctx.written) nextGoal result ∧
      Section.Compares goalComparison
        (site.finish (ExpectedType.introduceGlue formed originalBase originalPart originalFits)).member result.member := by
  have partCompared : Section.Compares across.formation.partComparison originalPart.member targetPart.member :=
    across.formation.partOnFace_compares partAgrees
  have fits := DependentGlue.compatible_substitute across.formation.baseComparison across.formation.partComparison
    originalBase.member originalPart.member targetBase.member targetPart.member originalFits baseAgrees partCompared
  let headResult := ExpectedType.introduceGlue across.formation.target targetBase targetPart fits
  refine ⟨across.siteAt.finish headResult, ?_, ?_⟩
  · exact Checks.glue (goal := nextGoal) across.selected baseAt partAt across.offers fits
  · exact IntroductionComparison.finish_compares ctx across.finishSquare
      (DependentGlue.introduce_substitute across.formation.baseComparison across.formation.partComparison formed.extension
        originalBase.member originalPart.member targetBase.member targetPart.member originalFits baseAgrees partCompared)

/-- Data about the actual selected unglue heads, including when the
checker exposes a pulled formation first. Selection is recorded as
an equation of the original head inspector. -/
structure UnglueAcross (ctx : SubstitutionContext)
    (original : SurfaceReading ctx.source) (targetRead : SurfaceReading ctx.target) where
  formed : DependentGlue.Formation ctx.old
  formation : GlueFormationAcross ctx formed
  first : SurfaceAt ctx.source formed.tree
  next : SurfaceAt ctx.target formation.target.tree
  originalResult : original = SurfaceReading.ofDecorated (.unglue formed first.term)
  selected : targetRead.unglue = some (SurfaceReading.ofDecorated (.unglue formation.target next.term))
  agrees : Section.Compares formation.comparison first.member next.member

theorem UnglueAcross.rebuild {host : LexicalHost} {ctx : SubstitutionContext} {operand : ctx.SourceTerm}
    {prior original : SurfaceReading ctx.source}
    (replayed : RecheckedSynthesis host ctx operand prior) (across : UnglueAcross ctx original replayed.reading) :
    Nonempty (RecheckedSynthesis host ctx (.unglue operand) original) := by
  have agrees : Section.Compares across.formation.baseComparison
      (DependentGlue.unglue across.formed.input across.first.member)
      (DependentGlue.unglue across.formation.target.input across.next.member) :=
    DependentGlue.unglue_substitute across.formation.baseComparison across.formation.partComparison
      across.formed.extension across.first.member across.next.member across.agrees
  rw [across.originalResult]
  exact ⟨⟨_, .unglue replayed.synthesizes across.selected, across.formation.baseComparison, agrees⟩⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical
