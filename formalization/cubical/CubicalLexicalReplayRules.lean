import CubicalLexicalGlueReplay
import CubicalLexicalPathReplay
import CubicalLexicalKanReplay

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical

open ScheduledRussellProducts (Small Former)
open FormationCompiler (Comparison Derivation)
open BoundSides (Dimension)
open DependentPaths (Ambient Endpoints endpointSite endpointComparison formPath declaredPathComparison)

/-- Local compatibility data for the full lexical grammar. These
premises relate primitive lookups, actual exposed heads, and boundary
test availability. Recursive checking supplies compound operands. -/
structure CubicalReplayRules (sourceHost targetHost : LexicalHost)
    extends ReplayRules sourceHost targetHost where
  dimension : ∀ ctx : SubstitutionContext, admissible ctx → admissible ctx.dimensionBinder
  face : ∀ (ctx : SubstitutionContext), admissible ctx → ∀ guard : Face ctx.old, admissible (ctx.faceBinder guard)
  typeName : ∀ (ctx : SubstitutionContext), admissible ctx →
    ∀ {label : Nat} {original : ExpectedType ctx.old},
      sourceHost.typeName ctx.source label = some original →
      ∃ (next : ExpectedType ctx.new) (compares : Comparison next.type original.type ctx.geometry.map),
        targetHost.typeName ctx.target label = some next ∧ aligned ctx original next compares
  binderFormation : ∀ (ctx : SubstitutionContext), admissible ctx →
    ∀ (kind : Former) {domain : Small ctx.old} {nextDomain : Small ctx.new}
      {body : Small domain.family.total} {nextBody : Small nextDomain.family.total}
      {head : Derivation ctx.old domain} {nextHead : Derivation ctx.new nextDomain}
      {tail : Derivation _ body} {nextTail : Derivation _ nextBody}
      (domains : Comparison nextDomain domain ctx.geometry.map)
      (bodies : Comparison nextBody body domains.map.value),
        aligned ctx ⟨domain, head⟩ ⟨nextDomain, nextHead⟩ domains →
        aligned (ctx.termBinder head nextHead domains) ⟨body, tail⟩ ⟨nextBody, nextTail⟩ bodies →
        aligned ctx (binderExpected kind head tail) (binderExpected kind nextHead nextTail) (binderComparison kind domains bodies)
  endpoint : ∀ (ctx : SubstitutionContext), admissible ctx →
    ∀ {original : Ambient ctx.old} {next : Ambient ctx.new}
      (form : Derivation _ original) (nextForm : Derivation _ next)
      (families : Comparison next original ctx.dimensionBinder.geometry.map) (side : Bool),
      aligned ctx.dimensionBinder ⟨original, form⟩ ⟨next, nextForm⟩ families →
      aligned ctx ⟨_, .pull form (endpointSite ctx.old side)⟩ ⟨_, .pull nextForm (endpointSite ctx.new side)⟩
        (endpointComparison ctx.geometry.map families side)
  pathFormation : ∀ (ctx : SubstitutionContext), admissible ctx →
    ∀ {original : Ambient ctx.old} {next : Ambient ctx.new}
      (form : Derivation _ original) (nextForm : Derivation _ next)
      (families : Comparison next original ctx.dimensionBinder.geometry.map)
      (first : Endpoints original) (last : Endpoints next)
      (ends : ∀ side, Section.Compares (endpointComparison ctx.geometry.map families side) (first side) (last side)),
      aligned ctx.dimensionBinder ⟨original, form⟩ ⟨next, nextForm⟩ families →
      aligned ctx ⟨_, formPath form first⟩ ⟨_, formPath nextForm last⟩
        (declaredPathComparison ctx.geometry.map families first last ends)
  pathIntroduction : ∀ (ctx : SubstitutionContext), admissible ctx →
    ∀ {goal : TypeReading ctx.old} {nextGoal : TypeReading ctx.new}
      (comparison : Comparison nextGoal.expected.type goal.expected.type ctx.geometry.map)
      {family : Ambient ctx.old} {form : Derivation _ family} {ends : Endpoints family}
      {site : IntroductionSite goal.expected ⟨_, formPath form ends⟩}
      {test : DependentPaths.BoundaryCheck family},
      aligned ctx goal.expected nextGoal.expected comparison →
      goal.canonicalPath.isSome = nextGoal.canonicalPath.isSome →
      choosePath sourceHost goal = some ⟨_, site, .formed form ends⟩ →
      sourceHost.pathBoundary family = some test →
      ∃ across : PathAbstractionAcross targetHost ctx comparison form ends site,
        aligned ctx.dimensionBinder ⟨family, form⟩ ⟨across.nextFamily, across.nextForm⟩ across.ambient
  pathApplication : ∀ (ctx : SubstitutionContext), admissible ctx →
    ∀ {written : ctx.SourceTerm} {operand result : SurfaceReading ctx.source}
      (_original : Synthesizes sourceHost ctx.source ctx.sourceDecls written operand)
      (moved : RecheckedSynthesis targetHost ctx written operand)
      (position : Dimension ctx.source.dimensionCount),
      operand.pathApplyScoped position = some result →
      ∃ (first : PathApplicationHead ctx.source) (next : PathApplicationHead ctx.target),
        first.applyExact position = result ∧
        moved.reading.pathApplyScoped (position.subst ctx.written.dimension) =
          some (next.applyExact (position.subst ctx.written.dimension)) ∧ Nonempty (PathApplicationAcross ctx first next)
  glueIntroduction : ∀ (ctx : SubstitutionContext), admissible ctx →
    ∀ {goal : TypeReading ctx.old} {nextGoal : TypeReading ctx.new}
      (comparison : Comparison nextGoal.expected.type goal.expected.type ctx.geometry.map)
      {formed : DependentGlue.Formation ctx.old} {site : IntroductionSite goal.expected ⟨formed.type, formed.tree⟩}
      {test : DependentGlue.BoundaryCheck formed.input},
      aligned ctx goal.expected nextGoal.expected comparison →
      chooseGlue goal.expected = some ⟨_, site, .formed formed⟩ →
      sourceHost.glueBoundary formed.input = some test →
      Nonempty (GlueIntroductionAcross targetHost ctx aligned comparison formed site)
  unglue : ∀ (ctx : SubstitutionContext), admissible ctx →
    ∀ {written : ctx.SourceTerm} {operand result : SurfaceReading ctx.source}
      (_original : Synthesizes sourceHost ctx.source ctx.sourceDecls written operand)
      (moved : RecheckedSynthesis targetHost ctx written operand),
      operand.unglue = some result →
      Nonempty (UnglueAcross ctx result moved.reading)
  walls : KanWallReplayRules admissible aligned
  kanBoundary : ∀ (ctx : SubstitutionContext), admissible ctx →
    ∀ {firstFamily : Ambient ctx.old} {nextFamily : Ambient ctx.new}
      {firstForm : Derivation _ firstFamily} {nextForm : Derivation _ nextFamily}
      {comparison : Comparison nextFamily firstFamily ctx.dimensionBinder.geometry.map}
      {written : LexicalWalls ctx.n ctx.source.dimensionCount}
      {first : WallReadings ctx.source firstForm}
      (moved : RecheckedKanWalls targetHost ctx nextForm comparison written first)
      {test : DependentKan.BoundaryCheck (wallExteriors first) firstFamily},
      aligned ctx.dimensionBinder ⟨firstFamily, firstForm⟩ ⟨nextFamily, nextForm⟩ comparison →
      sourceHost.kanBoundary (wallExteriors first) firstFamily = some test →
      ∃ nextTest : DependentKan.BoundaryCheck (wallExteriors moved.reading) nextFamily,
        targetHost.kanBoundary (wallExteriors moved.reading) nextFamily = some nextTest

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical
