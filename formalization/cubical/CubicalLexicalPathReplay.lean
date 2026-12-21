import CubicalLexicalPathSubstitution
import CubicalLexicalOrdinarySubstitutionRules

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical

open FormationCompiler (Comparison Derivation)
open ScheduledRussellProducts (Small)
open BoundSides (Dimension)
open DependentPaths (Ambient Endpoints BoundaryMatches Interval formPath endpointComparison declaredPathComparison
  boundary_substitute_declared abstractAt_compares_declared evaluationSite applyHead pathComparison selectedComparison
  substitute_application)

/-- The actual Path introduction selected at the target goal and the
local data needed to compare it with the selected source introduction.
The restoration square also covers a Path head exposed by rebuilding. -/
structure PathAbstractionAcross (targetHost : LexicalHost) (ctx : SubstitutionContext)
    {goal : TypeReading ctx.old} {nextGoal : TypeReading ctx.new}
    (goalComparison : Comparison nextGoal.expected.type goal.expected.type ctx.geometry.map)
    {family : Ambient ctx.old} (form : Derivation _ family) (ends : Endpoints family)
    (site : IntroductionSite goal.expected ⟨_, formPath form ends⟩) where
  nextFamily : Ambient ctx.new
  nextForm : Derivation _ nextFamily
  nextEnds : Endpoints nextFamily
  nextSite : IntroductionSite nextGoal.expected ⟨_, formPath nextForm nextEnds⟩
  selected : choosePath targetHost nextGoal = some ⟨_, nextSite, .formed nextForm nextEnds⟩
  ambient : Comparison nextFamily family ctx.geometry.underDimension.map
  endpoints : ∀ side, Section.Compares (endpointComparison ctx.geometry.map ambient side) (ends side) (nextEnds side)
  boundary : DependentPaths.BoundaryCheck nextFamily
  offers : targetHost.pathBoundary nextFamily = some boundary
  finishSquare : IntroductionComparison ctx site nextSite
    (declaredPathComparison ctx.geometry.map ambient ends nextEnds endpoints) goalComparison

namespace PathAbstractionAcross

/-- Transport the source boundary equation using the recursively
checked body and both endpoints, then use the actual selected target
rule and its restoration comparison. -/
theorem rebuild {targetHost : LexicalHost} {ctx : SubstitutionContext}
    {goal : TypeReading ctx.old} {nextGoal : TypeReading ctx.new}
    {goalComparison : Comparison nextGoal.expected.type goal.expected.type ctx.geometry.map}
    {family : Ambient ctx.old} {form : Derivation _ family} {ends : Endpoints family}
    {site : IntroductionSite goal.expected ⟨_, formPath form ends⟩}
    (across : PathAbstractionAcross targetHost ctx goalComparison form ends site)
    {written : LexicalTerm ctx.n (ctx.source.dimensionCount + 1)}
    {body : SurfaceAt (.dimension ctx.source) form}
    {nextBody : SurfaceAt (.dimension ctx.target) across.nextForm}
    (targetChecked : Checks targetHost (.dimension ctx.target) ctx.targetDecls.dimensionExtension
      (written.subst ctx.written.dimensionBinder) ⟨⟨_, across.nextForm⟩, none⟩ nextBody)
    (bodyAgrees : Section.Compares across.ambient body.member nextBody.member)
    (fits : BoundaryMatches body.member ends) :
    ∃ next : SurfaceAt ctx.target nextGoal.expected.form,
      Checks targetHost ctx.target ctx.targetDecls ((LexicalTerm.pathAbstract written).subst ctx.written) nextGoal next ∧
      Section.Compares goalComparison (site.finish (ExpectedType.introducePath form ends body fits)).member next.member := by
  have nextFits := boundary_substitute_declared ctx.geometry.map across.ambient body.member nextBody.member
    bodyAgrees ends across.nextEnds across.endpoints fits
  refine ⟨across.nextSite.finish (ExpectedType.introducePath across.nextForm across.nextEnds nextBody nextFits),
    .pathAbstract across.selected targetChecked across.offers nextFits, ?_⟩
  exact IntroductionComparison.finish_compares ctx across.finishSquare
    (abstractAt_compares_declared ctx.geometry.map across.ambient body.member nextBody.member bodyAgrees
      ends across.nextEnds across.endpoints fits nextFits)

end PathAbstractionAcross

/-- A Path head from the dependent elimination rule. Its ambient context
and line may be arbitrary, even though the written argument is scoped. -/
structure PathApplicationHead {context : Presheaf.{0}} (scope : Telescope context count) where
  lineContext : Presheaf.{0}
  family : Small lineContext
  form : Derivation lineContext family
  line : PathLine context family.family.projection
  member : Section (line.fibrant family.kan)
  term : ParameterDecorated scope member
  formation : term.read.formation = .path form line

namespace PathApplicationHead

variable {context : Presheaf.{0}} {scope : Telescope context count}

/-- The actual interval map read by the decorated Path rule. -/
abbrev position (scope : Telescope context count) (written : Dimension scope.dimensionCount) : Map context Interval :=
  (WrittenPosition.ofScoped scope written).interpret

def applyExact (head : PathApplicationHead scope) (written : Dimension scope.dimensionCount) : SurfaceReading scope :=
  .ofDecorated (.pathApply head.form head.line head.term (.ofScoped scope written) (position scope written) rfl)

theorem applyExact_reading (head : PathApplicationHead scope) (written : Dimension scope.dimensionCount) :
    (head.applyExact written).inferredMember =
      ⟨_, applyHead head.line head.member (position scope written), .pull head.form (evaluationSite head.line (position scope written))⟩ :=
  rfl

theorem visible (head : PathApplicationHead scope) (written : Dimension scope.dimensionCount) :
    (SurfaceReading.ofDecorated head.term).pathApplyScoped written = some (head.applyExact written) :=
  SurfaceReading.pathApply_visible head.form head.line head.term head.formation _

theorem position_substitution (ctx : SubstitutionContext) (written : Dimension ctx.source.dimensionCount) :
    ctx.geometry.map.thenMap (position ctx.source written) = position ctx.target (written.subst ctx.written.dimension) := by
  unfold position
  rw [WrittenPosition.interpret_scoped, WrittenPosition.interpret_scoped]
  exact ctx.geometry.position written

/-- Invert a successful Path selector. Its recorded operand is exactly
the original decorated reading or the actual rebuilt reading used by
the checker, and the returned result comes from that concrete head. -/
theorem selected_of_success {context : Presheaf.{0}} {scope : Telescope context count}
    (operand : SurfaceReading scope) (written : Dimension scope.dimensionCount) {result : SurfaceReading scope}
    (accepted : operand.pathApplyScoped written = some result) :
    ∃ head : PathApplicationHead scope, head.applyExact written = result ∧
      (SurfaceReading.ofDecorated head.term = operand ∨ SurfaceReading.ofDecorated head.term = operand.expose) := by
  unfold SurfaceReading.pathApplyScoped SurfaceReading.pathApply at accepted
  generalize hExpose : operand.expose = exposed at accepted ⊢
  cases operand
  rename_i firstType firstMember firstTerm
  cases exposed
  rename_i secondType secondMember secondTerm
  dsimp only [SurfaceReading.formation] at accepted
  generalize hDirect : firstTerm.read.formation = direct at accepted
  generalize hRebuilt : secondTerm.read.formation = rebuilt at accepted
  cases direct
  case path lineContext family form line =>
    exact ⟨⟨lineContext, family, form, line, firstMember, firstTerm, hDirect⟩,
      Option.some.inj accepted, Or.inl rfl⟩
  all_goals
    cases rebuilt <;> try contradiction
  all_goals
    rename_i lineContext family form line
    exact ⟨⟨lineContext, family, form, line, secondMember, secondTerm, hRebuilt⟩,
      Option.some.inj accepted, Or.inr rfl⟩

end PathApplicationHead

/-- Comparison data for the whole line of the actually selected Path
operands. Arbitrary selected ambient contexts are allowed. -/
structure PathApplicationAcross (ctx : SubstitutionContext)
    (first : PathApplicationHead ctx.source) (next : PathApplicationHead ctx.target) where
  ambientChange : Map next.lineContext first.lineContext
  ambient : Comparison next.family first.family ambientChange
  shape : PathLine.LinePull first.line ctx.geometry.map ambientChange
  line_eq : shape.path ambient.map ambient.lift = next.line
  agrees : Section.Compares (pathComparison shape ambient) first.member (Eq.mpr (congrArg (fun data => Section (data.fibrant next.family.kan)) line_eq) next.member)

namespace PathApplicationAcross

private def selectedAlong {old new oldAmbient newAmbient : Presheaf.{0}}
    {first : Small oldAmbient} {next : Small newAmbient} {base : Map new old} {change : Map newAmbient oldAmbient}
    {firstLine : PathLine old first.family.projection} {nextLine : PathLine new next.family.projection}
    (ambient : Comparison next first change) (shape : PathLine.LinePull firstLine base change)
    (sameLine : shape.path ambient.map ambient.lift = nextLine)
    (firstPosition : Map old Interval) (nextPosition : Map new Interval)
    (samePosition : base.thenMap firstPosition = nextPosition) :
    Comparison (next.reindex (evaluationSite nextLine nextPosition)) (first.reindex (evaluationSite firstLine firstPosition)) base := by
  subst nextLine
  subst nextPosition
  exact selectedComparison shape ambient firstPosition

private theorem applicationAlong {old new oldAmbient newAmbient : Presheaf.{0}}
    {first : Small oldAmbient} {next : Small newAmbient} {base : Map new old} {change : Map newAmbient oldAmbient}
    {firstLine : PathLine old first.family.projection} {nextLine : PathLine new next.family.projection}
    (ambient : Comparison next first change) (shape : PathLine.LinePull firstLine base change)
    (sameLine : shape.path ambient.map ambient.lift = nextLine)
    (member : Section (firstLine.fibrant first.kan)) (nextMember : Section (nextLine.fibrant next.kan))
    (agrees : Section.Compares (pathComparison shape ambient) member (Eq.mpr (congrArg (fun data => Section (data.fibrant next.kan)) sameLine) nextMember))
    (firstPosition : Map old Interval) (nextPosition : Map new Interval)
    (samePosition : base.thenMap firstPosition = nextPosition) :
    Section.Compares (selectedAlong ambient shape sameLine firstPosition nextPosition samePosition)
      (applyHead firstLine member firstPosition) (applyHead nextLine nextMember nextPosition) := by
  subst nextLine
  subst nextPosition
  exact substitute_application shape ambient member nextMember agrees firstPosition

variable {ctx : SubstitutionContext} {first : PathApplicationHead ctx.source} {next : PathApplicationHead ctx.target}

private theorem lineExt {base family ambient : Presheaf.{0}} {over : Map family ambient}
    {first next : PathLine base over} (lines : @first.line = @next.line) (ends : first.endpoint = next.endpoint) :
    first = next := by
  cases first
  cases next
  cases lines
  cases ends
  rfl

private theorem genericPointsCompare {old new oldAmbient newAmbient : Presheaf.{0}}
    {first : Small oldAmbient} {next : Small newAmbient} {base : Map new old} {change : Map newAmbient oldAmbient}
    {firstLine : PathLine old first.family.projection} {nextLine : PathLine new next.family.projection}
    (ambient : Comparison next first change) (shape : PathLine.LinePull firstLine base change)
    (sameLine : shape.path ambient.map ambient.lift = nextLine)
    (member : Section (firstLine.fibrant first.kan)) (nextMember : Section (nextLine.fibrant next.kan))
    (points : ∀ {d : Nat} (site : new.At d),
      ambient.map.value.apply (nextMember.member.apply site).2.value =
        (member.member.apply (base.apply site)).2.value) :
    Section.Compares (pathComparison shape ambient) member
      (Eq.mpr (congrArg (fun data => Section (data.fibrant next.kan)) sameLine) nextMember) := by
  subst nextLine
  intro d site
  have indices := (congrArg base.apply (nextMember.indexed site)).trans (member.indexed (base.apply site)).symm
  exact Sigma.ext indices (PathLine.Member.heq_value indices (points site))

/-- Build the native Path comparison directly on the selected heads.
The common generic line and the two endpoint equations determine the
actual target line by Cartesian uniqueness. Only the compared generic
values of the two already checked Path sections are then required. -/
def fromPointwise (change : Map next.lineContext first.lineContext)
    (ambient : Comparison next.family first.family change)
    (lines : ∀ {d : Nat} (site : ctx.new.At d),
      change.apply (next.line.line site) = first.line.line (ctx.geometry.map.apply site))
    (ends : ∀ (side : Bool) {d : Nat} (site : ctx.new.At d),
      ambient.map.value.apply ((next.line.endpoint side).apply site) =
        (first.line.endpoint side).apply (ctx.geometry.map.apply site))
    (points : ∀ {d : Nat} (site : ctx.new.At d),
      ambient.map.value.apply (next.member.member.apply site).2.value =
        (first.member.member.apply (ctx.geometry.map.apply site)).2.value) : PathApplicationAcross ctx first next := by
  let shape : PathLine.LinePull first.line ctx.geometry.map change := ⟨next.line.line, next.line.natural, lines⟩
  have sameLine : shape.path ambient.map ambient.lift = next.line := by
    refine lineExt (first := shape.path ambient.map ambient.lift) (next := next.line) rfl ?_
    funext side
    apply Map.equal_of_apply_eq
    intro d site
    apply ambient.lift.ext
    · exact ((shape.path ambient.map ambient.lift).endpoint_at side site).trans (next.line.endpoint_at side site).symm
    · exact (shape.endpoint_maps ambient.map ambient.lift side site).trans (ends side site).symm
  exact ⟨change, ambient, shape, sameLine, genericPointsCompare ambient shape sameLine first.member next.member points⟩

def selected (across : PathApplicationAcross ctx first next) (written : Dimension ctx.source.dimensionCount) :
    Comparison (next.applyExact (written.subst ctx.written.dimension)).type (first.applyExact written).type ctx.geometry.map :=
  selectedAlong across.ambient across.shape across.line_eq _ _ (PathApplicationHead.position_substitution ctx written)

theorem application_compares (across : PathApplicationAcross ctx first next) (written : Dimension ctx.source.dimensionCount) :
    Section.Compares (across.selected written) (first.applyExact written).member
      (next.applyExact (written.subst ctx.written.dimension)).member :=
  applicationAlong across.ambient across.shape across.line_eq first.member next.member across.agrees _ _
    (PathApplicationHead.position_substitution ctx written)

/-- Rebuild an elimination from separately accepted target synthesis
and the exact target Path selector equation. -/
def rebuild {targetHost : LexicalHost} {written : ctx.SourceTerm} {sourceOperand : SurfaceReading ctx.source}
    (across : PathApplicationAcross ctx first next) (moved : RecheckedSynthesis targetHost ctx written sourceOperand)
    (position : Dimension ctx.source.dimensionCount)
    (picked : moved.reading.pathApplyScoped (position.subst ctx.written.dimension) =
      some (next.applyExact (position.subst ctx.written.dimension))) :
    RecheckedSynthesis targetHost ctx (.pathApply written position) (first.applyExact position) :=
  ⟨_, .pathApply moved.synthesizes picked, across.selected position, across.application_compares position⟩

/-- Retain the literal source result supplied by the successful source
selector while rebuilding the actual target rule. -/
def rebuildSelected {targetHost : LexicalHost} {written : ctx.SourceTerm} {sourceOperand : SurfaceReading ctx.source}
    {original : SurfaceReading ctx.source} (across : PathApplicationAcross ctx first next)
    (moved : RecheckedSynthesis targetHost ctx written sourceOperand) (position : Dimension ctx.source.dimensionCount)
    (sourceAccepted : sourceOperand.pathApplyScoped position = some original)
    (sourcePicked : sourceOperand.pathApplyScoped position = some (first.applyExact position))
    (targetPicked : moved.reading.pathApplyScoped (position.subst ctx.written.dimension) =
      some (next.applyExact (position.subst ctx.written.dimension))) :
    RecheckedSynthesis targetHost ctx (.pathApply written position) original :=
  (Option.some.inj (sourcePicked.symm.trans sourceAccepted)) ▸ across.rebuild moved position targetPicked

end PathApplicationAcross

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical
