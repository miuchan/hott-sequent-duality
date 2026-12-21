import CubicalLexicalVariableSubstitution

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical

open ScheduledRussellProducts (Small Former)
open FormationCompiler (Comparison Derivation)
open LexicalSubstitution (Geometry)

/-- The geometric map, written substitution, and actual declared
variable formations at one pair of telescopes. -/
structure SubstitutionContext where
  {old new : Presheaf.{0}}
  {n m : Nat}
  source : Telescope old n
  target : Telescope new m
  written : LexicalSubstitution n source.dimensionCount m target.dimensionCount
  geometry : Geometry source target written
  sourceDecls : VariableDeclarations source
  targetDecls : VariableDeclarations target

namespace SubstitutionContext

abbrev SourceTerm (ctx : SubstitutionContext) := LexicalTerm ctx.n ctx.source.dimensionCount
abbrev TargetTerm (ctx : SubstitutionContext) := LexicalTerm ctx.m ctx.target.dimensionCount

/-- The target binder is formed over the domain actually selected by
checking. Its context map is furnished by the Cartesian comparison. -/
def termBinder (ctx : SubstitutionContext) {domain : Small ctx.old} {nextDomain : Small ctx.new}
    (head : Derivation ctx.old domain) (nextHead : Derivation ctx.new nextDomain)
    (domainComparison : Comparison nextDomain domain ctx.geometry.map) : SubstitutionContext :=
  ⟨.term ctx.source domain, .term ctx.target nextDomain, ctx.written.termBinder,
    ctx.geometry.underTermComparison domainComparison, ctx.sourceDecls.termExtension head,
    ctx.targetDecls.termExtension nextHead⟩

end SubstitutionContext

structure RecheckedSynthesis (targetHost : LexicalHost) (ctx : SubstitutionContext) (written : ctx.SourceTerm)
    (original : SurfaceReading ctx.source) where
  reading : SurfaceReading ctx.target
  synthesizes : Synthesizes targetHost ctx.target ctx.targetDecls (written.subst ctx.written) reading
  comparison : Comparison reading.type original.type ctx.geometry.map
  agrees : Section.Compares comparison original.member reading.member

theorem RecheckedSynthesis.accepts {targetHost : LexicalHost} {ctx : SubstitutionContext} {written : ctx.SourceTerm}
    {original : SurfaceReading ctx.source} (moved : RecheckedSynthesis targetHost ctx written original) :
    synthesizeWithDeclarations targetHost ctx.target ctx.targetDecls (written.subst ctx.written) = some moved.reading :=
  (synthesize_iff targetHost ctx.target ctx.targetDecls _ _).mpr moved.synthesizes

namespace IntroductionSite

def conversion {context : Presheaf.{0}} {goal selected : ExpectedType context}
    (site : IntroductionSite goal selected) : FibrantIso selected.type goal.type :=
  match site with
  | .direct => FibrantIso.identity _
  | .rebuilt => goal.rebuilt.comparison

theorem finish_member {context : Presheaf.{0}} {scope : Telescope context count} {goal selected : ExpectedType context}
    (site : IntroductionSite goal selected) (operand : SurfaceAt scope selected.form) :
    (site.finish operand).member = convert site.conversion operand.member := by
  cases site with
  | direct =>
    apply section_eq_of_member
    exact Map.equal_of_apply_eq fun _ => rfl
  | rebuilt => rfl

end IntroductionSite

/-- A square of actual family maps for the local presentation and the
requested goal. The two horizontal arrows are the selected restoration
isomorphisms, including the identity for a visible head. -/
def IntroductionComparison (ctx : SubstitutionContext) {goal selected : ExpectedType ctx.old}
    {nextGoal nextSelected : ExpectedType ctx.new}
    (site : IntroductionSite goal selected) (nextSite : IntroductionSite nextGoal nextSelected)
    (comparison : Comparison nextSelected.type selected.type ctx.geometry.map)
    (goalComparison : Comparison nextGoal.type goal.type ctx.geometry.map) : Prop :=
  ∀ {d : Nat} (value : nextSelected.type.family.total.At d),
    goalComparison.map.value.apply (nextSite.conversion.forward.value.apply value) =
      site.conversion.forward.value.apply (comparison.map.value.apply value)

theorem IntroductionComparison.finish_compares (ctx : SubstitutionContext) {goal selected : ExpectedType ctx.old}
    {nextGoal nextSelected : ExpectedType ctx.new}
    {site : IntroductionSite goal selected} {nextSite : IntroductionSite nextGoal nextSelected}
    {comparison : Comparison nextSelected.type selected.type ctx.geometry.map}
    {goalComparison : Comparison nextGoal.type goal.type ctx.geometry.map}
    (square : IntroductionComparison ctx site nextSite comparison goalComparison)
    {first : SurfaceAt ctx.source selected.form} {next : SurfaceAt ctx.target nextSelected.form}
    (agrees : Section.Compares comparison first.member next.member) :
    Section.Compares goalComparison (site.finish first).member (nextSite.finish next).member := by
  rw [IntroductionSite.finish_member, IntroductionSite.finish_member]
  intro d atSite
  exact (square (next.member.member.apply atSite)).trans
    (congrArg site.conversion.forward.value.apply (agrees atSite))

theorem IntroductionComparison.direct (ctx : SubstitutionContext) {goal : ExpectedType ctx.old}
    {nextGoal : ExpectedType ctx.new} (comparison : Comparison nextGoal.type goal.type ctx.geometry.map) :
    IntroductionComparison ctx IntroductionSite.direct IntroductionSite.direct comparison comparison :=
  fun _ => rfl

def binderExpected {context : Presheaf.{0}} (kind : Former) {domain : Small context}
    {body : Small domain.family.total} (head : Derivation context domain) (tail : Derivation _ body) :
    ExpectedType context :=
  match kind with
  | .pi => ⟨domain.pi body, .pi head tail⟩
  | .sigma => ⟨domain.sigma body, .sigma head tail⟩

def binderComparison {old new : Presheaf.{0}} {change : Map new old}
    {domain : Small old} {body : Small domain.family.total}
    {nextDomain : Small new} {nextBody : Small nextDomain.family.total}
    {head : Derivation old domain} {tail : Derivation _ body}
    {nextHead : Derivation new nextDomain} {nextTail : Derivation _ nextBody} (kind : Former)
    (domainComparison : Comparison nextDomain domain change)
    (tailComparison : Comparison nextBody body domainComparison.map.value) :
    Comparison (binderExpected kind nextHead nextTail).type (binderExpected kind head tail).type change :=
  match kind with
  | .pi => domainComparison.pi tailComparison
  | .sigma => domainComparison.sigma tailComparison

def selectedBinder {context : Presheaf.{0}} (kind : Former) (goal : ExpectedType context)
    {domain : Small context} {body : Small domain.family.total}
    (head : Derivation context domain) (tail : Derivation _ body)
    (site : IntroductionSite goal (binderExpected kind head tail)) : Prop :=
  match kind with
  | .pi => choosePi goal = some ⟨_, site, .formed head tail⟩
  | .sigma => chooseSigma goal = some ⟨_, site, .formed head tail⟩

/-- The expected formations on which the chosen local checking policy
agrees. A Cartesian comparison alone need not expose the same head. -/
abbrev ExpectedTypesAlong :=
  (ctx : SubstitutionContext) → (goal : ExpectedType ctx.old) → (nextGoal : ExpectedType ctx.new) →
    Comparison nextGoal.type goal.type ctx.geometry.map → Prop

structure BinderAcross (aligned : ExpectedTypesAlong) (ctx : SubstitutionContext) (kind : Former)
    {goal : ExpectedType ctx.old} {nextGoal : ExpectedType ctx.new}
    (goalComparison : Comparison nextGoal.type goal.type ctx.geometry.map)
    {domain : Small ctx.old} {body : Small domain.family.total}
    (head : Derivation ctx.old domain) (tail : Derivation _ body)
    (site : IntroductionSite goal (binderExpected kind head tail)) where
  nextDomain : Small ctx.new
  nextBody : Small nextDomain.family.total
  nextHead : Derivation ctx.new nextDomain
  nextTail : Derivation _ nextBody
  nextSite : IntroductionSite nextGoal (binderExpected kind nextHead nextTail)
  selected : selectedBinder kind nextGoal nextHead nextTail nextSite
  domainComparison : Comparison nextDomain domain ctx.geometry.map
  tailComparison : Comparison nextBody body domainComparison.map.value
  domainAligned : aligned ctx ⟨domain, head⟩ ⟨nextDomain, nextHead⟩ domainComparison
  tailAligned : aligned (ctx.termBinder head nextHead domainComparison) ⟨body, tail⟩ ⟨nextBody, nextTail⟩ tailComparison
  finishSquare : IntroductionComparison ctx site nextSite (binderComparison kind domainComparison tailComparison) goalComparison

structure ProductHeadAcross (aligned : ExpectedTypesAlong) (ctx : SubstitutionContext) (head : SurfaceReading.ProductHead ctx.source)
    (target : SurfaceReading ctx.target) where
  next : SurfaceReading.ProductHead ctx.target
  selected : target.productHead = some next
  domainComparison : Comparison next.domain head.domain ctx.geometry.map
  tailComparison : Comparison next.codomain head.codomain domainComparison.map.value
  domainAligned : aligned ctx ⟨head.domain, head.head⟩ ⟨next.domain, next.head⟩ domainComparison
  agrees : Section.Compares (domainComparison.pi tailComparison) head.member next.member

structure SumHeadAcross (ctx : SubstitutionContext) (head : SurfaceReading.SumHead ctx.source)
    (target : SurfaceReading ctx.target) where
  next : SurfaceReading.SumHead ctx.target
  selected : target.sumHead = some next
  domainComparison : Comparison next.domain head.domain ctx.geometry.map
  tailComparison : Comparison next.codomain head.codomain domainComparison.map.value
  agrees : Section.Compares (domainComparison.sigma tailComparison) head.member next.member

/-- Local premises for replay. A caller supplies stability of names
and variables and agreement of the actual conversion and head choices.
The rules below derive compound term checking from these premises. -/
structure ReplayRules (sourceHost targetHost : LexicalHost) where
  admissible : SubstitutionContext → Prop
  aligned : ExpectedTypesAlong
  extend : ∀ (ctx : SubstitutionContext), admissible ctx →
    ∀ {domain : Small ctx.old} {nextDomain : Small ctx.new}
      (head : Derivation ctx.old domain) (nextHead : Derivation ctx.new nextDomain)
      (comparison : Comparison nextDomain domain ctx.geometry.map),
      aligned ctx ⟨domain, head⟩ ⟨nextDomain, nextHead⟩ comparison → admissible (ctx.termBinder head nextHead comparison)
  name : ∀ (ctx : SubstitutionContext), admissible ctx → ∀ {label : Nat} {read : SurfaceReading ctx.source},
    sourceHost.termName ctx.source label = some read → Nonempty (RecheckedSynthesis targetHost ctx (.name label) read)
  «variable» : ∀ (ctx : SubstitutionContext), admissible ctx → ∀ index : Fin ctx.n,
    Nonempty (RecheckedSynthesis targetHost ctx (.variable index) (ctx.sourceDecls.readVariable index))
  product : ∀ (ctx : SubstitutionContext), admissible ctx →
    ∀ {written : ctx.SourceTerm} {read : SurfaceReading ctx.source} {head : SurfaceReading.ProductHead ctx.source},
      Synthesizes sourceHost ctx.source ctx.sourceDecls written read →
      read.productHead = some head → (moved : RecheckedSynthesis targetHost ctx written read) →
      Nonempty (ProductHeadAcross aligned ctx head moved.reading)
  sum : ∀ (ctx : SubstitutionContext), admissible ctx →
    ∀ {written : ctx.SourceTerm} {read : SurfaceReading ctx.source} {head : SurfaceReading.SumHead ctx.source},
      Synthesizes sourceHost ctx.source ctx.sourceDecls written read →
      read.sumHead = some head → (moved : RecheckedSynthesis targetHost ctx written read) →
      Nonempty (SumHeadAcross ctx head moved.reading)
  binder : ∀ (ctx : SubstitutionContext), admissible ctx →
    ∀ (kind : Former) {goal : ExpectedType ctx.old} {nextGoal : ExpectedType ctx.new}
      (comparison : Comparison nextGoal.type goal.type ctx.geometry.map)
      {domain : Small ctx.old} {body : Small domain.family.total}
      {head : Derivation ctx.old domain} {tail : Derivation _ body}
      {site : IntroductionSite goal (binderExpected kind head tail)},
      aligned ctx goal nextGoal comparison → selectedBinder kind goal head tail site →
      Nonempty (BinderAcross aligned ctx kind comparison head tail site)
  fibre : ∀ (ctx : SubstitutionContext), admissible ctx →
    ∀ {domain : Small ctx.old} {nextDomain : Small ctx.new}
      {body : Small domain.family.total} {nextBody : Small nextDomain.family.total}
      (head : Derivation ctx.old domain) (nextHead : Derivation ctx.new nextDomain)
      (tail : Derivation _ body) (nextTail : Derivation _ nextBody)
      (domainComparison : Comparison nextDomain domain ctx.geometry.map)
      (tailComparison : Comparison nextBody body domainComparison.map.value)
      (first : Section domain) (next : Section nextDomain)
      (agrees : Section.Compares domainComparison first next),
      aligned (ctx.termBinder head nextHead domainComparison) ⟨body, tail⟩ ⟨nextBody, nextTail⟩ tailComparison →
      aligned ctx ⟨_, .pull tail first.member⟩ ⟨_, .pull nextTail next.member⟩
        (selectedBody domainComparison tailComparison first next agrees)
  conversion : ∀ (ctx : SubstitutionContext), admissible ctx →
    ∀ {written : ctx.SourceTerm} {read : SurfaceReading ctx.source}
      (_initial : Synthesizes sourceHost ctx.source ctx.sourceDecls written read)
      (moved : RecheckedSynthesis targetHost ctx written read)
      {goal : ExpectedType ctx.old} {nextGoal : ExpectedType ctx.new}
      (comparison : Comparison nextGoal.type goal.type ctx.geometry.map) {iso : FibrantIso read.type goal.type},
      aligned ctx goal nextGoal comparison →
      sourceHost.conversions.query read.formation goal.form = some iso →
      ∃ actualIso, targetHost.conversions.query moved.reading.formation nextGoal.form = some actualIso ∧
        convert actualIso moved.reading.member =
          convert (reindexCheckingIso ctx.geometry moved.comparison comparison iso) moved.reading.member

/-- Ordinary replay uses a separate checker for its path-free type
annotations. Cubical replay derives annotation formation and its
endpoint checks in the same induction as term checking. -/
structure OrdinaryReplayRules (sourceHost targetHost : LexicalHost)
    extends ReplayRules sourceHost targetHost where
  formation : ∀ (ctx : SubstitutionContext), admissible ctx →
    ∀ {written : LexicalType ctx.n ctx.source.dimensionCount} {original : TypeReading ctx.old},
      Forms sourceHost ctx.source ctx.sourceDecls written original → ¬ containsPath written →
      ∃ moved : RecheckedFormation targetHost ctx.target ctx.targetDecls
          (written.subst ctx.written) original.expected.type ctx.geometry.map,
        aligned ctx original.expected moved.reading.expected moved.comparison

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical
