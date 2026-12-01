import CubicalLexicalOrdinarySubstitution
import CubicalPresheafPiBaseChangeCoherence
import CubicalParameterPathConfluenceObstruction

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical.OrdinaryReplayIdentity

open ScheduledRussellProducts (Small Former)
open FormationCompiler (Comparison Derivation)
open LexicalSubstitution (Geometry)

variable {context : Presheaf.{0}} {scope : Telescope context count}

def sameContext (scope : Telescope context count) (declarations : VariableDeclarations scope)
    (written : LexicalSubstitution count scope.dimensionCount count scope.dimensionCount)
    (geometry : Geometry scope scope written) : SubstitutionContext :=
  ⟨scope, scope, written, geometry, declarations, declarations⟩

inductive Admissible : SubstitutionContext → Prop
  | same {context : Presheaf.{0}} {count : Nat} (scope : Telescope context count) (declarations : VariableDeclarations scope)
      (written : LexicalSubstitution count scope.dimensionCount count scope.dimensionCount)
      (geometry : Geometry scope scope written)
      (syntaxEq : written = LexicalSubstitution.identity) (map : geometry.map = Map.identityMap context) :
      Admissible (sameContext scope declarations written geometry)

def Fixed {type : Small context} {change : Map context context}
    (comparison : Comparison type type change) : Prop :=
  ∀ {d} (value : type.family.total.At d), comparison.map.value.apply value = value

inductive Aligned : ExpectedTypesAlong
  | same {context : Presheaf.{0}} {count : Nat} (scope : Telescope context count) (declarations : VariableDeclarations scope)
      (written : LexicalSubstitution count scope.dimensionCount count scope.dimensionCount)
      (geometry : Geometry scope scope written) (goal : ExpectedType context)
      (comparison : Comparison goal.type goal.type geometry.map)
      (map : geometry.map = Map.identityMap context) (fixed : Fixed comparison) :
      Aligned (sameContext scope declarations written geometry) goal goal comparison

private def identityCmp (type : Small context) {change : Map context context}
    (map : change = Map.identityMap context) : Comparison type type change :=
  map.symm ▸ ⟨FamilyMap.identityFamily type.family.projection,
    FamilyMap.identityLift type.family.projection, FamilyMap.identity_preserves type.kan⟩

private theorem identityCmp_fixed (type : Small context) {change : Map context context}
    (map : change = Map.identityMap context) : Fixed (identityCmp type map) := by
  subst change
  exact fun _ => rfl

private theorem fixed_map {type : Small context} {change : Map context context}
    (cmp : Comparison type type change) (fixed : Fixed cmp) : cmp.map.value = Map.identityMap type.family.total :=
  Map.equal_of_apply_eq fixed

private theorem fixed_compares {type : Small context} {change : Map context context}
    (comparison : Comparison type type change) (map : change = Map.identityMap context) (fixed : Fixed comparison)
    (member : Section type) : Section.Compares comparison member member := by
  intro d site
  exact (fixed (member.member.apply site)).trans (congrArg (fun action => member.member.apply (action.apply site)) map.symm)

private theorem identitySynthesis {host : LexicalHost} {declarations : VariableDeclarations scope}
    {written : LexicalSubstitution count scope.dimensionCount count scope.dimensionCount}
    {geometry : Geometry scope scope written} {term : LexicalTerm count scope.dimensionCount}
    {original : SurfaceReading scope} (initial : Synthesizes host scope declarations term original)
    (syntaxEq : written = LexicalSubstitution.identity)
    (moved : RecheckedSynthesis host (sameContext scope declarations written geometry) term original) :
    moved.reading = original := by
  subst written
  have returns := moved.accepts
  change synthesizeWithDeclarations host scope declarations (term.subst LexicalSubstitution.identity) = some moved.reading at returns
  rw [LexicalTerm.subst_identity] at returns
  exact Option.some.inj (returns.symm.trans ((synthesize_iff host scope declarations term original).mpr initial))

private theorem firstFamilyFixed {type : Small context} {change : Map context context}
    (comparison : Comparison type type change) (map : change = Map.identityMap context) (fixed : Fixed comparison) :
    (map ▸ comparison.map : FamilyMap type.family.projection type.family.projection (Map.identityMap context)) =
      FamilyMap.identityFamily type.family.projection := by
  subst change
  exact FamilyMap.equal_of_value_eq fixed

theorem piFixed {dom : Small context} {cod : Small dom.family.total} {change : Map context context}
    (head : Comparison dom dom change) (headMap : change = Map.identityMap context) (headFixed : Fixed head)
    (tail : Comparison cod cod head.map.value) (tailFixed : Fixed tail) :
    Fixed (head.pi tail) := by
  subst change
  have h := firstFamilyFixed head rfl headFixed
  cases head with
  | mk headMap headLift headPres =>
    change headMap = _ at h
    subst headMap
    have t := firstFamilyFixed tail rfl tailFixed
    cases tail with
    | mk tailMap tailLift tailPres =>
      change tailMap = _ at t
      subst tailMap
      intro d value
      change (DependentProduct.productMap (FamilyMap.identityFamily dom.family.projection)
        (FamilyMap.identityFamily cod.family.projection) headLift).value.apply value = value
      rw [DependentProduct.productMap_identity]
      rfl

theorem sigmaFixed {dom : Small context} {cod : Small dom.family.total} {change : Map context context}
    (head : Comparison dom dom change) (headMap : change = Map.identityMap context) (headFixed : Fixed head)
    (tail : Comparison cod cod head.map.value) (tailFixed : Fixed tail) :
    Fixed (head.sigma tail) := by
  subst change
  have h := firstFamilyFixed head rfl headFixed
  cases head with
  | mk headMap headLift headPres =>
    change headMap = _ at h
    subst headMap
    have t := firstFamilyFixed tail rfl tailFixed
    cases tail with
    | mk tailMap tailLift tailPres =>
      change tailMap = _ at t
      subst tailMap
      intro d value
      rfl

/-- Admit any expected formation unchanged along an admissible identity context. -/
theorem alignGoal (ctx : SubstitutionContext) (allowed : Admissible ctx)
    (goal : ExpectedType ctx.old) : Nonempty (Σ next : ExpectedType ctx.new,
      {cmp : Comparison next.type goal.type ctx.geometry.map // Aligned ctx goal next cmp}) := by
  cases allowed with
  | same scope decl written geometry syntaxEq mapEq =>
    exact ⟨⟨goal, identityCmp goal.type mapEq, .same scope decl written geometry goal _ mapEq (identityCmp_fixed _ mapEq)⟩⟩

private theorem extend_rule (ctx : SubstitutionContext) (allowed : Admissible ctx)
    {domain : Small ctx.old} {newDomain : Small ctx.new}
    (head : Derivation ctx.old domain) (nextHead : Derivation ctx.new newDomain)
    (cmp : Comparison newDomain domain ctx.geometry.map)
    (aligned : Aligned ctx ⟨domain, head⟩ ⟨newDomain, nextHead⟩ cmp) :
    Admissible (ctx.termBinder head nextHead cmp) := by
  cases allowed with
  | same scope decl sigma geometry syntaxEq mapEq =>
    cases aligned
    rename_i fixed
    have termEq : sigma.termBinder = LexicalSubstitution.identity :=
      (congrArg LexicalSubstitution.termBinder syntaxEq).trans LexicalSubstitution.termBinder_identity
    exact .same _ _ _ _ termEq (fixed_map _ fixed)

private theorem formation_rule (host : LexicalHost) (ctx : SubstitutionContext) (allowed : Admissible ctx)
    {written : LexicalType ctx.n ctx.source.dimensionCount} {original : TypeReading ctx.old}
    (formed : Forms host ctx.source ctx.sourceDecls written original) (_ordinary : ¬ containsPath written) :
    ∃ moved : RecheckedFormation host ctx.target ctx.targetDecls
      (written.subst ctx.written) original.expected.type ctx.geometry.map,
      Aligned ctx original.expected moved.reading.expected moved.comparison := by
  cases allowed with
  | same scope decl sigma geometry syntaxEq mapEq =>
    subst sigma
    let comparison := identityCmp original.expected.type mapEq
    have actual : Forms host scope decl (written.subst LexicalSubstitution.identity) original :=
      (LexicalType.subst_identity written).symm ▸ formed
    exact ⟨⟨original, actual, comparison⟩, .same scope decl _ geometry original.expected comparison mapEq
      (identityCmp_fixed _ mapEq)⟩

private theorem name_rule (host : LexicalHost) (ctx : SubstitutionContext) (allowed : Admissible ctx)
    {label : Nat} {read : SurfaceReading ctx.source} (declared : host.termName ctx.source label = some read) :
    Nonempty (RecheckedSynthesis host ctx (.name label) read) := by
  cases allowed with
  | same scope decl sigma geometry syntaxEq mapEq =>
    let cmp := identityCmp read.type mapEq
    exact ⟨⟨read, .name declared, cmp, fixed_compares cmp mapEq (identityCmp_fixed _ mapEq) read.member⟩⟩

private theorem variable_rule (host : LexicalHost) (ctx : SubstitutionContext) (allowed : Admissible ctx) (index : Fin ctx.n) :
    Nonempty (RecheckedSynthesis host ctx (.variable index) (ctx.sourceDecls.readVariable index)) := by
  cases allowed with
  | same scope decl sigma geometry syntaxEq mapEq =>
    subst sigma
    let selected := decl.readVariable index
    let cmp := identityCmp selected.type mapEq
    have reading : Synthesizes host scope decl ((LexicalTerm.variable index).subst LexicalSubstitution.identity) selected :=
      .variable decl index
    exact ⟨⟨selected, reading, cmp, fixed_compares cmp mapEq (identityCmp_fixed _ mapEq) selected.member⟩⟩

private theorem product_rule (host : LexicalHost) (ctx : SubstitutionContext) (allowed : Admissible ctx)
    {written : ctx.SourceTerm} {read : SurfaceReading ctx.source} {head : SurfaceReading.ProductHead ctx.source}
    (initial : Synthesizes host ctx.source ctx.sourceDecls written read)
    (selected : read.productHead = some head) (moved : RecheckedSynthesis host ctx written read) :
    Nonempty (ProductHeadAcross Aligned ctx head moved.reading) := by
  cases allowed with
  | same scope decl sigma geometry syntaxEq mapEq =>
    have same := identitySynthesis initial syntaxEq moved
    let headCmp := identityCmp head.domain mapEq
    let tailCmp := identityCmp head.codomain (fixed_map headCmp (identityCmp_fixed _ mapEq))
    exact ⟨⟨head, same.symm ▸ selected, headCmp, tailCmp, .same scope decl sigma geometry ⟨head.domain, head.head⟩
      headCmp mapEq (identityCmp_fixed _ mapEq), fixed_compares (headCmp.pi tailCmp) mapEq
      (piFixed headCmp mapEq (identityCmp_fixed _ mapEq) tailCmp
        (identityCmp_fixed _ (fixed_map headCmp (identityCmp_fixed _ mapEq)))) head.member⟩⟩

private theorem sum_rule (host : LexicalHost) (ctx : SubstitutionContext) (allowed : Admissible ctx)
    {written : ctx.SourceTerm} {read : SurfaceReading ctx.source} {head : SurfaceReading.SumHead ctx.source}
    (initial : Synthesizes host ctx.source ctx.sourceDecls written read)
    (selected : read.sumHead = some head) (moved : RecheckedSynthesis host ctx written read) :
    Nonempty (SumHeadAcross ctx head moved.reading) := by
  cases allowed with
  | same scope decl sigma geometry syntaxEq mapEq =>
    have same := identitySynthesis initial syntaxEq moved
    let headCmp := identityCmp head.domain mapEq
    let tailCmp := identityCmp head.codomain (fixed_map headCmp (identityCmp_fixed _ mapEq))
    exact ⟨⟨head, same.symm ▸ selected, headCmp, tailCmp,
      fixed_compares (headCmp.sigma tailCmp) mapEq
        (sigmaFixed headCmp mapEq (identityCmp_fixed _ mapEq) tailCmp
          (identityCmp_fixed _ (fixed_map headCmp (identityCmp_fixed _ mapEq)))) head.member⟩⟩

private theorem transportQuery {host : LexicalHost} {read next : SurfaceReading scope}
    (same : next = read) (goal : ExpectedType context) (iso : FibrantIso read.type goal.type)
    (query : host.conversions.query read.formation goal.form = some iso) :
    ∃ targetIso, host.conversions.query next.formation goal.form = some targetIso ∧
      convert targetIso next.member = convert iso read.member := by
  subst next
  exact ⟨iso, query, rfl⟩

private theorem conversion_rule (host : LexicalHost) (ctx : SubstitutionContext) (allowed : Admissible ctx)
    {written : ctx.SourceTerm} {read : SurfaceReading ctx.source}
    (initial : Synthesizes host ctx.source ctx.sourceDecls written read) (moved : RecheckedSynthesis host ctx written read)
    {goal : ExpectedType ctx.old} {nextGoal : ExpectedType ctx.new}
    (cmp : Comparison nextGoal.type goal.type ctx.geometry.map) {iso : FibrantIso read.type goal.type}
    (aligned : Aligned ctx goal nextGoal cmp) (query : host.conversions.query read.formation goal.form = some iso) :
    ∃ actualIso, host.conversions.query moved.reading.formation nextGoal.form = some actualIso ∧
      convert actualIso moved.reading.member =
        convert (reindexCheckingIso ctx.geometry moved.comparison cmp iso) moved.reading.member := by
  cases allowed with
  | same scope decl sigma geometry syntaxEq mapEq =>
    cases aligned
    rename_i _ cmp fixed
    have same := identitySynthesis initial syntaxEq moved
    obtain ⟨targetIso, selected, value⟩ := transportQuery same goal iso query
    refine ⟨targetIso, selected, value.trans ?_⟩
    apply section_eq_of_member
    apply Map.equal_of_apply_eq
    intro d site
    have basePoint := congrArg (fun map => (convert iso read.member).member.apply (map.apply site)) mapEq.symm
    have movedPoint := reindexCheckingIso_compares geometry moved.comparison cmp iso moved.agrees site
    exact basePoint.trans (movedPoint.symm.trans (fixed _))

private theorem binder_rule (ctx : SubstitutionContext) (allowed : Admissible ctx)
    (kind : Former) {goal : ExpectedType ctx.old} {nextGoal : ExpectedType ctx.new}
    (comparison : Comparison nextGoal.type goal.type ctx.geometry.map)
    {domain : Small ctx.old} {body : Small domain.family.total}
    {head : Derivation ctx.old domain} {tail : Derivation _ body}
    {site : IntroductionSite goal (binderExpected kind head tail)}
    (aligned : Aligned ctx goal nextGoal comparison) (selected : selectedBinder kind goal head tail site) :
    Nonempty (BinderAcross Aligned ctx kind comparison head tail site) := by
  cases allowed
  cases aligned with
  | same _ _ _ _ goal comparison mapEq goalFixed =>
    rename_i scope decl written geometry _ _
    let domainCmp := identityCmp domain mapEq
    have domainFixed : Fixed domainCmp := identityCmp_fixed domain mapEq
    have tailMap := fixed_map domainCmp domainFixed
    let tailCmp := identityCmp body tailMap
    have tailFixed : Fixed tailCmp := identityCmp_fixed body tailMap
    have binderFixed : Fixed (binderComparison (head := head) (tail := tail)
        (nextHead := head) (nextTail := tail) kind domainCmp tailCmp) := by
      cases kind
      · exact piFixed domainCmp mapEq domainFixed tailCmp tailFixed
      · exact sigmaFixed domainCmp mapEq domainFixed tailCmp tailFixed
    have square : IntroductionComparison (sameContext scope decl written geometry) site site
        (binderComparison kind domainCmp tailCmp) comparison := by
      intro d member
      exact (goalFixed (site.conversion.forward.value.apply member)).trans
        (congrArg site.conversion.forward.value.apply (binderFixed member)).symm
    have tailAligned : Aligned ((sameContext scope decl written geometry).termBinder head head domainCmp)
        ⟨body, tail⟩ ⟨body, tail⟩ tailCmp :=
      .same (.term scope domain) (decl.termExtension head) written.termBinder
        (geometry.underTermComparison domainCmp) ⟨body, tail⟩ tailCmp tailMap (fun value => tailFixed value)
    exact ⟨⟨domain, body, head, tail, site, selected, domainCmp, tailCmp,
      .same scope decl written geometry ⟨domain, head⟩ domainCmp mapEq domainFixed, tailAligned, square⟩⟩

private def newestType {context : Presheaf.{0}} {count : Nat} (scope : Telescope context count) :
    Option (Σ context : Presheaf.{0}, Small context) :=
  match count with
  | 0 => none
  | _ + 1 => some ⟨(scope.field 0).prefixContext, (scope.field 0).type⟩

private theorem alignedNewest {ctx : SubstitutionContext} {first : ExpectedType ctx.old} {next : ExpectedType ctx.new}
    {cmp : Comparison next.type first.type ctx.geometry.map} (aligned : Aligned ctx first next cmp) :
    newestType ctx.source = newestType ctx.target := by
  cases aligned
  rfl

private theorem alignedGoal {ctx : SubstitutionContext} {first : ExpectedType ctx.old} {next : ExpectedType ctx.new}
    {cmp : Comparison next.type first.type ctx.geometry.map} (aligned : Aligned ctx first next cmp) :
    HEq first next := by
  cases aligned
  rfl

private theorem alignedParameterMap {ctx : SubstitutionContext} {first : ExpectedType ctx.old} {next : ExpectedType ctx.new}
    {cmp : Comparison next.type first.type ctx.geometry.map} (aligned : Aligned ctx first next cmp) :
    HEq ctx.geometry.map (Map.identityMap ctx.old) := by
  cases aligned
  rename_i mapEq _
  exact heq_of_eq mapEq

private theorem alignedComparisonMap {ctx : SubstitutionContext} {first : ExpectedType ctx.old} {next : ExpectedType ctx.new}
    {cmp : Comparison next.type first.type ctx.geometry.map} (aligned : Aligned ctx first next cmp) :
    HEq cmp.map.value (Map.identityMap first.type.family.total) := by
  cases aligned
  rename_i fixed
  exact heq_of_eq (fixed_map _ fixed)

private theorem fibre_rule (ctx : SubstitutionContext) (allowed : Admissible ctx)
    {domain : Small ctx.old} {nextDomain : Small ctx.new}
    {body : Small domain.family.total} {nextBody : Small nextDomain.family.total}
    (head : Derivation ctx.old domain) (nextHead : Derivation ctx.new nextDomain)
    (tail : Derivation _ body) (nextTail : Derivation _ nextBody)
    (domainComparison : Comparison nextDomain domain ctx.geometry.map)
    (tailComparison : Comparison nextBody body domainComparison.map.value)
    (first : Section domain) (next : Section nextDomain)
    (agrees : Section.Compares domainComparison first next)
    (tailAligned : Aligned (ctx.termBinder head nextHead domainComparison) ⟨body, tail⟩ ⟨nextBody, nextTail⟩ tailComparison) :
    Aligned ctx ⟨_, .pull tail first.member⟩ ⟨_, .pull nextTail next.member⟩
      (selectedBody domainComparison tailComparison first next agrees) := by
  cases allowed with
  | same scope decl sigma geometry syntaxEq mapEq =>
    have binderType := alignedNewest tailAligned
    change some (⟨_, domain⟩ : Σ context : Presheaf.{0}, Small context) = some ⟨_, nextDomain⟩ at binderType
    have equal := Option.some.inj binderType
    rw [Sigma.mk.injEq] at equal
    have domainSame := eq_of_heq equal.2
    subst nextDomain
    have forms : (⟨body, tail⟩ : ExpectedType domain.family.total) = ⟨nextBody, nextTail⟩ :=
      eq_of_heq (alignedGoal tailAligned)
    injection forms with sameBody sameTail
    subst nextBody
    cases eq_of_heq sameTail
    have mapDomain : domainComparison.map.value = Map.identityMap domain.family.total :=
      eq_of_heq (alignedParameterMap tailAligned)
    have mapTail : tailComparison.map.value = Map.identityMap body.family.total :=
      eq_of_heq (alignedComparisonMap tailAligned)
    have argSame : next = first := by
      apply section_eq_of_member
      apply Map.equal_of_apply_eq
      intro d site
      calc
        _ = domainComparison.map.value.apply (next.member.apply site) :=
          (congrArg (fun map => map.apply (next.member.apply site)) mapDomain).symm
        _ = first.member.apply (geometry.map.apply site) := agrees site
        _ = _ := congrArg (fun map => first.member.apply (map.apply site)) mapEq
    subst next
    let comp := selectedBody domainComparison tailComparison first first agrees
    have fixed : Fixed comp := by
      intro d value
      apply (body.family.reindexLift first.member).ext
      · exact (comp.map.over value).trans (congrArg (fun map => map.apply value.1) mapEq)
      · exact (selectedBody_projects domainComparison tailComparison first first agrees value).trans
          (congrArg (fun map => map.apply ((body.family.reindexFamilyMap first.member).value.apply value)) mapTail)
    exact .same scope decl sigma geometry ⟨_, .pull tail first.member⟩ comp mapEq fixed


/-- The complete same-host identity policy. It requires an identity written
substitution and an identity underlying map, independent of the geometry's
chosen typed code. -/
def rules (host : LexicalHost) : OrdinaryReplayRules host host where
  admissible := Admissible
  aligned := Aligned
  extend := extend_rule
  formation := formation_rule host
  name := name_rule host
  «variable» := variable_rule host
  product := product_rule host
  sum := sum_rule host
  binder := binder_rule
  fibre := fibre_rule
  conversion := conversion_rule host

/-- The canonical starting point for replay under identity. -/
def identityContext (scope : Telescope context count) (declarations : VariableDeclarations scope) :
    SubstitutionContext := sameContext scope declarations LexicalSubstitution.identity (Geometry.identity scope)

theorem identity_admissible (scope : Telescope context count) (declarations : VariableDeclarations scope) :
    Admissible (identityContext scope declarations) := .same _ _ _ _ rfl rfl


/-- Replay produces the very same accepted reading, including its exact
formation and decorated term, when starting at the canonical identity. -/
theorem recheckSynthesis_exact (host : LexicalHost) (declarations : VariableDeclarations scope)
    {term : LexicalTerm count scope.dimensionCount} {reading : SurfaceReading scope}
    (accepted : Synthesizes host scope declarations term reading) (ordinary : ordinaryTerm term) :
    ∃ moved : RecheckedSynthesis host (identityContext scope declarations) term reading,
      moved.reading = reading := by
  obtain ⟨moved⟩ := recheckOrdinarySynthesis (rules host) (identityContext scope declarations)
    (identity_admissible scope declarations) accepted ordinary
  exact ⟨moved, identitySynthesis accepted rfl moved⟩

namespace Example

open PresheafNat (terminal fibrantNat)
open PathConfluenceObstruction (eqIso registry)

private abbrev emptyScope := Telescope.empty terminal
private def declarations := VariableDeclarations.default emptyScope
private def terminalMap (context : Presheaf.{0}) : Map context terminal := ⟨fun _ => (), fun _ _ => rfl⟩

private def natIn (context : Presheaf.{0}) : ExpectedType context :=
  ⟨fibrantNat.reindex (terminalMap context), .pull (.given fibrantNat) (terminalMap context)⟩

private def namedNumeral (scope : Telescope context count) (number : Nat) : SurfaceReading scope :=
  .ofDecorated (.given (natIn context).form ⟨⟨fun site => ⟨site, number⟩, fun _ _ => rfl⟩, fun _ => rfl⟩)

private noncomputable def host : LexicalHost where
  conversions := registry
  typeName {context} {_count} _ label := if label = 0 then some (natIn context) else none
  termName scope label := if label = 7 ∨ label = 9 then some (namedNumeral scope label) else none
  pathHead _ := none
  pathBoundary _ := none
  glueBoundary _ := none
  kanBoundary _ _ := none

private theorem registryQuery {left right : Small context} (source : Derivation context left)
    (goal : Derivation context right) (same : left = right) :
    registry.query source goal = some (eqIso same) := by
  classical
  change (if eq : left = right then some (eqIso eq) else none) = _
  rw [dite_eq_left same]

private abbrev head := (natIn terminal).form
private abbrev tail := (natIn (natIn terminal).type.family.total).form
private def first : SurfaceAt emptyScope head :=
  ⟨_, .convert head (eqIso rfl) (namedNumeral emptyScope 7).term, rfl⟩

private theorem selectedNat : (natIn terminal).type =
    (natIn (natIn terminal).type.family.total).type.reindex first.member.member := by
  symm
  change (fibrantNat.reindex (terminalMap (natIn terminal).type.family.total)).reindex first.member.member =
    fibrantNat.reindex (terminalMap terminal)
  rw [fibrantNat.reindex_compose]
  exact congrArg fibrantNat.reindex (Map.equal_of_apply_eq fun _ => rfl)

private def second : SurfaceAt emptyScope (.pull tail first.member.member) :=
  ⟨_, .convert (.pull tail first.member.member) (eqIso selectedNat) (namedNumeral emptyScope 9).term, rfl⟩

private def annotatedPair : LexicalTerm 0 emptyScope.dimensionCount :=
  .annotate (.sigma (.name 0) (.name 0)) (.pair (.name 7) (.name 9))

private def pair : SurfaceAt emptyScope (.sigma head tail) := ExpectedType.pairResult tail first second

private theorem pairAccepted : Synthesizes host emptyScope declarations annotatedPair (.ofDecorated pair.term) := by
  have domain : Forms host emptyScope declarations (.name 0) ⟨natIn terminal, none⟩ := .name rfl
  have body : Forms host (.term emptyScope (natIn terminal).type) (declarations.termExtension head)
      (.name 0) ⟨natIn (natIn terminal).type.family.total, none⟩ := .name rfl
  have form := Forms.sigma domain body
  have firstAccepted : Checks host emptyScope declarations (.name 7) ⟨⟨_, head⟩, none⟩ first :=
    .convert (.name rfl) (registryQuery (namedNumeral emptyScope 7).formation head rfl)
  have secondAccepted : Checks host emptyScope declarations (.name 9)
      ⟨⟨_, .pull tail first.member.member⟩, none⟩ second :=
    .convert (.name rfl) (registryQuery (namedNumeral emptyScope 9).formation (.pull tail first.member.member) selectedNat)
  have checked := Checks.pair (goal := ⟨⟨_, .sigma head tail⟩, none⟩)
    (site := IntroductionSite.direct) rfl firstAccepted secondAccepted
  exact .annotate form checked

private def actualSum : SurfaceReading.SumHead emptyScope := ⟨_, _, head, tail, pair.member, pair.term, rfl⟩

private theorem projectionAccepted : Synthesizes host emptyScope declarations (.second annotatedPair) actualSum.secondExact :=
  .second pairAccepted ((SurfaceReading.second_exact _ _).mpr ⟨actualSum, rfl, rfl⟩)

/-- The replay theorem applies to an accepted annotated pair with two
registry-checked numerals and then synthesizes its dependent second
projection, keeping the literal selected formation and reading. -/
theorem replays_checked_second_projection :
    let ctx := identityContext emptyScope declarations
    ∃ moved : RecheckedSynthesis host ctx (.second annotatedPair) actualSum.secondExact,
      synthesizeWithDeclarations host ctx.target ctx.targetDecls ((.second annotatedPair : ctx.SourceTerm).subst ctx.written) =
        some actualSum.secondExact ∧
      HEq moved.reading.formation (Derivation.pull tail (sigmaFirst pair.member).member) ∧
      moved.reading.term.ruleTree = .node .second [.node .pair [.node .leaf [], .node .leaf []]] := by
  obtain ⟨replayed, selected⟩ := recheckSynthesis_exact host declarations projectionAccepted
    (by simp [annotatedPair, ordinaryTerm, containsPath])
  refine ⟨replayed, replayed.accepts.trans (congrArg some selected), ?_⟩
  rw [selected]
  exact ⟨HEq.rfl, rfl⟩

end Example

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical.OrdinaryReplayIdentity
