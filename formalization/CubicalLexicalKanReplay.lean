import CubicalLexicalReplayContext
import CubicalLexicalKanSubstitution

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical

open BoundSides (Dimension)
open DependentKan (Exterior Sides sideComparison endpointComparison Valid)
open DependentPaths (Ambient endpointSite)
open FormationCompiler (Comparison Derivation)
open MixedSubstitution (liftDimension)
open Russell.UATransport (intervalProduct)

private def moveSide {context : Presheaf.{0}} {ambient : Ambient context}
    {first next : Exterior context} (same : first = next) (wall : Section (ambient.reindex first.includeInterval)) :
    Section (ambient.reindex next.includeInterval) :=
  Eq.mp (congrArg (fun exterior : Exterior context => Section (ambient.reindex exterior.includeInterval)) same) wall

private theorem transportSides_at {old new : Presheaf.{0}} {n m : Nat} {change : Map new old}
    {first : Fin n → Exterior old} {next : Fin m → Exterior new} (order : WallOrder change first next)
    {ambient : Ambient new} (sections : Sides next ambient) (index : Fin n) (targetIndex : Fin m)
    (indices : index.cast order.arity = targetIndex) (faces : next targetIndex = (first index).pull change) :
    order.transportSides sections index = moveSide faces (sections targetIndex) := by
  subst targetIndex
  rcases order with ⟨arity, same⟩
  subst m
  change next = (fun j => (first j).pull change) at same
  subst next
  rfl

private theorem comparisonMap_cast {old new : Presheaf.{0}} {first next : Map new old}
    {oldType : ScheduledRussellProducts.Small old} {newType : ScheduledRussellProducts.Small new}
    (same : first = next) (comparison : Comparison newType oldType first) (member : newType.family.total.At d) :
    (same ▸ comparison : Comparison newType oldType next).map.value.apply member = comparison.map.value.apply member := by
  subst next
  rfl

private theorem sideComparison_projects {old new : Presheaf.{0}} {change : Map new old}
    {firstFamily : Ambient old} {nextFamily : Ambient new}
    (comparison : Comparison nextFamily firstFamily (liftDimension change)) (guard : Exterior old)
    (member : (nextFamily.reindex (guard.pull change).includeInterval).family.total.At d) :
    (firstFamily.family.reindexFamilyMap guard.includeInterval).value.apply
      ((sideComparison comparison guard).map.value.apply member) =
      comparison.map.value.apply ((nextFamily.family.reindexFamilyMap (guard.pull change).includeInterval).value.apply member) := by
  let movedSite := (guard.pull change).includeInterval
  let canonical := Comparison.canonical nextFamily movedSite
  let combined : Comparison (nextFamily.reindex movedSite) firstFamily (movedSite.thenMap (liftDimension change)) :=
    ⟨canonical.map.thenFamily comparison.map, canonical.lift.thenLift comparison.lift,
      FamilyMap.Preserves.thenFamily canonical.preserves comparison.preserves⟩
  let faceMap := liftDimension (guard.face.contextMap change)
  let incidence : movedSite.thenMap (liftDimension change) = faceMap.thenMap guard.includeInterval :=
    Map.equal_of_apply_eq (fun _ => rfl)
  let moved : Comparison (nextFamily.reindex movedSite) firstFamily (faceMap.thenMap guard.includeInterval) :=
    incidence ▸ combined
  have factored : sideComparison comparison guard = Comparison.factor guard.includeInterval faceMap moved := rfl
  rw [factored]
  exact ((firstFamily.family.reindexLift guard.includeInterval).lift_value _ _ (moved.map.over member)).trans
    (comparisonMap_cast incidence combined member)

section WholeWall

variable (ctx : SubstitutionContext)
variable {firstFamily : Ambient ctx.old} {nextFamily : Ambient ctx.new}
variable (comparison : Comparison nextFamily firstFamily ctx.dimensionBinder.geometry.map)

abbrev sourceWallExterior (guard : Dimension ctx.source.dimensionCount) : Exterior ctx.old :=
  (WrittenFace.ofScoped ctx.source guard).interpret

abbrev targetWallExterior (guard : Dimension ctx.source.dimensionCount) : Exterior ctx.new :=
  (WrittenFace.ofScoped ctx.target (guard.subst ctx.written.dimension)).interpret

private opaque sideComparisonData (first : Exterior ctx.old) (next : Exterior ctx.new)
    (same : next = first.pull ctx.geometry.map)
    (map : Map (intervalProduct next.face.context) (intervalProduct first.face.context))
    (mapMatches : HEq map (liftDimension (first.face.contextMap ctx.geometry.map))) :
    { selected : Comparison (nextFamily.reindex next.includeInterval) (firstFamily.reindex first.includeInterval) map //
      (∀ (oldWall : Section (firstFamily.reindex first.includeInterval))
        (newWall : Section (nextFamily.reindex next.includeInterval)),
          Section.Compares selected oldWall newWall →
          Section.Compares (sideComparison (change := ctx.geometry.map) (ambient := firstFamily) (localType := nextFamily)
            comparison first) oldWall (moveSide (ambient := nextFamily) same newWall)) ∧
      (∀ {d} (value : (nextFamily.reindex next.includeInterval).family.total.At d),
        (firstFamily.family.reindexFamilyMap first.includeInterval).value.apply (selected.map.value.apply value) =
          comparison.map.value.apply ((nextFamily.family.reindexFamilyMap next.includeInterval).value.apply value)) } := by
  subst next
  have exactMap := eq_of_heq mapMatches
  subst map
  exact ⟨sideComparison comparison first, fun _ _ agrees => agrees, sideComparison_projects comparison first⟩

private abbrev wallSideData (guard : Dimension ctx.source.dimensionCount) :=
  sideComparisonData ctx comparison (sourceWallExterior ctx guard) (targetWallExterior ctx guard)
    (ctx.geometry.writtenFace guard) ((ctx.writtenFaceBinder guard).dimensionBinder).geometry.map
    (kanWallGeometry_map ctx.geometry guard)

/-- The comparison used by the recursive check lives over the literal
map of the actual written face, extended by the fresh wall dimension. -/
def wallSideComparison (guard : Dimension ctx.source.dimensionCount) :
    Comparison (nextFamily.reindex (targetWallExterior ctx guard).includeInterval)
      (firstFamily.reindex (sourceWallExterior ctx guard).includeInterval)
      ((ctx.writtenFaceBinder guard).dimensionBinder).geometry.map :=
  (wallSideData ctx comparison guard).val

set_option maxHeartbeats 1000000 in
theorem wallSideComparison_agrees (guard : Dimension ctx.source.dimensionCount)
    (oldWall : Section (firstFamily.reindex (sourceWallExterior ctx guard).includeInterval))
    (newWall : Section (nextFamily.reindex (targetWallExterior ctx guard).includeInterval))
    (compares : Section.Compares (wallSideComparison ctx comparison guard) oldWall newWall) :
    Section.Compares (sideComparison (change := ctx.geometry.map) (ambient := firstFamily) (localType := nextFamily)
      comparison (sourceWallExterior ctx guard)) oldWall
      (moveSide (ambient := nextFamily) (first := targetWallExterior ctx guard)
        (next := (sourceWallExterior ctx guard).pull ctx.geometry.map) (ctx.geometry.writtenFace guard) newWall) := by
  unfold wallSideComparison at compares
  have spec := (@wallSideData ctx firstFamily nextFamily comparison guard).property.1
  exact @spec oldWall newWall (@compares)

/-- The wall comparison projects to the given ambient comparison on
the whole interval, using the actual interpreted source and target sites. -/
theorem wallSideComparison_projects (guard : Dimension ctx.source.dimensionCount)
    (value : (nextFamily.reindex (targetWallExterior ctx guard).includeInterval).family.total.At d) :
    (firstFamily.family.reindexFamilyMap (sourceWallExterior ctx guard).includeInterval).value.apply
      ((wallSideComparison ctx comparison guard).map.value.apply value) =
      comparison.map.value.apply ((nextFamily.family.reindexFamilyMap
        (targetWallExterior ctx guard).includeInterval).value.apply value) := by
  exact (@wallSideData ctx firstFamily nextFamily comparison guard).property.2 (d := d) value

end WholeWall

/-- The ordinary recursive checker can be used on a whole wall once
its actual site is admitted and its selected body formations align. -/
abbrev WallCheckReplay (sourceHost targetHost : LexicalHost) (admissible : SubstitutionContext → Prop)
    (aligned : ExpectedTypesAlong) (fuel : Nat) : Prop :=
  ∀ (ctx : SubstitutionContext), admissible ctx →
    ∀ {term : ctx.SourceTerm} {firstGoal : TypeReading ctx.old} {nextGoal : TypeReading ctx.new}
      {first : SurfaceAt ctx.source firstGoal.expected.form},
      Checks sourceHost ctx.source ctx.sourceDecls term firstGoal first → term.weight < fuel →
      (comparison : Comparison nextGoal.expected.type firstGoal.expected.type ctx.geometry.map) →
      aligned ctx firstGoal.expected nextGoal.expected comparison →
      firstGoal.canonicalPath.isSome = nextGoal.canonicalPath.isSome →
      ∃ next : SurfaceAt ctx.target nextGoal.expected.form,
        Checks targetHost ctx.target ctx.targetDecls (term.subst ctx.written) nextGoal next ∧
        Section.Compares comparison first.member next.member

structure KanWallReplayRules (admissible : SubstitutionContext → Prop) (aligned : ExpectedTypesAlong) where
  admit : ∀ (ctx : SubstitutionContext), admissible ctx → (guard : Dimension ctx.source.dimensionCount) →
    admissible ((ctx.writtenFaceBinder guard).dimensionBinder)
  align : ∀ (ctx : SubstitutionContext), admissible ctx →
    ∀ {firstFamily : Ambient ctx.old} {nextFamily : Ambient ctx.new}
      (firstForm : Derivation _ firstFamily) (nextForm : Derivation _ nextFamily)
      (comparison : Comparison nextFamily firstFamily ctx.dimensionBinder.geometry.map),
      aligned ctx.dimensionBinder ⟨firstFamily, firstForm⟩ ⟨nextFamily, nextForm⟩ comparison →
      ∀ guard : Dimension ctx.source.dimensionCount,
        aligned ((ctx.writtenFaceBinder guard).dimensionBinder)
          ⟨_, .pull firstForm (sourceWallExterior ctx guard).includeInterval⟩
          ⟨_, .pull nextForm (targetWallExterior ctx guard).includeInterval⟩ (wallSideComparison ctx comparison guard)

structure RecheckedKanWalls (targetHost : LexicalHost) (ctx : SubstitutionContext)
    {firstFamily : Ambient ctx.old} {nextFamily : Ambient ctx.new}
    {firstForm : Derivation _ firstFamily} (nextForm : Derivation _ nextFamily)
    (comparison : Comparison nextFamily firstFamily ctx.dimensionBinder.geometry.map)
    (walls : LexicalWalls ctx.n ctx.source.dimensionCount) (first : WallReadings ctx.source firstForm) where
  reading : WallReadings ctx.target nextForm
  checked : ChecksWalls targetHost ctx.target ctx.targetDecls nextForm (walls.subst ctx.written) reading
  order : WallOrder ctx.geometry.map (wallExteriors first) (wallExteriors reading)
  compares : ∀ index, Section.Compares (sideComparison comparison (wallExteriors first index))
    (wallSections first index) (order.transportSides (wallSections reading) index)

/-- A literal guard and its entire bound line occur at one position in
the finite wall list. Coincident or empty faces keep their occurrences. -/
inductive WallOccurs {n d : Nat} (guard : Dimension d) (line : LexicalTerm n (d + 1)) : LexicalWalls n d → Prop
  | first (rest : LexicalWalls n d) : WallOccurs guard line (.extend guard line rest)
  | later {head : Dimension d} {body : LexicalTerm n (d + 1)} {rest : LexicalWalls n d} :
      WallOccurs guard line rest → WallOccurs guard line (.extend head body rest)

theorem WallOccurs.line_lt_weight {guard : Dimension d} {line : LexicalTerm n (d + 1)} {walls : LexicalWalls n d}
    (occurs : WallOccurs guard line walls) : line.weight < walls.weight := by
  induction occurs with
  | first rest => exact Nat.lt_succ_of_le (Nat.le_add_right _ _)
  | later _ smaller => exact Nat.lt_trans smaller (Nat.lt_succ_of_le (Nat.le_add_left _ _))

/-- A local callback handles exactly the checked whole lines occurring
in this wall table, at their actual face and dimension scopes. -/
abbrev OccurringWallReplay (sourceHost targetHost : LexicalHost) (ctx : SubstitutionContext)
    {firstFamily : Ambient ctx.old} {nextFamily : Ambient ctx.new}
    (firstForm : Derivation _ firstFamily) (nextForm : Derivation _ nextFamily)
    (comparison : Comparison nextFamily firstFamily ctx.dimensionBinder.geometry.map)
    (walls : LexicalWalls ctx.n ctx.source.dimensionCount) : Prop :=
  ∀ {guard : Dimension ctx.source.dimensionCount} {line : LexicalTerm ctx.n (ctx.source.dimensionCount + 1)},
    WallOccurs guard line walls →
    let wallCtx := (ctx.writtenFaceBinder guard).dimensionBinder
    let sourceGoal : TypeReading wallCtx.old := ⟨⟨_, .pull firstForm (sourceWallExterior ctx guard).includeInterval⟩, none⟩
    let targetGoal : TypeReading wallCtx.new := ⟨⟨_, .pull nextForm (targetWallExterior ctx guard).includeInterval⟩, none⟩
    ∀ {first : SurfaceAt wallCtx.source sourceGoal.expected.form},
      Checks sourceHost wallCtx.source wallCtx.sourceDecls line sourceGoal first →
      ∃ next : SurfaceAt wallCtx.target targetGoal.expected.form,
        Checks targetHost wallCtx.target wallCtx.targetDecls (line.subst wallCtx.written) targetGoal next ∧
        Section.Compares (wallSideComparison ctx comparison guard) first.member next.member

theorem RecheckedKanWalls.accepts {targetHost : LexicalHost} {ctx : SubstitutionContext}
    {firstFamily : Ambient ctx.old} {nextFamily : Ambient ctx.new}
    {firstForm : Derivation _ firstFamily} {nextForm : Derivation _ nextFamily}
    {comparison : Comparison nextFamily firstFamily ctx.dimensionBinder.geometry.map}
    {walls : LexicalWalls ctx.n ctx.source.dimensionCount} {first : WallReadings ctx.source firstForm}
    (moved : RecheckedKanWalls targetHost ctx nextForm comparison walls first) :
    checkWallsWithDeclarations targetHost ctx.target ctx.targetDecls nextForm (walls.subst ctx.written) =
      some moved.reading :=
  (checkWalls_iff targetHost _ _ _ _ _).mpr moved.checked

private theorem extendedWalls_compare {old new : Presheaf.{0}} {change : Map new old}
    {source : Telescope old n} {target : Telescope new m}
    {firstFamily : Ambient old} {nextFamily : Ambient new}
    {firstForm : Derivation _ firstFamily} {nextForm : Derivation _ nextFamily}
    (comparison : Comparison nextFamily firstFamily (liftDimension change))
    (firstGuard : WrittenFace source) (nextGuard : WrittenFace target)
    (firstHead : SurfaceAt (.dimension (.face source firstGuard.interpret.face))
      (.pull firstForm firstGuard.interpret.includeInterval))
    (nextHead : SurfaceAt (.dimension (.face target nextGuard.interpret.face))
      (.pull nextForm nextGuard.interpret.includeInterval))
    (firstTail : WallReadings source firstForm) (nextTail : WallReadings target nextForm)
    (tailOrder : WallOrder change (wallExteriors firstTail) (wallExteriors nextTail))
    (firstFace : nextGuard.interpret = firstGuard.interpret.pull change)
    (comparesHead : Section.Compares (sideComparison comparison firstGuard.interpret) firstHead.member
      (moveSide (ambient := nextFamily) (first := nextGuard.interpret) (next := firstGuard.interpret.pull change)
        firstFace nextHead.member))
    (comparesTail : ∀ index, Section.Compares (sideComparison comparison (wallExteriors firstTail index))
      (wallSections firstTail index) (tailOrder.transportSides (wallSections nextTail) index)) :
    let first := extendWalls firstGuard firstHead firstTail
    let next := extendWalls nextGuard nextHead nextTail
    ∀ (order : WallOrder change (wallExteriors first) (wallExteriors next)) index,
      Section.Compares (sideComparison comparison (wallExteriors first index))
        (wallSections first index) (order.transportSides (wallSections next) index) := by
  dsimp only
  intro order index
  let first := extendWalls firstGuard firstHead firstTail
  let next := extendWalls nextGuard nextHead nextTail
  change Section.Compares (sideComparison comparison (wallExteriors first index))
    (wallSections first index) (order.transportSides (wallSections next) index)
  refine Fin.cases ?_ (fun oldIndex => ?_) index
  · have indices : (0 : Fin (firstTail.arity + 1)).cast order.arity = (0 : Fin (nextTail.arity + 1)) := Fin.ext rfl
    erw [transportSides_at order (wallSections next) (0 : Fin (firstTail.arity + 1)) (0 : Fin (nextTail.arity + 1))
      indices firstFace]
    intro site
    exact comparesHead site
  · let targetIndex := oldIndex.cast tailOrder.arity
    have indices : oldIndex.succ.cast order.arity = targetIndex.succ := Fin.ext rfl
    have exterior := congrFun tailOrder.faces oldIndex
    rw [transportSides_at order (wallSections next) oldIndex.succ targetIndex.succ indices exterior]
    have compared := @comparesTail oldIndex
    rw [transportSides_at tailOrder (wallSections nextTail) oldIndex targetIndex rfl exterior] at compared
    intro site
    exact compared site

set_option maxHeartbeats 600000 in
private theorem recheckKanWallsInternal {sourceHost targetHost : LexicalHost} (ctx : SubstitutionContext)
    {firstFamily : Ambient ctx.old} {nextFamily : Ambient ctx.new}
    (firstForm : Derivation _ firstFamily) (nextForm : Derivation _ nextFamily)
    (comparison : Comparison nextFamily firstFamily ctx.dimensionBinder.geometry.map) :
    (walls : LexicalWalls ctx.n ctx.source.dimensionCount) → {first : WallReadings ctx.source firstForm} →
      ChecksWalls sourceHost ctx.source ctx.sourceDecls firstForm walls first →
      OccurringWallReplay sourceHost targetHost ctx firstForm nextForm comparison walls →
      Nonempty (RecheckedKanWalls targetHost ctx nextForm comparison walls first)
  | .empty, _, sourceAt, _ => by
    cases sourceAt
    let next : WallReadings ctx.target nextForm := ⟨0, fun i => i.elim0, fun i => i.elim0⟩
    exact ⟨⟨next, .empty _ _, ⟨rfl, funext fun i => i.elim0⟩, fun i => i.elim0⟩⟩
  | .extend guard line rest, _, sourceAt, recheck => by
    cases sourceAt with
    | extend firstChecked remaining =>
      rename_i tail checked
      obtain ⟨newWall, newAt, wallMatch⟩ := recheck (.first rest) firstChecked
      obtain ⟨movedTail⟩ := recheckKanWallsInternal ctx firstForm nextForm comparison rest remaining
        (by
          intro guard line occurs
          dsimp only
          intro first checked
          exact @recheck guard line (.later occurs) first checked)
      let original := extendWalls (WrittenFace.ofScoped ctx.source guard) checked tail
      let moved := extendWalls (WrittenFace.ofScoped ctx.target (guard.subst ctx.written.dimension)) newWall movedTail.reading
      have oldTable : ChecksWalls sourceHost ctx.source ctx.sourceDecls firstForm (.extend guard line rest) original :=
        .extend firstChecked remaining
      have newTable : ChecksWalls targetHost ctx.target ctx.targetDecls nextForm
          ((LexicalWalls.extend guard line rest).subst ctx.written) moved :=
        .extend newAt movedTail.checked
      let order := checkedWallOrder ctx.geometry ((checkWalls_iff sourceHost _ _ _ _ _).mpr oldTable)
        ((checkWalls_iff targetHost _ _ _ _ _).mpr newTable)
      refine ⟨⟨moved, newTable, order, ?_⟩⟩
      refine extendedWalls_compare (old := ctx.old) (new := ctx.new) (change := ctx.geometry.map)
        (source := ctx.source) (target := ctx.target) (firstFamily := firstFamily) (nextFamily := nextFamily)
        (firstForm := firstForm) (nextForm := nextForm) comparison (WrittenFace.ofScoped ctx.source guard)
        (WrittenFace.ofScoped ctx.target (guard.subst ctx.written.dimension)) checked newWall tail movedTail.reading
        movedTail.order (ctx.geometry.writtenFace guard) ?_ (@movedTail.compares) order
      have headMatch := @wallSideComparison_agrees ctx firstFamily nextFamily comparison guard
      exact @headMatch checked.member newWall.member (@wallMatch)
termination_by walls => walls.weight
decreasing_by
  simp_wf
  exact Nat.lt_succ_of_le (Nat.le_add_left _ _)

/-- Replay all the checked wall premises from the callbacks for their
actual occurrences. The callback need only handle this wall list. -/
theorem recheckKanWallsAlong {sourceHost targetHost : LexicalHost} (ctx : SubstitutionContext)
    {firstFamily : Ambient ctx.old} {nextFamily : Ambient ctx.new}
    (firstForm : Derivation _ firstFamily) (nextForm : Derivation _ nextFamily)
    (comparison : Comparison nextFamily firstFamily ctx.dimensionBinder.geometry.map)
    {walls : LexicalWalls ctx.n ctx.source.dimensionCount} {first : WallReadings ctx.source firstForm}
    (sourceAt : ChecksWalls sourceHost ctx.source ctx.sourceDecls firstForm walls first)
    (recheck : OccurringWallReplay sourceHost targetHost ctx firstForm nextForm comparison walls) :
    Nonempty (RecheckedKanWalls targetHost ctx nextForm comparison walls first) :=
  recheckKanWallsInternal ctx firstForm nextForm comparison walls sourceAt recheck

/-- Replay each source wall premise structurally. The callback sees
the entire wall in its restricted context under the fresh dimension.
The rebuilt table keeps the checked lines in their original order. -/
theorem recheckKanWalls {sourceHost targetHost : LexicalHost} {admissible : SubstitutionContext → Prop}
    {aligned : ExpectedTypesAlong} (rules : KanWallReplayRules admissible aligned) {fuel : Nat}
    (recheck : WallCheckReplay sourceHost targetHost admissible aligned fuel)
    (ctx : SubstitutionContext) (allowed : admissible ctx)
    {firstFamily : Ambient ctx.old} {nextFamily : Ambient ctx.new}
    (firstForm : Derivation _ firstFamily) (nextForm : Derivation _ nextFamily)
    (comparison : Comparison nextFamily firstFamily ctx.dimensionBinder.geometry.map)
    (ambientAligned : aligned ctx.dimensionBinder ⟨firstFamily, firstForm⟩ ⟨nextFamily, nextForm⟩ comparison)
    {walls : LexicalWalls ctx.n ctx.source.dimensionCount} {first : WallReadings ctx.source firstForm}
    (sourceAt : ChecksWalls sourceHost ctx.source ctx.sourceDecls firstForm walls first) (bound : walls.weight < fuel) :
    Nonempty (RecheckedKanWalls targetHost ctx nextForm comparison walls first) := by
  apply recheckKanWallsAlong ctx firstForm nextForm comparison sourceAt
  intro guard line occurs
  dsimp only
  intro checked sourceAt
  let wallCtx := (ctx.writtenFaceBinder guard).dimensionBinder
  let sourceGoal : TypeReading wallCtx.old := ⟨⟨_, .pull firstForm (sourceWallExterior ctx guard).includeInterval⟩, none⟩
  let targetGoal : TypeReading wallCtx.new := ⟨⟨_, .pull nextForm (targetWallExterior ctx guard).includeInterval⟩, none⟩
  exact recheck wallCtx (rules.admit ctx allowed guard) (firstGoal := sourceGoal) (nextGoal := targetGoal)
    sourceAt (Nat.lt_trans occurs.line_lt_weight bound)
    (wallSideComparison ctx comparison guard) (rules.align ctx allowed firstForm nextForm comparison ambientAligned guard) rfl
set_option maxHeartbeats 1000000 in
/-- Assemble a lexical Kan result from the recursively replayed whole
walls and the independently rechecked cap and ambient formation. The
local tests apply to precisely the two checked wall tables. -/
theorem recheckKanFromWalls {sourceHost targetHost : LexicalHost} (ctx : SubstitutionContext)
    {original : TypeReading (intervalProduct ctx.old)} {localForm : TypeReading (intervalProduct ctx.new)}
    {family : LexicalType ctx.n (ctx.source.dimensionCount + 1)}
    {cap : ctx.SourceTerm} {walls : LexicalWalls ctx.n ctx.source.dimensionCount}
    {firstCap : SurfaceAt ctx.source (.pull original.expected.form (endpointSite ctx.old false))}
    {nextCap : SurfaceAt ctx.target (.pull localForm.expected.form (endpointSite ctx.new false))}
    {firstWalls : WallReadings ctx.source original.expected.form}
    (sourceFormed : Forms sourceHost ctx.source.dimension ctx.sourceDecls.dimensionExtension family original)
    (targetFormed : Forms targetHost ctx.target.dimension ctx.targetDecls.dimensionExtension
      (family.subst ctx.written.dimensionBinder) localForm)
    (comparison : Comparison localForm.expected.type original.expected.type ctx.dimensionBinder.geometry.map)
    (sourceCapAt : Checks sourceHost ctx.source ctx.sourceDecls cap
      ⟨⟨_, .pull original.expected.form (endpointSite ctx.old false)⟩, none⟩ firstCap)
    (targetCapAt : Checks targetHost ctx.target ctx.targetDecls (cap.subst ctx.written)
      ⟨⟨_, .pull localForm.expected.form (endpointSite ctx.new false)⟩, none⟩ nextCap)
    (sourceWallsAt : ChecksWalls sourceHost ctx.source ctx.sourceDecls original.expected.form walls firstWalls)
    (moved : RecheckedKanWalls targetHost ctx localForm.expected.form comparison walls firstWalls)
    (capMatches : Section.Compares (endpointComparison comparison false) firstCap.member nextCap.member)
    (valid : Valid (wallExteriors firstWalls) firstCap.member (wallSections firstWalls))
    {firstTest : DependentKan.BoundaryCheck (wallExteriors firstWalls) original.expected.type}
    (sourceOffers : sourceHost.kanBoundary (wallExteriors firstWalls) original.expected.type = some firstTest)
    {nextTest : DependentKan.BoundaryCheck (wallExteriors moved.reading) localForm.expected.type}
    (targetOffers : targetHost.kanBoundary (wallExteriors moved.reading) localForm.expected.type = some nextTest) :
    Nonempty (RecheckedSynthesis targetHost ctx (.compose family cap walls)
      (SurfaceReading.ofDecorated (.compose (wallExteriors firstWalls) firstWalls.guards rfl original.expected.form
        firstCap.term (fun index => (firstWalls.checked index).term) valid))) := by
  have originalAt := (checkWalls_iff sourceHost _ _ _ _ _).mpr sourceWallsAt
  obtain ⟨ready, _, next, _, targetAccepted, _, nextReading, compared, _⟩ :=
    recheckKanComposition ctx.geometry sourceFormed targetFormed comparison sourceCapAt targetCapAt originalAt moved.accepts
      capMatches moved.compares valid sourceOffers targetOffers
  let written := (LexicalTerm.compose family cap walls).subst ctx.written
  have targetAt := (synthesize_iff targetHost ctx.target ctx.targetDecls written next).mp targetAccepted
  obtain ⟨type, member, term⟩ := next
  have readingEq := (InferredMember.mk.injEq ..).mp nextReading
  obtain ⟨sameType, sameMember, _⟩ := readingEq
  change type = localForm.expected.type.reindex (endpointSite ctx.new true) at sameType
  change HEq member (DependentKan.compose ready) at sameMember
  subst type
  cases eq_of_heq sameMember
  exact ⟨⟨⟨_, _, term⟩, targetAt, endpointComparison comparison true, compared⟩⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical
