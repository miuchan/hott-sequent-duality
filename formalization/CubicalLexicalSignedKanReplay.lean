import CubicalLexicalKanReplay
import CubicalParameterPathConfluenceObstruction

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical.SignedKanReplay

open BoundSides (CubeSub Dimension)
open DependentKan (Exterior Sides Valid BoundaryCheck endpointComparison sideComparison)
open DependentPaths (Ambient endpointSite scopedPosition)
open FormationCompiler (Comparison Derivation)
open LexicalSubstitution (Geometry)
open MixedSubstitution (liftDimension)
open PathConfluenceObstruction (convert_section_heq eqIso registry)
open PresheafNat (terminal fibrantNat)
open Russell.UATransport (intervalProduct intervalEndpoint)

private abbrev parameter := intervalProduct terminal
private abbrev scope := Telescope.dimension (Telescope.empty terminal)
private abbrev declarations := VariableDeclarations.default scope

private def positive : Dimension scope.dimensionCount := .literal ⟨0, by decide⟩ true
private def negative : Dimension scope.dimensionCount := .literal ⟨0, by decide⟩ false

private def flip : Map parameter parameter :=
  MixedSubstitution.pairDimension (forgetDimension terminal) (scopedPosition scope negative)

private def sigma : LexicalSubstitution 0 scope.dimensionCount 0 scope.dimensionCount :=
  LexicalSubstitution.ofRenaming (.ofDimensions (fun _ => negative))

private def geometry : Geometry scope scope sigma :=
  .ofMap flip (fun index => by
    change Fin 1 at index
    have only : index = 0 := Subsingleton.elim _ _
    subst index
    exact Map.equal_of_apply_eq (fun _ => rfl))

private def site (side : Bool) : parameter.At 0 := ((), intervalEndpoint side)
private abbrev selectedFace := DependentKan.Exterior.scoped scope positive

theorem reversal_is_nonidentity : geometry.map ≠ Map.identityMap parameter := by
  intro same
  have seen := congrArg (fun action : Map parameter parameter => selectedFace.test.exposed (action.apply (site false))) same
  change true = false at seen
  cases seen

private def terminalMap (context : Presheaf.{0}) : Map context terminal := ⟨fun _ => (), fun _ _ => rfl⟩

private abbrev natFamily (context : Presheaf.{0}) := fibrantNat.reindex (terminalMap context)

private def natIn (context : Presheaf.{0}) : ExpectedType context := ⟨natFamily context, .pull (.given fibrantNat) (terminalMap context)⟩

private abbrev ambient : Ambient parameter := natFamily (intervalProduct parameter)
private abbrev form : Derivation _ ambient := (natIn (intervalProduct parameter)).form
private def formation : TypeReading (intervalProduct parameter) := ⟨natIn _, none⟩

private def numeral (context : Presheaf.{0}) : Section (natFamily context) :=
  ⟨⟨fun point => ⟨point, (7 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

private def named {context : Presheaf.{0}} (localScope : Telescope context count) : SurfaceReading localScope :=
  .ofDecorated (.given (natIn context).form (numeral context))

private noncomputable def boundary {context : Presheaf.{0}} {arity : Nat}
    (faces : Fin arity → Exterior context) (family : Ambient context) : BoundaryCheck faces family := by
  classical
  exact ⟨fun cap sides => decide (Valid faces cap sides), fun _ _ => Iff.of_eq decide_eq_true_eq⟩

private noncomputable def host : LexicalHost where
  conversions := registry
  typeName {context} {_count} _ label := if label = 0 then some (natIn context) else none
  termName localScope label := if label = 7 then some (named localScope) else none
  pathHead _ := none
  pathBoundary _ := none
  glueBoundary _ := none
  kanBoundary faces family := some (boundary faces family)

private theorem sameNat {old new : Presheaf.{0}} (change : Map new old) :
    natFamily new = (natFamily old).reindex change := by
  symm
  rw [natFamily, fibrantNat.reindex_compose]
  exact congrArg fibrantNat.reindex (Map.equal_of_apply_eq fun _ => rfl)

private def sevenAt {context : Presheaf.{0}} (localScope : Telescope context count)
    (change : Map context (intervalProduct parameter)) : SurfaceAt localScope (.pull form change) :=
  ⟨convert (eqIso (sameNat change)) (numeral context), .convert (.pull form change) (eqIso (sameNat change))
    (named localScope).term, rfl⟩

private def readNumeral {context : Presheaf.{0}} (change : Map context (intervalProduct parameter)) :
    Section (ambient.reindex change) :=
  ⟨⟨fun point => ⟨point, (7 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

private theorem sevenAt_reads {context : Presheaf.{0}} (localScope : Telescope context count)
    (change : Map context (intervalProduct parameter)) : (sevenAt localScope change).member = readNumeral change := by
  apply section_eq_of_member
  apply Map.equal_of_apply_eq
  intro d point
  apply eq_of_heq
  exact convert_section_heq (sameNat change) (numeral context) point

private theorem sevenAt_checked {context : Presheaf.{0}} (localScope : Telescope context count)
    (decl : VariableDeclarations localScope) (change : Map context (intervalProduct parameter)) :
    Checks host localScope decl (.name 7) ⟨⟨_, .pull form change⟩, none⟩ (sevenAt localScope change) := by
  have query : registry.query (natIn context).form (.pull form change) = some (eqIso (sameNat change)) := by
    classical
    change (if same : natFamily context = ambient.reindex change then some (eqIso same) else none) = _
    rw [dite_eq_left (sameNat change)]
  have reads : Synthesizes host localScope decl (.name 7) (named localScope) := .name rfl
  exact Checks.convert (goal := ⟨⟨_, .pull form change⟩, none⟩) reads query

private abbrev cap : SurfaceAt scope (.pull form (endpointSite parameter false)) := sevenAt scope _

private def sideReading (guard : Dimension scope.dimensionCount) :=
  let face := (WrittenFace.ofScoped scope guard).interpret
  sevenAt (.dimension (.face scope face.face)) face.includeInterval

private def sideCode (guard : Dimension scope.dimensionCount) : LexicalWalls 0 scope.dimensionCount :=
  .extend guard (.name 7) (.extend guard (.name 7) .empty)

private def table (guard : Dimension scope.dimensionCount) : WallReadings scope form :=
  extendWalls (WrittenFace.ofScoped scope guard) (sideReading guard)
    (extendWalls (WrittenFace.ofScoped scope guard) (sideReading guard) ⟨0, fun i => i.elim0, fun i => i.elim0⟩)

private theorem table_checked (guard : Dimension scope.dimensionCount) :
    ChecksWalls host scope declarations form (sideCode guard) (table guard) := by
  let face := (WrittenFace.ofScoped scope guard).interpret
  have line := sevenAt_checked (.dimension (.face scope face.face))
    (declarations.faceExtension face.face).dimensionExtension face.includeInterval
  exact .extend line (.extend line (.empty _ _))

private theorem table_arity (guard : Dimension scope.dimensionCount) : (table guard).arity = 2 := rfl

private theorem twoRows (property : Fin 2 → Prop) (first : property 0) (second : property 1) :
    ∀ i, property i :=
  fun i => Fin.cases first (fun previous => (show (0 : Fin 1) = previous from Subsingleton.elim _ _) ▸ second) i

private theorem exteriorTable (guard : Dimension scope.dimensionCount) (index : Fin (table guard).arity) :
    wallExteriors (table guard) index = (WrittenFace.ofScoped scope guard).interpret :=
  twoRows (fun i => wallExteriors (table guard) i = (WrittenFace.ofScoped scope guard).interpret) rfl rfl index

private theorem sectionTable (guard : Dimension scope.dimensionCount) (index : Fin (table guard).arity) :
    wallSections (table guard) index = readNumeral (wallExteriors (table guard) index).includeInterval :=
  let face := (WrittenFace.ofScoped scope guard).interpret
  let exact := sevenAt_reads (.dimension (.face scope face.face)) face.includeInterval
  twoRows (fun i => wallSections (table guard) i = readNumeral (wallExteriors (table guard) i).includeInterval) exact exact index

private theorem native_valid (guard : Dimension scope.dimensionCount) :
    Valid (wallExteriors (table guard)) cap.member (wallSections (table guard)) := by
  constructor
  · intro d index point
    have names := (ambient.family.projection.natural
      (DependentKan.sideLine (wallExteriors (table guard) index) (wallSections (table guard) index) point)
      (CubeSub.close false)).symm.trans
      ((congrArg (fun site => (intervalProduct parameter).restrict site (CubeSub.close false))
        (DependentKan.sideLine_parameter _ _ point)).trans (DependentKan.capMember_parameter false cap.member point.val).symm)
    apply Sigma.ext names
    rw [sectionTable, sevenAt_reads]
    exact HEq.rfl
  · intro d first next point onFirst onNext
    have names := (DependentKan.sideLine_parameter (wallExteriors (table guard) first)
      (wallSections (table guard) first) ⟨point, onFirst⟩).trans
      (DependentKan.sideLine_parameter (wallExteriors (table guard) next) (wallSections (table guard) next)
        ⟨point, onNext⟩).symm
    apply Sigma.ext names
    rw [sectionTable, sectionTable]
    exact HEq.rfl

private theorem equalComparisonMaps {old new : Presheaf.{0}} {before after : Map new old}
    {first : ScheduledRussellProducts.Small old} {next : ScheduledRussellProducts.Small new}
    (comparison : Comparison next first before) (same : before = after) (value : next.family.total.At d) :
    (same ▸ comparison : Comparison next first after).map.value.apply value = comparison.map.value.apply value := by
  subst after
  rfl

private theorem terminalMap_square {old new : Presheaf.{0}} (change : Map new old) :
    terminalMap new = change.thenMap (terminalMap old) := Map.equal_of_apply_eq fun _ => rfl

private def naturalNumbersCompare {old new : Presheaf.{0}} (change : Map new old) :
    Comparison (natFamily new) (natFamily old) change :=
  Comparison.factor (terminalMap old) change
    (terminalMap_square change ▸ Comparison.canonical fibrantNat (terminalMap new))

private theorem naturalNumbersCompare_label {old new : Presheaf.{0}} (change : Map new old)
    (value : (natFamily new).family.total.At d) : ((naturalNumbersCompare change).map.value.apply value).2 = value.2 := by
  let before := Comparison.canonical fibrantNat (terminalMap new)
  let moved : Comparison (natFamily new) fibrantNat (change.thenMap (terminalMap old)) := terminalMap_square change ▸ before
  have literal := (fibrantNat.family.reindexLift (terminalMap old)).lift_value (change.apply value.1)
    (moved.map.value.apply value) (moved.map.over value)
  exact (congrArg (fun item : fibrantNat.family.total.At d => item.2) literal).trans
    (congrArg (fun item : fibrantNat.family.total.At d => item.2) (equalComparisonMaps before (terminalMap_square change) value))

private def ambientComparison : Comparison ambient ambient (liftDimension geometry.map) :=
  naturalNumbersCompare (liftDimension geometry.map)

private def ctx : SubstitutionContext := ⟨scope, scope, sigma, geometry, declarations, declarations⟩

private theorem constant_comparison {old new : Presheaf.{0}} {base : Map new old}
    {first : Map old (intervalProduct parameter)} {next : Map new (intervalProduct parameter)}
    (comparison : Comparison (ambient.reindex next) (ambient.reindex first) base)
    (labels : ∀ {d} (value : (ambient.reindex next).family.total.At d),
      (comparison.map.value.apply value).2 = value.2) :
    Section.Compares comparison (readNumeral first) (readNumeral next) := by
  intro d point
  exact Sigma.ext (comparison.map.over ⟨point, (7 : Nat)⟩) (heq_of_eq (labels ⟨point, (7 : Nat)⟩))

private theorem cap_matches : Section.Compares (endpointComparison ambientComparison false) cap.member cap.member := by
  rw [sevenAt_reads]
  refine constant_comparison (endpointComparison ambientComparison false) ?_
  intro d value
  have projects := DependentPaths.endpointComparison_projects geometry.map ambientComparison false value
  change (ambient.family.reindexFamilyMap (endpointSite parameter false)).value.apply
    ((endpointComparison ambientComparison false).map.value.apply value) =
      ambientComparison.map.value.apply ((ambient.family.reindexFamilyMap (endpointSite parameter false)).value.apply value) at projects
  exact (congrArg (fun item : ambient.family.total.At d => item.2) projects).trans
    (naturalNumbersCompare_label _ ((ambient.family.reindexFamilyMap (endpointSite parameter false)).value.apply value))

private theorem transport_const {first next : Exterior parameter} (same : first = next) :
    Eq.mp (congrArg (fun face : Exterior parameter => Section (ambient.reindex face.includeInterval)) same)
      (readNumeral first.includeInterval) = readNumeral next.includeInterval := by
  subst next
  rfl

private theorem literal_signed_wall (guard : Dimension scope.dimensionCount) :
    Section.Compares (wallSideComparison ctx ambientComparison guard)
      (readNumeral (sourceWallExterior ctx guard).includeInterval)
      (readNumeral (targetWallExterior ctx guard).includeInterval) := by
  refine constant_comparison (wallSideComparison ctx ambientComparison guard) ?_
  intro d value
  have projected := @wallSideComparison_projects ctx ambient ambient ambientComparison d guard value
  exact (congrArg (fun item : ambient.family.total.At d => item.2) projected).trans
    (naturalNumbersCompare_label _ ((ambient.family.reindexFamilyMap (targetWallExterior ctx guard).includeInterval).value.apply value))

private theorem selected_wall_matches :
    let first := sourceWallExterior ctx positive
    Section.Compares (sideComparison ambientComparison first) (readNumeral first.includeInterval)
      (readNumeral (first.pull geometry.map).includeInterval) := by
  let first := sourceWallExterior ctx positive
  let next := targetWallExterior ctx positive
  let actual := wallSideComparison ctx ambientComparison positive
  have aligns : Section.Compares actual (readNumeral first.includeInterval) (readNumeral next.includeInterval) :=
    @literal_signed_wall positive
  have compared : Section.Compares (sideComparison ambientComparison first) (readNumeral first.includeInterval)
      (Eq.mp (congrArg (fun face : Exterior parameter => Section (ambient.reindex face.includeInterval))
        (geometry.writtenFace positive)) (readNumeral next.includeInterval)) := by
    exact @wallSideComparison_agrees ctx ambient ambient ambientComparison positive
      (readNumeral first.includeInterval) (readNumeral next.includeInterval) (@aligns)
  erw [transport_const (geometry.writtenFace positive)] at compared
  change Section.Compares (sideComparison ambientComparison first) (readNumeral first.includeInterval)
    (readNumeral (first.pull geometry.map).includeInterval)
  intro d point
  exact @compared d point

private theorem transportedRows_literal {n m : Nat} {first : Fin n → Exterior parameter} {next : Fin m → Exterior parameter}
    (order : WallOrder geometry.map first next) (sections : Sides next ambient)
    (literal : ∀ i, sections i = readNumeral (next i).includeInterval) (index : Fin n) :
    order.transportSides sections index = readNumeral ((first index).pull geometry.map).includeInterval := by
  rcases order with ⟨arity, faces⟩
  subst m
  change next = (fun i => (first i).pull geometry.map) at faces
  subst next
  exact literal index

private theorem firstTable : checkWallsWithDeclarations host scope declarations form (sideCode positive) =
    some (table positive) := (checkWalls_iff host _ _ _ _ _).mpr (table_checked positive)

private theorem flippedTable : checkWallsWithDeclarations host scope declarations form ((sideCode positive).subst sigma) =
    some (table negative) := (checkWalls_iff host _ _ _ _ _).mpr (table_checked negative)

private theorem matchingRows (index : Fin (table positive).arity) :
    Section.Compares (sideComparison ambientComparison (wallExteriors (table positive) index))
      (wallSections (table positive) index)
      ((checkedWallOrder geometry firstTable flippedTable).transportSides (wallSections (table negative)) index) := by
  rw [transportedRows_literal _ _ (sectionTable negative) index, sectionTable positive index]
  have guard := exteriorTable positive index
  rw [guard]
  intro d point
  exact @selected_wall_matches d point

private def written : LexicalTerm 0 scope.dimensionCount := .compose (.name 0) (.name 7) (sideCode positive)

private theorem typedFamily : Forms host (.dimension scope) declarations.dimensionExtension (.name 0) formation :=
  .name rfl

private theorem typedCap : Checks host scope declarations (.name 7)
    ⟨⟨_, .pull form (endpointSite parameter false)⟩, none⟩ cap := sevenAt_checked scope declarations _

private def activeSecond (index : Fin 2) (atEnd : Bool) : Bool :=
  (wallExteriors (table negative) index).test.exposed (site atEnd)

theorem both_replayed_walls_are_active :
    ∀ index : Fin (table negative).arity, (wallExteriors (table negative) index).face.holds (site false) := by
  intro index
  rw [exteriorTable negative index]
  exact (WrittenFace.ofScoped scope negative).interpret.test.exposed_iff (site false) |>.mp rfl

theorem flipped_side_order :
    List.ofFn (wallExteriors (table negative)) = (List.ofFn (wallExteriors (table positive))).map (fun face => face.pull geometry.map) :=
  checkedWallExteriors_substitute geometry firstTable flippedTable

/-- The actual raw composed term and its signed substitution both
synthesize, with two independently checked whole walls and a
Cartesian comparison at the upper fibre. The target lower and
overlap laws follow from source validity and exact wall comparisons. -/
theorem lexical_signed_kan_replay :
    ∃ (ready : Valid (wallExteriors (table negative)) cap.member (wallSections (table negative)))
      (first next : SurfaceReading scope),
      synthesizeWithDeclarations host scope declarations written = some first ∧
      synthesizeWithDeclarations host scope declarations (written.subst sigma) = some next ∧
      next.inferredMember = ⟨_, DependentKan.compose ready, .pull form (endpointSite parameter true)⟩ ∧
      Section.Compares (endpointComparison ambientComparison true)
        (DependentKan.compose (native_valid positive)) (DependentKan.compose ready) ∧
      next.term.ruleTree = .node .kan [.node .leaf [], .node .leaf [], .node .leaf []] := by
  obtain ⟨ready, first, next, sourceAt, targetAt, _, exactTarget, compares, tree⟩ :=
    recheckKanComposition geometry typedFamily typedFamily ambientComparison typedCap typedCap firstTable flippedTable
      cap_matches matchingRows (native_valid positive) rfl rfl
  refine ⟨ready, first, next, sourceAt, targetAt, exactTarget, compares, ?_⟩
  exact tree.trans rfl

/-- At the target overlap either checked wall supplies the same
actual upper numeral. This reads the composed section, not only the
guard or the shape of the accepted derivation. -/
theorem replayed_upper_reads_seven
    (ready : Valid (wallExteriors (table negative)) cap.member (wallSections (table negative)))
    (index : Fin (table negative).arity) :
    ((DependentKan.capMember true (DependentKan.compose ready)).apply (site false)).2 = (7 : Nat) := by
  let point := site false
  let identity : CubeSub 0 0 := CubeSub.identity
  let face := wallExteriors (table negative) index
  have exposed : face.face.holds (parameter.restrict point identity) :=
    (parameter.identity point).symm ▸ both_replayed_walls_are_active index
  have computed := DependentKan.compose_on_row ready point identity index exposed
  rw [show ambient.family.total.restrict ((DependentKan.capMember true (DependentKan.compose ready)).apply point) identity = _
    from ambient.family.total.identity _] at computed
  have wallValue : (ambient.family.total.restrict (DependentKan.sideLine face (wallSections (table negative) index)
      ⟨parameter.restrict point identity, exposed⟩) (CubeSub.close true)).2 = (7 : Nat) := by
    rw [sectionTable negative index]
    rfl
  exact (congrArg (fun value : ambient.family.total.At 0 => value.2) computed).trans wallValue

private theorem actual_primitive_wall {guard : Dimension scope.dimensionCount}
    {line : LexicalTerm 0 (scope.dimensionCount + 1)} (found : WallOccurs guard line (sideCode positive)) :
    guard = positive ∧ line = .name 7 := by
  change WallOccurs guard line (.extend positive (.name 7) (.extend positive (.name 7) .empty)) at found
  cases found with
  | first => exact ⟨rfl, rfl⟩
  | later remaining =>
    cases remaining with
    | first => exact ⟨rfl, rfl⟩
    | later impossible => cases impossible

private theorem occurrenceReplay : OccurringWallReplay host host ctx form form ambientComparison (sideCode positive) := by
  intro guard line occurs
  obtain ⟨faceEq, lineEq⟩ := actual_primitive_wall occurs
  subst guard
  subst line
  dsimp only
  intro original originalAt
  let firstCtx := (ctx.writtenFaceBinder positive).dimensionBinder
  have firstAt : Checks host firstCtx.source firstCtx.sourceDecls (.name 7)
      ⟨⟨_, .pull form (sourceWallExterior ctx positive).includeInterval⟩, none⟩ (sideReading positive) :=
    sevenAt_checked firstCtx.source firstCtx.sourceDecls (sourceWallExterior ctx positive).includeInterval
  have literal := Option.some.inj (((check_iff host _ _ _ _ _).mpr originalAt).symm.trans
    ((check_iff host _ _ _ _ _).mpr firstAt))
  subst original
  refine ⟨sideReading negative, sevenAt_checked firstCtx.target firstCtx.targetDecls
    (targetWallExterior ctx positive).includeInterval, ?_⟩
  change Section.Compares (wallSideComparison ctx ambientComparison positive) (sideReading positive).member (sideReading negative).member
  unfold sideReading
  rw [sevenAt_reads, sevenAt_reads]
  intro d point
  exact @literal_signed_wall positive d point

/-- Recursive replay of the actual two checked wall occurrences gives
exactly the independently computed target table. -/
theorem recursive_wall_replay :
    ∃ moved : RecheckedKanWalls host ctx form ambientComparison (sideCode positive) (table positive),
      moved.reading = table negative := by
  obtain ⟨moved⟩ := recheckKanWallsAlong ctx form form ambientComparison (table_checked positive) occurrenceReplay
  exact ⟨moved, Option.some.inj (moved.accepts.symm.trans flippedTable)⟩

/-- The recursive wall result is consumed by the actual Kan synthesis
rule. Both target occurrences are present, with the original cap. -/
theorem recursive_signed_kan_replay :
    let original := SurfaceReading.ofDecorated (.compose (wallExteriors (table positive)) (table positive).guards rfl form
      cap.term (fun i => ((table positive).checked i).term) (native_valid positive))
    ∃ moved : RecheckedSynthesis host ctx written original,
      moved.reading.term.ruleTree = .node .kan [.node .leaf [], .node .leaf [], .node .leaf []] := by
  obtain ⟨walls, _⟩ := recursive_wall_replay
  obtain ⟨compiled⟩ := recheckKanFromWalls ctx typedFamily typedFamily ambientComparison typedCap typedCap
    (table_checked positive) walls cap_matches (native_valid positive) rfl rfl
  obtain ⟨_, _, next, _, accepted, _, _, nextTree⟩ := lexical_signed_kan_replay
  have same := Option.some.inj (compiled.accepts.symm.trans accepted)
  exact ⟨compiled, same.symm ▸ nextTree⟩

#guard (wallExteriors (table positive) (0 : Fin 2)).test.exposed (site true)
#guard !(activeSecond 0 true) && !(activeSecond 1 true)
#guard activeSecond 0 false && activeSecond 1 false

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical.SignedKanReplay
