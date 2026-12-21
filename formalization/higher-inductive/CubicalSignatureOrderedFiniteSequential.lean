import CubicalSignatureOrderedSequential

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.OrderedUnion

open Signature LedgerIteration ScheduledTarget PresentationEquivalence

universe m u v

namespace FiniteSequential

variable {Index : Type u} [order : StageOrder Index] {J : SortCategory.{max u m,max u m}}
  {S : DirectedStages.{max u m}} {C : DiagramChain.{max u m,max u m,max u m,max u m} S J}
  {catalogue : Catalogue Index J}

/-- A finite succession of inclusions of actual ordered prefixes. -/
inductive Chain : Index → Index → Type u
  | nil (index : Index) : Chain index index
  | snoc {i j k : Index} (earlier : Chain i j) (next : j ≤ k) : Chain i k

namespace Chain

theorem reach : {i j : Index} → Chain i j → i ≤ j
  | _, _, .nil i => StageOrder.refl i
  | _, _, .snoc earlier next => StageOrder.trans earlier.reach next

def concat {i j : Index} (before : Chain i j) : {k : Index} → Chain j k → Chain i k
  | _, .nil _ => before
  | _, .snoc earlier next => .snoc (before.concat earlier) next

theorem concat_assoc {i j k l : Index} (first : Chain i j) (second : Chain j k) (third : Chain k l) :
    (first.concat second).concat third = first.concat (second.concat third) := by
  induction third with
  | nil => rfl
  | snoc earlier next ih => exact congrArg (fun preceding => Chain.snoc preceding next) ih

end Chain

structure Prefix (n : Index) where
  carrier : Diagram.{max u m,max u m,max u m} J
  rows : catalogue.AtRows C n carrier

variable {i j k : Index}

private def identity {D : SortCategory.{v,v}} {X : Diagram.{v,v,v} D} : DiagramMap X X where
  component n := Map.identityMap (X.carrier n)
  commutes _ _ := rfl

private def identityRows {D : SortCategory.{v,v}} {X : Diagram.{v,v,v} D}
    {sig : Signature D} {T : DirectedStages.{v}} {E : DiagramChain.{v,v,v,v} T D}
    (model : DemandInterpretation.{v,v,v,v,v,v,v,v,v} (sig.profile E) X) :
    DemandInterpretation.Map model model identity where
  row record := record
  input _ _ := rfl
  output _ := rfl

namespace Prefix

variable (first : Prefix (C := C) (catalogue := catalogue) i)

/-- A strict diagram map into the exact restriction of a later prefix. -/
structure Over (le : i ≤ j) (last : Prefix (C := C) (catalogue := catalogue) j) where
  map : DiagramMap first.carrier last.carrier
  strict : DemandInterpretation.Map first.rows (Catalogue.restrictAlong le last.rows) map

def Over.identity : first.Over (StageOrder.refl i) first :=
  ⟨FiniteSequential.identity, identityRows first.rows⟩

def Over.comp {le : i ≤ j} {later : j ≤ k} {middle : Prefix (C := C) (catalogue := catalogue) j}
    {last : Prefix (C := C) (catalogue := catalogue) k} (left : first.Over le middle) (right : middle.Over later last) :
    first.Over (StageOrder.trans le later) last :=
  ⟨composeMap left.map right.map, composeRows left.strict (Catalogue.restrictMapAlong le right.strict)⟩

variable (written : Written catalogue) (le : i ≤ j)

noncomputable abbrev stepCut : @SeedCut Index (@Sequential.orderAt Index order i) :=
  @Sequential.cutAt Index order i

noncomputable def extendRows : catalogue.AtRows C j first.carrier :=
  Catalogue.restrict j (@seedRows Index (@Sequential.orderAt Index order i) J S C catalogue
    (stepCut (order := order) (i := i)) first.carrier first.rows)

noncomputable def step : Prefix (C := C) (catalogue := catalogue) j :=
  ⟨RelativeModel.Free (written.presentationAt j) first.extendRows,
    RelativeModel.rows (written.presentationAt j) first.extendRows⟩

private theorem old_extendRows (le : i ≤ j) : Catalogue.restrictAlong le first.extendRows = first.rows :=
  @restrict_seedRows Index (@Sequential.orderAt Index order i) J S C catalogue
    (stepCut (order := order) (i := i)) first.carrier first.rows

noncomputable def stepUnit : first.Over le (first.step written) := by
  let into := RelativeModel.unit (written.presentationAt j) first.extendRows
  let carries := RelativeModel.unitRows (written.presentationAt j) first.extendRows
  refine ⟨into, ?_⟩
  exact Eq.mp (congrArg (fun source => DemandInterpretation.Map source
    (Catalogue.restrictAlong le (first.step written).rows) into) (first.old_extendRows le))
    (Catalogue.restrictMapAlong le carries)

variable (typed : ∀ n, ConsequentLaws.Typed (C := C) (written.presentationAt n))

theorem step_full : FullTarget (first.step (j := j) written).rows ((written.prefixDomains j).templates C) :=
  RelativeModel.full (written.presentationAt j) first.extendRows

include typed in
theorem step_computes : (written.presentationAt j).RowsCompute (first.step (j := j) written).rows :=
  RelativeModel.computes (written.presentationAt j) first.extendRows (typed j)

include typed in
theorem step_initial (last : Prefix (C := C) (catalogue := catalogue) j)
    (full : FullTarget last.rows ((written.prefixDomains j).templates C))
    (laws : (written.presentationAt j).RowsCompute last.rows) (base : first.Over le last) :
    ∃ lift : DiagramMap (first.step (j := j) written).carrier last.carrier,
      Nonempty (DemandInterpretation.Map (first.step (j := j) written).rows last.rows lift) ∧
      composeMap (first.stepUnit written le).map lift = base.map ∧
      ∀ other, DemandInterpretation.Map (first.step (j := j) written).rows last.rows other →
        composeMap (first.stepUnit written le).map other = base.map → other = lift := by
  let seeded := @seedRows Index (@Sequential.orderAt Index order j) J S C catalogue
    (stepCut (order := order) (i := j)) last.carrier last.rows
  have exactRows : Catalogue.restrict j seeded = last.rows :=
    @restrict_seedRows Index (@Sequential.orderAt Index order j) J S C catalogue
      (stepCut (order := order) (i := j)) last.carrier last.rows
  have oldIntoSeed : DemandInterpretation.Map first.rows (Catalogue.restrict i seeded) base.map :=
    Eq.mpr (congrArg (fun target => DemandInterpretation.Map first.rows (Catalogue.restrictAlong le target) base.map)
      exactRows) base.strict
  let extended := @seedRowsMap Index (@Sequential.orderAt Index order i) J S C catalogue
    (stepCut (order := order) (i := i)) first.carrier last.carrier first.rows seeded base.map oldIntoSeed
  have carries : DemandInterpretation.Map first.extendRows last.rows base.map :=
    Eq.mp (congrArg (fun records => DemandInterpretation.Map first.extendRows records base.map) exactRows)
      (Catalogue.restrictMap j extended)
  exact RelativeModel.initial (written.presentationAt j) first.extendRows (typed j) last.rows full laws base.map carries

end Prefix


namespace Chain

variable (written : Written catalogue)

/-- Each inclusion completes the actual rows produced by the preceding
    prefix. The empty chain retains the assigned seed verbatim. -/
noncomputable def run (first : Prefix (C := C) (catalogue := catalogue) i) :
    {j : Index} → Chain i j → Prefix (C := C) (catalogue := catalogue) j
  | _, .nil _ => first
  | _, .snoc earlier _ => (run first earlier).step written

noncomputable def unit (first : Prefix (C := C) (catalogue := catalogue) i) :
    {j : Index} → (chain : Chain i j) → first.Over chain.reach (run written first chain)
  | _, .nil _ => Prefix.Over.identity first
  | _, .snoc earlier next => Prefix.Over.comp first (unit first earlier) ((run written first earlier).stepUnit written next)

private noncomputable def advance {l : Index} {first : Prefix (C := C) (catalogue := catalogue) i}
    {lastReach : i ≤ j} (next : j ≤ l)
    (state : Σ last : Prefix (C := C) (catalogue := catalogue) j, first.Over lastReach last)
    : Σ last : Prefix (C := C) (catalogue := catalogue) l, first.Over (StageOrder.trans lastReach next) last :=
  ⟨state.1.step written, Prefix.Over.comp first state.2 (state.1.stepUnit written next)⟩

/-- Grouping at an actual prefix preserves the completed state and the
    composite unit that carries the original rows. -/
theorem run_unit_concat (first : Prefix (C := C) (catalogue := catalogue) i)
    (before : Chain i j) (after : Chain j k) :
    (⟨run written first (before.concat after), unit written first (before.concat after)⟩ :
      Σ last : Prefix (C := C) (catalogue := catalogue) k, first.Over (before.concat after).reach last) =
    ⟨run written (run written first before) after,
      Prefix.Over.comp first (unit written first before) (unit written (run written first before) after)⟩ := by
  induction after with
  | nil => rfl
  | snoc earlier next ih =>
    have moved := congrArg (advance written (first := first) (lastReach := (before.concat earlier).reach) next) ih
    exact moved

theorem run_concat (first : Prefix (C := C) (catalogue := catalogue) i)
    (before : Chain i j) (after : Chain j k) :
    run written first (before.concat after) = run written (run written first before) after :=
  congrArg Sigma.fst (run_unit_concat written first before after)

variable (typed : ∀ n, ConsequentLaws.Typed (C := C) (written.presentationAt n))

include typed in
/-- The prefix comparison is already relative to the original assigned rows.
    At a successor, the target is first restricted along its actual inclusion. -/
theorem prefix_initial (first : Prefix (C := C) (catalogue := catalogue) i) (chain : Chain i j)
    (target : Prefix (C := C) (catalogue := catalogue) j)
    (full : FullTarget target.rows ((written.prefixDomains j).templates C))
    (computes : (written.presentationAt j).RowsCompute target.rows)
    (base : first.Over chain.reach target) :
    ∃ lift : DiagramMap (run written first chain).carrier target.carrier,
      Nonempty (DemandInterpretation.Map (run written first chain).rows target.rows lift) ∧
      composeMap (unit written first chain).map lift = base.map ∧
      ∀ other, DemandInterpretation.Map (run written first chain).rows target.rows other →
        composeMap (unit written first chain).map other = base.map → other = lift := by
  induction chain with
  | nil =>
    exact ⟨base.map, ⟨base.strict⟩, rfl, fun _ _ same => same⟩
  | @snoc j k earlier next ih =>
    let targetBefore : Prefix (C := C) (catalogue := catalogue) j :=
      ⟨target.carrier, Catalogue.restrictAlong next target.rows⟩
    let baseBefore : first.Over earlier.reach targetBefore := ⟨base.map, base.strict⟩
    obtain ⟨factor, ⟨moves⟩, agrees, unique⟩ :=
      ih targetBefore (written.full_along next target.rows full) (written.rows_along next target.rows computes) baseBefore
    let mid := run written first earlier
    let into : mid.Over next target := ⟨factor, moves⟩
    obtain ⟨lift, ⟨strict⟩, triangles, uniqueAtLast⟩ := mid.step_initial written next typed target full computes into
    let prefixUnit := (unit written first earlier).map
    let nextUnit := (mid.stepUnit written next).map
    refine ⟨lift, ⟨strict⟩, ?_, ?_⟩
    · exact (congrArg (composeMap prefixUnit) triangles).trans agrees
    · intro other otherMoves same
      let otherFactor := composeMap nextUnit other
      let mapsToBefore := composeRows (mid.stepUnit written next).strict (Catalogue.restrictMapAlong next otherMoves)
      have sameBefore : composeMap prefixUnit otherFactor = baseBefore.map := same
      exact uniqueAtLast other otherMoves (unique otherFactor mapsToBefore sameBefore)

end Chain



variable (written : Written catalogue) (first : Prefix (C := C) (catalogue := catalogue) i)

/-- A full union model with a strict assignment of the original seed rows. -/
structure UnionModel where
  carrier : Diagram.{max u m,max u m,max u m} J
  rows : catalogue.UnionRows C carrier
  full : FullTarget rows (written.unionDomains.templates C)
  computes : written.union.RowsCompute rows
  unit : DiagramMap first.carrier carrier
  unitRows : DemandInterpretation.Map first.rows (Catalogue.restrict i rows) unit

namespace UnionModel

/-- Strict relative initiality, with uniqueness at the diagram-map level. -/
def Initial (model : UnionModel written first) : Prop :=
  ∀ target : UnionModel written first,
    ∃ lift : DiagramMap model.carrier target.carrier,
      Nonempty (DemandInterpretation.Map model.rows target.rows lift) ∧
      composeMap model.unit lift = target.unit ∧
      ∀ other, DemandInterpretation.Map model.rows target.rows other →
        composeMap model.unit other = target.unit → other = lift

variable {written first}

structure Map (source target : UnionModel written first) where
  map : DiagramMap source.carrier target.carrier
  strict : DemandInterpretation.Map source.rows target.rows map
  agrees : composeMap source.unit map = target.unit

def Map.identity (source : UnionModel written first) : Map source source :=
  ⟨FiniteSequential.identity, identityRows source.rows, rfl⟩

def Map.comp {source middle target : UnionModel written first} (firstMap : Map source middle)
    (second : Map middle target) : Map source target :=
  ⟨composeMap firstMap.map second.map, composeRows firstMap.strict second.strict,
    (congrArg (fun map => composeMap map second.map) firstMap.agrees).trans second.agrees⟩

theorem Initial.unique_maps {source target : UnionModel written first} (initial : source.Initial)
    (left right : Map source target) : left.map = right.map := by
  obtain ⟨_, _, _, unique⟩ := initial target
  exact (unique _ left.strict left.agrees).trans (unique _ right.strict right.agrees).symm

noncomputable def Initial.mapTo {source : UnionModel written first} (initial : source.Initial)
    (target : UnionModel written first) : Map source target :=
  Classical.choice (by
    obtain ⟨lift, ⟨strict⟩, agrees, _⟩ := initial target
    exact ⟨⟨lift, strict, agrees⟩⟩)

/-- Changing the decomposition into intermediate prefixes commutes with
    the unique comparison to any other relatively initial union model. -/
theorem Initial.mapTo_comp {source middle target : UnionModel written first}
    (initialSource : source.Initial) (through : middle.Initial) :
    ((initialSource.mapTo middle).comp (through.mapTo target)).map = (initialSource.mapTo target).map :=
  initialSource.unique_maps _ _

theorem Initial.mapTo_inverse {source target : UnionModel written first}
    (initialSource : source.Initial) (back : target.Initial) :
    ((initialSource.mapTo target).comp (back.mapTo source)).map = (Map.identity source).map ∧
    ((back.mapTo source).comp (initialSource.mapTo target)).map = (Map.identity target).map :=
  ⟨initialSource.unique_maps _ _, back.unique_maps _ _⟩

end UnionModel

variable (typed : ∀ n, ConsequentLaws.Typed (C := C) (written.presentationAt n))

/-- Direct completion starts with precisely the rows assigned at i. -/
noncomputable def direct : UnionModel written first where
  carrier := Sequential.freeFrom written i first.rows
  rows := Sequential.rowsFrom written i first.rows
  full := Sequential.fullFrom written i first.rows
  computes := Sequential.computesFrom written i first.rows typed
  unit := Sequential.unitFrom written i first.rows
  unitRows := Sequential.unitRowsFrom written i first.rows

theorem direct_initial : (direct written first typed).Initial :=
  fun target => Sequential.initialFrom written i first.rows typed
    target.rows target.full target.computes target.unit target.unitRows

namespace Chain

private noncomputable def finish {reach : i ≤ j}
    (state : Σ mid : Prefix (C := C) (catalogue := catalogue) j, first.Over reach mid) :
    UnionModel written first := by
  let mid := state.1
  let into := Sequential.unitFrom written j mid.rows
  let old := state.2
  exact {
    carrier := Sequential.freeFrom written j mid.rows
    rows := Sequential.rowsFrom written j mid.rows
    full := Sequential.fullFrom written j mid.rows
    computes := Sequential.computesFrom written j mid.rows typed
    unit := composeMap old.map into
    unitRows := composeRows old.strict (Catalogue.restrictMapAlong reach (Sequential.unitRowsFrom written j mid.rows))
  }

/-- After reaching the final actual prefix, extend its completed rows
    to the union. The empty prefix chain still performs this completion. -/
noncomputable def toUnion (chain : Chain i j) : UnionModel written first :=
  finish written first typed ⟨run written first chain, unit written first chain⟩

/-- Execute two separately grouped prefix chains before the union completion. -/
noncomputable def groupedToUnion (before : Chain i j) (after : Chain j k) : UnionModel written first :=
  finish written first typed ⟨run written (run written first before) after,
    Prefix.Over.comp first (unit written first before) (unit written (run written first before) after)⟩

/-- The grouped execution retains the original composite row assignment
    exactly, and produces the same completed union model. -/
theorem groupedToUnion_eq (before : Chain i j) (after : Chain j k) :
    groupedToUnion written first typed before after = toUnion written first typed (before.concat after) :=
  (congrArg (finish written first typed (reach := (before.concat after).reach))
    (run_unit_concat written first before after)).symm

/-- The successive union model has the original seed's relative
    universal property, including when the original rows are partial. -/
theorem union_initial (chain : Chain i j) : (toUnion written first typed chain).Initial := by
  intro target
  let atLast : Prefix (C := C) (catalogue := catalogue) j := ⟨target.carrier, Catalogue.restrict j target.rows⟩
  let mid := run written first chain
  let firstUnit := (unit written first chain).map
  let lastUnit := Sequential.unitFrom written j mid.rows
  let targetMap : first.Over chain.reach atLast := ⟨target.unit, target.unitRows⟩
  obtain ⟨factor, ⟨carries⟩, agrees, unique⟩ := prefix_initial written typed first chain atLast
    (written.full_at target.rows target.full j) ((written.rows_compute_iff target.rows).mp target.computes j) targetMap
  obtain ⟨lift, ⟨strict⟩, triangles, uniqueAtUnion⟩ := Sequential.initialFrom written j mid.rows typed
    target.rows target.full target.computes factor carries
  refine ⟨lift, ⟨strict⟩, ?_, ?_⟩
  · exact (congrArg (composeMap firstUnit) triangles).trans agrees
  · intro other otherMoves same
    let otherFactor := composeMap lastUnit other
    let moves := composeRows (Sequential.unitRowsFrom written j mid.rows) (Catalogue.restrictMap j otherMoves)
    have sameBefore : composeMap firstUnit otherFactor = targetMap.map := same
    exact uniqueAtUnion other otherMoves (unique otherFactor moves sameBefore)

/-- Unique strict inverse comparison on the exact original assigned
    rows, for an arbitrary finite chain of comparable prefixes. -/
theorem compare_direct (chain : Chain i j) :
    let successive := toUnion written first typed chain
    let single := direct written first typed
    ∃ forward : UnionModel.Map successive single,
    ∃ backward : UnionModel.Map single successive,
      (forward.comp backward).map = (UnionModel.Map.identity successive).map ∧
      (backward.comp forward).map = (UnionModel.Map.identity single).map ∧
      (∀ other : UnionModel.Map successive single, other.map = forward.map) ∧
      (∀ other : UnionModel.Map single successive, other.map = backward.map) := by
  let initialSource := union_initial written first typed chain
  let back := direct_initial written first typed
  obtain ⟨firstInverse, secondInverse⟩ := initialSource.mapTo_inverse back
  exact ⟨initialSource.mapTo _, back.mapTo _, firstInverse, secondInverse, fun other => initialSource.unique_maps other _,
    fun other => back.unique_maps other _⟩

/-- Compare any two finite executions from the same originally assigned rows. -/
noncomputable def comparison (left : Chain i j) (right : Chain i k) :
    UnionModel.Map (toUnion written first typed left) (toUnion written first typed right) :=
  (union_initial written first typed left).mapTo (toUnion written first typed right)

/-- Any choice of intermediate grouping gives the same strict comparison
    on underlying diagrams because the comparisons all carry the actual seed. -/
theorem comparison_comp {l : Index} (left : Chain i j) (middle : Chain i k) (right : Chain i l) :
    ((comparison written first typed left middle).comp (comparison written first typed middle right)).map =
      (comparison written first typed left right).map :=
  (union_initial written first typed left).mapTo_comp (union_initial written first typed middle)

theorem comparison_inverse (left : Chain i j) (right : Chain i k) :
    ((comparison written first typed left right).comp (comparison written first typed right left)).map =
      (UnionModel.Map.identity (toUnion written first typed left)).map ∧
    ((comparison written first typed right left).comp (comparison written first typed left right)).map =
      (UnionModel.Map.identity (toUnion written first typed right)).map :=
  (union_initial written first typed left).mapTo_inverse (union_initial written first typed right)

end Chain


end FiniteSequential

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.OrderedUnion
