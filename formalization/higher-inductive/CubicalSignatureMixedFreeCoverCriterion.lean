import CubicalSignatureVaryingMixedCovers
import CubicalSignatureNativeChartRowPullback

namespace NatCubical.Glue.Sections.SignatureMixedFreeCoverCriterion

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open PrefixLimits.CoverModels
open PrefixLimits.CoverModels.BrownDenominators (UniformLeg UniformFillers)
open LedgerIteration ScheduledTarget
open DeclarativeRaw.Named (Names)
open SignatureKaposiKovacsSyntax (Scope)
open SignatureMemberChartDescent (DegreewiseSurjective)
open SignatureMixedParametricInitiality (Frame Seeds freeFull freeSeparated freeMap freeMap_factors freeMap_unique freeMap_id)
open SignatureVaryingMixedModels (Model Hom category freeAt free forget lift lift_unique)
open SignatureVaryingMixedCovers (Cover freeOver)
open SignatureRelativeChartCocycles (FreeLeftCovers)

universe m u

noncomputable section

section Ordinary

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {R : SupportBoundRowChain.{m,m,m,m,m,m,m} C} {X Y Z : Diagram.{m,m,m} J}
  {x : RowImage.Rows R X} {y : RowImage.Rows R Y} {z : RowImage.Rows R Z}

/-- The two ordinary requirements of a simultaneous mixed cover. -/
structure OrdinaryCover (map : RowImage.Strict x y) : Prop where
  uniform : Nonempty (UniformLeg map.1 Cofibrations.original)
  rows : ∀ op, Function.Surjective (map.2.row (op := op))

namespace OrdinaryCover

theorem thenMap {first : RowImage.Strict x y} {next : RowImage.Strict y z}
    (one : OrdinaryCover first) (two : OrdinaryCover next) : OrdinaryCover (first.thenMap next) := by
  obtain ⟨firstUniform⟩ := one.uniform
  obtain ⟨nextUniform⟩ := two.uniform
  exact ⟨⟨UniformLeg.compose first.1 firstUniform nextUniform⟩,
    fun op => (two.rows op).comp (one.rows op)⟩

theorem of_inverse (map : RowImage.Strict x y) (back : RowImage.Strict y x)
    (one : map.thenMap back = RowImage.Strict.id x)
    (two : back.thenMap map = RowImage.Strict.id y) : OrdinaryCover map := by
  constructor
  · refine ⟨fun sort => ?_⟩
    let retract : UniformFillers.ArrowRetract (map.1.component sort) (Map.identityMap (Y.carrier sort)) := {
      intoDomain := map.1.component sort
      backDomain := back.1.component sort
      intoBase := Map.identityMap _
      backBase := Map.identityMap _
      intoSquare _ := rfl
      backSquare point := congrArg (fun move : RowImage.Strict y y => (move.1.component sort).apply point) two
      domainCancel point := congrArg (fun move : RowImage.Strict x x => (move.1.component sort).apply point) one
      baseCancel _ := rfl }
    exact UniformFillers.retract retract (UniformFillers.identity _ Cofibrations.original)
  · intro op row
    exact ⟨back.2.row row, congrArg (fun move : RowImage.Strict y y => move.2.row row) two⟩

end OrdinaryCover

end Ordinary

section FreeComparison

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}

set_option hygiene false in
local notation "Stage" => AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq

variable {original terminal : Stage} (chain : AdaptiveSequential.Chain original terminal)
  {finish : Scope.{u}} (seeds : Seeds original finish) {before after : Frame finish} (chart : Frame.Arrow before after)

set_option hygiene false in
local notation "Free" p:arg => (freeAt chain seeds p).rows
set_option hygiene false in
local notation "Unit" p:arg => chain.strictSeed (seeds.rows p)
set_option hygiene false in
local notation "Move" => freeMap chain seeds chart

/-- A strict section of the seed map gives a strict section of the
actual canonical free comparison for any checked chain. -/
theorem free_split
    (back : RowImage.Strict (seeds.rows after) (seeds.rows before))
    (cancels : back.thenMap (seeds.map chart) = RowImage.Strict.id (seeds.rows after)) :
    ∃ sectionMap : RowImage.Strict (Free after) (Free before),
      sectionMap.thenMap (Move) = RowImage.Strict.id (Free after) := by
  obtain ⟨sectionMap, sectionOnSeed, _⟩ := chain.free_strict_initial (seeds.rows after) (Free before)
    (freeFull chain seeds before) (freeSeparated chain seeds before) (back.thenMap (Unit before))
  refine ⟨sectionMap, (freeMap_unique chain seeds (Frame.id after) _ ?_).trans (freeMap_id chain seeds after)⟩
  apply RowImage.Strict.ext (chain.reduct_separated _ (freeSeparated chain seeds after))
  have toSection := congrArg Sigma.fst sectionOnSeed
  have toMove := congrArg Sigma.fst (freeMap_factors chain seeds chart)
  have toId := congrArg Sigma.fst cancels
  change composeMap (Unit after).1 (composeMap sectionMap.1 (Move).1) =
    composeMap (seeds.map (Frame.id after)).1 (Unit after).1
  rw [seeds.identity]
  calc
    _ = composeMap (composeMap (Unit after).1 sectionMap.1) (Move).1 := rfl
    _ = composeMap back.1 (composeMap (Unit before).1 (Move).1) :=
      congrArg (fun map => composeMap map (Move).1) toSection
    _ = composeMap (composeMap back.1 (seeds.map chart).1) (Unit after).1 :=
      congrArg (composeMap back.1) toMove
    _ = _ := congrArg (fun map => composeMap map (Unit after).1) toId

theorem free_rows_surjective_of_split
    (back : RowImage.Strict (seeds.rows after) (seeds.rows before))
    (cancels : back.thenMap (seeds.map chart) = RowImage.Strict.id (seeds.rows after)) :
    ∀ op, Function.Surjective ((Move).2.row (op := op)) := by
  obtain ⟨sectionMap, cancelsFree⟩ := free_split chain seeds chart back cancels
  intro op row
  exact ⟨sectionMap.2.row row, congrArg (fun map : RowImage.Strict (Free after) (Free after) => map.2.row row) cancelsFree⟩

theorem free_cubes_surjective_of_split
    (back : RowImage.Strict (seeds.rows after) (seeds.rows before))
    (cancels : back.thenMap (seeds.map chart) = RowImage.Strict.id (seeds.rows after)) :
    ∀ sort, DegreewiseSurjective ((Move).1.component sort) := by
  obtain ⟨sectionMap, cancelsFree⟩ := free_split chain seeds chart back cancels
  intro sort degree cube
  exact ⟨(sectionMap.1.component sort).apply cube,
    congrArg (fun map : RowImage.Strict (Free after) (Free after) => (map.1.component sort).apply cube) cancelsFree⟩

/-- A concrete componentwise cubical retract of the seed comparison
transports its uniform fillers. The row part follows from the strict
section on seeds. -/
theorem free_cover_of_split_retract
    (chartCovers : DegreewiseSurjective chart.map)
    (back : RowImage.Strict (seeds.rows after) (seeds.rows before))
    (cancels : back.thenMap (seeds.map chart) = RowImage.Strict.id (seeds.rows after))
    (seedUniform : UniformLeg (seeds.map chart).1 Cofibrations.original)
    (retracts : ∀ sort, UniformFillers.ArrowRetract ((Move).1.component sort)
      ((seeds.map chart).1.component sort)) :
    Cover ((free chain seeds).map chart) :=
  ⟨chartCovers, ⟨fun sort => UniformFillers.retract (retracts sort) (seedUniform sort)⟩,
    free_rows_surjective_of_split chain seeds chart back cancels⟩

theorem lift_to_free :
    lift chain seeds (freeAt chain seeds after) chart = (free chain seeds).map chart :=
  (lift_unique chain seeds (freeAt chain seeds after) chart ((free chain seeds).map chart) rfl).symm

/-- Conditions at the actual seed comparison suffice to replace each
covered left leg by its free comparison. -/
theorem freeLeftCovers_of_seed_lifts (start : Frame finish)
    (seedLifts : ∀ {apex : Model chain seeds} (left : Hom chain seeds apex (freeAt chain seeds start)),
      Cover left →
        ∃ back : RowImage.Strict (seeds.rows start) (seeds.rows apex.frame),
          back.thenMap (seeds.map left.chart) = RowImage.Strict.id (seeds.rows start) ∧
          Nonempty (UniformLeg (seeds.map left.chart).1 Cofibrations.original) ∧
          Nonempty (∀ sort, UniformFillers.ArrowRetract ((freeMap chain seeds left.chart).1.component sort)
            ((seeds.map left.chart).1.component sort))) :
    FreeLeftCovers (forget chain seeds) (fun left => Cover left) (freeOver chain seeds) (freeAt chain seeds start) := by
  intro apex left covered
  obtain ⟨back, cancels, ⟨uniform⟩, ⟨retraction⟩⟩ := seedLifts left covered
  change Cover (lift chain seeds (freeAt chain seeds start) left.chart)
  exact (lift_to_free chain seeds left.chart).symm ▸
    free_cover_of_split_retract chain seeds left.chart covered.chart back cancels uniform retraction

end FreeComparison

section SaturatedSeed

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}

set_option hygiene false in
local notation "Stage" => AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq

variable {origin : Stage} {finish : Scope.{u}} (seeds : Seeds origin finish)

set_option hygiene false in
local notation "Nil" => (AdaptiveSequential.Chain.nil : AdaptiveSequential.Chain origin origin)
set_option hygiene false in
local notation "FreeSeed" frame:arg => (freeAt (Nil) seeds frame).rows
set_option hygiene false in
local notation "Unit" frame:arg => (Nil).strictSeed (seeds.rows frame)

variable (frame : Frame finish) (full : origin.Full (seeds.rows frame))
  (separated : RowImage.Separated (seeds.rows frame))

/-- Completing an already full, separated seed in the empty chain has
an inverse on actual rows as well as on cubical carriers. -/
def collapse : RowImage.Strict (FreeSeed frame) (seeds.rows frame) :=
  Classical.choose ((Nil).free_strict_initial (seeds.rows frame) (seeds.rows frame)
    full separated (RowImage.Strict.id (seeds.rows frame)))

theorem unit_collapse :
    (Unit frame).thenMap (collapse seeds frame full separated) = RowImage.Strict.id (seeds.rows frame) :=
  (Classical.choose_spec ((Nil).free_strict_initial (seeds.rows frame) (seeds.rows frame)
    full separated (RowImage.Strict.id (seeds.rows frame)))).1

theorem collapse_unit :
    (collapse seeds frame full separated).thenMap (Unit frame) = RowImage.Strict.id (FreeSeed frame) := by
  apply Eq.trans (freeMap_unique (Nil) seeds (Frame.id frame) _ ?_) (freeMap_id (Nil) seeds frame)
  rw [seeds.identity]
  exact (congrArg (fun move => move.thenMap (Unit frame)) (unit_collapse seeds frame full separated))

variable {before after : Frame finish} (chart : Frame.Arrow before after)
  (earlierFull : origin.Full (seeds.rows before)) (laterFull : origin.Full (seeds.rows after))
  (earlierSeparated : RowImage.Separated (seeds.rows before)) (laterSeparated : RowImage.Separated (seeds.rows after))

include earlierFull laterFull earlierSeparated laterSeparated in
/-- On an already full separated pair the free comparison covers if and
only if the original seed comparison covers. -/
theorem cover_iff_saturated :
    Cover ((free (Nil) seeds).map chart) ↔
      DegreewiseSurjective chart.map ∧ OrdinaryCover (seeds.map chart) := by
  let old := collapse seeds before earlierFull earlierSeparated
  let next := collapse seeds after laterFull laterSeparated
  have oldUnit := OrdinaryCover.of_inverse (Unit before) old
    (unit_collapse seeds before earlierFull earlierSeparated) (collapse_unit seeds before earlierFull earlierSeparated)
  have oldBack := OrdinaryCover.of_inverse old (Unit before)
    (collapse_unit seeds before earlierFull earlierSeparated) (unit_collapse seeds before earlierFull earlierSeparated)
  have newUnit := OrdinaryCover.of_inverse (Unit after) next
    (unit_collapse seeds after laterFull laterSeparated) (collapse_unit seeds after laterFull laterSeparated)
  have newBack := OrdinaryCover.of_inverse next (Unit after)
    (collapse_unit seeds after laterFull laterSeparated) (unit_collapse seeds after laterFull laterSeparated)
  let move := freeMap (Nil) seeds chart
  have seedSquare : (Unit before).thenMap move = (seeds.map chart).thenMap (Unit after) :=
    freeMap_factors (Nil) seeds chart
  refine ⟨fun covered => ⟨covered.chart, ?_⟩, fun ⟨native, ordinary⟩ => ?_⟩
  · have carries : OrdinaryCover move := ⟨covered.uniform, covered.rows⟩
    have composed := (oldUnit.thenMap carries).thenMap newBack
    change OrdinaryCover (((Unit before).thenMap move).thenMap next) at composed
    rw [seedSquare] at composed
    change OrdinaryCover ((seeds.map chart).thenMap ((Unit after).thenMap next)) at composed
    rw [unit_collapse seeds after laterFull laterSeparated] at composed
    exact composed
  · have composed := oldBack.thenMap (ordinary.thenMap newUnit)
    change OrdinaryCover (old.thenMap ((seeds.map chart).thenMap (Unit after))) at composed
    rw [← seedSquare] at composed
    change OrdinaryCover ((old.thenMap (Unit before)).thenMap move) at composed
    rw [collapse_unit seeds before earlierFull earlierSeparated] at composed
    exact ⟨native, composed.uniform, composed.rows⟩

end SaturatedSeed

section DiscreteFailure

open BoundSides (CubeSub)

def discrete (A : Type m) : Presheaf.{m} where
  At _ := A
  restrict value _ := value
  identity _ := rfl
  compose _ _ _ := rfl
  congruent := by intros; rfl

abbrev TwoPoints := discrete (ULift.{m,0} Bool)
abbrev OnePoint := discrete PUnit.{m+1}

def eraseBit : Map (TwoPoints.{m}) (OnePoint.{m}) :=
  ⟨fun _ => PUnit.unit, fun _ _ => rfl⟩

def selectBit : Map (OnePoint.{m}) (TwoPoints.{m}) :=
  ⟨fun _ => ULift.up false, fun _ _ => rfl⟩

theorem eraseBit_surjective : DegreewiseSurjective (eraseBit.{m}) := by
  intro d point
  change PUnit.{m+1} at point
  cases point
  exact ⟨⟨false⟩, rfl⟩

private def ends : Extent 1 := (Extent.newest 0 false).union (Extent.newest 0 true)

private def endpoint (side : Bool) : Partial (TwoPoints.{m}) (Extent.newest 0 side) where
  value _ _ := ULift.up side
  natural _ _ _ _ := rfl
  congruent _ _ _ := rfl

private def wall : Partial (TwoPoints.{m}) ends := by
  letI {e} (move : CubeSub 1 e) := Extent.newestDecidable false move
  exact (endpoint false).union (endpoint true)
    (fun move low high => (Extent.newest_disjoint move low high).elim)

private theorem wall_at (side : Bool) :
    wall.value (CubeSub.close side)
      (show ends.holds (CubeSub.close side) from by
        cases side
        · exact Or.inl (Extent.newest_close_active 0 false)
        · exact Or.inr (Extent.newest_close_active 0 true)) = (⟨side⟩ : ULift.{m,0} Bool) := by
  letI {e} (move : CubeSub 1 e) := Extent.newestDecidable false move
  cases side
  · exact Partial.union_left (endpoint false) (endpoint true)
      (fun move low high => (Extent.newest_disjoint move low high).elim)
      (CubeSub.close false) (Extent.newest_close_active 0 false)
  · exact Partial.union_right (endpoint false) (endpoint true)
      (fun move low high => (Extent.newest_disjoint move low high).elim)
      (CubeSub.close true) (Extent.newest_close_active 0 true)

/-- Degreewise-surjective native charts can fail the actual cubical
filler test with both signed endpoints prescribed. -/
theorem eraseBit_no_fillers : ¬ Nonempty (CubeLifting.HasFillers (eraseBit.{m}) Cofibrations.original) := by
  rintro ⟨fill⟩
  let cube := fill ends (Cofibrations.original.union (Extent.newest_allowed 0 false) (Extent.newest_allowed 0 true))
    PUnit.unit wall (fun _ _ => rfl)
  have low := (cube.agrees (CubeSub.close false) (.inl (Extent.newest_close_active 0 false))).trans (wall_at.{m} false)
  have high := (cube.agrees (CubeSub.close true) (.inr (Extent.newest_close_active 0 true))).trans (wall_at.{m} true)
  have impossible : false = true := congrArg ULift.down (low.symm.trans high)
  cases impossible

theorem eraseBit_no_uniform : ¬ Nonempty (UniformFillers (over := eraseBit.{m}) Cofibrations.original) :=
  fun ⟨uniform⟩ => eraseBit_no_fillers ⟨uniform.lifts⟩

end DiscreteFailure

section FailureOfReplacement

open SignatureNativeChartRowPullback (parameters parameterMap)

variable {J : SortCategory.{u+1,u+1}} {S : DirectedStages.{u+1}} {C : DiagramChain.{u+1,u+1,u+1,u+1} S J}
  {SortLabel VarLabel Token : Type (u+1)} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}

set_option hygiene false in
local notation "Stage" => AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq

variable (origin : Stage)

def emptyRows (Γ : SignatureIdentityCompiler.Context.{u}) : origin.Rows (parameters Γ) where
  Row _ := PEmpty
  input row _ := row.elim
  output row := row.elim

theorem emptyRows_full (empty : ∀ _op : origin.signature.Operation, False)
    (Γ : SignatureIdentityCompiler.Context.{u}) : origin.Full (emptyRows origin Γ) := by
  constructor
  · exact ⟨fun left _ _ => left.elim, fun {op} _ _ => (empty op).elim, fun row _ => row.elim⟩
  · exact fun {_ _} _ row => row.elim

theorem emptyRows_separated (Γ : SignatureIdentityCompiler.Context.{u}) :
    RowImage.Separated (emptyRows origin Γ) :=
  fun left _ _ => left.elim

/-- Take the actual native chart as the ordinary seed carrier, with
the no-row table at an empty checked signature. -/
def nativeSeeds (finish : Scope.{u}) : Seeds origin finish where
  carrier frame := parameters frame.scope.total
  rows frame := emptyRows origin frame.scope.total
  map arrow := ⟨parameterMap arrow.map, ⟨PEmpty.elim, fun row _ => row.elim, fun row => row.elim⟩⟩
  identity frame := RowImage.Strict.ext (emptyRows_separated origin frame.scope.total) rfl
  compose {_ _ last} _ _ := RowImage.Strict.ext (emptyRows_separated origin last.scope.total) rfl

def singletonScope : Scope.{u} := .empty OnePoint.{u+1}

def booleanFrame : Frame singletonScope.{u} := ⟨.empty TwoPoints.{u+1}, eraseBit.{u+1}⟩

def singletonFrame : Frame singletonScope.{u} := ⟨singletonScope.{u}, Map.identityMap _⟩

def booleanArrow : Frame.Arrow booleanFrame.{u} singletonFrame.{u} := ⟨eraseBit.{u+1}, rfl⟩

set_option hygiene false in
local notation "NilRun" => (AdaptiveSequential.Chain.nil : AdaptiveSequential.Chain origin origin)
set_option hygiene false in
local notation "TheSeeds" => nativeSeeds origin singletonScope.{u}
set_option hygiene false in
local notation "Target" => freeAt (NilRun) (TheSeeds) singletonFrame.{u}

def coveredApex : Model (NilRun) (TheSeeds) :=
  ⟨booleanFrame.{u}, (Target).carrier, (Target).rows, (Target).full, (Target).separated,
    ((TheSeeds).map booleanArrow.{u}).thenMap (Target).unit⟩

/-- A simultaneous cover exists before free replacement. Its ordinary
part is literally the identity on the target free model. -/
def coveredLeft : Hom (NilRun) (TheSeeds) (coveredApex origin) (Target) :=
  ⟨booleanArrow.{u}, RowImage.Strict.id (Target).rows, rfl⟩

theorem coveredLeft_covers : Cover (coveredLeft origin) :=
  ⟨eraseBit_surjective, ⟨UniformLeg.identity (Target).carrier Cofibrations.original⟩, fun _ row => ⟨row, rfl⟩⟩

/-- Even the seed comparison in this example has a strict section.
The missing property is precisely the uniform cubical filling. -/
theorem boolean_seed_split : ∃ back : RowImage.Strict ((TheSeeds).rows singletonFrame.{u})
    ((TheSeeds).rows booleanFrame.{u}), back.thenMap ((TheSeeds).map booleanArrow.{u}) =
      RowImage.Strict.id ((TheSeeds).rows singletonFrame.{u}) := by
  let back : RowImage.Strict (emptyRows origin OnePoint.{u+1}) (emptyRows origin TwoPoints.{u+1}) :=
    ⟨parameterMap selectBit.{u+1}, ⟨PEmpty.elim, fun row _ => row.elim, fun row => row.elim⟩⟩
  refine ⟨back, RowImage.Strict.ext (emptyRows_separated origin OnePoint.{u+1}) ?_⟩
  apply DiagramMap.ext_components
  intro sort degree value
  change PUnit.{u+2} at value
  cases value
  rfl

theorem boolean_free_misses_cover (empty : ∀ _op : origin.signature.Operation, False) (sort : J.Obj) :
    ¬ Cover ((free (NilRun) (TheSeeds)).map booleanArrow.{u}) := by
  intro covered
  have rejected := (cover_iff_saturated (TheSeeds) booleanArrow.{u}
    (emptyRows_full origin empty TwoPoints.{u+1}) (emptyRows_full origin empty OnePoint.{u+1})
    (emptyRows_separated origin TwoPoints.{u+1}) (emptyRows_separated origin OnePoint.{u+1})).mp covered
  obtain ⟨uniform⟩ := rejected.2.uniform
  exact eraseBit_no_uniform ⟨uniform sort⟩

/-- Arbitrary native-indexed seed families do not satisfy the free-left
cover hypothesis, already for an empty checked ordinary chain. -/
theorem freeLeftCovers_fails (empty : ∀ _op : origin.signature.Operation, False) (sort : J.Obj) :
    ¬ FreeLeftCovers (forget (NilRun) (TheSeeds)) (fun left => Cover left)
      (freeOver (NilRun) (TheSeeds)) (Target) := by
  intro preserves
  have lifted : Cover (lift (NilRun) (TheSeeds) (Target) booleanArrow.{u}) :=
    preserves (coveredLeft origin) (coveredLeft_covers origin)
  exact boolean_free_misses_cover origin empty sort ((lift_to_free (NilRun) (TheSeeds) booleanArrow.{u}) ▸ lifted)

end FailureOfReplacement

namespace CheckedExample

open SignatureNativeChartRowPullback (parameters)
open FiniteRawScope (WrittenLayouts)
open ConstructorOperands (Layout)

private def sorts : SortCategory.{1,1} where
  Obj := PUnit.{2}
  Hom _ _ := PUnit.{2}
  id _ := .unit
  thenDo _ _ := .unit
  id_then := by intros; rfl
  then_id := by intros; rfl
  assoc := by intros; rfl

private def stages : DirectedStages.{1} where
  Stage := PUnit.{2}
  reaches _ _ := True
  start := .unit
  refl _ := .intro
  trans _ _ := .intro
  upper _ _ := ⟨.unit, .intro, .intro⟩

private def modelChain : DiagramChain.{1,1,1,1} stages sorts where
  stage _ := parameters OnePoint.{1}
  advance _ := RowImage.identity _
  identity _ := rfl
  compose _ _ _ := rfl

private def sortNames : Names PUnit.{2} sorts.Obj where
  lookup _ := some PUnit.unit
  denotes _ sort := PUnit.unit = sort
  exact _ _ := ⟨Option.some.inj, congrArg some⟩

private def sortEq : DecidableEq sorts.Obj := fun first next => .isTrue (Subsingleton.elim (α := PUnit.{2}) first next)
private def arrowEq (first next : sorts.Obj) : DecidableEq (sorts.Hom first next) :=
  fun one two => .isTrue (Subsingleton.elim (α := PUnit.{2}) one two)

private def emptyTable : Table PUnit.{2} PUnit.{2} PUnit.{2} PEmpty.{2} PUnit.{2} where
  names := ⟨fun _ _ => False, fun _ => none, by simp⟩
  declare root := root.elim

private def emptyBody : Body (J := sorts) emptyTable where
  arguments op := op.1.elim
  IndexLaw _ _ := PEmpty
  index law := law.elim
  Identity := PEmpty
  identity law := law.elim

private def emptyLayouts : WrittenLayouts emptyBody where
  roots := Layout.empty
  binders root := root.elim
  indices := ⟨[], fun address => address.2.2.elim⟩
  cells := AdaptiveGuards.ArityLayout.cover Layout.empty

private def check := emptyLayouts.compile modelChain sortNames sortEq arrowEq

private theorem check_passes : check.isSome := by decide

def emptyStage : AdaptiveSequential.Stage (VarLabel := PUnit.{2}) (Token := PUnit.{2}) modelChain sortNames sortEq :=
  ⟨PEmpty, PUnit, emptyTable, emptyBody, check.get check_passes⟩

theorem empty_operations (op : emptyStage.signature.Operation) : False := op.1.elim

theorem native_chart_counterexample :
    Cover (coveredLeft emptyStage) ∧ ¬ Cover ((free (AdaptiveSequential.Chain.nil : AdaptiveSequential.Chain emptyStage emptyStage)
      (nativeSeeds emptyStage singletonScope.{0})).map booleanArrow.{0}) :=
  ⟨coveredLeft_covers emptyStage, boolean_free_misses_cover emptyStage empty_operations PUnit.unit⟩

end CheckedExample

end

end NatCubical.Glue.Sections.SignatureMixedFreeCoverCriterion
