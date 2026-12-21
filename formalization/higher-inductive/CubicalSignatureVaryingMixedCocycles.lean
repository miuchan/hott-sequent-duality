import CubicalSignatureVaryingMixedCovers

namespace NatCubical.Glue.Sections.SignatureRelativeChartCocycleEquivalence

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent PrefixLimits CoverModels
open RoofLocalization (Functor Transformation)
open RoofNerves
open OperationalHypercovers (Cocycle)
open SignatureRelativeChartCocycles (FreeOver)

universe u v w x

variable {T : SortCategory.{u,v}} {B : SortCategory.{w,x}} (charts : Functor T B)
  (W : ∀ {a b : T.Obj}, T.Hom a b → Prop) (V : ∀ {a b : B.Obj}, B.Hom a b → Prop)
  {source target : T.Obj}

set_option hygiene false in
local notation "Native" => Cocycle.category (D := T) W source target
set_option hygiene false in
local notation "Charts" => Cocycle.category (D := B) V (charts.obj source) (charts.obj target)

variable (project : ∀ {apex : T.Obj} (left : T.Hom apex source), W left → V (charts.map left))

def forget : Functor (Native) (Charts) where
  obj roof := ⟨charts.obj roof.apex, charts.map roof.left, charts.map roof.right, project roof.left roof.cover⟩
  map move := ⟨charts.map move.value,
    (charts.map_comp _ _).symm.trans (congrArg charts.map move.left),
    (charts.map_comp _ _).symm.trans (congrArg charts.map move.right)⟩
  map_id roof := Cocycle.Refinement.ext V (charts.map_id roof.apex)
  map_comp first next := Cocycle.Refinement.ext V (charts.map_comp first.value next.value)

variable (free : FreeOver charts)
  (liftMark : ∀ {base : B.Obj} (left : B.Hom base (charts.obj source)), V left → W (free.lift base source left))

def liftObject (roof : (Charts).Obj) : (Native).Obj :=
  ⟨free.obj roof.apex, free.lift roof.apex source roof.left, free.lift roof.apex target roof.right, liftMark roof.left roof.cover⟩

def liftTo {base : (Charts).Obj} {native : (Native).Obj}
    (move : (Charts).Hom base ((forget charts W V project).obj native)) :
    (Native).Hom (liftObject charts W V free liftMark base) native :=
  ⟨free.lift base.apex native.apex move.value,
    free.hom_ext ((free.coordinate_then _ _).trans ((congrArg (fun f => B.thenDo f (charts.map native.left))
      (free.coordinate_lift move.value)).trans (move.left.trans (free.coordinate_lift base.left).symm))),
    free.hom_ext ((free.coordinate_then _ _).trans ((congrArg (fun f => B.thenDo f (charts.map native.right))
      (free.coordinate_lift move.value)).trans (move.right.trans (free.coordinate_lift base.right).symm)))⟩

def baseUnit (roof : (Charts).Obj) :
    (Charts).Hom roof ((forget charts W V project).obj (liftObject charts W V free liftMark roof)) :=
  ⟨free.unit roof.apex, free.coordinate_lift roof.left, free.coordinate_lift roof.right⟩

def liftMove {before after : (Charts).Obj} (move : (Charts).Hom before after) :
    (Native).Hom (liftObject charts W V free liftMark before) (liftObject charts W V free liftMark after) :=
  liftTo charts W V project free liftMark ((Charts).thenDo move (baseUnit charts W V project free liftMark after))

theorem liftMove_coordinate {before after : (Charts).Obj} (move : (Charts).Hom before after) :
    free.coordinate (liftMove charts W V project free liftMark move).value =
      B.thenDo move.value (free.unit after.apex) :=
  free.coordinate_lift _

def lift : Functor (Charts) (Native) where
  obj := liftObject charts W V free liftMark
  map := liftMove charts W V project free liftMark
  map_id roof := by
    apply Cocycle.Refinement.ext W
    apply free.hom_ext
    rw [liftMove_coordinate]
    exact (B.id_then _).trans (free.coordinate_id roof.apex).symm
  map_comp {before mid after} first next := by
    apply Cocycle.Refinement.ext W
    apply free.hom_ext
    rw [liftMove_coordinate]
    change B.thenDo (B.thenDo first.value next.value) (free.unit after.apex) =
      free.coordinate (T.thenDo (liftMove charts W V project free liftMark first).value (liftMove charts W V project free liftMark next).value)
    rw (config := {transparency := .default}) [free.coordinate_then, liftMove_coordinate,
      B.assoc first.value (free.unit mid.apex)]
    change B.thenDo (B.thenDo first.value next.value) (free.unit after.apex) =
      B.thenDo first.value (free.coordinate (liftMove charts W V project free liftMark next).value)
    rw [liftMove_coordinate, B.assoc]
    rfl

def unit : Transformation (Nerve.identity (Charts)) ((lift charts W V project free liftMark).comp (forget charts W V project)) where
  component := baseUnit charts W V project free liftMark
  natural {before after} move := by
    apply Cocycle.Refinement.ext V
    change B.thenDo move.value (free.unit after.apex) =
      free.coordinate (liftMove charts W V project free liftMark move).value
    exact (liftMove_coordinate charts W V project free liftMark move).symm

def toNative (roof : (Native).Obj) :
    (Native).Hom (liftObject charts W V free liftMark ((forget charts W V project).obj roof)) roof :=
  liftTo charts W V project free liftMark ((Charts).id ((forget charts W V project).obj roof))

theorem toNative_coordinate (roof : (Native).Obj) :
    free.coordinate (toNative charts W V project free liftMark roof).value = B.id (charts.obj roof.apex) :=
  free.coordinate_lift _

def counit : Transformation ((forget charts W V project).comp (lift charts W V project free liftMark)) (Nerve.identity (Native)) where
  component := toNative charts W V project free liftMark
  natural {before after} move := by
    apply Cocycle.Refinement.ext W
    apply free.hom_ext
    let projected := (forget charts W V project).map move
    change free.coordinate (T.thenDo (liftMove charts W V project free liftMark projected).value
      (toNative charts W V project free liftMark after).value) =
      free.coordinate (T.thenDo (toNative charts W V project free liftMark before).value move.value)
    rw (config := {transparency := .default}) [free.coordinate_then, free.coordinate_then,
      liftMove_coordinate, toNative_coordinate, B.id_then,
      B.assoc (charts.map move.value) (free.unit (charts.obj after.apex))]
    change B.thenDo (charts.map move.value) (free.coordinate (toNative charts W V project free liftMark after).value) = _
    rw (config := {transparency := .default}) [toNative_coordinate, B.then_id]

def chartHomotopy :
    Nerve.SimplicialHomotopy (Nerve.identity (Charts)) ((lift charts W V project free liftMark).comp (forget charts W V project)) :=
  Nerve.transformationHomotopy (unit charts W V project free liftMark)

def nativeHomotopy :
    Nerve.SimplicialHomotopy ((forget charts W V project).comp (lift charts W V project free liftMark)) (Nerve.identity (Native)) :=
  Nerve.transformationHomotopy (counit charts W V project free liftMark)

/-- The projection and free lift of the ordinary cocycles extend to
both simplicial homotopies by the explicit natural transformations. -/
structure Comparison where
  project : Functor (Native) (Charts)
  lift : Functor (Charts) (Native)
  charts : Nerve.SimplicialHomotopy (Nerve.identity (Charts)) (lift.comp project)
  models : Nerve.SimplicialHomotopy (project.comp lift) (Nerve.identity (Native))

def comparison : Comparison charts W V (source := source) (target := target) :=
  ⟨forget charts W V project, lift charts W V project free liftMark,
    chartHomotopy charts W V project free liftMark, nativeHomotopy charts W V project free liftMark⟩

end NatCubical.Glue.Sections.SignatureRelativeChartCocycleEquivalence

namespace NatCubical.Glue.Sections.SignatureVaryingMixedCocycles

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open PrefixLimits.CoverModels.RoofLocalization (Functor)
open PrefixLimits.CoverModels.RoofNerves
open PrefixLimits.CoverModels.OperationalHypercovers (Cocycle)
open PrefixLimits.CoverModels.BrownDenominators (UniformLeg)
open LedgerIteration
open DeclarativeRaw.Named (Names)
open SignatureKaposiKovacsSyntax (Scope)
open SignatureMixedParametricInitiality (Frame Seeds freeMap freeMap_unique freeSeparated)
open SignatureMixedFramePullbacks (ChartCover)
open SignatureVaryingMixedModels (Model Hom category freeAt forget lift lift_unique)
open SignatureVaryingMixedCovers (Cover freeOver)
open SignatureRelativeChartCocycles (FreeLeftCovers)

universe u m

noncomputable section

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}

set_option hygiene false in
local notation "Stage" => AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq

variable {original terminal : Stage} (chain : AdaptiveSequential.Chain original terminal)
  {finish : Scope.{u}} (seeds : Seeds original finish) (start : Frame finish)

set_option hygiene false in
local notation "Native" => category chain seeds
set_option hygiene false in
local notation "Charts" => Frame.category finish
set_option hygiene false in
local notation "MixedCover" => fun arrow => Cover (chain := chain) (seeds := seeds) arrow
set_option hygiene false in
local notation "ModelChart" => forget chain seeds
set_option hygiene false in
local notation "Source" => freeAt chain seeds start

/-- The strict lift between two free models uses precisely the functorial
extension of the seed map along the chosen chart arrow. -/
theorem lift_free_exact {apex : Frame finish} (chart : Frame.Arrow apex start) :
    lift chain seeds (Source) chart = (SignatureVaryingMixedModels.free chain seeds).map chart :=
  (lift_unique chain seeds (Source) chart ((SignatureVaryingMixedModels.free chain seeds).map chart) rfl).symm

theorem project_cover {apex : Model chain seeds} (arrow : Hom chain seeds apex (Source)) (covered : Cover arrow) :
    ChartCover arrow.chart :=
  covered.chart

/-- An unrestricted lift to the full native chart cocycle category
tests all marked chart maps into the selected free source. -/
def LiftsChartCovers : Prop :=
  ∀ {apex : Frame finish} (chart : Frame.Arrow apex start), ChartCover chart →
    Cover (lift chain seeds (Source) chart)

/-- Chart surjectivity is inherited automatically. The additional
conditions are exactly the uniform carrier lifts and surjectivity on the
original ordinary row witnesses of the actual free map. -/
theorem liftsChartCovers_iff :
    LiftsChartCovers chain seeds start ↔
      ∀ {apex : Frame finish} (chart : Frame.Arrow apex start), ChartCover chart →
        Nonempty (UniformLeg (freeMap chain seeds chart).1 Cofibrations.original) ∧
          ∀ op, Function.Surjective ((freeMap chain seeds chart).2.row (op := op)) := by
  constructor
  · intro valid apex chart covered
    have actual := valid chart covered
    rw [lift_free_exact] at actual
    exact ⟨actual.uniform, actual.rows⟩
  · intro valid apex chart covered
    obtain ⟨uniform, rows⟩ := valid chart covered
    rw [lift_free_exact]
    exact ⟨covered, uniform, rows⟩

variable (target : Model chain seeds)

set_option hygiene false in
local notation "Comparison" => SignatureRelativeChartCocycleEquivalence.Comparison (ModelChart)
  (source := Source) (target := target)

/-- Compare the nerves of all simultaneous mixed covers and all
degreewise-surjective chart covers at the same fixed two objects. -/
def compareFull (covers : LiftsChartCovers chain seeds start) :
    (Comparison) (MixedCover) (ChartCover (finish := finish)) :=
  SignatureRelativeChartCocycleEquivalence.comparison (ModelChart) (MixedCover) (ChartCover (finish := finish))
    (project_cover chain seeds start) (freeOver chain seeds) (fun left marked => covers left marked)

/-- A chart cover may carry the actual additional row certificate
by virtue of its free extension. -/
def FreeChartCover {first next : Frame finish} (arrow : Frame.Arrow first next) : Prop :=
  Cover ((SignatureVaryingMixedModels.free chain seeds).map arrow)

theorem freeChart_cover {first next : Frame finish} {arrow : Frame.Arrow first next}
    (covered : FreeChartCover chain seeds arrow) : ChartCover arrow :=
  covered.chart

private theorem lift_freeCover {apex : Frame finish} (chart : Frame.Arrow apex start)
    (covered : FreeChartCover chain seeds chart) : Cover (lift chain seeds (Source) chart) := by
  rw [lift_free_exact]
  exact covered

private theorem project_freeCover
    (lifts : FreeLeftCovers (ModelChart) (MixedCover) (freeOver chain seeds) (Source))
    {apex : Model chain seeds} (arrow : Hom chain seeds apex (Source)) (covered : Cover arrow) :
    FreeChartCover chain seeds arrow.chart := by
  have selected : Cover (lift chain seeds (Source) arrow.chart) := lifts arrow covered
  rw (config := {transparency := .default}) [lift_free_exact chain seeds start arrow.chart] at selected
  exact selected

/-- With the actual chart marks supplied by free covers, the existing
left replacement law replays already marked mixed maps. Its chart
roofs use maps with a marked free extension. -/
def compareFreeCovers
    (lifts : FreeLeftCovers (ModelChart) (MixedCover) (freeOver chain seeds) (Source)) :
    (Comparison) (MixedCover) (FreeChartCover chain seeds) :=
  SignatureRelativeChartCocycleEquivalence.comparison (ModelChart) (MixedCover) (FreeChartCover chain seeds)
    (project_freeCover chain seeds start lifts) (freeOver chain seeds) (lift_freeCover chain seeds start)

def CompatibleCover {first next : Model chain seeds} (arrow : Hom chain seeds first next) : Prop :=
  Cover arrow ∧ FreeChartCover chain seeds arrow.chart

/-- On the two compatible marked subcategories the comparison is
unconditional. Both the original mixed map and its free chart lift
carry the actual row and uniform cube cover evidence. -/
def compareCompatible :
    (Comparison) (CompatibleCover chain seeds) (FreeChartCover chain seeds) :=
  SignatureRelativeChartCocycleEquivalence.comparison (ModelChart) (CompatibleCover chain seeds) (FreeChartCover chain seeds)
    (fun _ covered => covered.2) (freeOver chain seeds) (fun left covered => ⟨lift_freeCover chain seeds start left covered, covered⟩)

section ConstantSeeds

variable {X : Diagram.{m,m,m} J} (rows : original.Rows X) (separated : RowImage.Separated rows)

/-- The same separated seed can be used at every native chart while
varying the parameter context and its morphisms. -/
def constantSeeds (finish : Scope.{u}) : Seeds original finish where
  carrier _ := X
  rows _ := rows
  map _ := RowImage.Strict.id rows
  identity _ := rfl
  compose _ _ := RowImage.Strict.ext separated rfl

theorem constant_freeMap {first next : Frame finish} (arrow : Frame.Arrow first next) :
    freeMap chain (constantSeeds rows separated finish) arrow = RowImage.Strict.id (chain.freeStrictRows rows) := by
  refine (freeMap_unique chain (constantSeeds rows separated finish) arrow (RowImage.Strict.id (chain.freeStrictRows rows)) ?_).symm
  exact RowImage.Strict.ext
    (chain.reduct_separated _ (freeSeparated chain (constantSeeds rows separated finish) next)) rfl

/-- Constant seeds give a concrete full comparison. The free row map
of every chart change is literally the identity on the same free rows. -/
theorem constant_liftsChartCovers :
    LiftsChartCovers chain (constantSeeds rows separated finish) start := by
  apply (liftsChartCovers_iff chain (constantSeeds rows separated finish) start).mpr
  intro apex chart _
  rw [constant_freeMap chain rows separated chart]
  exact ⟨⟨UniformLeg.identity _ Cofibrations.original⟩, fun _ witness => ⟨witness, rfl⟩⟩

end ConstantSeeds

end

end NatCubical.Glue.Sections.SignatureVaryingMixedCocycles
