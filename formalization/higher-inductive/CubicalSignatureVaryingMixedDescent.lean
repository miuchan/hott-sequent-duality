import CubicalSignatureVaryingMixedCovers

namespace NatCubical.Glue.Sections.SignatureVaryingMixedDescent

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction LedgerIteration ScheduledTarget
open PrefixLimits.CoverModels.BrownDenominators (UniformFillers)
open DeclarativeRaw.Named (Names)
open SignatureKaposiKovacsSyntax (Scope)
open SignatureMixedParametricInitiality (Frame Seeds)
open SignatureMixedFramePullbacks (descendArrow descendArrow_reads descent_test)
open SignatureMemberChartDescent (DegreewiseSurjective ConstantOnFibers descendMap descendMap_reads precompose_injective)
open SignatureVaryingMixedModels (Model Hom category)
open SignatureVaryingMixedPullbacks (toLeft toRight commutes)
open SignatureVaryingMixedCovers (Cover)

universe u m

noncomputable section

section Diagrams

variable {J : SortCategory.{m,m}} {Y X Z : Diagram.{m,m,m} J} (cover : DiagramMap Y X)
  (onto : ∀ sort, DegreewiseSurjective (cover.component sort)) (localMap : DiagramMap Y Z)
  (common : ∀ sort, ConstantOnFibers (cover.component sort) (localMap.component sort))

private def descendedComponent (sort : J.Obj) : Map (X.carrier sort) (Z.carrier sort) :=
  descendMap (cover.component sort) (onto sort) (localMap.component sort) (common sort)

private theorem component_reads (sort : J.Obj) :
    (cover.component sort).thenMap (descendedComponent cover onto localMap common sort) = localMap.component sort :=
  descendMap_reads (cover.component sort) (onto sort) (localMap.component sort) (common sort)

/-- The component descents are compatible with every structural sort
    arrow, as may be checked on the original covered carrier cubes. -/
def descendDiagram : DiagramMap X Z where
  component := descendedComponent cover onto localMap common
  commutes {a b degree} arrow point := by
    obtain ⟨lifted, selected⟩ := onto a degree point
    let first := descendedComponent cover onto localMap common a
    let last := descendedComponent cover onto localMap common b
    have readsFirst := congrArg (fun name => name.apply lifted) (component_reads cover onto localMap common a)
    have readsLast := congrArg (fun name => name.apply ((Y.arrow arrow).apply lifted))
      (component_reads cover onto localMap common b)
    have moved := (cover.commutes arrow lifted).symm.trans (congrArg (X.arrow arrow).apply selected)
    calc
      _ = (Z.arrow arrow).apply ((localMap.component a).apply lifted) :=
        congrArg (Z.arrow arrow).apply ((congrArg first.apply selected).symm.trans readsFirst)
      _ = (localMap.component b).apply ((Y.arrow arrow).apply lifted) := localMap.commutes arrow lifted
      _ = _ := readsLast.symm.trans (congrArg last.apply moved)

theorem descendDiagram_reads : composeMap cover (descendDiagram cover onto localMap common) = localMap :=
  DiagramMap.ext_components fun sort _ point => congrArg (fun name => name.apply point) (component_reads cover onto localMap common sort)

include onto in
theorem diagram_cancel {first last : DiagramMap X Z} (same : composeMap cover first = composeMap cover last) : first = last := by
  apply DiagramMap.ext_components
  intro sort degree point
  have components := congrArg (fun diagram => diagram.component sort) same
  exact congrArg (fun name => name.apply point) (precompose_injective (cover.component sort) (onto sort) components)

end Diagrams

section Mixed

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}

set_option hygiene false in
local notation "Stage" => AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq

variable {original terminal : Stage} {chain : AdaptiveSequential.Chain original terminal}
  {finish : Scope.{u}} {seeds : Seeds original finish} {source base target : Model chain seeds}
  (cover : Hom chain seeds source base) (covered : Cover cover) (localMap : Hom chain seeds source target)

include covered in
theorem carrier_cover (sort : J.Obj) : DegreewiseSurjective (cover.rows.1.component sort) := by
  intro degree point
  obtain ⟨uniform⟩ := covered.uniform
  let fibres := (uniform sort).contractedFibres
  exact ⟨fibres.centre.apply point, fibres.sectionAt point⟩

/-- Actual equality on the two projections from the mixed Čech
    pullback, including both its native and ordinary components. -/
def Matches : Prop := Hom.thenMap (toLeft cover cover) localMap = Hom.thenMap (toRight cover cover) localMap

variable (matched : Matches cover localMap)

include matched in
theorem charts_match : Frame.thenMap (SignatureMixedFramePullbacks.leftArrow cover.chart cover.chart) localMap.chart =
    Frame.thenMap (SignatureMixedFramePullbacks.rightArrow cover.chart cover.chart) localMap.chart :=
  congrArg Hom.chart matched

include matched in
theorem carriers_match (sort : J.Obj) : ConstantOnFibers (cover.rows.1.component sort) (localMap.rows.1.component sort) := by
  intro degree first last same
  let point : ((SignatureVaryingMixedPullbacks.model cover cover).carrier.carrier sort).At degree :=
    ⟨⟨first, last⟩, same.symm⟩
  exact congrArg (fun arrow => (arrow.rows.1.component sort).apply point) matched

def globalChart : Frame.Arrow base.frame target.frame :=
  descendArrow cover.chart covered.chart localMap.chart
    ((descent_test cover.chart localMap.chart).mp (charts_match cover localMap matched))

theorem globalChart_reads : Frame.thenMap cover.chart (globalChart cover covered localMap matched) = localMap.chart :=
  descendArrow_reads cover.chart covered.chart localMap.chart
    ((descent_test cover.chart localMap.chart).mp (charts_match cover localMap matched))

def globalCarrier : DiagramMap base.carrier target.carrier :=
  descendDiagram cover.rows.1 (carrier_cover cover covered) localMap.rows.1 (carriers_match cover localMap matched)

theorem globalCarrier_reads : composeMap cover.rows.1 (globalCarrier cover covered localMap matched) = localMap.rows.1 :=
  descendDiagram_reads _ _ _ _

private def liftRow {op} (row : base.rows.Row op) : source.rows.Row op := Classical.choose (covered.rows op row)

private theorem liftRow_reads {op} (row : base.rows.Row op) : cover.rows.2.row (liftRow cover covered row) = row :=
  Classical.choose_spec (covered.rows op row)

/-- Lift each actual base row using row coverage, then read its image
    under the original local map. Inputs and outputs descend with it. -/
def globalRows : RowImage.Strict base.rows target.rows :=
  ⟨globalCarrier cover covered localMap matched, {
    row row := localMap.rows.2.row (liftRow cover covered row)
    input row slot := by
      refine (localMap.rows.2.input (liftRow cover covered row) slot).trans ?_
      have read := congrArg (fun map => (map.component _).apply (source.rows.input (liftRow cover covered row) slot))
        (globalCarrier_reads cover covered localMap matched)
      exact read.symm.trans (congrArg (fun cube => ((globalCarrier cover covered localMap matched).component _).apply cube)
        ((cover.rows.2.input (liftRow cover covered row) slot).symm.trans
          (congrArg (fun entry => base.rows.input entry slot) (liftRow_reads cover covered row))))
    output row := by
      refine (localMap.rows.2.output (liftRow cover covered row)).trans ?_
      have read := congrArg (fun map => (map.component _).apply (source.rows.output (liftRow cover covered row)))
        (globalCarrier_reads cover covered localMap matched)
      exact read.symm.trans (congrArg (fun cube => ((globalCarrier cover covered localMap matched).component _).apply cube)
        ((cover.rows.2.output (liftRow cover covered row)).symm.trans
          (congrArg (fun entry => base.rows.output entry) (liftRow_reads cover covered row)))) }⟩

theorem globalRows_reads : cover.rows.thenMap (globalRows cover covered localMap matched) = localMap.rows :=
  RowImage.Strict.ext target.separated (globalCarrier_reads cover covered localMap matched)

include covered in
theorem cancel_cover {first last : Hom chain seeds base target}
    (same : Hom.thenMap cover first = Hom.thenMap cover last) : first = last :=
  Hom.ext (Frame.Arrow.ext (precompose_injective cover.chart.map covered.chart (congrArg (fun arrow => arrow.chart.map) same)))
    (RowImage.Strict.ext target.separated (diagram_cancel cover.rows.1 (carrier_cover cover covered)
      (congrArg (fun arrow => arrow.rows.1) same)))

include covered in
/-- The simultaneous cover condition reflects across a covered first
    leg. For ordinary carriers, the chosen fibre centre retracts the
    lifting problem for the second arrow from the composite problem. -/
theorem cover_of_composite (other : Hom chain seeds base target) (composite : Cover (Hom.thenMap cover other)) : Cover other := by
  constructor
  · intro degree point
    obtain ⟨lifted, exactPoint⟩ := composite.chart degree point
    exact ⟨cover.chart.map.apply lifted, exactPoint⟩
  · obtain ⟨fromSource⟩ := covered.uniform
    obtain ⟨fromComposite⟩ := composite.uniform
    refine ⟨fun sort => ?_⟩
    let fibres := (fromSource sort).contractedFibres
    let retract : UniformFillers.ArrowRetract (other.rows.1.component sort)
        ((Hom.thenMap cover other).rows.1.component sort) := {
      intoDomain := fibres.centre
      backDomain := cover.rows.1.component sort
      intoBase := Map.identityMap _
      backBase := Map.identityMap _
      intoSquare point := congrArg (other.rows.1.component sort).apply (fibres.sectionAt point)
      backSquare _ := rfl
      domainCancel := fibres.sectionAt
      baseCancel _ := rfl }
    exact UniformFillers.retract retract (fromComposite sort)
  · intro op row
    obtain ⟨lifted, exactRow⟩ := composite.rows op row
    exact ⟨cover.rows.2.row lifted, exactRow⟩

/-- Matching alone descends the chart and row witnesses. These actual
    descended maps must still make the seed square of a mixed arrow. -/
def SeedSquare : Prop :=
  base.unit.thenMap (chain.restrictStrict (globalRows cover covered localMap matched)) =
    (seeds.map (globalChart cover covered localMap matched)).thenMap target.unit

variable (compatible : SeedSquare cover covered localMap matched)

def global : Hom chain seeds base target :=
  ⟨globalChart cover covered localMap matched, globalRows cover covered localMap matched, compatible⟩

theorem global_reads : Hom.thenMap cover (global cover covered localMap matched compatible) = localMap :=
  Hom.ext (globalChart_reads cover covered localMap matched) (globalRows_reads cover covered localMap matched)

theorem global_unique (other : Hom chain seeds base target) (reads : Hom.thenMap cover other = localMap) :
    other = global cover covered localMap matched compatible :=
  cancel_cover cover covered (reads.trans (global_reads cover covered localMap matched compatible).symm)

theorem global_cover_iff : Cover (global cover covered localMap matched compatible) ↔ Cover localMap := by
  have reads := global_reads cover covered localMap matched compatible
  constructor
  · intro proof
    exact reads ▸ Cover.thenMap covered proof
  · intro proof
    exact cover_of_composite cover covered _ (reads.symm ▸ proof)

/-- Exact obstruction: once the original Čech pair agrees, the seed
    square of the two actual descents is necessary and sufficient. -/
theorem descent_iff_seed : (∃ arrow : Hom chain seeds base target, Hom.thenMap cover arrow = localMap) ↔
    SeedSquare cover covered localMap matched := by
  constructor
  · rintro ⟨arrow, read⟩
    have chart : arrow.chart = globalChart cover covered localMap matched :=
      Frame.Arrow.ext (precompose_injective cover.chart.map covered.chart
        ((congrArg (fun move => move.chart.map) read).trans
          (congrArg Frame.Arrow.map (globalChart_reads cover covered localMap matched)).symm))
    have rows : arrow.rows = globalRows cover covered localMap matched :=
      RowImage.Strict.ext target.separated (diagram_cancel cover.rows.1 (carrier_cover cover covered)
        ((congrArg (fun move => move.rows.1) read).trans (globalCarrier_reads cover covered localMap matched).symm))
    unfold SeedSquare
    rw [← chart, ← rows]
    exact arrow.over
  · intro accepted
    exact ⟨global cover covered localMap matched accepted, global_reads cover covered localMap matched accepted⟩

omit compatible in
/-- If the ordinary seed map at the given chart cover is degreewise
    onto, its actual carrier maps reflect the descended seed square. -/
theorem seedSquare_of_surjective
    (seedOnto : ∀ sort, DegreewiseSurjective ((seeds.map cover.chart).1.component sort)) :
    SeedSquare cover covered localMap matched := by
  let descChart := globalChart cover covered localMap matched
  let descRows := globalCarrier cover covered localMap matched
  let seedCover := (seeds.map cover.chart).1
  have coverSquare := congrArg Sigma.fst cover.over
  have localSquare := congrArg Sigma.fst localMap.over
  have chartReads := congrArg (fun arrow => (seeds.map arrow).1) (globalChart_reads cover covered localMap matched)
  have seedsRead : composeMap seedCover (seeds.map descChart).1 = (seeds.map localMap.chart).1 :=
    (congrArg Sigma.fst (seeds.compose cover.chart descChart)).symm.trans chartReads
  apply RowImage.Strict.ext (chain.reduct_separated _ target.separated)
  change composeMap base.unit.1 descRows = composeMap (seeds.map descChart).1 target.unit.1
  apply diagram_cancel seedCover seedOnto
  calc
    _ = composeMap (composeMap seedCover base.unit.1) descRows := rfl
    _ = composeMap (composeMap source.unit.1 cover.rows.1) descRows :=
      congrArg (fun map => composeMap map descRows) coverSquare.symm
    _ = composeMap source.unit.1 localMap.rows.1 :=
      congrArg (composeMap source.unit.1) (globalCarrier_reads cover covered localMap matched)
    _ = composeMap (seeds.map localMap.chart).1 target.unit.1 := localSquare
    _ = _ := congrArg (fun map => composeMap map target.unit.1) seedsRead.symm

include covered matched in
theorem descend_from_cech
    (seedOnto : ∀ sort, DegreewiseSurjective ((seeds.map cover.chart).1.component sort)) :
    ∃ arrow : Hom chain seeds base target, Hom.thenMap cover arrow = localMap ∧
      ∀ other : Hom chain seeds base target, Hom.thenMap cover other = localMap → other = arrow :=
  let verified := seedSquare_of_surjective cover covered localMap matched seedOnto
  ⟨global cover covered localMap matched verified, global_reads cover covered localMap matched verified,
    fun other read => global_unique cover covered localMap matched verified other read⟩

section Sections

variable (projection : Hom chain seeds target base)

/-- Descending a local section along the actual mixed Čech pair
    preserves its section equation, including the true row functions. -/
theorem global_is_section (someSection : Hom.thenMap localMap projection = cover) :
    Hom.thenMap (global cover covered localMap matched compatible) projection = Hom.id base := by
  apply cancel_cover cover covered
  exact ((category chain seeds).assoc cover (global cover covered localMap matched compatible) projection).symm.trans
    ((congrArg (fun move => Hom.thenMap move projection) (global_reads cover covered localMap matched compatible)).trans
      (someSection.trans ((category chain seeds).then_id cover).symm))

end Sections

omit covered matched compatible in
theorem matches_of_descends (arrow : Hom chain seeds base target) (reads : Hom.thenMap cover arrow = localMap) : Matches cover localMap := by
  unfold Matches
  rw [← reads]
  exact ((category chain seeds).assoc (toLeft cover cover) cover arrow).symm.trans
    ((congrArg (fun selected => Hom.thenMap selected arrow) (commutes cover cover)).trans
      ((category chain seeds).assoc (toRight cover cover) cover arrow))

include compatible in
/-- Under any change of mixed base, the original descended map
    agrees with descent reconstructed on the actual pulled cover. -/
theorem global_pullback {probe : Model chain seeds} (change : Hom chain seeds probe base) :
    let pulled := toLeft change cover
    let restricted := Hom.thenMap (toRight change cover) localMap
    let covers := Cover.pullback (one := change) covered
    ∃ atProbe : Matches pulled restricted, ∃ seed : SeedSquare pulled covers restricted atProbe,
      global pulled covers restricted atProbe seed = Hom.thenMap change (global cover covered localMap matched compatible) := by
  intro pulled restricted covers
  let original := global cover covered localMap matched compatible
  let candidate := Hom.thenMap change original
  have reads : Hom.thenMap pulled candidate = restricted :=
    ((category chain seeds).assoc pulled change original).symm.trans
      ((congrArg (fun map => Hom.thenMap map original) (commutes change cover)).trans
        (((category chain seeds).assoc (toRight change cover) cover original).trans
          (congrArg (Hom.thenMap (toRight change cover)) (global_reads cover covered localMap matched compatible))))
  let matched := matches_of_descends pulled restricted candidate reads
  let seed := (descent_iff_seed pulled covers restricted matched).mp ⟨candidate, reads⟩
  exact ⟨matched, seed, (global_unique pulled covers restricted matched seed candidate reads).symm⟩

end Mixed

end
end NatCubical.Glue.Sections.SignatureVaryingMixedDescent
