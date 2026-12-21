import CubicalSignatureVaryingMixedPullbacks
import CubicalSignatureBrownDenominatorComparison
import CubicalSignatureRelativeChartCocycles

namespace NatCubical.Glue.Sections.SignatureVaryingMixedCovers

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open PrefixLimits.CoverModels.BrownDenominators (UniformLeg UniformFillers)
open PrefixLimits.CoverModels.OperationalHypercovers (Pullback HypercoverSystem)
open PrefixLimits.CoverModels.RoofLocalization (Inverse)
open LedgerIteration
open DeclarativeRaw.Named (Names)
open SignatureKaposiKovacsSyntax (Scope)
open SignatureMemberChartDescent (DegreewiseSurjective)
open SignatureMixedParametricInitiality (Frame Seeds)
open SignatureVaryingMixedModels (Model Hom category freeAt forget lift lift_unique Under)
open SignatureVaryingMixedPullbacks (chosen toLeft)
open SignatureRelativeChartCocycles (FreeOver FreeLeftCovers contract_with_covers)

universe u m

noncomputable section

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}

set_option hygiene false in
local notation "Stage" => AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq

variable {original terminal : Stage} {chain : AdaptiveSequential.Chain original terminal}
  {finish : Scope.{u}} {seeds : Seeds original finish} {first middle last : Model chain seeds}

/-- A marked map covers the native chart and the actual admitted row witnesses, and carries
    uniform cubical lifts on its ordinary carriers. -/
structure Cover (arrow : Hom chain seeds first last) : Prop where
  chart : DegreewiseSurjective arrow.chart.map
  uniform : Nonempty (UniformLeg arrow.rows.1 Cofibrations.original)
  rows : ∀ op, Function.Surjective (arrow.rows.2.row (op := op))

namespace Cover

theorem identity (source : Model chain seeds) : Cover (Hom.id source) :=
  ⟨fun _ value => ⟨value, rfl⟩, ⟨UniformLeg.identity source.carrier Cofibrations.original⟩, fun _ row => ⟨row, rfl⟩⟩

theorem thenMap {one : Hom chain seeds first middle} {two : Hom chain seeds middle last}
    (p : Cover one) (q : Cover two) : Cover (Hom.thenMap one two) := by
  obtain ⟨uniformP⟩ := p.uniform
  obtain ⟨uniformQ⟩ := q.uniform
  exact ⟨fun degree => (q.chart degree).comp (p.chart degree), ⟨UniformLeg.compose one.rows.1 uniformP uniformQ⟩,
    fun op => (q.rows op).comp (p.rows op)⟩

include chain seeds in
theorem ofInverse {arrow : Hom chain seeds first last} (inverse : Inverse (E := category chain seeds) arrow) : Cover arrow := by
  constructor
  · intro degree cube
    exact ⟨inverse.inv.chart.map.apply cube, congrArg (fun move : Hom chain seeds last last => move.chart.map.apply cube) inverse.inv_forward⟩
  · refine ⟨fun sort => ?_⟩
    let retract : UniformFillers.ArrowRetract (arrow.rows.1.component sort) (Map.identityMap (last.carrier.carrier sort)) := {
      intoDomain := arrow.rows.1.component sort
      backDomain := inverse.inv.rows.1.component sort
      intoBase := Map.identityMap _
      backBase := Map.identityMap _
      intoSquare _ := rfl
      backSquare cube := congrArg (fun move : Hom chain seeds last last => (move.rows.1.component sort).apply cube) inverse.inv_forward
      domainCancel cube := congrArg (fun move : Hom chain seeds first first => (move.rows.1.component sort).apply cube) inverse.forward_inv
      baseCancel _ := rfl }
    exact UniformFillers.retract retract (UniformFillers.identity _ Cofibrations.original)
  · intro op row
    exact ⟨inverse.inv.rows.2.row row, congrArg (fun move : Hom chain seeds last last => move.rows.2.row row) inverse.inv_forward⟩

theorem pullback {one : Hom chain seeds first last} {two : Hom chain seeds middle last}
    (cover : Cover two) : Cover (toLeft one two) := by
  obtain ⟨uniform⟩ := cover.uniform
  refine ⟨SignatureMixedFramePullbacks.left_cover one.chart two.chart cover.chart,
    ⟨UniformLeg.pullback two.rows.1 uniform one.rows.1⟩, ?_⟩
  intro op leftRow
  obtain ⟨rightRow, hits⟩ := cover.rows op (one.rows.2.row leftRow)
  exact ⟨⟨leftRow, rightRow, fun slot => (one.rows.2.input leftRow slot).symm.trans
    ((congrArg (fun row => last.rows.input row slot) hits).symm.trans (two.rows.2.input rightRow slot))⟩, rfl⟩

end Cover

/-- Actual mixed pullbacks give a hypercover system for the simultaneous native and row class. -/
def hypercovers (chain : AdaptiveSequential.Chain original terminal) (seeds : Seeds original finish) :
    HypercoverSystem (D := category chain seeds) (fun arrow => Cover arrow) where
  identities := Cover.identity
  composition := Cover.thenMap
  isomorphisms data := data.elim Cover.ofInverse
  baseChange first last covered := ⟨chosen first last, Cover.pullback covered⟩

variable (chain seeds) (start : Frame finish)

def freeOver : FreeOver (forget chain seeds) where
  obj := freeAt chain seeds
  unit := Frame.id
  unitInverse frame := ⟨Frame.id frame, (Frame.category finish).id_then _, (Frame.category finish).id_then _⟩
  lift _ target arrow := lift chain seeds target arrow
  lift_chart _ _ arrow := (Frame.category finish).id_then arrow
  lift_unique _ target arrow other comparison :=
    lift_unique chain seeds target arrow other (((Frame.category finish).id_then other.chart).symm.trans comparison)

/-- Over a prescribed native chart arrow, the total cocycle contraction applies when the
    simultaneous cover condition is preserved by the free left replacement. -/
def overChartContraction (target : Model chain seeds) (arrow : Frame.Arrow start target.frame)
    (lifts : FreeLeftCovers (forget chain seeds) (fun move => Cover move) (freeOver chain seeds) (freeAt chain seeds start)) :=
  contract_with_covers (freeOver chain seeds) start lifts arrow (hypercovers chain seeds)

private def underPullback {left right common : Under chain seeds start} (first : Under.Arrow left common)
    (last : Under.Arrow right common) :
    Pullback (D := Under.category (chain := chain) (seeds := seeds) start) first last := by
  let paired := chosen first.model last.model
  let charts := SignatureMixedFramePullbacks.chosenPullback first.model.chart last.model.chart
  have inSquare := first.chart.trans last.chart.symm
  let incoming := charts.lift left.incoming right.incoming inSquare
  let apex : Under chain seeds start := ⟨paired.apex, incoming⟩
  let toLeft : Under.Arrow apex left := ⟨paired.left, charts.lift_left left.incoming right.incoming inSquare⟩
  let toRight : Under.Arrow apex right := ⟨paired.right, charts.lift_right left.incoming right.incoming inSquare⟩
  let lift {source : Under chain seeds start} (f : Under.Arrow source left) (g : Under.Arrow source right)
      (same : (Under.category (chain := chain) (seeds := seeds) start).thenDo f first =
        (Under.category (chain := chain) (seeds := seeds) start).thenDo g last) : Under.Arrow source apex := by
    let agrees := congrArg Under.Arrow.model same
    let lifted := paired.lift f.model g.model agrees
    refine ⟨lifted, ?_⟩
    have leftDone : Frame.thenMap lifted.chart charts.left = f.model.chart :=
      congrArg Hom.chart (paired.lift_left f.model g.model agrees)
    have rightDone : Frame.thenMap lifted.chart charts.right = g.model.chart :=
      congrArg Hom.chart (paired.lift_right f.model g.model agrees)
    exact charts.unique left.incoming right.incoming inSquare (Frame.thenMap source.incoming lifted.chart)
      (((Frame.category finish).assoc source.incoming lifted.chart charts.left).trans
        ((congrArg (Frame.thenMap source.incoming) leftDone).trans f.chart))
      (((Frame.category finish).assoc source.incoming lifted.chart charts.right).trans
        ((congrArg (Frame.thenMap source.incoming) rightDone).trans g.chart))
  refine ⟨apex, toLeft, toRight, Under.Arrow.ext paired.square, lift, ?_, ?_, ?_⟩
  · intro source f g same
    exact Under.Arrow.ext (paired.lift_left f.model g.model (congrArg Under.Arrow.model same))
  · intro source f g same
    exact Under.Arrow.ext (paired.lift_right f.model g.model (congrArg Under.Arrow.model same))
  · intro source f g same candidate asLeft asRight
    exact Under.Arrow.ext (paired.unique f.model g.model (congrArg Under.Arrow.model same) candidate.model
      (congrArg Under.Arrow.model asLeft) (congrArg Under.Arrow.model asRight))

def underHypercovers : HypercoverSystem (D := Under.category (chain := chain) (seeds := seeds) start)
    (fun arrow => Cover arrow.model) where
  identities source := Cover.identity source.model
  composition first last := Cover.thenMap first last
  isomorphisms maybe := maybe.elim fun inverse =>
    Cover.ofInverse ⟨inverse.inv.model, congrArg Under.Arrow.model inverse.forward_inv,
      congrArg Under.Arrow.model inverse.inv_forward⟩
  baseChange first last cover := ⟨underPullback chain seeds start first last, Cover.pullback cover⟩

/-- Contract the actual mixed cocycle nerve under the given incoming seed chart, using the
    simultaneous native and ordinary cover class on its underlying maps. -/
def underContraction (target : Under chain seeds start) :=
  Under.cocycleContraction (fun arrow => Cover arrow.model)
    ((underHypercovers chain seeds start).identities (Under.free start)) target

end
end NatCubical.Glue.Sections.SignatureVaryingMixedCovers
