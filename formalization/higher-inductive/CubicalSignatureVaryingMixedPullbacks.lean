import CubicalSignatureVaryingMixedModels
import CubicalSignatureMixedFramePullbacks
import CubicalSignatureConsequentPullbacks

namespace NatCubical.Glue.Sections.SignatureVaryingMixedPullbacks

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open LedgerIteration ScheduledTarget
open PrefixLimits.CoverModels.OperationalHypercovers (Pullback)
open DeclarativeRaw.Named (Names)
open SignatureKaposiKovacsSyntax (Scope)
open SignatureMixedParametricInitiality (Frame Seeds)
open SignatureVaryingMixedModels (Model Hom category)

universe m u

noncomputable section

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}

set_option hygiene false in
local notation "Stage" => AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq

variable {original terminal : Stage} {chain : AdaptiveSequential.Chain original terminal}
  {finish : Scope.{u}} {seeds : Seeds original finish}
  {left right common : Model chain seeds} (first : Hom chain seeds left common) (last : Hom chain seeds right common)

set_option hygiene false in
local notation "Frames" => SignatureMixedFramePullbacks.chosenPullback first.chart last.chart
set_option hygiene false in
local notation "Carrier" => DiagramPullback.diagram first.rows.1 last.rows.1
set_option hygiene false in
local notation "Rows" => DemandInterpretation.Pullback.records first.rows.2 last.rows.2 common.full.1.functional
set_option hygiene false in
local notation "ToLeft" => DiagramPullback.left first.rows.1 last.rows.1
set_option hygiene false in
local notation "ToRight" => DiagramPullback.right first.rows.1 last.rows.1

private theorem separated : RowImage.Separated (Rows) := by
  intro op one two same
  have firstRow : one.left = two.left := left.separated _ _ (fun slot => congrArg (fun tuple => tuple.val.1) (same slot))
  have lastRow : one.right = two.right := right.separated _ _ (fun slot => congrArg (fun tuple => tuple.val.2) (same slot))
  cases one
  cases two
  cases firstRow
  cases lastRow
  rfl

private theorem projections_detect {X : Diagram.{m,m,m} J} {a b : DiagramMap X (Carrier)}
    (left : composeMap a (ToLeft) = composeMap b (ToLeft)) (right : composeMap a (ToRight) = composeMap b (ToRight)) : a = b :=
  DiagramMap.ext_components fun i _ point => Subtype.ext (Prod.ext
    (congrArg (fun map => (map.component i).apply point) left)
    (congrArg (fun map => (map.component i).apply point) right))

set_option hygiene false in
local notation "LeftSeed" => (seeds.map (Frames).left).thenMap left.unit
set_option hygiene false in
local notation "RightSeed" => (seeds.map (Frames).right).thenMap right.unit

private theorem seed_square : composeMap (LeftSeed).1 first.rows.1 = composeMap (RightSeed).1 last.rows.1 := by
  have paired := congrArg (fun arrow => (seeds.map arrow).1) (Frames).square
  change (seeds.map (Frame.thenMap (Frames).left first.chart)).1 = (seeds.map (Frame.thenMap (Frames).right last.chart)).1 at paired
  have maps := (congrArg Sigma.fst (seeds.compose (Frames).left first.chart)).symm.trans
    (paired.trans (congrArg Sigma.fst (seeds.compose (Frames).right last.chart)))
  have firstAt := congrArg Sigma.fst first.over
  have lastAt := congrArg Sigma.fst last.over
  calc
    _ = composeMap (seeds.map (Frames).left).1 (composeMap left.unit.1 first.rows.1) := rfl
    _ = composeMap (composeMap (seeds.map (Frames).left).1 (seeds.map first.chart).1) common.unit.1 :=
      congrArg (composeMap (seeds.map (Frames).left).1) firstAt
    _ = composeMap (seeds.map (Frames).right).1 (composeMap (seeds.map last.chart).1 common.unit.1) :=
      congrArg (fun map => composeMap map common.unit.1) maps
    _ = _ := congrArg (composeMap (seeds.map (Frames).right).1) lastAt.symm

private def unit : RowImage.Strict (seeds.rows (Frames).apex) (chain.reduct (Rows)) :=
  let carrier := DiagramPullback.lift first.rows.1 last.rows.1 (LeftSeed).1 (RightSeed).1 (seed_square first last)
  let enlarged := DemandInterpretation.Pullback.liftRows first.rows.2 last.rows.2 common.full.1.functional
    (chain.extendSeedMap (LeftSeed).2) (chain.extendSeedMap (RightSeed).2) (seed_square first last)
  ⟨carrier, Eq.mp (congrArg (fun rows => DemandInterpretation.Map rows (chain.reduct (Rows)) carrier)
    (chain.reduct_seedRows (seeds.rows (Frames).apex))) (chain.restrictMap enlarged)⟩

/-- Pair the actual native parameter contexts and full ordinary row models. The seed map is
    paired from the two actual seed squares and their compatible chart substitutions. -/
def model : Model chain seeds where
  frame := (Frames).apex
  carrier := Carrier
  rows := Rows
  full := ⟨DemandInterpretation.Pullback.full first.rows.2 last.rows.2 common.full.1.functional left.full.1 right.full.1,
    ConsequentLaws.pullback_computes terminal.written first.rows.2 last.rows.2 common.full.1.functional left.full.2 right.full.2⟩
  separated := separated first last
  unit := unit first last

def toLeft : Hom chain seeds (model first last) left :=
  ⟨(Frames).left, ⟨ToLeft, DemandInterpretation.Pullback.leftRows first.rows.2 last.rows.2 common.full.1.functional⟩,
    RowImage.Strict.ext (chain.reduct_separated _ left.separated) rfl⟩

def toRight : Hom chain seeds (model first last) right :=
  ⟨(Frames).right, ⟨ToRight, DemandInterpretation.Pullback.rightRows first.rows.2 last.rows.2 common.full.1.functional⟩,
    RowImage.Strict.ext (chain.reduct_separated _ right.separated) rfl⟩

theorem commutes : Hom.thenMap (toLeft first last) first = Hom.thenMap (toRight first last) last :=
  Hom.ext (Frames).square (RowImage.Strict.ext common.separated (DiagramPullback.commutes _ _))

variable {source : Model chain seeds} (f : Hom chain seeds source left) (g : Hom chain seeds source right)
  (square : Hom.thenMap f first = Hom.thenMap g last)

private def chartPair : Frame.Arrow source.frame (Frames).apex :=
  (Frames).lift f.chart g.chart (congrArg Hom.chart square)

private def rowPair : RowImage.Strict source.rows (Rows) :=
  let agrees := congrArg (fun arrow => arrow.rows.1) square
  ⟨DiagramPullback.lift first.rows.1 last.rows.1 f.rows.1 g.rows.1 agrees,
    DemandInterpretation.Pullback.liftRows first.rows.2 last.rows.2 common.full.1.functional f.rows.2 g.rows.2 agrees⟩

private theorem lift_over :
    source.unit.thenMap (chain.restrictStrict (rowPair first last f g square)) =
      (seeds.map (chartPair first last f g square)).thenMap (unit first last) := by
  apply RowImage.Strict.ext (chain.reduct_separated _ (separated first last))
  apply projections_detect first last
  · have carrier := congrArg Sigma.fst f.over
    have chart := congrArg (fun arrow => (seeds.map arrow).1) ((Frames).lift_left f.chart g.chart (congrArg Hom.chart square))
    change (seeds.map (Frame.thenMap (chartPair first last f g square) (Frames).left)).1 = (seeds.map f.chart).1 at chart
    have maps := (congrArg Sigma.fst (seeds.compose (chartPair first last f g square) (Frames).left)).symm.trans chart
    exact carrier.trans (congrArg (fun map => composeMap map left.unit.1) maps).symm
  · have carrier := congrArg Sigma.fst g.over
    have chart := congrArg (fun arrow => (seeds.map arrow).1) ((Frames).lift_right f.chart g.chart (congrArg Hom.chart square))
    change (seeds.map (Frame.thenMap (chartPair first last f g square) (Frames).right)).1 = (seeds.map g.chart).1 at chart
    have maps := (congrArg Sigma.fst (seeds.compose (chartPair first last f g square) (Frames).right)).symm.trans chart
    exact carrier.trans (congrArg (fun map => composeMap map right.unit.1) maps).symm

def lift : Hom chain seeds source (model first last) :=
  ⟨chartPair first last f g square, rowPair first last f g square, lift_over first last f g square⟩

theorem lift_left : Hom.thenMap (lift first last f g square) (toLeft first last) = f :=
  Hom.ext ((Frames).lift_left f.chart g.chart (congrArg Hom.chart square)) (RowImage.Strict.ext left.separated rfl)

theorem lift_right : Hom.thenMap (lift first last f g square) (toRight first last) = g :=
  Hom.ext ((Frames).lift_right f.chart g.chart (congrArg Hom.chart square)) (RowImage.Strict.ext right.separated rfl)

theorem lift_unique (other : Hom chain seeds source (model first last))
    (onLeft : Hom.thenMap other (toLeft first last) = f) (onRight : Hom.thenMap other (toRight first last) = g) :
    other = lift first last f g square :=
  Hom.ext ((Frames).unique f.chart g.chart (congrArg Hom.chart square) other.chart
    (congrArg Hom.chart onLeft) (congrArg Hom.chart onRight))
    (RowImage.Strict.ext (separated first last) (DiagramPullback.lift_unique _ _
      (square := congrArg (fun arrow => arrow.rows.1) square) other.rows.1
      (congrArg (fun arrow => arrow.rows.1) onLeft) (congrArg (fun arrow => arrow.rows.1) onRight)))

omit f g square in
/-- A categorical pullback in the varying mixed models, keeping the full original row laws. -/
def chosen : Pullback (D := category chain seeds) first last :=
  ⟨model first last, toLeft first last, toRight first last, commutes first last,
    fun f g square => lift first last f g square, fun f g square => lift_left first last f g square,
    fun f g square => lift_right first last f g square,
    fun f g square other onLeft onRight => lift_unique first last f g square other onLeft onRight⟩

end
end NatCubical.Glue.Sections.SignatureVaryingMixedPullbacks
