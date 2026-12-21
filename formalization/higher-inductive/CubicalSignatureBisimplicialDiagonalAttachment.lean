import CubicalSignatureBisimplicialRelativeAttachment
import CubicalSignatureBisimplicialDiagonalRightAdjoint
import CubicalSignatureSimplicialFiltrationLifting

namespace NatCubical.Glue.Sections.SignatureBisimplicialDiagonalAttachment

open SignatureSimplicialRealization (Simplicial Bisimplicial)
open SignatureSimplicialFiltrationLifting (Pushout Filtration Lifts Square)
open SignatureBisimplicialSkeletalAttachment (earlier earlier_mono cells)
open SignatureBisimplicialRelativeAttachment
open SignatureBisimplicialDiagonalRightAdjoint (right compose curry uncurry curry_precompose uncurry_precompose uncurry_curry)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves.Nerve
  (OrdinalMap)

universe u

noncomputable section

private theorem row_ext {A B : Bisimplicial.{u}} {first next : Bisimplicial.Map A B}
    (same : ∀ p, first.row p = next.row p) : first = next := by
  cases first with
  | mk f _ =>
    cases next with
    | mk g _ =>
      cases funext same
      rfl

variable {X Y : Bisimplicial.{u}} (f : Bisimplicial.Map X Y) (n : Nat)

section Glue

variable {Z : Simplicial.{u}} (old : Simplicial.Map (stage f n).diagonal Z)
  (cell : Simplicial.Map (cells Y n).diagonal Z)
  (agrees : (attachToStage f n).diagonal.thenMap old = (attachingInclusion f n).diagonal.thenMap cell)

include agrees in
private theorem compatible : Compatible f n (curry old) (curry cell) := by
  intro p q point
  have reads := (curry_precompose (attachToStage f n) old).symm.trans
    ((congrArg (fun g => curry g) agrees).trans (curry_precompose (attachingInclusion f n) cell))
  exact congrArg (fun g : Bisimplicial.Map (attachingDomain f n) (right Z) =>
    (g.row p).apply (n := q) point) reads

private def gluing := glue f n (curry old) (curry cell) (compatible f n old cell agrees)

private theorem gluing_reads_old : (stageStep f n).diagonal.thenMap (uncurry (gluing f n old cell agrees)) = old := by
  have read : compose (stageStep f n) (gluing f n old cell agrees) = curry old :=
    row_ext fun _ => Simplicial.Map.ext (glue_reads_old f n (curry old) (curry cell) (compatible f n old cell agrees))
  exact (uncurry_precompose (stageStep f n) (gluing f n old cell agrees)).symm.trans
    ((congrArg (fun g => uncurry g) read).trans (uncurry_curry old))

private theorem gluing_reads_cell : (cellToStage f n).diagonal.thenMap (uncurry (gluing f n old cell agrees)) = cell := by
  have read : compose (cellToStage f n) (gluing f n old cell agrees) = curry cell :=
    row_ext fun _ => Simplicial.Map.ext (glue_reads_cell f n (curry old) (curry cell) (compatible f n old cell agrees))
  exact (uncurry_precompose (cellToStage f n) (gluing f n old cell agrees)).symm.trans
    ((congrArg (fun g => uncurry g) read).trans (uncurry_curry cell))

end Glue

/-- The relative bisimplicial attaching square remains an actual
    pushout on the diagonal. It uses the genuine right adjoint, so the
    gluing map is natural in all simplex degrees. -/
def pushout : Pushout (attachToStage f n).diagonal (attachingInclusion f n).diagonal
    (stageStep f n).diagonal (cellToStage f n).diagonal where
  square := Simplicial.Map.ext (attaching_square f n)
  glue old cell agrees := uncurry (gluing f n old cell agrees)
  readsLeft old cell agrees := gluing_reads_old f n old cell agrees
  readsRight old cell agrees := gluing_reads_cell f n old cell agrees
  unique first next agreeOld agreeCell := by
    apply Simplicial.Map.ext
    intro q point
    rcases covered f n point with ⟨old, reads⟩ | ⟨cell, reads⟩
    · rw [← reads]
      exact congrArg (fun g : Simplicial.Map (stage f n).diagonal _ => g.apply (n := q) old) agreeOld
    · rw [← reads]
      exact congrArg (fun g : Simplicial.Map (cells Y n).diagonal _ => g.apply (n := q) cell) agreeCell

def filtration : Filtration Y.diagonal where
  contains k {_} value := previously f k value
  restrict {k _ _} shape value inside :=
    ((stage f k).diagonal.restrict shape ⟨value, inside⟩).property
  grows bound _ inside := inside.imp id (earlier_mono Y _ bound)
  covers {q} value := ⟨q+1, (stagePoint f value).property⟩

/-- If the diagonal boundaries with their relative latching parts have
    lifts against a given map, then so does the whole diagonal beyond
    the original image. The successive lifts agree literally. -/
def liftFromCells {E T : Simplicial.{u}} (test : Simplicial.Map E T)
    (cellLifts : ∀ k, Lifts (attachingInclusion f k).diagonal test) :
    Lifts ((filtration f).toOriginal 0) test :=
  fun square => (filtration f).liftFromStages test square (fun k => (pushout f k).lift test (cellLifts k))

/-- For a pointwise monomorphism the original source is the stage-zero
    subpresheaf. The cellwise lifting conclusion therefore applies to
    the actual diagonal of the supplied map. -/
def liftDiagonal {E T : Simplicial.{u}} (test : Simplicial.Map E T)
    (mono : ∀ p q, Function.Injective ((f.row p).apply (n := q)))
    (cellLifts : ∀ k, Lifts (attachingInclusion f k).diagonal test) : Lifts f.diagonal test := fun square => by
  let original := (imageAtZero f).diagonal
  let back := (zeroToSource f mono).diagonal
  let union := (filtration f).toOriginal 0
  have readsStage : back.thenMap original = Simplicial.Map.identity (stage f 0).diagonal :=
    Simplicial.Map.ext (source_zero_round f mono)
  have readsSource : original.thenMap back = Simplicial.Map.identity X.diagonal :=
    Simplicial.Map.ext (zero_source_round f mono)
  have commutes : (back.thenMap square.top).thenMap test = union.thenMap square.bottom :=
    (congrArg back.thenMap square.commutes).trans (congrArg (fun g => g.thenMap (union.thenMap square.bottom)) readsStage)
  let chosen := liftFromCells f test cellLifts ⟨back.thenMap square.top, square.bottom, commutes⟩
  have reads : f.diagonal.thenMap chosen.map = square.top :=
    (congrArg original.thenMap chosen.readsTop).trans (congrArg (fun g => g.thenMap square.top) readsSource)
  exact ⟨chosen.map, reads, chosen.readsBottom⟩

end
end NatCubical.Glue.Sections.SignatureBisimplicialDiagonalAttachment
