import CubicalSignatureNativePrefixDirectedRecursiveCells
import CubicalSignatureNativeDirectedComparison

namespace NatCubical.Glue.Sections.SignatureNativeCompletedHistoryMaps

open PrincipalMatching (DirectedStages)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixLoopPairLifting (Mono)
open SignatureNativePrefixRecursiveCellTower (Signature StageArrow StageMap Move Preserves)
open SignatureNativePrefixRecursiveCellTower.Directed (History Diagram)

universe u

noncomputable section

variable {A : Context.{u}} {I : DirectedStages.{u}} {theory : Signature A}
  {source middle target : History theory I}

/-- A natural comparison of the original stages, including both
    carrier tracks and the partial operation on every original input. -/
structure Comparison (source target : History theory I) where
  atStage : ∀ a, StageArrow (source.stages a) (target.stages a)
  commutes : ∀ {a b} (step : I.reaches a b),
    (source.advance step).thenDo (atStage b) = (atStage a).thenDo (target.advance step)

namespace Comparison

variable (comparison : Comparison source target)

def carrierCone : Diagram.Cone source.after target.accumulated where
  leg a := (comparison.atStage a).after.thenDo (target.after.leg a)
  law {_ _} step :=
    (congrArg (fun move => move.after.thenDo (target.after.leg _)) (comparison.commutes step)).trans
      (congrArg (comparison.atStage _).after.thenDo (target.after.leg_commutes step))

/-- The actual map of accumulators depends only on the after maps
    and the naturality of their original stage restrictions. -/
abbrev colimit : Move source.accumulated target.accumulated := comparison.carrierCone.factor

theorem colimit_after (a : I.Stage) :
    (source.after.leg a).thenDo comparison.colimit = (comparison.atStage a).after.thenDo (target.after.leg a) :=
  Subtype.ext (comparison.carrierCone.reads a)

theorem colimit_before (a : I.Stage) :
    (source.retained.leg a).thenDo comparison.colimit = (comparison.atStage a).before.thenDo (target.retained.leg a) :=
  Subtype.ext
    ((congrArg (source.stages a).inclusion.val.thenMap (comparison.carrierCone.reads a)).trans
      (congrArg (fun move => move.thenMap (target.after.leg a).val) (comparison.atStage a).seedSquare))

theorem colimit_unique (map : Move source.accumulated target.accumulated)
    (reads : ∀ a, (source.after.leg a).thenDo map = (comparison.atStage a).after.thenDo (target.after.leg a)) :
    map = comparison.colimit :=
  Diagram.Cone.factor_ext fun a => congrArg Subtype.val ((reads a).trans (comparison.colimit_after a).symm)

theorem colimit_mono : Mono comparison.colimit.val :=
  comparison.carrierCone.factor_mono fun a d _ _ same =>
    (comparison.atStage a).monoAfter d
      (target.after.chain.inclusion_mono (fun step => (target.advance step).monoAfter) a d same)

/-- The original stage map into the completed target preserves its
    entire operation, not merely the carrier inclusion. -/
def stageMap (finished : target.Complete) (a : I.Stage) : StageMap theory (source.stages a) finished.algebra where
  before := (comparison.atStage a).before.thenDo (target.retained.leg a)
  after := (comparison.atStage a).after.thenDo (target.after.leg a)
  onSeed := congrArg (fun move => move.thenMap (target.after.leg a).val) (comparison.atStage a).seedSquare
  onOperations :=
    (congrArg (fun move => move.thenMap (target.after.leg a).val) (comparison.atStage a).operationSquare).trans
      ((congrArg (theory.input.map (comparison.atStage a).before).val.thenMap (finished.stage_operation a).symm).trans
        (congrArg (fun move => move.thenMap finished.algebra.operation.val)
          (theory.input.map_comp_val (comparison.atStage a).before (target.retained.leg a))).symm)

def targetCone (finished : target.Complete) : source.TargetCone finished.algebra where
  stages := comparison.stageMap finished
  compatible := comparison.carrierCone.law

theorem colimit_preserves (original : source.Complete) (finished : target.Complete) :
    Preserves theory original.algebra finished.algebra comparison.colimit :=
  original.target_preserves (comparison.targetCone finished)

def strict (original : source.Complete) (finished : target.Complete) :
    { map : Move original.algebra.carrier finished.algebra.carrier //
      Preserves theory original.algebra finished.algebra map } :=
  ⟨comparison.colimit, comparison.colimit_preserves original finished⟩

/-- The completed operation square on every original constructor
    input is the same operation square already witnessed by its stage. -/
theorem operation_read (original : source.Complete) (finished : target.Complete) (a : I.Stage) :
    (theory.input.map (source.retained.leg a)).val.thenMap
        (original.algebra.operation.val.thenMap comparison.colimit.val) =
      (finished.algebra.evaluate (comparison.stageMap finished a).before).val := by
  exact (congrArg (fun move => move.thenMap comparison.colimit.val) (original.stage_operation a)).trans
    ((congrArg (source.stages a).operation.val.thenMap (comparison.carrierCone.reads a)).trans
      (comparison.stageMap finished a).onOperations)

/-- The completed operation-preserving map has the exact pointwise
    colimit comparison as its underlying relative carrier map. -/
def afterComparison : SignatureNativeDirectedComparison.Arrow source.after target.after where
  atStage a := (comparison.atStage a).after
  commutes step := congrArg StageArrow.after (comparison.commutes step)

theorem afterComparison_colimit : comparison.afterComparison.colimit = comparison.colimit :=
  comparison.colimit_unique _ comparison.afterComparison.colimit_leg

open SignatureNativePrefixTestArities (Tests)
open SignatureNativePrefixRecursiveCellTower.Directed (ClosedUnderDirectedColimits)

theorem strict_weak {test : Tests.{u}} (closed : ClosedUnderDirectedColimits test.weak)
    (weak : ∀ a, test.weak (comparison.atStage a).after.val) (original : source.Complete) (finished : target.Complete) :
    test.weak (comparison.strict original finished).val.val := by
  change test.weak comparison.colimit.val
  rw [← comparison.afterComparison_colimit]
  exact comparison.afterComparison.colimit_weak closed weak

def id (history : History theory I) : Comparison history history where
  atStage a := StageArrow.id (history.stages a)
  commutes _ := StageArrow.ext rfl rfl

theorem colimit_id (history : History theory I) : (id history).colimit = Move.id history.accumulated :=
  ((id history).colimit_unique (Move.id history.accumulated) (fun _ => rfl)).symm

def thenDo (first : Comparison source middle) (next : Comparison middle target) : Comparison source target where
  atStage a := (first.atStage a).thenDo (next.atStage a)
  commutes {a b} step := calc
    (source.advance step).thenDo ((first.atStage b).thenDo (next.atStage b)) =
        ((source.advance step).thenDo (first.atStage b)).thenDo (next.atStage b) := StageArrow.ext rfl rfl
    _ = ((first.atStage a).thenDo (middle.advance step)).thenDo (next.atStage b) :=
      congrArg (fun move => move.thenDo (next.atStage b)) (first.commutes step)
    _ = (first.atStage a).thenDo ((middle.advance step).thenDo (next.atStage b)) := StageArrow.ext rfl rfl
    _ = (first.atStage a).thenDo ((next.atStage a).thenDo (target.advance step)) :=
      congrArg (first.atStage a).thenDo (next.commutes step)
    _ = ((first.atStage a).thenDo (next.atStage a)).thenDo (target.advance step) := StageArrow.ext rfl rfl

theorem colimit_thenDo (first : Comparison source middle) (next : Comparison middle target) :
    (first.thenDo next).colimit = first.colimit.thenDo next.colimit :=
  ((first.thenDo next).colimit_unique (first.colimit.thenDo next.colimit) fun a =>
    (congrArg (fun move => move.thenDo next.colimit) (first.colimit_after a)).trans
      (congrArg (first.atStage a).after.thenDo (next.colimit_after a))).symm

end Comparison
end
end NatCubical.Glue.Sections.SignatureNativeCompletedHistoryMaps
