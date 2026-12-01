import CubicalRelativeEquivalenceReindex

namespace NatCubical.Glue.Sections.Data.GlueComparison

open BoundSides (CubeSub)

universe u v w x y z

variable {source : Presheaf.{w}} {middle : Presheaf.{x}} {target : Presheaf.{y}}
variable {sourceFace : Face source} {middleFace : Face middle} {targetFace : Face target}
variable {first : Data.{w,u} source sourceFace} {middleData : Data.{x,v} middle middleFace}
variable {next : Data.{y,z} target targetFace}
variable {initialChange : Map source middle} {finalChange : Map middle target}
variable (initial : GlueComparison first middleData initialChange)
variable (final : GlueComparison middleData next finalChange)

/-- The two exact component comparisons and their commuting forward
    squares compose as maps over the actual composite parameter map. -/
def thenComparison : GlueComparison first next (initialChange.thenMap finalChange) where
  face value := (initial.face value).trans (final.face (initialChange.apply value))
  base := initial.base.thenFamily final.base
  part := initial.part.thenFamily final.part
  forward value :=
    (congrArg final.base.value.apply (initial.forward value)).trans
      (final.forward (initial.part.value.apply value))

theorem thenComparison_boundary {d : Nat} {base : first.Base.At d} {extent : Extent d}
    (boundary : FibreBoundary (data := first) base extent) :
    final.mapFibreBoundary (initial.mapFibreBoundary boundary) =
      (initial.thenComparison final).mapFibreBoundary boundary := by
  apply eq_of_heq
  apply FibreBoundary.heq_fields rfl rfl
  · intros
    rfl
  · intros
    rfl

/-- Preservation of a chosen exact fibre operation is closed under
    composition of comparisons. The proof compares the whole path
    coordinate as well as the selected source. -/
theorem preservesExtension_then {cof : Cofibrations}
    {before : FibreExtension (data := first) (cof := cof)}
    {between : FibreExtension (data := middleData) (cof := cof)}
    {after : FibreExtension (data := next) (cof := cof)}
    (initialPreserves : initial.PreservesFibreExtension before between)
    (finalPreserves : final.PreservesFibreExtension between after) :
    (initial.thenComparison final).PreservesFibreExtension before after := by
  intro d base extent active afterActive allowed boundary
  let mid := initial.base.value.apply base
  let midBoundary := initial.mapFibreBoundary boundary
  let firstChoice := before.extend base extent active allowed boundary
  have midActive : middleFace.holds (middleData.baseOver.apply mid) :=
    (initial.base.over base).symm ▸ (initial.face _).mp active
  let midChoice := between.extend mid extent midActive allowed midBoundary
  let nextChoice := after.extend (final.base.value.apply mid) extent afterActive allowed (final.mapFibreBoundary midBoundary)
  let result := after.extend ((initial.thenComparison final).base.value.apply base) extent afterActive allowed
    ((initial.thenComparison final).mapFibreBoundary boundary)
  have agrees : (initial.part.value.apply firstChoice.piece, initial.base.value.apply firstChoice.path) =
      (midChoice.piece, midChoice.path) :=
    initialPreserves base extent active midActive allowed boundary
  have chosen : (final.part.value.apply midChoice.piece, final.base.value.apply midChoice.path) =
      (nextChoice.piece, nextChoice.path) :=
    finalPreserves mid extent midActive afterActive allowed midBoundary
  have same : nextChoice = result := by
    change after.extend _ _ _ _ (final.mapFibreBoundary (initial.mapFibreBoundary boundary)) =
      after.extend _ _ _ _ ((initial.thenComparison final).mapFibreBoundary boundary)
    rw [initial.thenComparison_boundary final boundary]
    rfl
  refine (congrArg (fun member : middleData.Part.At d × middleData.Base.At (d+1) =>
    (final.part.value.apply member.1, final.base.value.apply member.2)) agrees).trans ?_
  exact chosen.trans (congrArg (fun point => (point.piece, point.path)) same)

end NatCubical.Glue.Sections.Data.GlueComparison

namespace NatCubical.Glue.Sections.RelativeEquivalence

universe u v w z

variable {base : Presheaf.{v}} {middle : Presheaf.{w}} {localContext : Presheaf.{z}}
variable {source target : Fibrant.{v,u} base} (equivalence : RelativeEquivalence source target)
variable (change : Map middle base) (further : Map localContext middle)

/-- A repeated named restriction preserves the original chosen
    operation along its composite exact comparison. -/
theorem reindex_twice_preservesExtension :
    (((equivalence.reindex change).reindexComparison further).thenComparison
      (equivalence.reindexComparison change)).PreservesFibreExtension
      ((equivalence.reindex change).reindex further).fibreExtension equivalence.fibreExtension :=
  ((equivalence.reindex change).reindexComparison further).preservesExtension_then
    (equivalence.reindexComparison change) ((equivalence.reindex change).reindex_preservesExtension further)
    (equivalence.reindex_preservesExtension change)

end NatCubical.Glue.Sections.RelativeEquivalence
