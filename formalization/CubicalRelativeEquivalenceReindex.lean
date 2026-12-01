import CubicalNaturalLineEquivalence
import CubicalGlueExtensionPullback

namespace NatCubical.Glue.Sections

open BoundSides (CubeSub)

universe u w z

namespace Data.GlueComparison

variable {small : Presheaf.{w}} {large : Presheaf.{z}} {smallFace : Face small} {largeFace : Face large}
variable {first : Data small smallFace} {next : Data large largeFace} {change : Map small large}
variable (compare : GlueComparison first next change)

theorem liftExtension_preserves {cof : Cofibrations} (baseLift : compare.base.Lift) (partLift : compare.part.Lift)
    (extension : FibreExtension (data := next) (cof := cof)) :
    compare.PreservesFibreExtension (compare.liftExtension baseLift partLift extension) extension := by
  intro d base extent active nextActive allowed boundary
  let point := extension.extend (compare.base.value.apply base) extent nextActive allowed (compare.mapFibreBoundary boundary)
  exact Prod.ext (compare.liftFibrePoint_piece baseLift partLift point)
    (compare.liftFibrePoint_path baseLift partLift point)

private theorem point_eq {d : Nat} {base : first.Base.At d}
    {left right : FibrePoint (data := first) base} (pieces : left.piece = right.piece) (paths : left.path = right.path) :
    left = right := by
  cases left
  cases right
  cases pieces
  cases paths
  rfl

/-- A selected fibre operation preserved by an exact comparison is
    uniquely determined by its projected operation. -/
theorem extension_unique {cof : Cofibrations} (baseLift : compare.base.Lift) (partLift : compare.part.Lift)
    {left right : FibreExtension (data := first) (cof := cof)}
    (extension : FibreExtension (data := next) (cof := cof))
    (leftPreserves : compare.PreservesFibreExtension left extension)
    (rightPreserves : compare.PreservesFibreExtension right extension) :
    left = right := by
  have output : @left.extend = @right.extend := by
    funext d base extent active allowed boundary
    let leftPoint := left.extend base extent active allowed boundary
    let rightPoint := right.extend base extent active allowed boundary
    have moved : largeFace.holds (next.baseOver.apply (compare.base.value.apply base)) :=
      (compare.base.over base).symm ▸ (compare.face _).mp active
    have common := (leftPreserves base extent active moved allowed boundary).trans
      (rightPreserves base extent active moved allowed boundary).symm
    apply point_eq
    · exact partLift.ext (leftPoint.pieceAt.trans rightPoint.pieceAt.symm) (congrArg Prod.fst common)
    · exact baseLift.ext (leftPoint.pathAt.trans rightPoint.pathAt.symm) (congrArg Prod.snd common)
  cases left
  cases right
  cases output
  rfl

end Data.GlueComparison

namespace RelativeEquivalence

variable {context : Presheaf.{w}} {new : Presheaf.{z}}
variable {source target : Fibrant.{w,u} context} (equivalence : RelativeEquivalence source target)
variable (change : Map new context)

abbrev sourceProjection := source.family.reindexFamilyMap change
abbrev targetProjection := target.family.reindexFamilyMap change

private def forwardAt {d : Nat} (value : (source.reindex change).family.total.At d) :
    (target.reindex change).family.total.At d :=
  let moved := (sourceProjection (source := source) change).value.apply value
  let output := equivalence.forward.value.apply moved
  (target.family.reindexLift change).lift value.1 output
    ((equivalence.forward.over moved).trans ((sourceProjection (source := source) change).over value))

theorem forwardAt_projection {d : Nat} (value : (source.reindex change).family.total.At d) :
    (targetProjection (target := target) change).value.apply (equivalence.forwardAt change value) =
      equivalence.forward.value.apply ((sourceProjection (source := source) change).value.apply value) :=
  (target.family.reindexLift change).lift_value value.1 _ _

def reindexForward :
    FamilyMap (source.reindex change).family.projection (target.reindex change).family.projection (Map.identityMap new) where
  value := {
    apply := equivalence.forwardAt change
    natural := by
      intro d e value sub
      let moved := (source.reindex change).family.total.restrict value sub
      let projection := (targetProjection (target := target) change).value
      apply (target.family.reindexLift change).ext
      · rfl
      · exact (projection.natural (equivalence.forwardAt change value) sub).symm.trans
          ((congrArg (fun v => target.family.total.restrict v sub)
            (equivalence.forwardAt_projection change value)).trans
              ((equivalence.forward.value.natural ((sourceProjection (source := source) change).value.apply value) sub).trans
                ((congrArg equivalence.forward.value.apply ((sourceProjection (source := source) change).value.natural value sub)).trans
                  (equivalence.forwardAt_projection change moved).symm)))
  }
  over _ := rfl

def reindexComparison :
    Data.GlueComparison (Data.fullFibreData (equivalence.reindexForward change))
      (Data.fullFibreData equivalence.forward) change where
  face _ := Iff.rfl
  base := targetProjection change
  part := sourceProjection change
  forward := equivalence.forwardAt_projection change

/-- Pull back an actual relative equivalence, with the exact selected
    operation lifted through the two displayed pullbacks. -/
def reindex : RelativeEquivalence (source.reindex change) (target.reindex change) where
  forward := equivalence.reindexForward change
  fibreExtension := (equivalence.reindexComparison change).liftExtension
    (target.family.reindexLift change) (source.family.reindexLift change) equivalence.fibreExtension

theorem reindex_preservesExtension :
    (equivalence.reindexComparison change).PreservesFibreExtension
      (equivalence.reindex change).fibreExtension equivalence.fibreExtension :=
  (equivalence.reindexComparison change).liftExtension_preserves
    (target.family.reindexLift change) (source.family.reindexLift change) equivalence.fibreExtension

end RelativeEquivalence

end NatCubical.Glue.Sections
