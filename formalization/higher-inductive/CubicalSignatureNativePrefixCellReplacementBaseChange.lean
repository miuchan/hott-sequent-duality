import CubicalSignatureNativePrefixCellAttachmentBaseChange
import CubicalSignatureNativePrefixCellFreeComparison

namespace NatCubical.Glue.Sections.SignatureNativePrefixCellReplacementBaseChange

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixCellAttachment (seed cell)
open SignatureNativePrefixCellAttachmentBaseChange
  (guardPull boundaryPull movedOver compare compare_seed compare_cell compare_over)
open SignatureNativePrefixCellFreeComparison (attachmentOver replacement_over)
open SignatureNativePrefixLoopPairLifting (Mono)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)

universe u

noncomputable section

variable {A N K S D : Context.{u}}
  (guard : Map K D) (boundary : Map K S) (overS : Map S A) (overD : Map D A)
  (fits : boundary.thenMap overS = guard.thenMap overD)
  (family : Fibrant.{u+1,u} A)
  (unitMap : FamilyMap (attachmentOver guard boundary overS overD fits) family.family.projection (Map.identityMap A))
  (change : Map N A)

private abbrev raw := attachmentOver guard boundary overS overD fits
private abbrev pulled := movedOver guard boundary overS overD fits change
private abbrev renamed := (compare guard boundary overS overD fits change).forward
private abbrev included := (family.family.reindexFamilyMap change).value
private abbrev cartesian := family.family.reindexLift change

private abbrev previous :=
  ((renamed guard boundary overS overD fits change).thenMap
    ((raw guard boundary overS overD fits).pullbackForget change)).thenMap unitMap.value

private theorem previous_over {d : Nat} (point : (SignatureNativePrefixCellAttachmentBaseChange.moved guard boundary overS overD fits change).At d) :
    family.family.projection.apply ((previous guard boundary overS overD fits family unitMap change).apply point) =
      change.apply ((pulled guard boundary overS overD fits change).apply point) :=
  ((unitMap.over ((renamed guard boundary overS overD fits change).apply point).val.2).trans
    ((renamed guard boundary overS overD fits change).apply point).property).trans
      (congrArg change.apply (congrArg (fun map => map.apply point) (compare_over guard boundary overS overD fits change)))

/-- Keep the complete chosen fibrant family over the new index, and
    lift the original unit through its actual Cartesian projection. -/
def reindexUnit :
    FamilyMap (pulled guard boundary overS overD fits change) (family.reindex change).family.projection (Map.identityMap N) :=
  ⟨liftMap (cartesian family change) (pulled guard boundary overS overD fits change)
    (previous guard boundary overS overD fits family unitMap change) (previous_over guard boundary overS overD fits family unitMap change),
    fun point => (cartesian family change).lift_parameter _ _ (previous_over guard boundary overS overD fits family unitMap change point)⟩

theorem reindexUnit_reads :
    (reindexUnit guard boundary overS overD fits family unitMap change).value.thenMap (included family change) =
      previous guard boundary overS overD fits family unitMap change :=
  Map.equal_of_apply_eq fun point => (cartesian family change).lift_value _ _
    (previous_over guard boundary overS overD fits family unitMap change point)

theorem reindexUnit_seed :
    (seed (guardPull guard boundary overS overD fits change) (boundaryPull boundary overS change)).thenMap
      ((reindexUnit guard boundary overS overD fits family unitMap change).value.thenMap (included family change)) =
    ((overS.pullbackForget change).thenMap (seed guard boundary)).thenMap unitMap.value :=
  (congrArg (seed (guardPull guard boundary overS overD fits change) (boundaryPull boundary overS change)).thenMap
    (reindexUnit_reads guard boundary overS overD fits family unitMap change)).trans
      (congrArg (fun map => (map.thenMap ((raw guard boundary overS overD fits).pullbackForget change)).thenMap unitMap.value)
        (compare_seed guard boundary overS overD fits change))

theorem reindexUnit_cell :
    (cell (guardPull guard boundary overS overD fits change) (boundaryPull boundary overS change)).thenMap
      ((reindexUnit guard boundary overS overD fits family unitMap change).value.thenMap (included family change)) =
    ((overD.pullbackForget change).thenMap (cell guard boundary)).thenMap unitMap.value :=
  (congrArg (cell (guardPull guard boundary overS overD fits change) (boundaryPull boundary overS change)).thenMap
    (reindexUnit_reads guard boundary overS overD fits family unitMap change)).trans
      (congrArg (fun map => (map.thenMap ((raw guard boundary overS overD fits).pullbackForget change)).thenMap unitMap.value)
        (compare_cell guard boundary overS overD fits change))

/-- The original monic replacement is monic after any strict slice base
    change. This uses both retained coordinates, not just the old name. -/
theorem reindexUnit_mono (mono : Mono unitMap.value) :
    Mono (reindexUnit guard boundary overS overD fits family unitMap change).value := by
  intro d first next same
  let iso := compare guard boundary overS overD fits change
  let moved := reindexUnit guard boundary overS overD fits family unitMap change
  have whole : iso.forward.apply first = iso.forward.apply next := by
    apply Subtype.ext
    apply Prod.ext
    · exact (congrArg (fun map => map.apply first) (compare_over guard boundary overS overD fits change)).trans
        ((moved.over first).symm.trans
          ((congrArg (family.reindex change).family.projection.apply same).trans
            ((moved.over next).trans (congrArg (fun map => map.apply next) (compare_over guard boundary overS overD fits change)).symm)))
    · apply mono d
      let observ := reindexUnit_reads guard boundary overS overD fits family unitMap change
      exact (congrArg (fun map => map.apply first) observ).symm.trans
        ((congrArg (included family change).apply same).trans (congrArg (fun map => map.apply next) observ))
  exact (iso.backward_forward first).symm.trans ((congrArg iso.backward.apply whole).trans (iso.backward_forward next))

end
end NatCubical.Glue.Sections.SignatureNativePrefixCellReplacementBaseChange
