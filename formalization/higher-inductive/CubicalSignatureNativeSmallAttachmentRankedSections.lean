import CubicalSignatureNativeSmallAttachmentSectionedRoofNerve
import CubicalSignatureNativeSmallAttachmentSectionChoices

namespace NatCubical.Glue.Sections.SignatureNativeSmallAttachmentRankedSections

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Attachment Model Arrow category)
open SignatureNativeSmallAttachmentCompletion (candidate)
open SignatureNativeSmallAttachmentSectionChoices (sections cube cube_index cube_seed cube_splits onSeed request)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeSmallAttachmentCotensor (cotensorAlgebra element_restrict)
open SignatureNativeSmallAttachmentRankedRoofs (ranked substitution)
open SignatureRankedSectionedRoofNerve (Section)
open SignatureNativeUniverseCotensors (nameFamily readFamily readFamily_apply read_name name_read element element_constant action_element cotensor_value_ext)
open SignatureAlgebraMapCubes (forget)
open SignatureNativeGuardedCellCorners (precompose)

universe u

noncomputable section
set_option maxHeartbeats 2200000

variable {B : Context.{u}} {P : Prefix B} {arity : Shape P.paths} {attached : Attachment arity}
  (base : ∀ i : P.models.Obj, Small.{u} (arity.space i))
  {start : P.models.Obj} (small : Small.{u} (attached.total start))

private abbrev source := candidate (attached := attached) (X := start) base small

variable {rank : Nat} {Y : Model attached}
  (roof : (ranked attached rank (source base small) Y).Obj)
  (oldSection : P.models.Hom start roof.apex.old)
  (oldSplits : P.models.thenDo oldSection roof.left.old = P.models.id start)

private abbrev chosenCubes := sections base small roof.left oldSection oldSplits
private abbrev resultOver := (source base small).project.thenMap (arity.change oldSection)

private def familyCube (value : (chosenCubes base small roof oldSection oldSplits).At rank) :
    SignatureNativeUniverseCotensors.Cube (resultOver base small roof oldSection) roof.apex.family rank :=
  ⟨cube base small roof.left oldSection oldSplits value,
    fun point => congrArg (fun map => map.apply point) (cube_index base small roof.left oldSection oldSplits value)⟩

private theorem familyCube_at (value : (chosenCubes base small roof oldSection oldSplits).At rank)
    {d : Nat} (point : (source base small).total.At d) (ticks : CubeSub rank d) :
    element roof.apex.family rank ((nameFamily roof.apex.family rank (familyCube base small roof oldSection oldSplits value)).value.apply point) ticks =
      (cube base small roof.left oldSection oldSplits value).apply (point, Quot.mk _ ticks) :=
  (readFamily_apply roof.apex.family rank (nameFamily roof.apex.family rank (familyCube base small roof oldSection oldSplits value))
    point ticks).symm.trans (congrArg (fun map => map.value.apply (point, Quot.mk _ ticks))
      (read_name roof.apex.family rank (familyCube base small roof oldSection oldSplits value)))

private def nameArrow (value : (chosenCubes base small roof oldSection oldSplits).At rank) :
    Arrow (source base small) ((cotensorAlgebra attached rank).power.obj roof.apex) where
  display := ⟨oldSection, ⟨(nameFamily roof.apex.family rank (familyCube base small roof oldSection oldSplits value)).value, fun point =>
    (nameFamily roof.apex.family rank (familyCube base small roof oldSection oldSplits value)).over point⟩⟩
  reads := by
    apply cotensor_value_ext roof.apex.family rank
    intro d point ticks
    have kept := congrArg (fun map => map.apply (point, Quot.mk _ ticks)) (cube_seed base small roof.left oldSection oldSplits value)
    exact (familyCube_at base small roof oldSection oldSplits value ((source base small).name.value.apply point) ticks).trans
      (kept.trans (element_constant roof.apex.family rank ((onSeed (attached := attached) (apex := roof.apex) oldSection).apply point) ticks).symm)

/-- Name an actual cubical section as a ranked strict section preserving
the attachment and both coordinates of its original left leg. -/
def toRanked (value : (chosenCubes base small roof oldSection oldSplits).At rank) :
    Section (cotensorAlgebra attached rank) (SignatureNativeSmallAttachmentModels.Marked attached) roof where
  value := nameArrow base small roof oldSection oldSplits value
  splits := by
    apply Arrow.ext oldSplits
    apply cotensor_value_ext (source base small).family rank
    intro d point ticks
    have split := congrArg (fun map => map.apply (point, Quot.mk _ ticks))
      (cube_splits base small roof.left oldSection oldSplits value)
    exact (action_element roof.left.display.value rank ((nameArrow base small roof oldSection oldSplits value).value.apply point) ticks).trans
      ((congrArg roof.left.value.apply (familyCube_at base small roof oldSection oldSplits value point ticks)).trans
        (split.trans (element_constant (source base small).family rank point ticks).symm))

theorem toRanked_old (value : (chosenCubes base small roof oldSection oldSplits).At rank) :
    (toRanked base small roof oldSection oldSplits value).value.old = oldSection := rfl

variable (chosen : Section (cotensorAlgebra attached rank) (SignatureNativeSmallAttachmentModels.Marked attached) roof)
  (chosenOld : chosen.value.old = oldSection)

private def readArrowFamily : FamilyMap (resultOver base small roof oldSection)
    ((cotensorAlgebra attached rank).power.obj roof.apex).project (Map.identityMap _) :=
  ⟨chosen.value.value, fun point => (chosen.value.display.value.over point).trans
    (congrArg (fun map => (arity.change map).apply ((source base small).project.apply point)) chosenOld)⟩

private abbrev readArrowCube := readFamily roof.apex.family rank (readArrowFamily base small roof oldSection chosen chosenOld)

/-- Read the exact selected section on every cube probe of the
original relative section presheaf. -/
def fromRanked : (chosenCubes base small roof oldSection oldSplits).At rank := by
  let read := readArrowCube base small roof oldSection chosen chosenOld
  refine ⟨(PUnit.unit, read.value), Subtype.ext (Prod.ext ?_ ?_)⟩
  · apply Map.equal_of_apply_eq
    rintro d ⟨point, clock⟩
    apply Subtype.ext
    apply Prod.ext
    · induction clock using Quot.ind with
      | mk ticks =>
        have compared := congrArg (fun (arrow : Arrow (source base small) ((cotensorAlgebra attached rank).power.obj (source base small))) =>
          element (source base small).family rank (arrow.value.apply point) ticks) chosen.splits
        exact (action_element roof.left.display.value rank (chosen.value.value.apply point) ticks).symm.trans
          (compared.trans (element_constant (source base small).family rank point ticks))
    · exact read.over (point, clock)
  · apply Map.equal_of_apply_eq
    rintro d ⟨point, clock⟩
    induction clock using Quot.ind with
    | mk ticks =>
      have same := congrArg (fun map => element roof.apex.family rank (map.apply point) ticks) chosen.value.reads
      exact same.trans ((element_constant roof.apex.family rank
        (((attached.map chosen.value.old).value.thenMap roof.apex.name.value).apply point) ticks).trans
        (congrArg (fun map => ((attached.map map).value.thenMap roof.apex.name.value).apply point) chosenOld))

theorem fromRanked_toRanked (value : (chosenCubes base small roof oldSection oldSplits).At rank) :
    fromRanked base small roof oldSection oldSplits (toRanked base small roof oldSection oldSplits value) rfl = value := by
  apply Subtype.ext
  apply Prod.ext
  · exact Subsingleton.elim (α := PUnit.{u+2}) _ _
  · exact congrArg FamilyMap.value (read_name roof.apex.family rank (familyCube base small roof oldSection oldSplits value))

theorem toRanked_fromRanked :
    toRanked base small roof oldSection oldSplits (fromRanked base small roof oldSection oldSplits chosen chosenOld) = chosen := by
  apply Section.ext
  apply Arrow.ext chosenOld.symm
  exact congrArg FamilyMap.value (name_read roof.apex.family rank (readArrowFamily base small roof oldSection chosen chosenOld))

variable {degree : Nat} (sub : CubeSub rank degree)

private abbrev movedRoof := (SignatureRankedRoofComparison.restrictRanked
  (SignatureNativeSmallAttachmentModels.Marked attached) (substitution attached sub) (source base small) Y).obj roof

/-- Naming a relative section is natural in every exterior cube
substitution, including connections and reversals. -/
theorem toRanked_restrict (value : (chosenCubes base small roof oldSection oldSplits).At rank) :
    (toRanked base small roof oldSection oldSplits value).restrict (substitution attached sub) =
      toRanked base small (movedRoof base small roof sub) oldSection oldSplits
        ((chosenCubes base small roof oldSection oldSplits).restrict value sub) := by
  apply Section.ext
  apply Arrow.ext (P.models.then_id oldSection)
  apply cotensor_value_ext roof.apex.family degree
  intro d point ticks
  let prepared := (nameArrow base small roof oldSection oldSplits value).value.apply point
  exact (element_restrict roof.apex.family sub prepared ticks).trans
    ((familyCube_at base small roof oldSection oldSplits value point (sub.thenDo ticks)).trans
      (familyCube_at base small (movedRoof base small roof sub) oldSection oldSplits
        ((chosenCubes base small roof oldSection oldSplits).restrict value sub) point ticks).symm)

theorem fromRanked_restrict :
    fromRanked base small (movedRoof base small roof sub) oldSection oldSplits (chosen.restrict (substitution attached sub))
      ((congrArg (fun arrow => P.models.thenDo arrow (P.models.id roof.apex.old)) chosenOld).trans (P.models.then_id oldSection)) =
      (chosenCubes base small roof oldSection oldSplits).restrict (fromRanked base small roof oldSection oldSplits chosen chosenOld) sub := by
  let value := fromRanked base small roof oldSection oldSplits chosen chosenOld
  let moved := (chosenCubes base small roof oldSection oldSplits).restrict value sub
  have same := (congrArg (fun name => Section.restrict (substitution attached sub) name)
    (toRanked_fromRanked base small roof oldSection oldSplits chosen chosenOld)).symm.trans
    (toRanked_restrict base small roof oldSection oldSplits sub value)
  have preserve : (chosen.restrict (substitution attached sub)).value.old = oldSection :=
    ((congrArg (fun arrow => P.models.thenDo arrow (P.models.id roof.apex.old)) chosenOld).trans (P.models.then_id oldSection))
  exact ((congrArg (fun name : {name : Section (cotensorAlgebra attached degree)
    (SignatureNativeSmallAttachmentModels.Marked attached) (movedRoof base small roof sub) // name.value.old = oldSection} =>
      fromRanked base small (movedRoof base small roof sub) oldSection oldSplits name.val name.property)
    (Subtype.ext (p := fun name => name.value.old = oldSection) (a1 := ⟨_, preserve⟩) (a2 := ⟨_, rfl⟩) same)).trans
      (fromRanked_toRanked base small (movedRoof base small roof sub) oldSection oldSplits moved))

end
end NatCubical.Glue.Sections.SignatureNativeSmallAttachmentRankedSections
