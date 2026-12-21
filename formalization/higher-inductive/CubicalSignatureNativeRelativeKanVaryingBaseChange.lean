import CubicalSignatureNativeRelativeKanForward

namespace NatCubical.Glue.Sections.SignatureNativeRelativeKanVaryingBaseChange

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower (Object Move)
open SignatureNativeRelativeKanBoxBaseChange (pullback pullbackMove)
open SignatureNativeRelativeKanCompletion (free)
open SignatureNativeRelativeKanCompletionBaseChange (comparison)
open SignatureNativeRelativeKanForward (forward forward_congr forward_comp)

universe u

noncomputable section

variable {A A' B B' : Context.{u}} {left : Map A' A} {right : Map B' B}
  {bottom : Map A B} {top : Map A' B'} {X : Object A} {Y : Object B}

/-- Change both result bases in an actual family map. Both coordinates
of a probe in the literal pullback are carried along the given square. -/
def pulledMap (square : left.thenMap bottom = top.thenMap right)
    (move : FamilyMap X.project Y.project bottom) :
    FamilyMap (pullback left X).project (pullback right Y).project top where
  value := ⟨fun point => ⟨(top.apply point.val.1, move.value.apply point.val.2),
    (move.over point.val.2).trans ((congrArg bottom.apply point.property).trans
      (congrArg (fun map => map.apply point.val.1) square))⟩,
    fun point sub => Subtype.ext (Prod.ext (top.natural point.val.1 sub) (move.value.natural point.val.2 sub))⟩
  over _ := rfl

variable (left X) in
/-- The projection of the fixed-base completion comparison is exactly
the arbitrary-base extension of the original pullback projection. -/
theorem comparison_projection :
    (comparison left X).val.thenMap ((free X).carrier.project.pullbackForget left) =
      (forward (X := pullback left X) (Y := X) (X.project.pullbackFamilyMap left)).value := rfl

variable (square : left.thenMap bottom = top.thenMap right)
  (move : FamilyMap X.project Y.project bottom)

private theorem projections_commute :
    ((forward (X := pullback left X) (Y := X) (X.project.pullbackFamilyMap left)).value).thenMap
        (forward (X := X) (Y := Y) move).value =
      ((forward (X := pullback left X) (Y := pullback right Y) (pulledMap square move)).value).thenMap
        (forward (X := pullback right Y) (Y := Y) (Y.project.pullbackFamilyMap right)).value := by
  let before := X.project.pullbackFamilyMap left
  let after := Y.project.pullbackFamilyMap right
  have old : (before.thenFamily move).value = ((pulledMap square move).thenFamily after).value := rfl
  exact (congrArg FamilyMap.value (forward_comp (X := pullback left X) (Y := X) (Z := Y) before move)).symm.trans
    ((forward_congr (X := pullback left X) (Y := Y) square (before.thenFamily move)
      ((pulledMap square move).thenFamily after) old).trans
      (congrArg FamilyMap.value
        (forward_comp (X := pullback left X) (Y := pullback right Y) (Z := Y) (pulledMap square move) after)))

/-- The chosen comparison between completion and pulling back is
strictly natural for a commuting square of arbitrary result-base maps.
The equality is in the literal pullback and keeps both coordinates. -/
theorem comparison_natural :
    (comparison left X).val.thenMap (pulledMap square (forward (X := X) (Y := Y) move)).value =
      (forward (X := pullback left X) (Y := pullback right Y) (pulledMap square move)).value.thenMap
        (comparison right Y).val := by
  apply Map.equal_of_apply_eq
  intro d point
  apply Subtype.ext
  apply Prod.ext
  · let mapped := forward (X := pullback left X) (Y := pullback right Y) (pulledMap square move)
    exact (congrArg top.apply (congrArg (fun map => map.apply point) (comparison left X).property)).trans
      ((mapped.over point).symm.trans
        (congrArg (fun map => map.apply (mapped.value.apply point)) (comparison right Y).property).symm)
  · have second := projections_commute square move
    rw [← comparison_projection left X, ← comparison_projection right Y] at second
    exact congrArg (fun map => map.apply point) second

section Iterated

variable {C : Context.{u}} (first : Map C A) (next : Map A B) (object : Object B)

/-- Remove the redundant intermediate base coordinate in a pair of
literal pullbacks. The remaining base coordinate is untouched. -/
def flatten : Move (pullback first (pullback next object)) (pullback (first.thenMap next) object) where
  val := ⟨fun point => ⟨(point.val.1, point.val.2.val.2), point.val.2.property.trans
    (congrArg next.apply point.property)⟩, fun _ _ => Subtype.ext rfl⟩
  property := rfl

def unflatten : Move (pullback (first.thenMap next) object) (pullback first (pullback next object)) where
  val := ⟨fun point => ⟨(point.val.1, ⟨(first.apply point.val.1, point.val.2), point.property⟩), rfl⟩,
    fun point sub => Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext (first.natural point.val.1 sub) rfl)))⟩
  property := rfl

theorem flatten_unflatten : (flatten first next object).thenDo (unflatten first next object) = Move.id _ :=
  Subtype.ext (Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext point.property.symm rfl))))

theorem unflatten_flatten : (unflatten first next object).thenDo (flatten first next object) = Move.id _ :=
  Subtype.ext (Map.equal_of_apply_eq fun _ => Subtype.ext rfl)

private def asFamily {U V : Object C} (move : Move U V) : FamilyMap U.project V.project (Map.identityMap C) :=
  ⟨move.val, fun point => congrArg (fun name => name.apply point) move.property⟩

/-- Pulling a completed family back twice or along the composite
gives the same comparison under the exact pullback coordinates. -/
theorem comparison_iterated :
    ((comparison first (pullback next object)).val.thenMap
      (pullbackMove first (comparison next object)).val).thenMap (flatten first next (free object).carrier).val =
      (forward (X := pullback first (pullback next object)) (Y := pullback (first.thenMap next) object)
        (asFamily (flatten first next object))).value.thenMap (comparison (first.thenMap next) object).val := by
  let raw := object.project.pullbackFamilyMap next
  let renamed := forward (X := pullback next object) (Y := object) raw
  have read := comparison_natural (X := pullback next object) (Y := object)
    (left := first) (right := first.thenMap next) (top := Map.identityMap C) rfl raw
  have projected :
      (pulledMap (left := first) (right := first.thenMap next) (top := Map.identityMap C) rfl renamed).value =
        (pullbackMove first (comparison next object)).val.thenMap (flatten first next (free object).carrier).val := by
    apply Map.equal_of_apply_eq
    intro d point
    exact Subtype.ext (Prod.ext rfl
      (congrArg (fun name => name.apply point.val.2) (comparison_projection next object)).symm)
  exact (congrArg (comparison first (pullback next object)).val.thenMap projected).symm.trans read

end Iterated

end
end NatCubical.Glue.Sections.SignatureNativeRelativeKanVaryingBaseChange
