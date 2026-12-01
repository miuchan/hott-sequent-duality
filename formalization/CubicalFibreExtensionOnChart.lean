import CubicalFibreExtensionPatching
import CubicalGlueComparisonKan
import CubicalGlueFibreBaseChange

namespace NatCubical.Glue.Sections

open BoundSides (CubeSub)

universe u v w z

namespace FamilyMap.Lift

variable {before : Presheaf.{u}} {after : Presheaf.{v}}
variable {small : Presheaf.{w}} {large : Presheaf.{z}}
variable {a : Map before small} {b : Map after large} {embed : Map small large}
variable {map : FamilyMap a b embed} (lift : map.Lift) (drop : Map large small)

private def back {d : Nat} (value : after.At d)
    (named : embed.apply (drop.apply (b.apply value)) = b.apply value) : before.At d :=
  lift.lift (drop.apply (b.apply value)) value named.symm

private theorem back_at {d : Nat} (value : after.At d) (named) :
    a.apply (lift.back drop value named) = drop.apply (b.apply value) :=
  lift.lift_parameter _ _ named.symm

private theorem back_value {d : Nat} (value : after.At d) (named) :
    map.value.apply (lift.back drop value named) = value :=
  lift.lift_value _ _ named.symm

private theorem back_natural {d e : Nat} (value : after.At d) (named) (sub : CubeSub d e) (moved) :
    before.restrict (lift.back drop value named) sub = lift.back drop (after.restrict value sub) moved := by
  apply lift.ext
  · rw [← a.natural, lift.back_at, lift.back_at, drop.natural, b.natural]
  · rw [← map.value.natural, lift.back_value, lift.back_value]

private theorem back_of_map {d : Nat} (value : before.At d) (named)
    (sectionLaw : ∀ {e} (parameter : small.At e), drop.apply (embed.apply parameter) = parameter) :
    lift.back drop (map.value.apply value) named = value := by
  apply lift.ext
  · rw [lift.back_at, map.over, sectionLaw]
  · exact lift.back_value _ _ _

end FamilyMap.Lift

namespace Data.GlueComparison

variable {small : Presheaf.{w}} {large : Presheaf.{z}} {smallFace : Face small} {largeFace : Face large}
variable {first : Data.{w,u} small smallFace} {next : Data.{z,v} large largeFace} {embed : Map small large}
variable (compare : GlueComparison first next embed)
variable (baseLift : compare.base.Lift) (partLift : compare.part.Lift)
variable (drop : Map large small)
variable {cof : Cofibrations} (chart : CofibrantParameterFace cof next.Base)

section Covered

variable (covered : ∀ {d} (base : next.Base.At d), chart.Holds base →
  embed.apply (drop.apply (next.baseOver.apply base)) = next.baseOver.apply base)

variable {d e f : Nat} {base : next.Base.At d} {extent : Extent d}
variable (here : chart.Holds base)

include chart covered here in
private theorem cover_restrict (sub : CubeSub d e) :
    embed.apply (drop.apply (large.restrict (next.baseOver.apply base) sub)) =
      large.restrict (next.baseOver.apply base) sub := by
  rw [next.baseOver.natural]
  exact covered _ (chart.stable here sub)

include chart covered here in
private theorem cover_piece (boundary : FibreBoundary (data := next) base extent)
    (sub : CubeSub d e) (visible : extent.holds sub) :
    embed.apply (drop.apply (next.partOver.apply (boundary.piece.value sub visible))) =
      next.partOver.apply (boundary.piece.value sub visible) := by
  rw [boundary.pieceAt sub visible]
  exact cover_restrict drop chart covered here sub

include chart covered here in
private theorem cover_path (boundary : FibreBoundary (data := next) base extent)
    (sub : CubeSub d e) (visible : extent.holds sub) :
    embed.apply (drop.apply (next.baseOver.apply (boundary.path.value sub visible))) =
      next.baseOver.apply (boundary.path.value sub visible) := by
  rw [boundary.pathAt sub visible]
  exact cover_restrict drop chart covered here (sub.thenDo CubeSub.weaken)

private def oldBase : first.Base.At d := baseLift.back drop base (covered base here)

private theorem oldBase_at : first.baseOver.apply (oldBase compare baseLift drop chart covered here) =
    drop.apply (next.baseOver.apply base) :=
  baseLift.back_at drop base _

private theorem oldBase_supported (active : largeFace.holds (next.baseOver.apply base)) :
    smallFace.holds (first.baseOver.apply (oldBase compare baseLift drop chart covered here)) := by
  apply (compare.face _).mpr
  rw [oldBase_at, covered base here]
  exact active

variable (boundary : FibreBoundary (data := next) base extent)

private def oldPiece (sub : CubeSub d e) (visible : extent.holds sub) : first.Part.At e :=
  partLift.back drop (boundary.piece.value sub visible) (cover_piece drop chart covered here boundary sub visible)

private def oldPath (sub : CubeSub d e) (visible : extent.holds sub) : first.Base.At (e+1) :=
  baseLift.back drop (boundary.path.value sub visible) (cover_path drop chart covered here boundary sub visible)

private theorem oldPiece_natural (sub : CubeSub d e) (nextSub : CubeSub e f)
    (visible : extent.holds sub) (later : extent.holds (sub.thenDo nextSub)) :
    first.Part.restrict (oldPiece compare partLift drop chart covered here boundary sub visible) nextSub =
      oldPiece compare partLift drop chart covered here boundary (sub.thenDo nextSub) later := by
  unfold oldPiece
  refine (partLift.back_natural drop _ _ nextSub ?_).trans ?_
  · rw [boundary.piece.natural sub nextSub visible later]
    exact cover_piece drop chart covered here boundary _ _
  · generalize boundary.piece.natural sub nextSub visible later = eq
    congr 1

private theorem oldPath_natural (sub : CubeSub d e) (nextSub : CubeSub e f)
    (visible : extent.holds sub) (later : extent.holds (sub.thenDo nextSub)) :
    first.Base.restrict (oldPath compare baseLift drop chart covered here boundary sub visible) nextSub.lift =
      oldPath compare baseLift drop chart covered here boundary (sub.thenDo nextSub) later := by
  unfold oldPath
  refine (baseLift.back_natural drop _ _ nextSub.lift ?_).trans ?_
  · rw [boundary.path.natural sub nextSub visible later]
    exact cover_path drop chart covered here boundary _ _
  · generalize boundary.path.natural sub nextSub visible later = eq
    congr 1

private def oldBoundary :
    FibreBoundary (data := first) (oldBase compare baseLift drop chart covered here) extent where
  piece :=
    { value := oldPiece compare partLift drop chart covered here boundary
      natural := oldPiece_natural compare partLift drop chart covered here boundary
      congruent := fun same visible later => by
        unfold oldPiece
        congr 1
        exact boundary.piece.congruent same visible later }
  path :=
    { value := oldPath compare baseLift drop chart covered here boundary
      natural := oldPath_natural compare baseLift drop chart covered here boundary
      congruent := fun same visible later => by
        unfold oldPath
        congr 1
        exact boundary.path.congruent same visible later }
  pathAt sub visible := by
    change first.baseOver.apply (oldPath compare baseLift drop chart covered here boundary sub visible) = _
    unfold oldPath
    rw [baseLift.back_at, boundary.pathAt, oldBase_at, drop.natural]
  lower sub visible := by
    change first.Base.restrict (oldPath compare baseLift drop chart covered here boundary sub visible) (CubeSub.close false) =
      first.Base.restrict (oldBase compare baseLift drop chart covered here) sub
    apply baseLift.ext
    · rw [← first.baseOver.natural, ← first.baseOver.natural, oldBase_at]
      unfold oldPath
      rw [baseLift.back_at, boundary.pathAt, ← drop.natural, small.compose, cube_compose,
        weaken_close, cube_right_identity]
    · rw [← compare.base.value.natural, ← compare.base.value.natural]
      unfold oldPath oldBase
      rw [baseLift.back_value, baseLift.back_value]
      exact boundary.lower sub visible
  upper sub visible := by
    change first.Base.restrict (oldPath compare baseLift drop chart covered here boundary sub visible) (CubeSub.close true) =
      first.forward.apply (oldPiece compare partLift drop chart covered here boundary sub visible)
    apply baseLift.ext
    · rw [← first.baseOver.natural, first.over]
      unfold oldPath oldPiece
      rw [baseLift.back_at, partLift.back_at, boundary.pathAt, boundary.pieceAt, ← drop.natural, ← drop.natural,
        small.compose, cube_compose, weaken_close, cube_right_identity]
    · rw [← compare.base.value.natural, compare.forward]
      unfold oldPath oldPiece
      rw [baseLift.back_value, partLift.back_value]
      exact boundary.upper sub visible

private theorem oldBase_natural (sub : CubeSub d e) :
    first.Base.restrict (oldBase compare baseLift drop chart covered here) sub =
      oldBase compare baseLift drop chart covered (chart.stable here sub) :=
  baseLift.back_natural drop base _ sub _

private theorem oldBoundary_pull (sub : CubeSub d e) :
    HEq ((oldBoundary compare baseLift partLift drop chart covered here boundary).pull sub)
      (oldBoundary compare baseLift partLift drop chart covered (chart.stable here sub) (boundary.pull sub)) := by
  apply FibreBoundary.heq_fields (oldBase_natural compare baseLift drop chart covered here sub) rfl
  · intros
    rfl
  · intros
    rfl

variable (extension : FibreExtension (data := first) (cof := cof))
variable (active : largeFace.holds (next.baseOver.apply base)) (allowed : cof.allows extent)

private def oldResult : FibrePoint (data := first) (oldBase compare baseLift drop chart covered here) :=
  extension.extend _ _ (oldBase_supported compare baseLift drop chart covered here active) allowed
    (oldBoundary compare baseLift partLift drop chart covered here boundary)

private def newResult : FibrePoint (data := next) base where
  piece := compare.part.value.apply (oldResult compare baseLift partLift drop chart covered here boundary extension active allowed).piece
  path := compare.base.value.apply (oldResult compare baseLift partLift drop chart covered here boundary extension active allowed).path
  pathAt := by
    let point := oldResult compare baseLift partLift drop chart covered here boundary extension active allowed
    change next.baseOver.apply (compare.base.value.apply point.path) = _
    rw [compare.base.over, point.pathAt, oldBase_at, ← embed.natural, covered base here]
  lower := by
    let point := oldResult compare baseLift partLift drop chart covered here boundary extension active allowed
    change next.Base.restrict (compare.base.value.apply point.path) (CubeSub.close false) = _
    rw [compare.base.value.natural, point.lower]
    exact baseLift.back_value drop base _
  upper := by
    let point := oldResult compare baseLift partLift drop chart covered here boundary extension active allowed
    change next.Base.restrict (compare.base.value.apply point.path) (CubeSub.close true) =
      next.forward.apply (compare.part.value.apply point.piece)
    rw [compare.base.value.natural, point.upper]
    exact compare.forward point.piece

private theorem newResult_piece (sub : CubeSub d e) (visible : extent.holds sub) :
    next.Part.restrict (newResult compare baseLift partLift drop chart covered here boundary extension active allowed).piece sub =
      boundary.piece.value sub visible := by
  change next.Part.restrict (compare.part.value.apply _) sub = _
  refine (compare.part.value.natural _ _).trans ?_
  refine (congrArg compare.part.value.apply (extension.pieceBoundary _ _
    (oldBase_supported compare baseLift drop chart covered here active) allowed
    (oldBoundary compare baseLift partLift drop chart covered here boundary) sub visible)).trans ?_
  exact partLift.back_value drop _ (cover_piece drop chart covered here boundary sub visible)

private theorem newResult_path (sub : CubeSub d e) (visible : extent.holds sub) :
    next.Base.restrict (newResult compare baseLift partLift drop chart covered here boundary extension active allowed).path sub.lift =
      boundary.path.value sub visible := by
  change next.Base.restrict (compare.base.value.apply _) sub.lift = _
  refine (compare.base.value.natural _ _).trans ?_
  refine (congrArg compare.base.value.apply (extension.pathBoundary _ _
    (oldBase_supported compare baseLift drop chart covered here active) allowed
    (oldBoundary compare baseLift partLift drop chart covered here boundary) sub visible)).trans ?_
  exact baseLift.back_value drop _ (cover_path drop chart covered here boundary sub visible)

private theorem newResult_natural (sub : CubeSub d e)
    (after : largeFace.holds (next.baseOver.apply (next.Base.restrict base sub))) :
    (newResult compare baseLift partLift drop chart covered here boundary extension active allowed).pull sub =
      newResult compare baseLift partLift drop chart covered (chart.stable here sub) (boundary.pull sub)
        extension after (cof.pull allowed sub) := by
  let named := oldBase compare baseLift drop chart covered here
  let original := oldBoundary compare baseLift partLift drop chart covered here boundary
  let supported := oldBase_supported compare baseLift drop chart covered here active
  have supportedAfter : smallFace.holds (first.baseOver.apply (first.Base.restrict named sub)) :=
    first.baseOver.natural named sub ▸ smallFace.stable supported sub
  have moved := oldBase_supported compare baseLift drop chart covered (chart.stable here sub) after
  have names := oldBase_natural compare baseLift drop chart covered here sub
  have boundaries := oldBoundary_pull compare baseLift partLift drop chart covered here boundary sub
  apply eq_of_heq
  apply FibrePoint.heq_fields rfl
  · refine (compare.part.value.natural _ sub).trans ?_
    exact congrArg compare.part.value.apply
      ((extension.pieceNatural named extent supported allowed original sub supportedAfter).trans
        (extension.piece_congr names rfl boundaries supportedAfter moved _ _))
  · refine (compare.base.value.natural _ sub.lift).trans ?_
    exact congrArg compare.base.value.apply
      ((extension.pathNatural named extent supported allowed original sub supportedAfter).trans
        (extension.path_congr names rfl boundaries supportedAfter moved _ _))

end Covered

/-- Transport an exact chosen extension from a split named chart to a
    local choice on the corresponding face of the larger datum. -/
def chartSelection (covered : ∀ {d} (base : next.Base.At d), chart.Holds base →
    embed.apply (drop.apply (next.baseOver.apply base)) = next.baseOver.apply base)
    (extension : FibreExtension (data := first) (cof := cof)) :
    FibreExtension.FaceSelection (data := next) chart where
  select _ _ active here allowed boundary :=
    ⟨newResult compare baseLift partLift drop chart covered here boundary extension active allowed,
      newResult_piece compare baseLift partLift drop chart covered here boundary extension active allowed,
      newResult_path compare baseLift partLift drop chart covered here boundary extension active allowed⟩
  natural _ _ active here allowed boundary sub after _ :=
    newResult_natural compare baseLift partLift drop chart covered here boundary extension active allowed sub after

section Recovery

variable (covered : ∀ {d} (base : next.Base.At d), chart.Holds base →
  embed.apply (drop.apply (next.baseOver.apply base)) = next.baseOver.apply base)
variable (sectionLaw : ∀ {d} (parameter : small.At d), drop.apply (embed.apply parameter) = parameter)
variable {d : Nat} {base : first.Base.At d} {extent : Extent d}
variable (here : chart.Holds (compare.base.value.apply base))
variable (boundary : FibreBoundary (data := first) base extent)

include sectionLaw in
private theorem oldBase_map : oldBase compare baseLift drop chart covered here = base :=
  baseLift.back_of_map drop base _ sectionLaw

include sectionLaw in
private theorem oldBoundary_map :
    HEq (oldBoundary compare baseLift partLift drop chart covered here (compare.mapFibreBoundary boundary)) boundary := by
  apply FibreBoundary.heq_fields (oldBase_map compare baseLift drop chart covered sectionLaw here) rfl
  · intro e sub visible after
    exact partLift.back_of_map drop (boundary.piece.value sub after)
      (cover_piece drop chart covered here (compare.mapFibreBoundary boundary) sub visible) sectionLaw
  · intro e sub visible after
    exact baseLift.back_of_map drop (boundary.path.value sub after)
      (cover_path drop chart covered here (compare.mapFibreBoundary boundary) sub visible) sectionLaw

include sectionLaw in
/-- On the image of the named chart, the local choice is literally the
    image of the selected point of the original extension. -/
theorem chartSelection_preserves
    (extension : FibreExtension (data := first) (cof := cof))
    (active : smallFace.holds (first.baseOver.apply base))
    (activeImage : largeFace.holds (next.baseOver.apply (compare.base.value.apply base)))
    (allowed : cof.allows extent) :
    let original := extension.extend base extent active allowed boundary
    let selected := (compare.chartSelection baseLift partLift drop chart covered extension).select
      (compare.base.value.apply base) extent activeImage here allowed (compare.mapFibreBoundary boundary)
    (compare.part.value.apply original.piece, compare.base.value.apply original.path) =
      (selected.point.piece, selected.point.path) := by
  dsimp only
  have names := oldBase_map compare baseLift drop chart covered sectionLaw here
  have boundaries := oldBoundary_map compare baseLift partLift drop chart covered sectionLaw here boundary
  let activeOld := oldBase_supported compare baseLift drop chart covered here activeImage
  apply Prod.ext
  · exact congrArg compare.part.value.apply (extension.piece_congr names rfl boundaries activeOld active allowed allowed).symm
  · exact congrArg compare.base.value.apply (extension.path_congr names rfl boundaries activeOld active allowed allowed).symm

end Recovery

end Data.GlueComparison
end NatCubical.Glue.Sections
