import CubicalRussellEquivPath
import CubicalIdentityFibreExtension

namespace NatCubical.Glue.Sections

open BoundSides (CubeSub)

namespace Data

variable {context : Presheaf} {face : Face context} {data : Data context face}

theorem FibreBoundary.piece_parameter {d e : Nat} {base : data.Base.At d} {extent : Extent d}
    (boundary : FibreBoundary (data := data) base extent) (sub : CubeSub d e) (active : extent.holds sub) :
    data.partOver.apply (boundary.piece.value sub active) = context.restrict (data.baseOver.apply base) sub := by
  let piece := boundary.piece.value sub active
  let path := boundary.path.value sub active
  calc
    data.partOver.apply piece = data.baseOver.apply (data.forward.apply piece) := (data.over piece).symm
    _ = data.baseOver.apply (data.Base.restrict path (CubeSub.close true)) := congrArg data.baseOver.apply (boundary.upper sub active).symm
    _ = context.restrict (data.baseOver.apply path) (CubeSub.close true) := (data.baseOver.natural path _).symm
    _ = context.restrict (data.baseOver.apply base) sub := by
      rw [boundary.pathAt sub active, context.compose, cube_compose, weaken_close, cube_right_identity]

theorem FibrePoint.piece_parameter {d : Nat} {base : data.Base.At d}
    (point : FibrePoint (data := data) base) : data.partOver.apply point.piece = data.baseOver.apply base := by
  calc
    data.partOver.apply point.piece = data.baseOver.apply (data.forward.apply point.piece) := (data.over point.piece).symm
    _ = data.baseOver.apply (data.Base.restrict point.path (CubeSub.close true)) := congrArg data.baseOver.apply point.upper.symm
    _ = context.restrict (data.baseOver.apply point.path) (CubeSub.close true) := (data.baseOver.natural point.path _).symm
    _ = data.baseOver.apply base := (congrArg (fun line => context.restrict line (CubeSub.close true)) point.pathAt).trans
      (restrict_weaken_close context _ true)

end Data

namespace Russell

universe u

variable (A B : RussellCode.{u} d)
variable (left : FamilyMap A.family.projection B.family.projection (Map.identityMap (representable d)))

abbrev uaPatchedInput :=
  uaGlueInput A B (uaPatchedForward A B left) (uaPatchedForward_over A B left)

abbrev uaPatchData := (uaPatchedInput A B left).glueData

abbrev uaBranchData (side : Bool) :=
  Data.fullFibreData (uaBranchForward A B left side)

namespace UAPatch

variable {A B left}
variable {e f : Nat} {base : (uaBase B).family.total.At e} {extent : Extent e}
variable (boundary : Data.FibreBoundary (data := uaPatchData A B left) base extent)
variable (active : (uaExtent d).asFace.holds base.1)

abbrev faceParameter : (uaContext d).At e := ⟨base.1, active⟩

abbrev projectBase := (B.family.reindexFamilyMap (uaExterior d)).value

theorem side_on_piece (sub : CubeSub e f) (visible : extent.holds sub) :
    uaSide (boundary.piece.value sub visible).1 = uaSide (faceParameter active) := by
  have named : (boundary.piece.value sub visible).1 = (uaContext d).restrict (faceParameter active) sub :=
    Subtype.ext (boundary.piece_parameter sub visible)
  exact (congrArg uaSide named).trans (uaSide_natural _ sub)

variable (side : Bool) (chosen : uaSide (faceParameter active) = side)

def projectPiece (sub : CubeSub e f) (visible : extent.holds sub) :
    (if side then B else A).family.total.At f :=
  uaBranchMember A B side (boundary.piece.value sub visible) ((side_on_piece boundary active sub visible).trans chosen)

private theorem branchMember_eq {first next : (uaPart A B).family.total.At f}
    (same : first = next) (before : uaSide first.1 = side) (after : uaSide next.1 = side) :
    uaBranchMember A B side first before = uaBranchMember A B side next after := by
  subst next
  rfl

theorem projectPiece_natural {g : Nat} (sub : CubeSub e f) (next : CubeSub f g)
    (before : extent.holds sub) (after : extent.holds (sub.thenDo next)) :
    (if side then B else A).family.total.restrict (projectPiece boundary active side chosen sub before) next =
      projectPiece boundary active side chosen (sub.thenDo next) after := by
  refine (uaBranchMember_natural A B side (boundary.piece.value sub before) _ next).trans ?_
  exact branchMember_eq side (boundary.piece.natural sub next before after) _ _

theorem projectPiece_congruent {sub next : CubeSub e f} (same : CubeEquivalent sub next)
    (before : extent.holds sub) (after : extent.holds next) :
    projectPiece boundary active side chosen sub before = projectPiece boundary active side chosen next after :=
  branchMember_eq side (boundary.piece.congruent same before after) _ _

def projectBoundary :
    Data.FibreBoundary (data := uaBranchData A B left side) (projectBase.apply base) extent where
  piece :=
    { value := projectPiece boundary active side chosen
      natural := fun sub next before after => projectPiece_natural boundary active side chosen sub next before after
      congruent := fun same before after => projectPiece_congruent boundary active side chosen same before after }
  path := boundary.path.map projectBase
  pathAt sub visible := by
    change (uaExterior d).apply (boundary.path.value sub visible).1 =
      (representable d).restrict ((uaExterior d).apply base.1) (sub.thenDo CubeSub.weaken)
    exact (congrArg (uaExterior d).apply (boundary.pathAt sub visible)).trans ((uaExterior d).natural _ _).symm
  lower sub visible := by
    change B.family.total.restrict (projectBase.apply (boundary.path.value sub visible)) (CubeSub.close false) =
      B.family.total.restrict (projectBase.apply base) sub
    exact (projectBase.natural _ _).trans
      ((congrArg projectBase.apply (boundary.lower sub visible)).trans (projectBase.natural _ _).symm)
  upper sub visible := by
    change B.family.total.restrict (projectBase.apply (boundary.path.value sub visible)) (CubeSub.close true) =
      (uaBranchForward A B left side).value.apply (projectPiece boundary active side chosen sub visible)
    exact (projectBase.natural _ _).trans
      ((congrArg projectBase.apply (boundary.upper sub visible)).trans
        (uaPatchedForward_value A B left side (boundary.piece.value sub visible)
          ((side_on_piece boundary active sub visible).trans chosen)))

theorem projectBoundary_pull (sub : CubeSub e f)
    (after : (uaExtent d).asFace.holds ((uaBase B).family.total.restrict base sub).1) :
    HEq ((projectBoundary boundary active side chosen).pull sub)
      (projectBoundary (boundary.pull sub) after side ((uaSide_natural (faceParameter active) sub).trans chosen)) := by
  apply Data.FibreBoundary.heq_fields (projectBase.natural base sub) rfl
  · intro g next before after
    rfl
  · intro g next before after
    rfl

section LiftPoint

variable (point : Data.FibrePoint (data := uaBranchData A B left side) (projectBase.apply base))

def liftPiece : (uaPart A B).family.total.At e :=
  (uaBranchMap A B side).value.apply point.piece

include chosen in
theorem liftPiece_parameter :
    (liftPiece side point).1 = faceParameter active := by
  refine ((uaBranchMap A B side).over point.piece).trans ?_
  refine (congrArg (uaEndpointMap d side).apply point.piece_parameter).trans ?_
  have factors := uaEndpoint_factor (faceParameter active)
  rw [chosen] at factors
  exact factors

private theorem branch_liftPiece :
    uaBranchMember A B side (liftPiece side point) ((congrArg uaSide (liftPiece_parameter active side chosen point)).trans chosen) =
      point.piece := by
  apply (uaBranchLift A B side).ext
  · exact (uaBranchMember_parameter A B side _ _).trans
      ((congrArg (uaPartExterior d).apply (liftPiece_parameter active side chosen point)).trans point.piece_parameter.symm)
  · exact uaBranchMember_value A B side _ _

def liftPath : (uaBase B).family.total.At (e+1) :=
  (B.family.reindexLift (uaExterior d)).lift
    ((representable (d+1)).restrict base.1 CubeSub.weaken) point.path
    (point.pathAt.trans ((uaExterior d).natural base.1 CubeSub.weaken))

theorem liftPath_parameter :
    (liftPath side point).1 = (representable (d+1)).restrict base.1 CubeSub.weaken := rfl

theorem liftPath_value :
    projectBase.apply (liftPath side point) = point.path :=
  (B.family.reindexLift (uaExterior d)).lift_value _ _ _

def liftPoint : Data.FibrePoint (data := uaPatchData A B left) base where
  piece := liftPiece side point
  path := liftPath side point
  pathAt := liftPath_parameter side point
  lower := by
    apply (B.family.reindexLift (uaExterior d)).ext
    · exact restrict_weaken_close (representable (d+1)) base.1 false
    · exact (projectBase.natural (liftPath side point) (CubeSub.close false)).symm.trans
        ((congrArg (fun path => B.family.total.restrict path (CubeSub.close false)) (liftPath_value side point)).trans point.lower)
  upper := by
    apply (B.family.reindexLift (uaExterior d)).ext
    · exact (restrict_weaken_close (representable (d+1)) base.1 true).trans
        (congrArg Subtype.val (liftPiece_parameter active side chosen point)).symm
    · exact (projectBase.natural (liftPath side point) (CubeSub.close true)).symm.trans
        ((congrArg (fun path => B.family.total.restrict path (CubeSub.close true)) (liftPath_value side point)).trans
          (point.upper.trans
            ((congrArg (uaBranchForward A B left side).value.apply (branch_liftPiece active side chosen point).symm).trans
              (uaPatchedForward_value A B left side _ _).symm)))

end LiftPoint

abbrev leftExtensionType :=
  Data.FibreExtension (data := Data.fullFibreData left) (cof := Cofibrations.original)

def branchExtension (leftExtension : leftExtensionType (left := left)) (side : Bool) :
    Data.FibreExtension (data := uaBranchData A B left side) (cof := Cofibrations.original) := by
  cases side
  · exact leftExtension
  · exact Data.identityFibreExtension B.kan.cchmFilling

variable (leftExtension : leftExtensionType (left := left)) (allowed : Cofibrations.original.allows extent)

def chosenPoint :
    Data.FibrePoint (data := uaBranchData A B left side) (projectBase.apply base) :=
  (branchExtension leftExtension side).extend _ _ True.intro allowed (projectBoundary boundary active side chosen)

def extendOn : Data.FibrePoint (data := uaPatchData A B left) base :=
  liftPoint active side chosen (chosenPoint boundary active side chosen leftExtension allowed)

theorem extendOn_choice {one other : Bool}
    (before : uaSide (faceParameter active) = one) (after : uaSide (faceParameter active) = other) :
    extendOn boundary active one before leftExtension allowed =
      extendOn boundary active other after leftExtension allowed := by
  have same := before.symm.trans after
  cases same
  rfl

theorem extendOn_pieceBoundary (sub : CubeSub e f) (visible : extent.holds sub) :
    (uaPart A B).family.total.restrict (extendOn boundary active side chosen leftExtension allowed).piece sub =
      boundary.piece.value sub visible := by
  let point := chosenPoint boundary active side chosen leftExtension allowed
  exact ((uaBranchMap A B side).value.natural point.piece sub).trans
    ((congrArg (uaBranchMap A B side).value.apply
      ((branchExtension leftExtension side).pieceBoundary _ _ True.intro allowed _ sub visible)).trans
      (uaBranchMember_value A B side (boundary.piece.value sub visible)
        ((side_on_piece boundary active sub visible).trans chosen)))

theorem extendOn_pathBoundary (sub : CubeSub e f) (visible : extent.holds sub) :
    (uaBase B).family.total.restrict (extendOn boundary active side chosen leftExtension allowed).path sub.lift =
      boundary.path.value sub visible := by
  let point := chosenPoint boundary active side chosen leftExtension allowed
  apply (B.family.reindexLift (uaExterior d)).ext
  · change (representable (d+1)).restrict ((representable (d+1)).restrict base.1 CubeSub.weaken) sub.lift =
        (boundary.path.value sub visible).1
    exact (restrict_weaken_lift (representable (d+1)) base.1 sub).trans
      (((representable (d+1)).compose base.1 sub CubeSub.weaken).trans (boundary.pathAt sub visible).symm)
  · exact (projectBase.natural (liftPath side point) sub.lift).symm.trans
      ((congrArg (fun value => B.family.total.restrict value sub.lift) (liftPath_value side point)).trans
        ((branchExtension leftExtension side).pathBoundary _ _ True.intro allowed _ sub visible))

section Natural

variable (sub : CubeSub e f)
variable (after : (uaExtent d).asFace.holds ((uaBase B).family.total.restrict base sub).1)

private abbrev movedChoice := (uaSide_natural (faceParameter active) sub).trans chosen

private theorem chosenPoint_pieceNatural :
    (if side then B else A).family.total.restrict (chosenPoint boundary active side chosen leftExtension allowed).piece sub =
      (chosenPoint (boundary.pull sub) after side (movedChoice active side chosen sub) leftExtension
        (Cofibrations.original.pull allowed sub)).piece := by
  let extension := branchExtension leftExtension side
  exact (extension.pieceNatural _ _ True.intro allowed _ sub True.intro).trans
    (extension.piece_congr (projectBase.natural base sub) rfl
      (projectBoundary_pull boundary active side chosen sub after) True.intro True.intro _ _)

private theorem chosenPoint_pathNatural :
    B.family.total.restrict (chosenPoint boundary active side chosen leftExtension allowed).path sub.lift =
      (chosenPoint (boundary.pull sub) after side (movedChoice active side chosen sub) leftExtension
        (Cofibrations.original.pull allowed sub)).path := by
  let extension := branchExtension leftExtension side
  exact (extension.pathNatural _ _ True.intro allowed _ sub True.intro).trans
    (extension.path_congr (projectBase.natural base sub) rfl
      (projectBoundary_pull boundary active side chosen sub after) True.intro True.intro _ _)

theorem extendOn_pieceNatural :
    (uaPart A B).family.total.restrict (extendOn boundary active side chosen leftExtension allowed).piece sub =
      (extendOn (boundary.pull sub) after side (movedChoice active side chosen sub) leftExtension
        (Cofibrations.original.pull allowed sub)).piece := by
  let point := chosenPoint boundary active side chosen leftExtension allowed
  exact ((uaBranchMap A B side).value.natural point.piece sub).trans
    (congrArg (uaBranchMap A B side).value.apply (chosenPoint_pieceNatural boundary active side chosen leftExtension allowed sub after))

theorem extendOn_pathNatural :
    (uaBase B).family.total.restrict (extendOn boundary active side chosen leftExtension allowed).path sub.lift =
      (extendOn (boundary.pull sub) after side (movedChoice active side chosen sub) leftExtension
        (Cofibrations.original.pull allowed sub)).path := by
  let point := chosenPoint boundary active side chosen leftExtension allowed
  let next := chosenPoint (boundary.pull sub) after side (movedChoice active side chosen sub) leftExtension
    (Cofibrations.original.pull allowed sub)
  apply (B.family.reindexLift (uaExterior d)).ext
  · exact restrict_weaken_lift (representable (d+1)) base.1 sub
  · exact (projectBase.natural (liftPath side point) sub.lift).symm.trans
      ((congrArg (fun path => B.family.total.restrict path sub.lift) (liftPath_value side point)).trans
        ((chosenPoint_pathNatural boundary active side chosen leftExtension allowed sub after).trans
          (liftPath_value side next).symm))

end Natural


end UAPatch

/-- The actual two-face equivalence system. Under restriction the
    selected branch stays fixed, so all marked pieces and paths retain
    the original natural extension equations. -/
def uaPatchedExtension (leftExtension : UAPatch.leftExtensionType (left := left)) :
    Data.FibreExtension (data := uaPatchData A B left) (cof := Cofibrations.original) where
  extend _ _ active allowed boundary :=
    UAPatch.extendOn boundary active (uaSide (UAPatch.faceParameter active)) rfl leftExtension allowed
  pieceBoundary _ _ active allowed boundary sub visible :=
    UAPatch.extendOn_pieceBoundary boundary active _ rfl leftExtension allowed sub visible
  pathBoundary _ _ active allowed boundary sub visible :=
    UAPatch.extendOn_pathBoundary boundary active _ rfl leftExtension allowed sub visible
  pieceNatural _ _ active allowed boundary sub after :=
    (UAPatch.extendOn_pieceNatural boundary active _ rfl leftExtension allowed sub after).trans
      (congrArg Data.FibrePoint.piece (UAPatch.extendOn_choice (boundary.pull sub) after leftExtension _ _ rfl))
  pathNatural _ _ active allowed boundary sub after :=
    (UAPatch.extendOn_pathNatural boundary active _ rfl leftExtension allowed sub after).trans
      (congrArg Data.FibrePoint.path (UAPatch.extendOn_choice (boundary.pull sub) after leftExtension _ _ rfl))

/-- Convert one actual relative equivalence to a code path with the
    exact original endpoint codes. -/
def uaPathOfEquivalence (leftExtension : UAPatch.leftExtensionType (left := left)) :
    (pathOfCodes A B).Member (genericCube d) :=
  uaPath A B (uaPatchedForward A B left) (uaPatchedForward_over A B left)
    (uaPatchedExtension A B left leftExtension)


end Russell
end NatCubical.Glue.Sections
