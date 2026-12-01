import CubicalPresheafLineEquivalence

namespace NatCubical.Glue.Sections

open BoundSides (CubeSub Dimension)
open SquareAxes

private theorem restrict_weakenLift_closeLift (family : Presheaf) (value : family.At (d+1)) (side : Bool) :
    family.restrict (family.restrict value CubeSub.weaken.lift) (CubeSub.close side).lift = value := by
  rw [family.compose, CubeSub.lift_compose, weaken_close, cube_lift_identity, family.identity]

private theorem diagonal_close_lift_lower :
    CubeEquivalent ((Connection.diagonal d).thenDo (closeJ d false))
      ((CubeSub.close false).thenDo CubeSub.weaken) := by
  intro name valuation
  refine Fin.cases ?_ (fun _ => rfl) name
  change (valuation (0, true) && false) = false
  simp

namespace Kan

variable {family : Presheaf.{u}} {context : Presheaf.{v}} {over : Map family context}
variable (kan : Kan Cofibrations.original over)
variable {parameter : context.At (d+1)} {target : family.At d}
variable (targetAt : over.apply target = context.restrict parameter (CubeSub.close true))
variable (point : LineFibrePoint kan parameter target)

/-- The lower side of CCHM's backward square, with endpoints the
    backward transport and the prescribed lower fibre value. -/
def lineLowerPath : family.At (d+1) :=
  family.restrict (kan.lineReverseSquare targetAt point) (CubeSub.close false)

theorem lineLowerPath_at : over.apply (kan.lineLowerPath targetAt point) =
    context.restrict (context.restrict parameter (CubeSub.close false)) CubeSub.weaken := by
  unfold lineLowerPath
  rw [← over.natural, kan.lineReverseSquare_at, ← Box.end_restrict]

theorem lineLowerPath_zero :
    family.restrict (kan.lineLowerPath targetAt point) (CubeSub.close false) =
      kan.lineBackward parameter target targetAt := by
  unfold lineLowerPath
  refine (Box.end_restrict _ (CubeSub.close false) false).trans ?_
  rw [kan.lineReverseSquare_wall targetAt point false]
  exact kan.lineBackwardFill_lower parameter target targetAt

theorem lineLowerPath_one :
    family.restrict (kan.lineLowerPath targetAt point) (CubeSub.close true) = point.source := by
  unfold lineLowerPath
  refine (Box.end_restrict _ (CubeSub.close true) false).trans ?_
  rw [kan.lineReverseSquare_wall targetAt point true]
  exact kan.lineForwardFill_lower parameter point.source point.sourceAt

theorem lineLowerPath_natural (sub : CubeSub d e)
    (localAt : over.apply (family.restrict target sub) =
      context.restrict (context.restrict parameter sub.lift) (CubeSub.close true)) :
    family.restrict (kan.lineLowerPath targetAt point) sub.lift =
      kan.lineLowerPath localAt (point.pull sub) := by
  unfold lineLowerPath
  rw [Box.end_restrict, kan.lineReverseSquare_natural targetAt point sub localAt]

private def contractionCap : family.At ((d+1)+1) :=
  family.restrict (kan.lineLowerPath targetAt point) (Connection.diagonal d)

private theorem contractionCap_at :
    over.apply (kan.contractionCap targetAt point) =
      context.restrict (context.restrict parameter (CubeSub.close false)) (dropBoth d) := by
  unfold contractionCap
  rw [← over.natural, kan.lineLowerPath_at, context.compose]
  rfl

private theorem contractionCap_kZero :
    family.restrict (kan.contractionCap targetAt point) (CubeSub.close false) =
      family.restrict (kan.lineBackward parameter target targetAt) CubeSub.weaken := by
  unfold contractionCap
  rw [family.compose]
  exact (family.congruent _ (Connection.diagonal_lower (d := d))).trans
    ((family.compose _ _ _).symm.trans
      (congrArg (fun value => family.restrict value CubeSub.weaken) (kan.lineLowerPath_zero targetAt point)))

private theorem contractionCap_kOne :
    family.restrict (kan.contractionCap targetAt point) (CubeSub.close true) =
      kan.lineLowerPath targetAt point := by
  unfold contractionCap
  rw [family.compose]
  exact (family.congruent _ (Connection.diagonal_upper (d := d))).trans (family.identity _)

private theorem contractionCap_jZero :
    family.restrict (kan.contractionCap targetAt point) (closeJ d false) =
      family.restrict (kan.lineBackward parameter target targetAt) CubeSub.weaken := by
  unfold contractionCap
  rw [family.compose]
  exact (family.congruent _ (diagonal_close_lift_lower (d := d))).trans
    ((family.compose _ _ _).symm.trans
      (congrArg (fun value => family.restrict value CubeSub.weaken) (kan.lineLowerPath_zero targetAt point)))

private theorem contractionCap_jOne :
    family.restrict (kan.contractionCap targetAt point) (closeJ d true) =
      kan.lineLowerPath targetAt point := by
  unfold contractionCap closeJ
  rw [family.compose]
  exact (family.congruent _ (Connection.diagonal_close_lift_upper (d := d))).trans (family.identity _)

private theorem liftedLowerAt :
    over.apply (kan.lineLowerPath targetAt point) =
      context.restrict (context.restrict parameter CubeSub.weaken.lift) (CubeSub.close false) :=
  (kan.lineLowerPath_at targetAt point).trans (Box.end_restrict parameter CubeSub.weaken false)

private def contractionJOne : family.At ((d+1)+1) :=
  kan.lineForwardFill (context.restrict parameter CubeSub.weaken.lift)
    (kan.lineLowerPath targetAt point) (kan.liftedLowerAt targetAt point)

private theorem contractionJOne_wall (side : Bool) :
    family.restrict (kan.contractionJOne targetAt point) (CubeSub.close side).lift =
      kan.lineForwardFill parameter
        (family.restrict (kan.lineLowerPath targetAt point) (CubeSub.close side))
        ((over.natural _ _).symm.trans
          ((congrArg (fun value => context.restrict value (CubeSub.close side))
            (kan.lineLowerPath_at targetAt point)).trans
              (restrict_weaken_close context _ _))) := by
  have same : context.restrict (context.restrict parameter CubeSub.weaken.lift) (CubeSub.close side).lift =
      parameter := restrict_weakenLift_closeLift context parameter side
  let cap := family.restrict (kan.lineLowerPath targetAt point) (CubeSub.close side)
  have capAt : over.apply cap = context.restrict parameter (CubeSub.close false) :=
    (over.natural _ _).symm.trans
      ((congrArg (fun value => context.restrict value (CubeSub.close side))
        (kan.lineLowerPath_at targetAt point)).trans (restrict_weaken_close context _ _))
  let localAt := capAt.trans
    (congrArg (fun value => context.restrict value (CubeSub.close false)) same.symm)
  exact (kan.lineForwardFill_natural _ _ _ (CubeSub.close side) localAt).trans
    (kan.lineForwardFill_congr same cap localAt capAt)

def lineContractionBox : FourWallBox over d where
  line := parameter
  cap := kan.contractionCap targetAt point
  capAt := kan.contractionCap_at targetAt point
  wallsK side := if side then kan.lineReverseSquare targetAt point
    else (kan.lineCentreBox parameter target targetAt).fill kan
  wallsJ side := if side then kan.contractionJOne targetAt point
    else family.restrict (kan.lineBackwardFill parameter target targetAt) CubeSub.weaken.lift
  wallKAt side := by
    cases side
    · exact (kan.lineCentreBox parameter target targetAt).fill_at kan
    · exact kan.lineReverseSquare_at targetAt point
  wallJAt side := by
    cases side
    · exact (over.natural _ _).symm.trans
        (congrArg (fun value => context.restrict value CubeSub.weaken.lift)
          (kan.lineBackwardFill_at parameter target targetAt))
    · exact kan.lineForwardFill_at _ _ _
  wallKLower side := by
    cases side
    · exact ((kan.lineCentreBox parameter target targetAt).fill_lower kan).trans
        (kan.contractionCap_kZero targetAt point).symm
    · exact (kan.contractionCap_kOne targetAt point).symm
  wallJLower side := by
    cases side
    · refine (Box.end_restrict (kan.lineBackwardFill parameter target targetAt) CubeSub.weaken false).symm.trans ?_
      exact (congrArg (fun value => family.restrict value CubeSub.weaken)
        (kan.lineBackwardFill_lower parameter target targetAt)).trans (kan.contractionCap_jZero targetAt point).symm
    · exact (kan.lineForwardFill_lower _ _ _).trans (kan.contractionCap_jOne targetAt point).symm
  corners k j := by
    cases k <;> cases j
    · exact ((kan.lineCentreBox parameter target targetAt).fill_wall kan false).trans
        (restrict_weakenLift_closeLift family (kan.lineBackwardFill parameter target targetAt) false).symm
    · refine ((kan.lineCentreBox parameter target targetAt).fill_wall kan true).trans ?_
      exact (kan.lineForwardFill_cap_congr parameter (kan.lineLowerPath_zero targetAt point).symm _ _).trans
        (kan.contractionJOne_wall targetAt point false).symm
    · exact (kan.lineReverseSquare_wall targetAt point false).trans
        (restrict_weakenLift_closeLift family (kan.lineBackwardFill parameter target targetAt) true).symm
    · refine (kan.lineReverseSquare_wall targetAt point true).trans ?_
      exact (kan.lineForwardFill_cap_congr parameter (kan.lineLowerPath_one targetAt point).symm _ _).trans
        (kan.contractionJOne_wall targetAt point true).symm

end Kan

namespace FourWallBox

variable {family : Presheaf.{u}} {context : Presheaf.{v}} {over : Map family context}
variable (input : FourWallBox over d) (kan : Kan Cofibrations.original over)

def composite : family.At ((d+1)+1) := kan.compose input.box input.allowed

theorem composite_k (side : Bool) :
    family.restrict (input.composite kan) (CubeSub.close side) =
      family.restrict (input.wallsK side) (CubeSub.close true) := by
  let sub : CubeSub ((d+1)+1) (d+1) := CubeSub.close side
  have active : (onK d side).holds sub := Extent.newest_close_active (d+1) side
  have visible : ((kBoundary d).union (jBoundary d)).holds sub := Or.inl (by
    cases side
    · exact Or.inl active
    · exact Or.inr active)
  refine (kan.onSide input.box input.allowed sub visible).trans ?_
  change family.restrict (input.side.value sub visible) (CubeSub.close true) = _
  rw [input.side_k side sub active visible]
  change family.restrict (family.restrict (input.wallsK side) (CubeSub.identity : CubeSub (d+1) (d+1)).lift)
    (CubeSub.close true) = _
  rw [cube_lift_identity, family.identity]

theorem composite_j (side : Bool) :
    family.restrict (input.composite kan) (closeJ d side) =
      family.restrict (input.wallsJ side) (CubeSub.close true) := by
  let sub := closeJ d side
  have active : (onJ d side).holds sub := onJ_close d side
  have visible : ((kBoundary d).union (jBoundary d)).holds sub := Or.inr (by
    cases side
    · exact Or.inl active
    · exact Or.inr active)
  refine (kan.onSide input.box input.allowed sub visible).trans ?_
  change family.restrict (input.side.value sub visible) (CubeSub.close true) = _
  rw [input.side_j side sub active visible]
  change family.restrict (family.restrict (input.wallsJ side) ((dropJ d).thenDo (closeJ d side)).lift)
    (CubeSub.close true) = _
  rw [dropJ_close, cube_lift_identity, family.identity]

end FourWallBox

namespace Kan

variable {family : Presheaf.{u}} {context : Presheaf.{v}} {over : Map family context}
variable (kan : Kan Cofibrations.original over)
variable {parameter : context.At (d+1)} {target : family.At d}
variable (targetAt : over.apply target = context.restrict parameter (CubeSub.close true))
variable (point : LineFibrePoint kan parameter target)

/-- The upper square of CCHM's four-wall composition. -/
def lineContractionSquare : family.At ((d+1)+1) :=
  (kan.lineContractionBox targetAt point).composite kan

theorem lineContractionSquare_at : over.apply (kan.lineContractionSquare targetAt point) =
    context.restrict (context.restrict parameter (CubeSub.close true)) (dropBoth d) :=
  (kan.atUpper _ _).trans (Box.end_restrict parameter (dropBoth d) true).symm

theorem lineContractionSquare_kZero :
    family.restrict (kan.lineContractionSquare targetAt point) (CubeSub.close false) =
      kan.lineCentrePath parameter target targetAt :=
  (kan.lineContractionBox targetAt point).composite_k kan false

theorem lineContractionSquare_kOne :
    family.restrict (kan.lineContractionSquare targetAt point) (CubeSub.close true) = point.path :=
  ((kan.lineContractionBox targetAt point).composite_k kan true).trans
    (kan.lineReverseSquare_upper targetAt point)

theorem lineContractionSquare_jZero :
    family.restrict (kan.lineContractionSquare targetAt point) (closeJ d false) =
      family.restrict target CubeSub.weaken :=
  ((kan.lineContractionBox targetAt point).composite_j kan false).trans
    ((Box.end_restrict (kan.lineBackwardFill parameter target targetAt) CubeSub.weaken true).symm.trans
      (congrArg (fun value => family.restrict value CubeSub.weaken)
        (kan.lineBackwardFill_upper parameter target targetAt)))

theorem lineContractionSquare_jOne :
    family.restrict (kan.lineContractionSquare targetAt point) (closeJ d true) =
      kan.lineForward (context.restrict parameter CubeSub.weaken.lift)
        (kan.lineLowerPath targetAt point) (kan.liftedLowerAt targetAt point) :=
  ((kan.lineContractionBox targetAt point).composite_j kan true).trans
    (kan.lineForwardFill_upper _ _ _)

end Kan
end NatCubical.Glue.Sections
