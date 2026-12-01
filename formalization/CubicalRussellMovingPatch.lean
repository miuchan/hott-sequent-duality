import CubicalFibreExtensionOnChart
import CubicalRussellMovingGlue

namespace NatCubical.Glue.Sections.Russell.MovingUa

open BoundSides (CubeSub)

universe u

variable {d : Nat} (A B : RussellCode.{u} d)
variable (path : (pathOfCodes A B).Member (genericCube d))

private noncomputable def endChart (side : Bool) :
    CofibrantParameterFace Cofibrations.original (movingBase B).family.total :=
  CofibrantParameterFace.ofExtent (Extent.newest (d+1) side) (Extent.newest_allowed (d+1) side)
    (movingBase B).family.projection

private theorem covered (side : Bool) {e : Nat} (base : (movingBase B).family.total.At e)
    (here : (endChart B side).Holds base) :
    (cubeMap (CubeSub.close side)).apply ((uaExterior (d+1)).apply base.1) = base.1 := by
  rcases base with ⟨name, value⟩
  induction name using Quot.ind with
  | mk sub =>
    have visible := (CofibrantParameterFace.ofExtent_holds_name (Extent.newest (d+1) side)
      (Extent.newest_allowed (d+1) side) (movingBase B).family.projection ⟨Quot.mk _ sub, value⟩ sub rfl).mp here
    exact Quot.sound (Extent.factor_newest side sub visible)

private theorem drop_closed (side : Bool) {e : Nat} (name : (representable (d+1)).At e) :
    (uaExterior (d+1)).apply ((cubeMap (CubeSub.close side)).apply name) = name := by
  induction name using Quot.ind with
  | mk sub => exact congrArg (Quot.mk _) (exteriorMap_close side sub)

private theorem chart_image (side : Bool) {e : Nat} (base : (uaBase B).family.total.At e) :
    (endChart B side).Holds ((endpointComparison A B path side).base.value.apply base) := by
  let compare := endpointComparison A B path side
  have site := compare.base.over base
  rcases base with ⟨name, value⟩
  induction name using Quot.ind with
  | mk sub =>
    refine (CofibrantParameterFace.ofExtent_holds_name (Extent.newest (d+1) side)
      (Extent.newest_allowed (d+1) side) (movingBase B).family.projection
      (compare.base.value.apply ⟨Quot.mk _ sub, value⟩) ((CubeSub.close side).thenDo sub) site).mpr ?_
    exact (Extent.newest (d+1) side).stable (Extent.newest_close_active (d+1) side) sub

private theorem charts_disjoint {e : Nat} (base : (movingBase B).family.total.At e)
    (lower : (endChart B false).Holds base) (upper : (endChart B true).Holds base) : False := by
  rcases base with ⟨name, value⟩
  induction name using Quot.ind with
  | mk sub =>
    exact Extent.newest_disjoint sub
      ((CofibrantParameterFace.ofExtent_holds_name (Extent.newest (d+1) false)
        (Extent.newest_allowed (d+1) false) (movingBase B).family.projection ⟨Quot.mk _ sub, value⟩ sub rfl).mp lower)
      ((CofibrantParameterFace.ofExtent_holds_name (Extent.newest (d+1) true)
        (Extent.newest_allowed (d+1) true) (movingBase B).family.projection ⟨Quot.mk _ sub, value⟩ sub rfl).mp upper)

private noncomputable def endSelection (side : Bool) :
    Data.FibreExtension.FaceSelection (data := (movingInput A B path).glueData) (endChart B side) :=
  (endpointComparison A B path side).chartSelection (closedBaseLift B side) (closedPartComparisonLift A B path side)
    (uaExterior (d+1)) (endChart B side) (covered B side) (closedExtension A B path side)

private theorem endAgree {e : Nat} (base : (movingBase B).family.total.At e) (extent : Extent e)
    (active : (movingExtent d).asFace.holds base.1)
    (lower : (endChart B false).Holds base) (upper : (endChart B true).Holds base)
    (allowed : Cofibrations.original.allows extent)
    (boundary : Data.FibreBoundary (data := (movingInput A B path).glueData) base extent) :
    ((endSelection A B path false).select base extent active lower allowed boundary).point =
      ((endSelection A B path true).select base extent active upper allowed boundary).point :=
  (charts_disjoint B base lower upper).elim

private noncomputable def bothSelections :=
  (endSelection A B path false).union (endSelection A B path true) (endAgree A B path)

/-- Install both old choices, including the complete fibre paths,
    over the corresponding two closed cylinders. -/
noncomputable def patchEndpoints
    (extension : Data.FibreExtension (data := (movingInput A B path).glueData) (cof := Cofibrations.original)) :=
  (bothSelections A B path).patch extension

theorem patchEndpoints_preserves (side : Bool)
    (extension : Data.FibreExtension (data := (movingInput A B path).glueData) (cof := Cofibrations.original)) :
    (endpointComparison A B path side).PreservesFibreExtension (closedExtension A B path side)
      (patchEndpoints A B path extension) := by
  intro e base extent active activeImage allowed boundary
  let compare := endpointComparison A B path side
  let lifted := compare.mapFibreBoundary boundary
  let visible := chart_image A B path side base
  let both : ((endChart B false).union (endChart B true)).Holds (compare.base.value.apply base) := by
    cases side
    · exact Or.inl visible
    · exact Or.inr visible
  have point := (bothSelections A B path).patch_onFace extension activeImage both allowed lifted
  have chosen : ((bothSelections A B path).select (compare.base.value.apply base) extent
      activeImage both allowed lifted).point =
        ((endSelection A B path side).select (compare.base.value.apply base) extent
          activeImage visible allowed lifted).point := by
    cases side
    · exact Data.FibreExtension.FaceSelection.union_onLeft (endSelection A B path false)
        (endSelection A B path true) (endAgree A B path) _ _ activeImage visible allowed lifted
    · exact Data.FibreExtension.FaceSelection.union_onRight (endSelection A B path false)
        (endSelection A B path true) (endAgree A B path) _ _ activeImage visible allowed lifted
  exact (compare.chartSelection_preserves (closedBaseLift B side) (closedPartComparisonLift A B path side)
    (uaExterior (d+1)) (endChart B side) (covered B side) (drop_closed side) visible boundary
    (closedExtension A B path side) active activeImage allowed).trans
    (congrArg (fun point : Data.FibrePoint (data := (movingInput A B path).glueData)
      (compare.base.value.apply base) => (point.piece, point.path)) (point.trans chosen).symm)

end NatCubical.Glue.Sections.Russell.MovingUa
