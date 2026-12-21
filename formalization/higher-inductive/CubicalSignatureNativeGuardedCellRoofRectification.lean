import CubicalSignatureNativeGuardedCellModelLifts

namespace NatCubical.Glue.Sections.SignatureNativeGuardedCellRoofRectification

open BoundSides (CubeSub)
open ConstructorIdentityIntegration (NamedLine)
open SignatureIdentityCompiler (Context)
open PrincipalMatching (SortCategory)
open SignatureNativeGuardedCellModels (Rule Model Arrow)
open SignatureNativeGuardedCellModelLifts (stationary stationary_map pulledValue pulled_index pulled_guard PreservationLine)
open SignatureNativeDependentCellLifts (fillLine fillLine_projects fillLine_cap fillLine_boundary)
open SignatureNativeGuardedCellFilling (faceContext inclusion)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths constant endpoint)
open OperationalHypercovers (Cocycle)
open RoofLocalization (Functor)

universe u v x y

noncomputable section

section JointTarget

variable {B : Context.{u}} {apex leftModel rightModel : SignatureNativeDependentSorts.Model B}
  (w : SignatureNativeDependentSorts.Arrow apex leftModel) (f : SignatureNativeDependentSorts.Arrow apex rightModel)

/-- A single request for the original index and the two actual image values. -/
structure JointPoint (d : Nat) where
  index : apex.index.family.total.At d
  left : leftModel.total.family.total.At d
  right : rightModel.total.family.total.At d
  leftAt : w.index.value.apply index = leftModel.projection.value.apply left
  rightAt : f.index.value.apply index = rightModel.projection.value.apply right

theorem JointPoint.ext {d : Nat} {one two : JointPoint w f d}
    (indexEq : one.index = two.index) (leftEq : one.left = two.left) (rightEq : one.right = two.right) :
    one = two := by
  cases one
  cases two
  cases indexEq
  cases leftEq
  cases rightEq
  rfl

include w f in
/-- The literal joint target uses one index shared by both output legs. -/
def jointTarget : Presheaf.{u+1} where
  At := JointPoint w f
  restrict point sub :=
    ⟨apex.index.family.total.restrict point.index sub, leftModel.total.family.total.restrict point.left sub,
      rightModel.total.family.total.restrict point.right sub,
      (w.index.value.natural point.index sub).symm.trans
        ((congrArg (fun value => leftModel.index.family.total.restrict value sub) point.leftAt).trans
          (leftModel.projection.value.natural point.left sub)),
      (f.index.value.natural point.index sub).symm.trans
        ((congrArg (fun value => rightModel.index.family.total.restrict value sub) point.rightAt).trans
          (rightModel.projection.value.natural point.right sub))⟩
  identity point := JointPoint.ext (w := w) (f := f) (apex.index.family.total.identity point.index)
    (leftModel.total.family.total.identity point.left) (rightModel.total.family.total.identity point.right)
  compose point first next := JointPoint.ext (w := w) (f := f) (apex.index.family.total.compose point.index first next)
    (leftModel.total.family.total.compose point.left first next) (rightModel.total.family.total.compose point.right first next)
  congruent point _ _ same := JointPoint.ext (w := w) (f := f) (apex.index.family.total.congruent point.index same)
    (leftModel.total.family.total.congruent point.left same) (rightModel.total.family.total.congruent point.right same)

def jointMap : Map apex.total.family.total (jointTarget w f) where
  apply point := ⟨apex.projection.value.apply point, w.total.value.apply point, f.total.value.apply point,
    w.commutes_at point, f.commutes_at point⟩
  natural point sub := JointPoint.ext (w := w) (f := f) (apex.projection.value.natural point sub)
    (w.total.value.natural point sub) (f.total.value.natural point sub)

def jointIndex : Map (jointTarget w f) apex.index.family.total :=
  ⟨JointPoint.index, fun _ _ => rfl⟩

def jointLeft : Map (jointTarget w f) leftModel.total.family.total :=
  ⟨JointPoint.left, fun _ _ => rfl⟩

def jointRight : Map (jointTarget w f) rightModel.total.family.total :=
  ⟨JointPoint.right, fun _ _ => rfl⟩

variable {S : Presheaf.{v}}
  (index : NamedLine S apex.index.family.total)
  (left : NamedLine S leftModel.total.family.total)
  (right : NamedLine S rightModel.total.family.total)
  (leftFits : index.map w.index.value = left.map leftModel.projection.value)
  (rightFits : index.map f.index.value = right.map rightModel.projection.value)

private def jointEnd (side : Bool) : Map S (jointTarget w f) where
  apply point := ⟨(index.endpoint side).apply point, (left.endpoint side).apply point, (right.endpoint side).apply point,
    congrArg (fun line => (line.endpoint side).apply point) leftFits,
    congrArg (fun line => (line.endpoint side).apply point) rightFits⟩
  natural point sub := JointPoint.ext (w := w) (f := f) ((index.endpoint side).natural point sub)
    ((left.endpoint side).natural point sub) ((right.endpoint side).natural point sub)

/-- Name the simultaneous moving request from both complete target values. -/
def jointLine : NamedLine S (jointTarget w f) where
  value point := ⟨index.value point, left.value point, right.value point,
    congrArg (fun line => line.value point) leftFits, congrArg (fun line => line.value point) rightFits⟩
  natural point sub := JointPoint.ext (w := w) (f := f) (index.natural point sub) (left.natural point sub) (right.natural point sub)
  endpoint := jointEnd w f index left right leftFits rightFits
  end_at point side := JointPoint.ext (w := w) (f := f) (index.end_at point side) (left.end_at point side) (right.end_at point side)

end JointTarget

private theorem line_ext {S : Presheaf.{v}} {T : Presheaf.{u}} {one two : NamedLine S T}
    (whole : ∀ {d} (point : S.At d), one.value point = two.value point) : one = two := by
  have names : @one.value = @two.value := funext fun _ => funext whole
  have ends : one.endpoint = two.endpoint := funext fun side => Map.equal_of_apply_eq fun point =>
    (one.end_at point side).symm.trans
      ((congrArg (fun value => T.restrict value (CubeSub.close side)) (whole point)).trans (two.end_at point side))
  cases one
  cases two
  cases names
  cases ends
  rfl
section Rectification

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {rule : Rule carrier}
  {source target cap : Model rule}
  {w : C.Hom cap.old source.old} {f : C.Hom cap.old target.old}
  (leftStrict : cap.value.thenMap (carrier.map w).total.value = pulledValue rule source w)
  (preservation : PreservationLine cap target f)

private theorem stationary_left_fits :
    (stationary (rule.index cap.old)).map (carrier.map w).index.value =
      (stationary (pulledValue rule source w)).map (carrier.obj source.old).projection.value :=
  (stationary_map (rule.index cap.old) (carrier.map w).index.value).trans
    ((congrArg stationary (pulled_index rule source w)).trans
      (stationary_map (pulledValue rule source w) (carrier.obj source.old).projection.value).symm)

private theorem stationary_right_fits :
    (stationary (rule.index cap.old)).map (carrier.map f).index.value =
      preservation.line.map (carrier.obj target.old).projection.value :=
  (stationary_map (rule.index cap.old) (carrier.map f).index.value).trans
    ((congrArg stationary (rule.index_natural f)).trans preservation.atIndex.symm)

abbrev request :
    NamedLine (rule.arity.space cap.old) (jointTarget (carrier.map w) (carrier.map f)) :=
  jointLine (carrier.map w) (carrier.map f) (stationary (rule.index cap.old))
    (stationary (pulledValue rule source w)) preservation.line stationary_left_fits (stationary_right_fits preservation)

private abbrev S := rule.arity.space cap.old
private abbrev U := (carrier.obj cap.old).total.family.total

private def stationaryWall : Map (faceContext (rule.arity.face cap.old)) (paths (U (cap := cap))) :=
  (rule.boundary cap.old).thenMap (constant _)

include leftStrict in
private theorem cap_at :
    cap.value.thenMap (jointMap (carrier.map w) (carrier.map f)) = (request (w := w) preservation).endpoint false :=
  Map.equal_of_apply_eq fun point => JointPoint.ext (w := carrier.map w) (f := carrier.map f)
    (congrArg (fun chart => chart.apply point) cap.over)
    (congrArg (fun chart => chart.apply point) leftStrict)
    (congrArg (fun chart => chart.apply point) preservation.lower.symm)

private theorem stationaryWall_image {P Q : Presheaf.{u+1}} {d : Nat} (p : Map P Q)
    {A : Presheaf.{u+1}} (wall : Map A P) (point : A.At d) :
    p.apply ((wall.thenMap (constant P)).apply point) =
      Q.restrict ((wall.thenMap p).apply point) CubeSub.weaken :=
  (p.natural (wall.apply point) CubeSub.weaken).symm

private theorem wall_at {d : Nat} (point : (faceContext (rule.arity.face cap.old)).At d) :
    (jointMap (carrier.map w) (carrier.map f)).apply ((stationaryWall (cap := cap)).apply point) =
      (request (w := w) preservation).value point.val := by
  let boundary := rule.boundary cap.old
  apply JointPoint.ext
  · exact (stationaryWall_image (carrier.obj cap.old).projection.value boundary point).trans
      (congrArg (fun chart => (carrier.obj cap.old).index.family.total.restrict (chart.apply point) CubeSub.weaken)
        (rule.boundary_over cap.old))
  · exact (stationaryWall_image (carrier.map w).total.value boundary point).trans
      (congrArg (fun chart => (carrier.obj source.old).total.family.total.restrict (chart.apply point) CubeSub.weaken)
        (pulled_guard rule source w))
  · exact (stationaryWall_image (carrier.map f).total.value boundary point).trans
      ((congrArg (fun chart => (carrier.obj target.old).total.family.total.restrict (chart.apply point) CubeSub.weaken)
        (rule.boundary_natural f)).trans (congrArg (fun line => line.value point) preservation.atBoundary).symm)

private theorem wall_cap :
    (stationaryWall (cap := cap)).thenMap (endpoint (U (cap := cap)) false) =
      (inclusion (rule.arity.face cap.old)).thenMap cap.value :=
  Map.equal_of_apply_eq fun point =>
    (restrict_weaken_close (U (cap := cap)) ((rule.boundary cap.old).apply point) false).trans
      (congrArg (fun chart => chart.apply point) cap.onBoundary.symm)

variable (chosen : Kan Cofibrations.original (jointMap (carrier.map w) (carrier.map f)))

/-- Fill one joint relative request using the original cap and wall. -/
def motion : NamedLine (S (cap := cap)) (U (cap := cap)) :=
  fillLine (rule.arity.face cap.old) (request (w := w) preservation) cap.value (stationaryWall (cap := cap))
    (cap_at leftStrict preservation) (wall_at (w := w) preservation) wall_cap chosen

theorem motion_projects :
    (motion leftStrict preservation chosen).map (jointMap (carrier.map w) (carrier.map f)) =
      request (w := w) preservation :=
  line_ext fun point =>
    fillLine_projects (rule.arity.face cap.old) (request (w := w) preservation) cap.value (stationaryWall (cap := cap))
      (cap_at leftStrict preservation) (wall_at (w := w) preservation) wall_cap chosen point

theorem motion_index :
    (motion leftStrict preservation chosen).map (carrier.obj cap.old).projection.value =
      stationary (rule.index cap.old) :=
  line_ext fun point => congrArg (fun line : NamedLine (S (cap := cap)) (jointTarget (carrier.map w) (carrier.map f)) =>
    (jointIndex (carrier.map w) (carrier.map f)).apply (line.value point))
    (motion_projects leftStrict preservation chosen)

theorem motion_left :
    (motion leftStrict preservation chosen).map (carrier.map w).total.value =
      stationary (pulledValue rule source w) :=
  line_ext fun point => congrArg (fun line : NamedLine (S (cap := cap)) (jointTarget (carrier.map w) (carrier.map f)) =>
    (jointLeft (carrier.map w) (carrier.map f)).apply (line.value point))
    (motion_projects leftStrict preservation chosen)

theorem motion_right :
    (motion leftStrict preservation chosen).map (carrier.map f).total.value = preservation.line :=
  line_ext fun point => congrArg (fun line : NamedLine (S (cap := cap)) (jointTarget (carrier.map w) (carrier.map f)) =>
    (jointRight (carrier.map w) (carrier.map f)).apply (line.value point))
    (motion_projects leftStrict preservation chosen)

theorem motion_cap : (motion leftStrict preservation chosen).endpoint false = cap.value :=
  fillLine_cap (rule.arity.face cap.old) (request (w := w) preservation) cap.value (stationaryWall (cap := cap))
    (cap_at leftStrict preservation) (wall_at (w := w) preservation) wall_cap chosen

theorem motion_boundary_probe {d e : Nat} (point : (S (cap := cap)).At d) (sub : CubeSub d e)
    (active : ((rule.arity.face cap.old).extent point).holds sub) :
    (U (cap := cap)).restrict ((motion leftStrict preservation chosen).value point) sub.lift =
      (stationaryWall (cap := cap)).apply ⟨(S (cap := cap)).restrict point sub,
        ((rule.arity.face cap.old).restriction_holds point sub).mpr active⟩ :=
  fillLine_boundary (rule.arity.face cap.old) (request (w := w) preservation) cap.value (stationaryWall (cap := cap))
    (cap_at leftStrict preservation) (wall_at (w := w) preservation) wall_cap chosen point sub active

theorem motion_boundary :
    (motion leftStrict preservation chosen).substitute (inclusion (rule.arity.face cap.old)) =
      stationary (rule.boundary cap.old) := by
  apply line_ext
  intro d point
  let whole := (motion leftStrict preservation chosen).value point.val
  let visible := ((rule.arity.face cap.old).restriction_holds point.val CubeSub.identity).mpr point.property
  let restricted : (faceContext (rule.arity.face cap.old)).At d :=
    ⟨(S (cap := cap)).restrict point.val CubeSub.identity, visible⟩
  have same : restricted = point := Subtype.ext ((S (cap := cap)).identity point.val)
  have identity : (U (cap := cap)).restrict whole (CubeSub.identity : CubeSub d d).lift = whole :=
    (congrArg ((U (cap := cap)).restrict whole) (cube_lift_identity d)).trans ((U (cap := cap)).identity whole)
  exact identity.symm.trans
    ((motion_boundary_probe leftStrict preservation chosen point.val CubeSub.identity point.property).trans
      (congrArg (stationaryWall (cap := cap)).apply same))

/-- Rectifying the right leg retains the source prefix and the actual left leg. -/
def adjusted : Model rule :=
  ⟨cap.old, (motion leftStrict preservation chosen).endpoint true,
    congrArg (fun line => line.endpoint true) (motion_index leftStrict preservation chosen),
    congrArg (fun line => line.endpoint true) (motion_boundary leftStrict preservation chosen)⟩

def leftArrow : Arrow (adjusted leftStrict preservation chosen) source :=
  ⟨w, congrArg (fun line => line.endpoint true) (motion_left leftStrict preservation chosen)⟩

def rightArrow : Arrow (adjusted leftStrict preservation chosen) target :=
  ⟨f, (congrArg (fun line => line.endpoint true) (motion_right leftStrict preservation chosen)).trans preservation.upper⟩

variable {W : ∀ {A C' : C.Obj}, C.Hom A C' → Prop}

/-- The strict rectification inherits exactly the original left marking. -/
def rectifyRoof (covered : W w) :
    Cocycle (D := SignatureNativeGuardedCellModels.category rule) (SignatureNativeGuardedCellModels.Marked rule W) source target :=
  ⟨adjusted leftStrict preservation chosen, leftArrow leftStrict preservation chosen,
    rightArrow leftStrict preservation chosen, covered⟩

def oldRoof (roof : Cocycle (D := SignatureNativeGuardedCellModels.category rule)
    (SignatureNativeGuardedCellModels.Marked rule W) source target) : Cocycle (D := C) W source.old target.old :=
  ⟨roof.apex.old, roof.left.old, roof.right.old, roof.cover⟩

theorem rectifyRoof_old (covered : W w) :
    oldRoof (rectifyRoof leftStrict preservation chosen covered) = ⟨cap.old, w, f, covered⟩ := rfl

end Rectification

section GivenRoof

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {rule : Rule carrier}
  {source target cap : Model rule} {W : ∀ {A C' : C.Obj}, C.Hom A C' → Prop}

abbrev alignLeg {A A' L : C.Obj} (same : A = A') (move : C.Hom A' L) : C.Hom A L :=
  same.symm ▸ move

private theorem align_cover {A A' L : C.Obj} (same : A = A') (move : C.Hom A' L) (covered : W move) :
    W (alignLeg (C := C) same move) := by
  cases same
  exact covered

variable (roof : Cocycle (D := C) W source.old target.old) (atApex : cap.old = roof.apex)
  (leftStrict : cap.value.thenMap (carrier.map (alignLeg atApex roof.left)).total.value =
    pulledValue rule source (alignLeg atApex roof.left))
  (preservation : PreservationLine cap target (alignLeg atApex roof.right))
  (chosen : Kan Cofibrations.original (jointMap (carrier.map (alignLeg atApex roof.left))
    (carrier.map (alignLeg atApex roof.right))))

/-- Rectify a pre-existing marked prefix roof while retaining its actual apex and legs. -/
def rectifyGivenRoof :
    Cocycle (D := SignatureNativeGuardedCellModels.category rule) (SignatureNativeGuardedCellModels.Marked rule W) source target :=
  rectifyRoof leftStrict preservation chosen (align_cover atApex roof.left roof.cover)

theorem rectifyGivenRoof_old : oldRoof (rectifyGivenRoof roof atApex leftStrict preservation chosen) = roof := by
  refine (rectifyRoof_old leftStrict preservation chosen (align_cover atApex roof.left roof.cover)).trans ?_
  cases roof
  cases atApex
  rfl

end GivenRoof

end
end NatCubical.Glue.Sections.SignatureNativeGuardedCellRoofRectification
