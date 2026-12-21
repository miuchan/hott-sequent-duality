import CubicalSignatureNativeDependentSorts
import CubicalSignatureNativeGuardedCellCorners
import CubicalPresheafFilling

namespace NatCubical.Glue.Sections.SignatureNativeDependentCellLifts

open BoundSides (CubeSub)
open ConstructorIdentityIntegration (NamedLine)
open SignatureIdentityCompiler (Context)
open SignatureNativeDependentSorts (Model Arrow matchingTarget matchingMap Marked)
open SignatureNativeGuardedCellFilling (faceContext inclusion partialAt pullFace pullBoundary)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators
  (UniformFillers ContractedFibres)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths
  (paths endpoint applyPaths)

universe u v

noncomputable section

section GuardedKan

variable {S : Presheaf.{v}} {U D : Presheaf.{u}} {f : Map U D}
  (face : CofibrantParameterFace Cofibrations.original S)
  (line : NamedLine S D) (cap : Map S U) (boundary : Map (faceContext face) (paths U))
  (capAt : cap.thenMap f = line.endpoint false)
  (wallAt : ∀ {d} (point : (faceContext face).At d), f.apply (boundary.apply point) = line.value point.val)
  (wallCap : boundary.thenMap (endpoint U false) = (inclusion face).thenMap cap)

private def guardedBox {d : Nat} (point : S.At d) : Box f d where
  parameter := line.value point
  extent := face.extent point
  cap := cap.apply point
  side :=
    ⟨(partialAt face boundary point).value, (partialAt face boundary point).natural,
      (partialAt face boundary point).congruent⟩
  capAt := (congrArg (fun move => move.apply point) capAt).trans (line.end_at point false).symm
  sideAt sub active :=
    (wallAt ⟨S.restrict point sub, (face.restriction_holds point sub).mpr active⟩).trans (line.natural point sub).symm
  lower sub active :=
    (congrArg (fun move => move.apply ⟨S.restrict point sub, (face.restriction_holds point sub).mpr active⟩) wallCap).trans
      (cap.natural point sub).symm

private theorem guardedBox_pull {d e : Nat} (point : S.At d) (sub : CubeSub d e) :
    (guardedBox face line cap boundary capAt wallAt wallCap point).pull sub =
      guardedBox face line cap boundary capAt wallAt wallCap (S.restrict point sub) := by
  apply Box.ext_components (line.natural point sub) (face.pull point sub) (cap.natural point sub)
  intro k later early late
  exact congrArg boundary.apply (Subtype.ext (S.compose point sub later).symm)

variable (chosen : Kan Cofibrations.original f)

/-- The full guarded lift is constructed over the actual moving line with the original cap. -/
def fillPaths : Map S (paths U) where
  apply point := chosen.cchmFilling.fill (guardedBox face line cap boundary capAt wallAt wallCap point) (face.allows point)
  natural point sub :=
    (chosen.cchmFilling.natural (guardedBox face line cap boundary capAt wallAt wallCap point)
      (face.allows point) sub).trans
      (chosen.cchmFilling.fill_equal (guardedBox_pull face line cap boundary capAt wallAt wallCap point sub) _ _)

def fillLine : NamedLine S U where
  value := (fillPaths face line cap boundary capAt wallAt wallCap chosen).apply
  natural := (fillPaths face line cap boundary capAt wallAt wallCap chosen).natural
  endpoint side := (fillPaths face line cap boundary capAt wallAt wallCap chosen).thenMap (endpoint U side)
  end_at _ _ := rfl

theorem fillLine_projects {d : Nat} (point : S.At d) :
    f.apply ((fillLine face line cap boundary capAt wallAt wallCap chosen).value point) = line.value point :=
  chosen.cchmFilling.atParameter (guardedBox face line cap boundary capAt wallAt wallCap point) (face.allows point)

theorem fillLine_cap : (fillLine face line cap boundary capAt wallAt wallCap chosen).endpoint false = cap :=
  Map.equal_of_apply_eq fun point => chosen.cchmFilling.lower
    (guardedBox face line cap boundary capAt wallAt wallCap point) (face.allows point)

theorem fillLine_endpoint (side : Bool) :
    ((fillLine face line cap boundary capAt wallAt wallCap chosen).endpoint side).thenMap f = line.endpoint side := by
  apply Map.equal_of_apply_eq
  intro d point
  let move := fillLine face line cap boundary capAt wallAt wallCap chosen
  exact (f.natural (move.value point) (CubeSub.close side)).symm.trans
    ((congrArg (fun value => D.restrict value (CubeSub.close side))
      (fillLine_projects face line cap boundary capAt wallAt wallCap chosen point)).trans (line.end_at point side))

theorem fillLine_boundary {d e : Nat} (point : S.At d) (sub : CubeSub d e) (active : (face.extent point).holds sub) :
    U.restrict ((fillLine face line cap boundary capAt wallAt wallCap chosen).value point) sub.lift =
      boundary.apply ⟨S.restrict point sub, (face.restriction_holds point sub).mpr active⟩ :=
  chosen.cchmFilling.onSide (guardedBox face line cap boundary capAt wallAt wallCap point) (face.allows point) sub active

end GuardedKan

section Dependent

variable {B : Context.{u}} {X Y : Model B} {S : Presheaf.{v}}
  (move : Arrow X Y) (index : Map S X.index.family.total) (desired : Map S Y.total.family.total)

/-- Name the actual simultaneous result-index and result-value request. -/
def request (agrees : index.thenMap move.index.value = desired.thenMap Y.projection.value) :
    Map S (matchingTarget move) where
  apply point := ⟨(desired.apply point, index.apply point), congrArg (fun map => map.apply point) agrees⟩
  natural point sub := Subtype.ext (Prod.ext (desired.natural point sub) (index.natural point sub))

variable (face : CofibrantParameterFace Cofibrations.original S)
  (boundary : Map (faceContext face) X.total.family.total)
  (fitsIndex : boundary.thenMap X.projection.value = (inclusion face).thenMap index)
  (fitsValue : boundary.thenMap move.total.value = (inclusion face).thenMap desired)

include fitsIndex fitsValue in
private theorem request_boundary
    (agrees : index.thenMap move.index.value = desired.thenMap Y.projection.value) :
    boundary.thenMap (matchingMap move) = (inclusion face).thenMap (request move index desired agrees) :=
  Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext
    (congrArg (fun map => map.apply point) fitsValue) (congrArg (fun map => map.apply point) fitsIndex))

structure CellLift where
  value : Map S X.total.family.total
  atIndex : value.thenMap X.projection.value = index
  atResult : value.thenMap move.total.value = desired
  atBoundary : (inclusion face).thenMap value = boundary

/-- A guarded constructor lifts through the relative matching arrow, retaining all actual reads. -/
def liftCell (agrees : index.thenMap move.index.value = desired.thenMap Y.projection.value)
    (uniform : UniformFillers (over := matchingMap move) Cofibrations.original) :
    CellLift move index desired face boundary := by
  let r := request move index desired agrees
  let boundaryCheck := request_boundary move index desired face boundary fitsIndex fitsValue agrees
  let lift := SignatureNativeGuardedCellFilling.extend face uniform r boundary boundaryCheck
  have both := SignatureNativeGuardedCellFilling.extend_over face uniform r boundary boundaryCheck
  exact ⟨lift,
    Map.equal_of_apply_eq fun point => congrArg (fun map => (map.apply point).val.2) both,
    Map.equal_of_apply_eq fun point => congrArg (fun map => (map.apply point).val.1) both,
    SignatureNativeGuardedCellFilling.extend_on_face face uniform r boundary boundaryCheck⟩

end Dependent

section LiftSpace

open SignatureNativeGuardedCellCorners (choiceProjection fixedRequest fixedContracted)

variable {B : Context.{u}} {X Y : Model B} {S : Context.{u}}
  (move : Arrow X Y) (index : Map S X.index.family.total) (desired : Map S Y.total.family.total)
  (face : CofibrantParameterFace Cofibrations.original S)
  (boundary : Map (faceContext face) X.total.family.total)
  (fitsIndex : boundary.thenMap X.projection.value = (inclusion face).thenMap index)
  (fitsValue : boundary.thenMap move.total.value = (inclusion face).thenMap desired)
  (agrees : index.thenMap move.index.value = desired.thenMap Y.projection.value)

/-- The whole cubical space of lifts with the specified index, result and guard has a chosen contraction. -/
def guardedLiftsContracted (uniform : UniformFillers (over := matchingMap move) Cofibrations.original) :
    ContractedFibres (choiceProjection face (matchingMap move)
      (fixedRequest face (matchingMap move) (request move index desired agrees) boundary
        (request_boundary move index desired face boundary fitsIndex fitsValue agrees))) :=
  fixedContracted face (matchingMap move) (request move index desired agrees) boundary
    (request_boundary move index desired face boundary fitsIndex fitsValue agrees) uniform

end LiftSpace

section Motion

variable {B : Context.{u}} {X Y : Model B} {S : Presheaf.{v}}
  (move : Arrow X Y) (index : NamedLine S X.index.family.total) (desired : NamedLine S Y.total.family.total)
  (agrees : index.map move.index.value = desired.map Y.projection.value)

private theorem namedLine_ext {U : Presheaf.{u}} {one two : NamedLine S U}
    (full : @one.value = @two.value) (ends : one.endpoint = two.endpoint) : one = two := by
  cases one
  cases two
  cases full
  cases ends
  rfl

/-- The matching base records the whole desired result and whole computed index at the same time. -/
def requestLine : NamedLine S (matchingTarget move) where
  value point := ⟨(desired.value point, index.value point), congrArg (fun line => line.value point) agrees⟩
  natural point sub := Subtype.ext (Prod.ext (desired.natural point sub) (index.natural point sub))
  endpoint side := request move (index.endpoint side) (desired.endpoint side)
    (congrArg (fun line => line.endpoint side) agrees)
  end_at point side := Subtype.ext (Prod.ext (desired.end_at point side) (index.end_at point side))

variable (face : CofibrantParameterFace Cofibrations.original S)
  (cap : Map S X.total.family.total)
  (boundary : Map (faceContext face) (paths X.total.family.total))
  (capIndex : cap.thenMap X.projection.value = index.endpoint false)
  (capResult : cap.thenMap move.total.value = desired.endpoint false)
  (wallIndex : ∀ {d} (point : (faceContext face).At d), X.projection.value.apply (boundary.apply point) = index.value point.val)
  (wallResult : ∀ {d} (point : (faceContext face).At d), move.total.value.apply (boundary.apply point) = desired.value point.val)
  (wallCap : boundary.thenMap (endpoint X.total.family.total false) = (inclusion face).thenMap cap)

include capIndex capResult in
private theorem motion_cap : cap.thenMap (matchingMap move) = (requestLine move index desired agrees).endpoint false :=
  Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext
    (congrArg (fun map => map.apply point) capResult) (congrArg (fun map => map.apply point) capIndex))

include wallIndex wallResult in
private theorem motion_wall {d : Nat} (point : (faceContext face).At d) :
    (matchingMap move).apply (boundary.apply point) = (requestLine move index desired agrees).value point.val :=
  Subtype.ext (Prod.ext (wallResult point) (wallIndex point))

structure CellMotion where
  whole : NamedLine S X.total.family.total
  atIndex : whole.map X.projection.value = index
  atResult : whole.map move.total.value = desired
  atCap : whole.endpoint false = cap
  atBoundary : ∀ {d e} (point : S.At d) (sub : CubeSub d e) (active : (face.extent point).holds sub),
    X.total.family.total.restrict (whole.value point) sub.lift =
      boundary.apply ⟨S.restrict point sub, (face.restriction_holds point sub).mpr active⟩

/-- Rectify a coherent constructor along a relative matching fibration while fixing
    the actual input boundary and both signed reads in the matching target. -/
def liftMotion (chosen : Kan Cofibrations.original (matchingMap move)) :
    CellMotion move index desired face cap boundary := by
  let line := requestLine move index desired agrees
  let checkedCap := motion_cap move index desired agrees cap capIndex capResult
  let checkedWall := @motion_wall B X Y S move index desired agrees face boundary wallIndex wallResult
  let whole := fillLine face line cap boundary checkedCap checkedWall wallCap chosen
  have projects {d : Nat} (point : S.At d) := fillLine_projects face line cap boundary checkedCap checkedWall wallCap chosen point
  have ends (side : Bool) := fillLine_endpoint face line cap boundary checkedCap checkedWall wallCap chosen side
  refine ⟨whole, ?_, ?_, fillLine_cap face line cap boundary checkedCap checkedWall wallCap chosen, ?_⟩
  · apply namedLine_ext
    · exact funext fun _ => funext fun point => congrArg (fun cube => cube.val.2) (projects point)
    · exact funext fun side => Map.equal_of_apply_eq fun point =>
        congrArg (fun map => (map.apply point).val.2) (ends side)
  · apply namedLine_ext
    · exact funext fun _ => funext fun point => congrArg (fun cube => cube.val.1) (projects point)
    · exact funext fun side => Map.equal_of_apply_eq fun point =>
        congrArg (fun map => (map.apply point).val.1) (ends side)
  · exact fillLine_boundary face line cap boundary checkedCap checkedWall wallCap chosen

end Motion

end
end NatCubical.Glue.Sections.SignatureNativeDependentCellLifts
