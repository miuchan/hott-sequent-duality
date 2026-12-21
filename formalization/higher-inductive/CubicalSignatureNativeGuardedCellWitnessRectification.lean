import CubicalSignatureNativeGuardedCellMappingFibres
import CubicalSignatureNativeGuardedCellRoofRectification
import CubicalSignatureNativeCodeLinePullbacks

namespace NatCubical.Glue.Sections.SignatureNativeGuardedCellModels

open BoundSides (CubeSub)
open ConstructorIdentityIntegration (NamedLine)
open SignatureIdentityCompiler (Context)
open SignatureAlgebraMapCubes (time)
open SignatureNativeCodeLinePullbacks (readLine)
open SignatureNativeGuardedCellFilling (faceContext inclusion)
open SignatureNativeGuardedCellModelLifts (PreservationLine stationary rectifyModel rectifyArrow)
open SignatureNativeGuardedCellRoofRectification (alignLeg jointMap oldRoof rectifyGivenRoof rectifyGivenRoof_old)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Functor)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers
  (Cocycle)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}} {carrier : Functor C (SignatureNativeDependentSorts.category B)}
  {rule : Rule carrier} (source target : Model rule) (arrow : C.Hom source.old target.old)
  (witness : (witnesses source target arrow).At 0)

private theorem emptyClock_end {d : Nat} (clock : (representable 0).At d) (side : Bool) :
    (cubeMap (CubeSub.close side : CubeSub 1 0)).apply clock = RelativeMapHomotopy.endPosition side := by
  induction clock using Quot.ind with
  | mk move =>
    apply congrArg (Quot.mk _)
    funext coordinate
    exact Fin.cases (by cases side <;> rfl) (fun impossible => impossible.elim0) coordinate

private theorem line_ext {S U : Context.{u}} {first next : NamedLine S U}
    (same : ∀ {d} (point : S.At d), first.value point = next.value point) : first = next := by
  have value : @first.value = @next.value := funext fun _ => funext same
  have ends : first.endpoint = next.endpoint := funext fun side => Map.equal_of_apply_eq fun point =>
    (first.end_at point side).symm.trans ((congrArg (fun node => U.restrict node (CubeSub.close side))
      (same point)).trans (next.end_at point side))
  cases first
  cases next
  cases value
  cases ends
  rfl

private abbrev line := readLine (read source target arrow witness)

private theorem line_end (side : Bool) :
    (line source target arrow witness).endpoint side =
      (if side then toValue source target arrow else fromValue source target arrow) := by
  apply Map.equal_of_apply_eq
  intro d point
  let name := (SignatureInferredResultRealization.pointParameter (rule.arity.space source.old)).apply point
  have actual := congrArg (fun move => move.apply (point, name)) (read_endpoint source target arrow witness side)
  have parameter : (SignatureNativeCodeLinePullbacks.endpointMap (rule.arity.space source.old) side).apply point =
      (time (rule.arity.space source.old) (CubeSub.close side : CubeSub 1 0)).apply (point, name) :=
    Prod.ext rfl (emptyClock_end name side).symm
  exact (congrArg (read source target arrow witness).apply parameter).trans actual

/-- A vertex of the actual preservation fibre is exactly a usable whole native preservation line. -/
def preservation : PreservationLine source target arrow where
  line := line source target arrow witness
  lower := line_end source target arrow witness false
  upper := line_end source target arrow witness true
  atIndex := by
    apply line_ext
    intro d point
    let S := rule.arity.space source.old
    let stamp : (representable 1).At (d+1) := Quot.mk _ (fun _ => .literal 0 true)
    let index := comparisonIndex source target arrow
    have checked := congrArg (fun move => move.apply (S.restrict point CubeSub.weaken, stamp))
      (read_index source target arrow witness)
    exact checked.trans ((index.natural point CubeSub.weaken).symm.trans
      (congrArg (fun move => (carrier.obj target.old).index.family.total.restrict (move.apply point) CubeSub.weaken)
        (rule.index_natural arrow)))
  atBoundary := by
    apply line_ext
    intro d point
    let S := faceContext (rule.arity.face source.old)
    let stamp : (representable 1).At (d+1) := Quot.mk _ (fun _ => .literal 0 true)
    let boundary := comparisonBoundary source target arrow
    have checked := congrArg (fun move => move.apply (S.restrict point CubeSub.weaken, stamp))
      (read_boundary source target arrow witness)
    exact checked.trans ((boundary.natural point CubeSub.weaken).symm.trans
      (congrArg (fun move => (carrier.obj target.old).total.family.total.restrict (move.apply point) CubeSub.weaken)
        (rule.boundary_natural arrow)))

variable (chosen : Kan Cofibrations.original (SignatureNativeDependentSorts.matchingMap (carrier.map arrow)))

def strictRepresentative : Arrow (rectifyModel (preservation source target arrow witness) chosen) target :=
  rectifyArrow (preservation source target arrow witness) chosen

theorem strictRepresentative_old : (strictRepresentative source target arrow witness chosen).old = arrow := rfl

section Roofs

variable {source target} {cap : Model rule} {W : ∀ {X Y : C.Obj}, C.Hom X Y → Prop}
  (roof : Cocycle (D := C) W source.old target.old) (atApex : cap.old = roof.apex)
  (leftStrict : cap.value.thenMap (carrier.map (alignLeg atApex roof.left)).total.value =
    (rule.arity.change (alignLeg atApex roof.left)).thenMap source.value)
  (rightWitness : (witnesses cap target (alignLeg atApex roof.right)).At 0)
  (joint : Kan Cofibrations.original (jointMap (carrier.map (alignLeg atApex roof.left))
    (carrier.map (alignLeg atApex roof.right))))

/-- A vertex of the relative witness space rectifies to a strict roof over the same old roof. -/
def roofRepresentative : Cocycle (D := category rule) (Marked rule W) source target :=
  rectifyGivenRoof roof atApex leftStrict (preservation cap target (alignLeg atApex roof.right) rightWitness) joint

theorem roofRepresentative_old : oldRoof (roofRepresentative roof atApex leftStrict rightWitness joint) = roof :=
  rectifyGivenRoof_old roof atApex leftStrict (preservation cap target (alignLeg atApex roof.right) rightWitness) joint

end Roofs

end
end NatCubical.Glue.Sections.SignatureNativeGuardedCellModels
