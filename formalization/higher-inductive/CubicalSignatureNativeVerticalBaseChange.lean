import CubicalSignatureNativeCompiledVerticalTower
import CubicalSignatureNativePrefixCellAttachmentBaseChange

namespace NatCubical.Glue.Sections.SignatureNativeVerticalBaseChange

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower (Object Move Algebra)
open SignatureNativePrefixCellAttachmentBaseChange (pullMap)
open SignatureNativePathInputExactness (Vertical verticalIndex verticalEndpoint verticalEndpoint_over)
open SignatureNativePrefixVerticalPathTower
  (withClocks ClockBoundary includeGuard boundary evaluate evaluate_guard signedInput signature rawAlgebra)
open SignatureNativePathInputRule (Clock clockGuard evaluateCube evaluateCube_map evaluateCube_constant)
open SignatureNativePrefixRelativeMapSpaces (Product)
open RelativeMapHomotopy (endPosition)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u

noncomputable section

variable {A N : Context.{u}} (base : Map N A)

def pull (X : Object A) : Object N :=
  ⟨X.project.pullback base, X.project.pullbackProjection base⟩

def pullMove {X Y : Object A} (map : Move X Y) : Move (pull base X) (pull base Y) :=
  ⟨pullMap base X.project Y.project map.val map.property, rfl⟩

theorem pullMove_id (X : Object A) : pullMove base (Move.id X) = Move.id (pull base X) := rfl

theorem pullMove_comp {X Y Z : Object A} (first : Move X Y) (next : Move Y Z) :
    pullMove base (first.thenDo next) = (pullMove base first).thenDo (pullMove base next) := rfl

section Vertical

variable (X : Object A)

abbrev paths (X : Object A) : Object A := ⟨Vertical X.project, verticalIndex X.project⟩

private def pathForward : Map (paths (pull base X)).total (pull base (paths X)).total where
  apply point :=
    let index := point.val.1
    let line := point.val.2
    let old : (Vertical X.project).At _ :=
      ⟨(base.apply index, line.val.2),
        (line.property.trans (congrArg base.apply point.property)).trans (base.natural index CubeSub.weaken).symm⟩
    ⟨(index, old), rfl⟩
  natural point sub := Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext (base.natural point.val.1 sub) rfl)))

private def pathBackward : Map (pull base (paths X)).total (paths (pull base X)).total where
  apply point :=
    let index := point.val.1
    let line := point.val.2
    ⟨(index, ⟨(N.restrict index CubeSub.weaken, line.val.2), line.property.trans
      ((congrArg (fun value => A.restrict value CubeSub.weaken) point.property).trans (base.natural index CubeSub.weaken))⟩), rfl⟩
  natural point sub := Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext
    (restrict_weaken_lift N point.val.1 sub) rfl)))

/-- Changing the declared result index preserves the entire vertical line.
    The new index is fixed throughout the pulled path. -/
def pathIso : Iso (paths (pull base X)).total (pull base (paths X)).total where
  forward := pathForward base X
  backward := pathBackward base X
  backward_forward point := Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext point.property.symm rfl)))
  forward_backward point := Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext point.property.symm rfl)))

theorem path_over : (pathIso base X).forward.thenMap (pull base (paths X)).project = (paths (pull base X)).project := rfl

theorem path_endpoint (side : Bool) :
    verticalEndpoint (pull base X).project side =
      (pathIso base X).forward.thenMap (pullMove base
        (⟨verticalEndpoint X.project side, verticalEndpoint_over X.project side⟩ : Move (paths X) X)).val := by
  apply Map.equal_of_apply_eq
  intro d point
  apply Subtype.ext
  refine Prod.ext ?_ rfl
  exact (congrArg (fun name => N.restrict name (CubeSub.close side)) point.property).trans
    (restrict_weaken_close N point.val.1 side)

end Vertical

section Clocks

variable (Q : Context.{u}) (X : Object A)

private def clockForward : Map ((withClocks Q).obj (pull base X)).total (pull base ((withClocks Q).obj X)).total where
  apply point :=
    let line := (pathIso base X).forward.apply point.1
    ⟨(line.val.1, (line.val.2, point.2)), line.property⟩
  natural {_ e} point sub :=
    let named := (pathIso base X).forward.natural point.1 sub
    Subtype.ext (Prod.ext
      (congrArg (fun line : (pull base (paths X)).total.At e => line.val.1) named)
      (Prod.ext (congrArg (fun line : (pull base (paths X)).total.At e => line.val.2) named) rfl))

private def clockBackward : Map (pull base ((withClocks Q).obj X)).total ((withClocks Q).obj (pull base X)).total where
  apply point :=
    ((pathIso base X).backward.apply ⟨(point.val.1, point.val.2.1), point.property⟩, point.val.2.2)
  natural point sub := Prod.ext ((pathIso base X).backward.natural ⟨(point.val.1, point.val.2.1), point.property⟩ sub) rfl

/-- The fixed clock, including the case of the original signed guard,
    passes unchanged through the result-base pullback. -/
def clockIso : Iso ((withClocks Q).obj (pull base X)).total (pull base ((withClocks Q).obj X)).total where
  forward := clockForward base Q X
  backward := clockBackward base Q X
  backward_forward point := Prod.ext ((pathIso base X).backward_forward point.1) rfl
  forward_backward {d} point :=
    let named := (pathIso base X).forward_backward ⟨(point.val.1, point.val.2.1), point.property⟩
    Subtype.ext (Prod.ext
      (congrArg (fun line : (pull base (paths X)).total.At d => line.val.1) named)
      (Prod.ext (congrArg (fun line : (pull base (paths X)).total.At d => line.val.2) named) rfl))

theorem clock_over :
    (clockIso base Q X).forward.thenMap (pull base ((withClocks Q).obj X)).project =
      ((withClocks Q).obj (pull base X)).project := rfl

def clockMove : Move ((withClocks Q).obj (pull base X)) (pull base ((withClocks Q).obj X)) :=
  ⟨(clockIso base Q X).forward, clock_over base Q X⟩

theorem clock_natural {Y : Object A} (f : Move X Y) :
    ((withClocks Q).map (pullMove base f)).thenDo (clockMove base Q Y) =
      (clockMove base Q X).thenDo (pullMove base ((withClocks Q).map f)) := rfl

end Clocks

section Guard

variable (X : Object A)

theorem guard_square :
    (includeGuard (pull base X)).thenDo (clockMove base Clock X) =
      (clockMove base ClockBoundary X).thenDo (pullMove base (includeGuard X)) := rfl

theorem boundary_square :
    boundary (pull base X) = (clockMove base ClockBoundary X).thenDo (pullMove base (boundary X)) := by
  apply Subtype.ext
  apply Map.equal_of_apply_eq
  intro d point
  exact congrArg (fun map => map.apply point.1)
    (path_endpoint base X (SignatureNativeClockEndpoints.readSign point.2.val.down))

theorem signed_clock (side : Bool) :
    (signedInput (pull base X) side).thenMap (clockIso base ClockBoundary X).forward =
      (pathIso base X).forward.thenMap
        (pullMove base (⟨signedInput X side, rfl⟩ : Move (paths X) ((withClocks ClockBoundary).obj X))).val := rfl

/-- Specializing the entire path at the given clock also commutes
    with base change, before restricting to either signed face. -/
theorem evaluate_square :
    evaluate (pull base X) = (clockMove base Clock X).thenDo (pullMove base (evaluate X)) := by
  apply Subtype.ext
  apply Map.equal_of_apply_eq
  intro d point
  apply Subtype.ext
  apply Prod.ext
  · exact (evaluateCube_map (pull base X).project point.1.val.2 point.2.down).trans
      ((congrArg (fun line => evaluateCube N line point.2.down) point.1.property).trans
        (evaluateCube_constant N point.1.val.1 point.2.down))
  · exact evaluateCube_map (X.project.pullbackForget base) point.1.val.2 point.2.down

/-- An arbitrary algebra's chosen vertical-path operations pull back
    along the very same clock and guard comparison. -/
def pullAlgebra (algebra : Algebra (signature A)) : Algebra (signature N) where
  carrier := pull base algebra.carrier
  operation := (clockMove base Clock algebra.carrier).thenDo (pullMove base algebra.operation)
  agrees := by
    let X := algebra.carrier
    have written : (includeGuard X).thenDo algebra.operation = boundary X := Subtype.ext algebra.agrees
    have square : (includeGuard (pull base X)).thenDo
        ((clockMove base Clock X).thenDo (pullMove base algebra.operation)) = boundary (pull base X) := by
      calc
        _ = ((includeGuard (pull base X)).thenDo (clockMove base Clock X)).thenDo (pullMove base algebra.operation) := rfl
        _ = ((clockMove base ClockBoundary X).thenDo (pullMove base (includeGuard X))).thenDo (pullMove base algebra.operation) :=
          congrArg (fun move => move.thenDo (pullMove base algebra.operation)) (guard_square base X)
        _ = (clockMove base ClockBoundary X).thenDo (pullMove base ((includeGuard X).thenDo algebra.operation)) :=
          congrArg ((clockMove base ClockBoundary X).thenDo) (pullMove_comp base (includeGuard X) algebra.operation).symm
        _ = (clockMove base ClockBoundary X).thenDo (pullMove base (boundary X)) :=
          congrArg (fun move => (clockMove base ClockBoundary X).thenDo (pullMove base move)) written
        _ = _ := (boundary_square base X).symm
    exact congrArg Subtype.val square

/-- Evaluating at a pulled seed map is the original algebra evaluation
    on the entire pulled arity. -/
theorem algebra_evaluate (algebra : Algebra (signature A)) (incoming : Move X algebra.carrier) :
    (pullAlgebra base algebra).evaluate (pullMove base incoming) =
      (clockMove base Clock X).thenDo (pullMove base (algebra.evaluate incoming)) := by
  exact congrArg (fun move => move.thenDo (pullMove base algebra.operation)) (clock_natural base Clock X incoming)

end Guard

end
end NatCubical.Glue.Sections.SignatureNativeVerticalBaseChange
