import CubicalSignatureNativeVerticalSliceAdjunction

namespace NatCubical.Glue.Sections.SignatureNativeVerticalAlgebraAdjunction

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower (Object Move Algebra Preserves)
open SignatureNativePrefixVerticalPathTower (signature withClocks ClockBoundary includeGuard boundary)
open SignatureNativePathInputRule (Clock)
open SignatureNativeVerticalBaseChange (pull pullMove pullAlgebra clockIso clockMove boundary_square algebra_evaluate)
open SignatureNativeVerticalAttachmentBaseChange (clockBack)
open SignatureNativeVerticalSliceAdjunction (push counit curry uncurry uncurry_injective uncurry_pre uncurry_curry)

universe u

noncomputable section

variable {A N : Context.{u}} (base : Map N A)

private theorem clock_back_then_move (Q : Context.{u}) (X : Object A) :
    (clockBack base X Q).thenDo (clockMove base Q X) = Move.id (pull base ((withClocks Q).obj X)) :=
  Subtype.ext (Map.equal_of_apply_eq (clockIso base Q X).forward_backward)

private theorem clock_move_then_back (Q : Context.{u}) (X : Object A) :
    (clockMove base Q X).thenDo (clockBack base X Q) = Move.id ((withClocks Q).obj (pull base X)) :=
  Subtype.ext (Map.equal_of_apply_eq (clockIso base Q X).backward_forward)

private theorem clock_back_natural {X Y : Object A} (map : Move X Y) :
    (pullMove base ((withClocks Clock).map map)).thenDo (clockBack base Y Clock) =
      (clockBack base X Clock).thenDo ((withClocks Clock).map (pullMove base map)) := rfl

private theorem guard_back (X : Object A) :
    (pullMove base (includeGuard X)).thenDo (clockBack base X Clock) =
      (clockBack base X ClockBoundary).thenDo (includeGuard (pull base X)) := rfl

private theorem boundary_back (X : Object A) :
    (clockBack base X ClockBoundary).thenDo (boundary (pull base X)) = pullMove base (boundary X) := by
  exact (congrArg ((clockBack base X ClockBoundary).thenDo) (boundary_square base X)).trans
    (congrArg (fun map => map.thenDo (pullMove base (boundary X))) (clock_back_then_move base ClockBoundary X))

variable (target : Algebra (signature N))

private abbrev moved (target : Algebra (signature N)) := push base target.carrier

private def operation : Move (pull base ((withClocks Clock).obj (moved base target))) target.carrier :=
  (clockBack base (moved base target) Clock).thenDo (target.evaluate (counit base target.carrier))

private theorem operation_guard :
    (pullMove base (includeGuard (moved base target))).thenDo (operation base target) =
      uncurry base (boundary (moved base target)) := by
  let X := moved base target
  let terminal := counit base target.carrier
  have evaluated : (includeGuard (pull base X)).thenDo (target.evaluate terminal) =
      (boundary (pull base X)).thenDo terminal :=
    Subtype.ext (target.evaluates_guard terminal)
  change ((pullMove base (includeGuard X)).thenDo (clockBack base X Clock)).thenDo (target.evaluate terminal) = _
  exact (congrArg (fun map => map.thenDo (target.evaluate terminal)) (guard_back base X)).trans
    ((congrArg ((clockBack base X ClockBoundary).thenDo) evaluated).trans
      (congrArg (fun map => map.thenDo terminal) (boundary_back base X)))

/-- The right adjoint carries the actual dependent product with the
    vertical operation obtained by evaluating at each new parameter. -/
def pushAlgebra : Algebra (signature A) where
  carrier := moved base target
  operation := curry base (operation base target)
  agrees := by
    have same : (includeGuard (moved base target)).thenDo (curry base (operation base target)) =
        boundary (moved base target) := by
      apply uncurry_injective base
      exact (uncurry_pre base (includeGuard (moved base target)) (curry base (operation base target))).trans
        ((congrArg ((pullMove base (includeGuard (moved base target))).thenDo)
          (uncurry_curry base (operation base target))).trans (operation_guard base target))
    exact congrArg Subtype.val same

private theorem uncurry_evaluate {X : Object A} (f : Move X (pushAlgebra base target).carrier) :
    uncurry base ((pushAlgebra base target).evaluate f) =
      (clockBack base X Clock).thenDo (target.evaluate (uncurry base f)) := by
  have source := uncurry_pre base ((withClocks Clock).map f) (curry base (operation base target))
  have evaluation := congrArg ((pullMove base ((withClocks Clock).map f)).thenDo) (uncurry_curry base (operation base target))
  refine source.trans (evaluation.trans ?_)
  change ((pullMove base ((withClocks Clock).map f)).thenDo (clockBack base (moved base target) Clock)).thenDo
    (target.evaluate (counit base target.carrier)) = _
  have square := congrArg (fun move => move.thenDo (target.evaluate (counit base target.carrier))) (clock_back_natural base f)
  refine square.trans ?_
  change (clockBack base X Clock).thenDo
    ((((withClocks Clock).map (pullMove base f)).thenDo ((withClocks Clock).map (counit base target.carrier))).thenDo
      target.operation) = _
  exact congrArg (fun move => (clockBack base X Clock).thenDo (move.thenDo target.operation))
    ((withClocks Clock).map_comp (pullMove base f) (counit base target.carrier)).symm

/-- The slice adjunction preserves strict operation equations in both
    directions, retaining the same guard and original argument. -/
theorem preserves_iff {first : Algebra (signature A)} (f : Move first.carrier (pushAlgebra base target).carrier) :
    Preserves (signature A) first (pushAlgebra base target) f ↔
      Preserves (signature N) (pullAlgebra base first) target (uncurry base f) := by
  constructor
  · intro known
    have equation : first.operation.thenDo f = (pushAlgebra base target).evaluate f := Subtype.ext known
    have moved := congrArg (uncurry base) equation
    have cut := moved.trans (uncurry_evaluate base target f)
    have comparison := congrArg ((clockMove base Clock first.carrier).thenDo) cut
    have restored := congrArg (fun move => move.thenDo (target.evaluate (uncurry base f)))
      (clock_move_then_back base Clock first.carrier)
    exact congrArg Subtype.val (comparison.trans restored)
  · intro known
    have equation : (pullAlgebra base first).operation.thenDo (uncurry base f) =
        target.evaluate (uncurry base f) := Subtype.ext known
    have inserted := congrArg (fun map => map.thenDo ((pullMove base first.operation).thenDo (uncurry base f)))
      (clock_back_then_move base Clock first.carrier).symm
    have transported := congrArg ((clockBack base first.carrier Clock).thenDo) equation
    have original : first.operation.thenDo f = (pushAlgebra base target).evaluate f :=
      uncurry_injective base (inserted.trans (transported.trans (uncurry_evaluate base target f).symm))
    exact congrArg Subtype.val original

/-- Pullback sends any strict native vertical algebra map to a strict
    map of the pulled algebras over the new result index. -/
theorem pull_preserves {first next : Algebra (signature A)} {map : Move first.carrier next.carrier}
    (keeps : Preserves (signature A) first next map) :
    Preserves (signature N) (pullAlgebra base first) (pullAlgebra base next) (pullMove base map) := by
  have moved : first.operation.thenDo map = next.evaluate map := Subtype.ext keeps
  exact congrArg Subtype.val ((congrArg (fun move => (clockMove base Clock first.carrier).thenDo (pullMove base move))
    moved).trans (algebra_evaluate base first.carrier next map).symm)

end
end NatCubical.Glue.Sections.SignatureNativeVerticalAlgebraAdjunction
