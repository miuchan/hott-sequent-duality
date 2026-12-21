import CubicalSignatureNativeVerticalSliceAdjunction

namespace NatCubical.Glue.Sections.SignatureNativeSliceAlgebraBaseChange

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower (Object Move Endofunctor Signature Algebra Preserves)
open SignatureNativeVerticalBaseChange (pull pullMove pullMove_comp)
open SignatureNativeVerticalSliceAdjunction (push counit curry uncurry uncurry_injective uncurry_pre uncurry_curry)

universe u

noncomputable section

variable {A N : Context.{u}} (base : Map N A)

/-- The exact raw comparison of an arity functor with its evaluation
    in the changed result slice. -/
structure ArityChange (old : Endofunctor A) (next : Endofunctor N) where
  forward : ∀ X, Move (next.obj (pull base X)) (pull base (old.obj X))
  backward : ∀ X, Move (pull base (old.obj X)) (next.obj (pull base X))
  into_out : ∀ X, (forward X).thenDo (backward X) = Move.id _
  out_into : ∀ X, (backward X).thenDo (forward X) = Move.id _
  backwards : ∀ {X Y : Object A} (f : Move X Y),
    (pullMove base (old.map f)).thenDo (backward Y) = (backward X).thenDo (next.map (pullMove base f))

private theorem turn_square {X₁ X₂ Y₁ Y₂ : Object N}
    (enter : Move X₁ X₂) (leave : Move X₂ X₁) (enter' : Move Y₁ Y₂) (leave' : Move Y₂ Y₁)
    (first : Move X₂ Y₂) (second : Move X₁ Y₁)
    (roundLeft : enter.thenDo leave = Move.id X₁) (roundRight : leave'.thenDo enter' = Move.id Y₂)
    (square : first.thenDo leave' = leave.thenDo second) :
    second.thenDo enter' = enter.thenDo first := by
  have inserted := congrArg (fun route => (route.thenDo second).thenDo enter') roundLeft.symm
  have toggled := congrArg (fun route => (enter.thenDo route).thenDo enter') square.symm
  have removed := congrArg ((enter.thenDo first).thenDo) roundRight
  exact inserted.trans (toggled.trans removed)

namespace ArityChange

variable {base} {old : Endofunctor A} {next : Endofunctor N}
  (chart : ArityChange base old next)

theorem forwards {X Y : Object A} (f : Move X Y) :
    (next.map (pullMove base f)).thenDo (chart.forward Y) =
      (chart.forward X).thenDo (pullMove base (old.map f)) :=
  turn_square (chart.forward X) (chart.backward X) (chart.forward Y) (chart.backward Y)
    _ _ (chart.into_out X) (chart.out_into Y) (chart.backwards f)

end ArityChange

/-- Compare the literal input, guard and boundary of two evaluated
    recursive signatures across the chosen result-base map. -/
structure SignatureChange (old : Signature A) (next : Signature N) where
  input : ArityChange base old.input next.input
  guard : ArityChange base old.guard next.guard
  inclusion : ∀ X,
    (pullMove base (old.includeGuard X)).thenDo (input.backward X) =
      (guard.backward X).thenDo (next.includeGuard (pull base X))
  boundary : ∀ X,
    (guard.backward X).thenDo (next.boundary (pull base X)) = pullMove base (old.boundary X)

namespace SignatureChange

variable {base} {old : Signature A} {next : Signature N}
  (chart : SignatureChange base old next)

theorem inclusion_forward (X : Object A) :
    (next.includeGuard (pull base X)).thenDo (chart.input.forward X) =
      (chart.guard.forward X).thenDo (pullMove base (old.includeGuard X)) :=
  turn_square (chart.guard.forward X) (chart.guard.backward X) (chart.input.forward X) (chart.input.backward X)
    _ _ (chart.guard.into_out X) (chart.input.out_into X) (chart.inclusion X)

theorem boundary_forward (X : Object A) :
    next.boundary (pull base X) = (chart.guard.forward X).thenDo (pullMove base (old.boundary X)) :=
  (congrArg (fun move => move.thenDo (next.boundary (pull base X))) (chart.guard.into_out X).symm).trans
    (congrArg ((chart.guard.forward X).thenDo) (chart.boundary X))

def pullAlgebra (first : Algebra old) : Algebra next where
  carrier := pull base first.carrier
  operation := (chart.input.forward first.carrier).thenDo (pullMove base first.operation)
  agrees := by
    let X := first.carrier
    have included := congrArg (fun move => move.thenDo (pullMove base first.operation)) (chart.inclusion_forward X)
    have guard := congrArg (fun move => (chart.guard.forward X).thenDo (pullMove base move))
      (show (old.includeGuard X).thenDo first.operation = old.boundary X from Subtype.ext first.agrees)
    exact congrArg Subtype.val (included.trans (guard.trans (chart.boundary_forward X).symm))

theorem pull_evaluate (first : Algebra old) {X : Object A} (incoming : Move X first.carrier) :
    (chart.pullAlgebra first).evaluate (pullMove base incoming) =
      (chart.input.forward X).thenDo (pullMove base (first.evaluate incoming)) :=
  congrArg (fun move => move.thenDo (pullMove base first.operation)) (chart.input.forwards incoming)

theorem pull_preserves {first last : Algebra old} {map : Move first.carrier last.carrier}
    (keeps : Preserves old first last map) :
    Preserves next (chart.pullAlgebra first) (chart.pullAlgebra last) (pullMove base map) := by
  have moved : first.operation.thenDo map = last.evaluate map := Subtype.ext keeps
  exact congrArg Subtype.val ((congrArg (fun move => (chart.input.forward first.carrier).thenDo (pullMove base move))
    moved).trans (chart.pull_evaluate last map).symm)

section Right

variable (target : Algebra next)

private abbrev moved := push base target.carrier

private def operation : Move (pull base (old.input.obj (moved (base := base) target))) target.carrier :=
  (chart.input.backward (moved (base := base) target)).thenDo (target.evaluate (counit base target.carrier))

private theorem operation_guard :
    (pullMove base (old.includeGuard (moved (base := base) target))).thenDo (chart.operation target) =
      uncurry base (old.boundary (moved (base := base) target)) := by
  let X := moved (base := base) target
  let terminal := counit base target.carrier
  have evaluated : (next.includeGuard (pull base X)).thenDo (target.evaluate terminal) =
      (next.boundary (pull base X)).thenDo terminal :=
    Subtype.ext (target.evaluates_guard terminal)
  change ((pullMove base (old.includeGuard X)).thenDo (chart.input.backward X)).thenDo (target.evaluate terminal) = _
  exact (congrArg (fun map => map.thenDo (target.evaluate terminal)) (chart.inclusion X)).trans
    ((congrArg ((chart.guard.backward X).thenDo) evaluated).trans
      (congrArg (fun map => map.thenDo terminal) (chart.boundary X)))

/-- The slice dependent product carries the operations obtained by
    evaluating the pulled inputs at the actual new parameter. -/
def pushAlgebra : Algebra old where
  carrier := moved (base := base) target
  operation := curry base (chart.operation target)
  agrees := by
    have same : (old.includeGuard (moved (base := base) target)).thenDo (curry base (chart.operation target)) =
        old.boundary (moved (base := base) target) := by
      apply uncurry_injective base
      exact (uncurry_pre base (old.includeGuard (moved (base := base) target)) (curry base (chart.operation target))).trans
        ((congrArg ((pullMove base (old.includeGuard (moved (base := base) target))).thenDo)
          (uncurry_curry base (chart.operation target))).trans (chart.operation_guard target))
    exact congrArg Subtype.val same

private theorem uncurry_evaluate {X : Object A} (f : Move X (chart.pushAlgebra target).carrier) :
    uncurry base ((chart.pushAlgebra target).evaluate f) =
      (chart.input.backward X).thenDo (target.evaluate (uncurry base f)) := by
  have source := uncurry_pre base (old.input.map f) (curry base (chart.operation target))
  have evaluation := congrArg ((pullMove base (old.input.map f)).thenDo) (uncurry_curry base (chart.operation target))
  refine source.trans (evaluation.trans ?_)
  change ((pullMove base (old.input.map f)).thenDo (chart.input.backward (moved (base := base) target))).thenDo
    (target.evaluate (counit base target.carrier)) = _
  have square := congrArg (fun move => move.thenDo (target.evaluate (counit base target.carrier))) (chart.input.backwards f)
  refine square.trans ?_
  change (chart.input.backward X).thenDo
    (((next.input.map (pullMove base f)).thenDo (next.input.map (counit base target.carrier))).thenDo target.operation) = _
  exact congrArg (fun move => (chart.input.backward X).thenDo (move.thenDo target.operation))
    (next.input.map_comp (pullMove base f) (counit base target.carrier)).symm

/-- Between actual strict recursive algebras the slice adjunction
    transports the full equation of operations in both directions. -/
theorem preserves_iff {first : Algebra old} (f : Move first.carrier (chart.pushAlgebra target).carrier) :
    Preserves old first (chart.pushAlgebra target) f ↔
      Preserves next (chart.pullAlgebra first) target (uncurry base f) := by
  constructor
  · intro known
    have equation : first.operation.thenDo f = (chart.pushAlgebra target).evaluate f := Subtype.ext known
    have moved := congrArg (uncurry base) equation
    have cut := moved.trans (chart.uncurry_evaluate target f)
    have comparison := congrArg ((chart.input.forward first.carrier).thenDo) cut
    have restored := congrArg (fun move => move.thenDo (target.evaluate (uncurry base f)))
      (chart.input.into_out first.carrier)
    exact congrArg Subtype.val (comparison.trans restored)
  · intro known
    have equation : (chart.pullAlgebra first).operation.thenDo (uncurry base f) =
        target.evaluate (uncurry base f) := Subtype.ext known
    have inserted := congrArg (fun map => map.thenDo ((pullMove base first.operation).thenDo (uncurry base f)))
      (chart.input.out_into first.carrier).symm
    have transported := congrArg ((chart.input.backward first.carrier).thenDo) equation
    have original : first.operation.thenDo f = (chart.pushAlgebra target).evaluate f :=
      uncurry_injective base (inserted.trans (transported.trans (chart.uncurry_evaluate target f).symm))
    exact congrArg Subtype.val original

end Right
end SignatureChange

end
end NatCubical.Glue.Sections.SignatureNativeSliceAlgebraBaseChange
