import SyntacticCwFHoTTPathExtensionFirstReflexivity

namespace SyntacticCwF.HoTTComprehension

open HoTTJudgments (HasTerm TermEquality)
open RawBinders (Expr)

/-- A path object together with its typed induction and reflexivity computation. -/
structure EliminablePath (X : TelescopeContext) where
  path : ContextPath contexts X
  eliminate : PathElimination path

private abbrev trivialPath (X : TelescopeContext) : ContextPath contexts X where
  total := X
  source := identity X
  target := identity X
  refl := identity X
  refl_source := contexts.id_then (identity X)
  refl_target := contexts.id_then (identity X)

private def trivialElimination (X : TelescopeContext) : PathElimination (trivialPath X) where
  fill C method := ⟨method.val, congrArg Subtype.val (pullType_identity C) ▸ method.property⟩
  computes C method := by
    change TermEquality X.written (method.val.substitute Expr.var) method.val (pullType C (identity X)).val
    rw [Expr.substitute_identity]
    exact .refl method.property

/-- Finite identity telescopes are built declaration by declaration.
    The newly added proof compares transport of the left member with
    the right member in the target family. -/
def telescopeInduction (base : TelescopeContext) : {X : TelescopeContext} → Telescope comprehension base X → EliminablePath X
  | _, .empty => ⟨trivialPath base, trivialElimination base⟩
  | _, .snoc previous A =>
    let older := telescopeInduction base previous
    ⟨PathExtension.extendPath older.path A older.eliminate, PathExtension.extendElimination older.path A older.eliminate⟩

/-- The endpoint maps agree on the original parameter telescope. -/
theorem telescopeInduction_over (base : TelescopeContext) : ∀ {X : TelescopeContext} (tower : Telescope comprehension base X),
    thenDo (telescopeInduction base tower).path.source tower.projection =
      thenDo (telescopeInduction base tower).path.target tower.projection
  | _, .empty => rfl
  | _, .snoc prior A => by
    let older := telescopeInduction base prior
    let transport := PathExtension.transportFromElimination older.path A older.eliminate
    let previous := PathExtension.previousPath older.path A transport
    let left := PathExtension.source older.path A transport
    let right := PathExtension.target older.path A transport
    change thenDo left (thenDo (project A) prior.projection) = thenDo right (thenDo (project A) prior.projection)
    calc
      _ = thenDo (thenDo left (project A)) prior.projection := (contexts.assoc _ _ _).symm
      _ = thenDo (thenDo previous older.path.source) prior.projection :=
        congrArg (fun f => thenDo f prior.projection) (PathExtension.source_over older.path A transport)
      _ = thenDo previous (thenDo older.path.source prior.projection) := contexts.assoc _ _ _
      _ = thenDo previous (thenDo older.path.target prior.projection) :=
        congrArg (thenDo previous) (telescopeInduction_over base prior)
      _ = thenDo (thenDo previous older.path.target) prior.projection := (contexts.assoc _ _ _).symm
      _ = thenDo (thenDo right (project A)) prior.projection :=
        congrArg (fun f => thenDo f prior.projection) (PathExtension.target_over older.path A transport).symm
      _ = _ := contexts.assoc _ _ _

/-- Every well-formed written context has the computed telescope path object
    with endpoints, reflexivity and contextual induction. -/
def contextInduction (X : TelescopeContext) : EliminablePath X :=
  telescopeInduction emptyContext (declarations X.written X.formed)

/-- The original upper coordinate of a display lifting problem is recovered
    by judgmental computation of contextual induction. -/
theorem contextDisplayLift {X B : TelescopeContext} (R : TypeAt B)
    (upper : Hom X (extend R)) (lower : Hom (contextInduction X).path.total B)
    (square : thenDo upper (project R) = thenDo (contextInduction X).path.refl lower) :
    ∃ lifted : Hom (contextInduction X).path.total (extend R),
      thenDo lifted (project R) = lower ∧ CoordinatesEqual (thenDo (contextInduction X).path.refl lifted) upper :=
  (contextInduction X).eliminate.displayLift R upper lower square

end SyntacticCwF.HoTTComprehension
