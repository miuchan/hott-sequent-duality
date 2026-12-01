import CubicalRankedFiniteWallPeaks
import CubicalPresheafPathKan

namespace NatCubical.RankedPathWalls

open BoundSides (CubeSub Dimension)
open NatCubical.Glue.Sections
open FibreAxes (specialize)

inductive Shape where
  | nat
  | arrow (argument result : Shape)
  | path (body : Shape)

inductive Var : List Shape → Shape → Type
  | here : Var (A :: Γ) A
  | there : Var Γ A → Var (B :: Γ) A

abbrev Renaming (Γ Δ : List Shape) := ∀ {A}, Var Γ A → Var Δ A

def Renaming.lift (names : Renaming Γ Δ) : Renaming (A :: Γ) (A :: Δ) :=
  fun {_} name => match name with
  | .here => .here
  | .there old => .there (names old)

variable {rank : Shape}

mutual
/-- Ordinary terms retain typed binders, and a path introduction and
a whole wall each bind a fresh actual dimension. -/
inductive Term (rank : Shape) : List Shape → Nat → Shape → Type
  | var : Var Γ A → Term rank Γ d A
  | lam : Term rank (A :: Γ) d B → Term rank Γ d (.arrow A B)
  | app : Term rank Γ d (.arrow A B) → Term rank Γ d A → Term rank Γ d B
  | cut : Term rank Γ d A → Term rank (A :: Γ) d B → Term rank Γ d B
  | pathLam : Term rank Γ (d+1) A → Term rank Γ d (.path A)
  | pathApp : Term rank Γ d (.path A) → Dimension d → Term rank Γ d A
  | box : Term rank Γ d rank → Walls rank Γ d → Term rank Γ d rank

inductive Walls (rank : Shape) : List Shape → Nat → Type
  | nil : Walls rank Γ d
  | cons : Dimension d → Term rank Γ (d+1) rank → Walls rank Γ d → Walls rank Γ d
end

mutual
def Term.reindex (sub : CubeSub d e) : Term rank Γ d A → Term rank Γ e A
  | .var name => .var name
  | .lam body => .lam (body.reindex sub)
  | .app fn arg => .app (fn.reindex sub) (arg.reindex sub)
  | .cut arg body => .cut (arg.reindex sub) (body.reindex sub)
  | .pathLam body => .pathLam (body.reindex sub.lift)
  | .pathApp path r => .pathApp (path.reindex sub) (r.subst sub)
  | .box cap sides => .box (cap.reindex sub) (sides.reindex sub)

def Walls.reindex (sub : CubeSub d e) : Walls rank Γ d → Walls rank Γ e
  | .nil => .nil
  | .cons guard wall rest => .cons (guard.subst sub) (wall.reindex sub.lift) (rest.reindex sub)
end

mutual
def Term.rename (names : Renaming Γ Δ) : Term rank Γ d A → Term rank Δ d A
  | .var name => .var (names name)
  | .lam body => .lam (body.rename names.lift)
  | .app fn arg => .app (fn.rename names) (arg.rename names)
  | .cut arg body => .cut (arg.rename names) (body.rename names.lift)
  | .pathLam body => .pathLam (body.rename names)
  | .pathApp path r => .pathApp (path.rename names) r
  | .box cap sides => .box (cap.rename names) (sides.rename names)

def Walls.rename (names : Renaming Γ Δ) : Walls rank Γ d → Walls rank Δ d
  | .nil => .nil
  | .cons guard wall rest => .cons guard (wall.rename names) (rest.rename names)
end

abbrev Environment (rank : Shape) (Γ Δ : List Shape) (d : Nat) :=
  ∀ {A}, Var Γ A → Term rank Δ d A

namespace Environment

def single (arg : Term rank Γ d A) : Environment rank (A :: Γ) Γ d :=
  fun {_} name => match name with
  | .here => arg
  | .there old => .var old

def lift (env : Environment rank Γ Δ d) : Environment rank (A :: Γ) (A :: Δ) d :=
  fun {_} name => match name with
  | .here => .var .here
  | .there old => (env old).rename Var.there

def reindex (env : Environment rank Γ Δ d) (sub : CubeSub d e) : Environment rank Γ Δ e :=
  fun {_} name => (env name).reindex sub

end Environment

mutual
def Term.subst (env : Environment rank Γ Δ d) : Term rank Γ d A → Term rank Δ d A
  | .var name => env name
  | .lam body => .lam (body.subst env.lift)
  | .app fn arg => .app (fn.subst env) (arg.subst env)
  | .cut arg body => .cut (arg.subst env) (body.subst env.lift)
  | .pathLam body => .pathLam (body.subst (env.reindex CubeSub.weaken))
  | .pathApp path r => .pathApp (path.subst env) r
  | .box cap sides => .box (cap.subst env) (sides.subst env)

def Walls.subst (env : Environment rank Γ Δ d) : Walls rank Γ d → Walls rank Δ d
  | .nil => .nil
  | .cons guard wall rest => .cons guard (wall.subst (env.reindex CubeSub.weaken)) (rest.subst env)
end

mutual
theorem Term.reindex_comp (sub : CubeSub d e) (next : CubeSub e f) :
    (term : Term rank Γ d A) → (term.reindex sub).reindex next = term.reindex (sub.thenDo next)
  | .var _ => rfl
  | .lam body => congrArg Term.lam (body.reindex_comp sub next)
  | .app fn arg => by simp only [Term.reindex, fn.reindex_comp sub next, arg.reindex_comp sub next]
  | .cut arg body => by simp only [Term.reindex, arg.reindex_comp sub next, body.reindex_comp sub next]
  | .pathLam body => by simp only [Term.reindex, body.reindex_comp, CubeSub.lift_compose]
  | .pathApp path r => by simp only [Term.reindex, path.reindex_comp sub next, r.subst_compose sub next]
  | .box cap sides => by simp only [Term.reindex, cap.reindex_comp sub next, sides.reindex_comp sub next]

theorem Walls.reindex_comp (sub : CubeSub d e) (next : CubeSub e f) :
    (sides : Walls rank Γ d) → (sides.reindex sub).reindex next = sides.reindex (sub.thenDo next)
  | .nil => rfl
  | .cons guard wall rest => by
    simp only [Walls.reindex, guard.subst_compose sub next, wall.reindex_comp, CubeSub.lift_compose,
      rest.reindex_comp sub next]
end

mutual
theorem Term.reindex_identity : (term : Term rank Γ d A) → term.reindex CubeSub.identity = term
  | .var _ => rfl
  | .lam body => congrArg Term.lam body.reindex_identity
  | .app fn arg => by simp only [Term.reindex, fn.reindex_identity, arg.reindex_identity]
  | .cut arg body => by simp only [Term.reindex, arg.reindex_identity, body.reindex_identity]
  | .pathLam body => by simp only [Term.reindex, cube_lift_identity, body.reindex_identity]
  | .pathApp path r => by simp only [Term.reindex, path.reindex_identity, r.subst_identity]
  | .box cap sides => by simp only [Term.reindex, cap.reindex_identity, sides.reindex_identity]

theorem Walls.reindex_identity : (sides : Walls rank Γ d) → sides.reindex CubeSub.identity = sides
  | .nil => rfl
  | .cons guard wall rest => by
    simp only [Walls.reindex, guard.subst_identity, cube_lift_identity, wall.reindex_identity, rest.reindex_identity]
end

mutual
theorem Term.reindex_rename (names : Renaming Γ Δ) (sub : CubeSub d e) :
    (term : Term rank Γ d A) → (term.rename names).reindex sub = (term.reindex sub).rename names
  | .var _ => rfl
  | .lam body => congrArg Term.lam (body.reindex_rename names.lift sub)
  | .app fn arg => by simp only [Term.rename, Term.reindex, fn.reindex_rename names sub, arg.reindex_rename names sub]
  | .cut arg body => by
    simp only [Term.rename, Term.reindex, arg.reindex_rename names sub, body.reindex_rename names.lift sub]
  | .pathLam body => congrArg Term.pathLam (body.reindex_rename names sub.lift)
  | .pathApp path _ => by simp only [Term.rename, Term.reindex, path.reindex_rename names sub]
  | .box cap sides => by simp only [Term.rename, Term.reindex, cap.reindex_rename names sub, sides.reindex_rename names sub]

theorem Walls.reindex_rename (names : Renaming Γ Δ) (sub : CubeSub d e) :
    (sides : Walls rank Γ d) → (sides.rename names).reindex sub = (sides.reindex sub).rename names
  | .nil => rfl
  | .cons _ wall rest => by
    simp only [Walls.rename, Walls.reindex, wall.reindex_rename names sub.lift, rest.reindex_rename names sub]
end

private theorem reindex_lift (env : Environment rank Γ Δ d) (sub : CubeSub d e) :
    (Environment.reindex (Environment.lift (A := A) env) sub : Environment rank (A :: Γ) (A :: Δ) e) =
      (Environment.lift (env.reindex sub) : Environment rank (A :: Γ) (A :: Δ) e) := by
  funext T name
  cases name with
  | here => rfl
  | there old => exact (env old).reindex_rename Var.there sub

private theorem reindex_weaken (env : Environment rank Γ Δ d) (sub : CubeSub d e) :
    (Environment.reindex (env.reindex (CubeSub.weaken : CubeSub d (d+1))) sub.lift : Environment rank Γ Δ (e+1)) =
      (Environment.reindex (env.reindex sub) CubeSub.weaken : Environment rank Γ Δ (e+1)) := by
  funext T name
  change ((env name).reindex CubeSub.weaken).reindex sub.lift = ((env name).reindex sub).reindex CubeSub.weaken
  rw [Term.reindex_comp, Term.reindex_comp, weaken_lift]

mutual
theorem Term.reindex_subst (env : Environment rank Γ Δ d) (sub : CubeSub d e) :
    (term : Term rank Γ d A) → (term.subst env).reindex sub = (term.reindex sub).subst (env.reindex sub)
  | .var _ => rfl
  | .lam body => by simp only [Term.subst, Term.reindex, body.reindex_subst env.lift sub, reindex_lift]
  | .app fn arg => by simp only [Term.subst, Term.reindex, fn.reindex_subst env sub, arg.reindex_subst env sub]
  | .cut arg body => by
    simp only [Term.subst, Term.reindex, arg.reindex_subst env sub, body.reindex_subst env.lift sub, reindex_lift]
  | .pathLam body => by
    simp only [Term.subst, Term.reindex, body.reindex_subst (env.reindex CubeSub.weaken) sub.lift, reindex_weaken]
  | .pathApp path _ => by simp only [Term.subst, Term.reindex, path.reindex_subst env sub]
  | .box cap sides => by simp only [Term.subst, Term.reindex, cap.reindex_subst env sub, sides.reindex_subst env sub]

theorem Walls.reindex_subst (env : Environment rank Γ Δ d) (sub : CubeSub d e) :
    (sides : Walls rank Γ d) → (sides.subst env).reindex sub = (sides.reindex sub).subst (env.reindex sub)
  | .nil => rfl
  | .cons _ wall rest => by
    simp only [Walls.subst, Walls.reindex, wall.reindex_subst (env.reindex CubeSub.weaken) sub.lift, reindex_weaken,
      rest.reindex_subst env sub]
end

/-- The actual path specialization commutes with ordinary substitution,
including replacements which themselves contain path or wall binders. -/
theorem specialize_subst (body : Term rank Γ (d+1) A) (position : Dimension d)
    (env : Environment rank Γ Δ d) :
    (body.reindex (specialize position)).subst env =
      (body.subst (env.reindex CubeSub.weaken)).reindex (specialize position) := by
  rw [Term.reindex_subst]
  apply congrArg (fun entries : Environment rank Γ Δ d => (body.reindex (specialize position)).subst entries)
  funext T name
  change env name = ((env name).reindex CubeSub.weaken).reindex (specialize position)
  rw [Term.reindex_comp, FibreAxes.weaken_specialize, Term.reindex_identity]

inductive Active (rank : Shape) : {Γ : List Shape} → {d : Nat} →
    Walls rank Γ d → Term rank Γ (d+1) rank → Prop
  | here (guard : Dimension d) (wall : Term rank Γ (d+1) rank) (rest : Walls rank Γ d) :
      (Extent.formula guard).holds CubeSub.identity → Active rank (.cons guard wall rest) wall
  | there (guard : Dimension d) (wall : Term rank Γ (d+1) rank) {rest : Walls rank Γ d}
      {selected : Term rank Γ (d+1) rank} :
      Active rank rest selected → Active rank (.cons guard wall rest) selected

private theorem restrict_full (guard : Dimension d) (sub : CubeSub d e)
    (active : (Extent.formula guard).holds CubeSub.identity) :
    (Extent.formula (guard.subst sub)).holds CubeSub.identity := by
  rw [← Extent.formula_pull]
  change (Extent.formula guard).holds (sub.thenDo CubeSub.identity)
  rw [cube_right_identity, ← cube_left_identity sub]
  exact (Extent.formula guard).stable active sub

theorem Active.reindex (sub : CubeSub d e) {sides : Walls rank Γ d} {wall : Term rank Γ (d+1) rank}
    (active : Active rank sides wall) : Active rank (sides.reindex sub) (wall.reindex sub.lift) := by
  induction active with
  | here guard wall rest forced =>
    exact .here (guard.subst sub) (wall.reindex sub.lift) (rest.reindex sub) (restrict_full guard sub forced)
  | there guard wall _ ih => exact .there (guard.subst sub) (wall.reindex sub.lift) (ih sub)

mutual
/-- Compatible source reduction for ordinary beta, principal cuts,
signed Path beta, and arbitrary active whole-wall boundaries. -/
inductive Step (rank : Shape) : {Γ : List Shape} → {d : Nat} → {A : Shape} →
    Term rank Γ d A → Term rank Γ d A → Prop
  | beta (arg : Term rank Γ d A) (body : Term rank (A :: Γ) d B) :
      Step rank (.app (.lam body) arg) (body.subst (Environment.single arg))
  | principal (arg : Term rank Γ d A) (body : Term rank (A :: Γ) d B) :
      Step rank (.cut arg body) (body.subst (Environment.single arg))
  | pathBeta (body : Term rank Γ (d+1) A) (position : Dimension d) :
      Step rank (.pathApp (.pathLam body) position) (body.reindex (specialize position))
  | lam {first next : Term rank (A :: Γ) d B} :
      Step rank first next → Step rank (.lam first) (.lam next)
  | fn (arg : Term rank Γ d A) {first next : Term rank Γ d (.arrow A B)} :
      Step rank first next → Step rank (.app first arg) (.app next arg)
  | arg (function : Term rank Γ d (.arrow A B)) {first next : Term rank Γ d A} :
      Step rank first next → Step rank (.app function first) (.app function next)
  | cutArg (body : Term rank (A :: Γ) d B) {first next : Term rank Γ d A} :
      Step rank first next → Step rank (.cut first body) (.cut next body)
  | cutBody (arg : Term rank Γ d A) {first next : Term rank (A :: Γ) d B} :
      Step rank first next → Step rank (.cut arg first) (.cut arg next)
  | pathLam {first next : Term rank Γ (d+1) A} :
      Step rank first next → Step rank (.pathLam first) (.pathLam next)
  | pathApp (position : Dimension d) {first next : Term rank Γ d (.path A)} :
      Step rank first next → Step rank (.pathApp first position) (.pathApp next position)
  | full (cap : Term rank Γ d rank) {sides : Walls rank Γ d} {wall : Term rank Γ (d+1) rank} :
      Active rank sides wall → Step rank (.box cap sides) (wall.reindex (CubeSub.close true))
  | cap (sides : Walls rank Γ d) {first next : Term rank Γ d rank} :
      Step rank first next → Step rank (.box first sides) (.box next sides)
  | walls (cap : Term rank Γ d rank) {first next : Walls rank Γ d} :
      WallStep rank first next → Step rank (.box cap first) (.box cap next)

inductive WallStep (rank : Shape) : {Γ : List Shape} → {d : Nat} →
    Walls rank Γ d → Walls rank Γ d → Prop
  | head (guard : Dimension d) (rest : Walls rank Γ d) {first next : Term rank Γ (d+1) rank} :
      Step rank first next → WallStep rank (.cons guard first rest) (.cons guard next rest)
  | tail (guard : Dimension d) (wall : Term rank Γ (d+1) rank) {first next : Walls rank Γ d} :
      WallStep rank first next → WallStep rank (.cons guard wall first) (.cons guard wall next)
end

private theorem ordinary_beta_reindex (body : Term rank (A :: Γ) d B) (arg : Term rank Γ d A) (sub : CubeSub d e) :
    (body.subst (Environment.single arg)).reindex sub =
      (body.reindex sub).subst (Environment.single (arg.reindex sub)) := by
  rw [Term.reindex_subst]
  apply congrArg (fun entries : Environment rank (A :: Γ) Γ e => (body.reindex sub).subst entries)
  funext T name
  cases name <;> rfl

mutual
theorem Step.reindex (sub : CubeSub d e) : {first next : Term rank Γ d A} →
    Step rank first next → Step rank (first.reindex sub) (next.reindex sub)
  | _, _, .beta operand body => by rw [ordinary_beta_reindex]; exact .beta (operand.reindex sub) (body.reindex sub)
  | _, _, .principal operand body => by rw [ordinary_beta_reindex]; exact .principal (operand.reindex sub) (body.reindex sub)
  | _, _, .pathBeta body position => by
    rw [Term.reindex_comp, PathLine.Member.specialize_restrict, ← Term.reindex_comp]
    exact .pathBeta (body.reindex sub.lift) (position.subst sub)
  | _, _, .lam move => .lam (Step.reindex sub move)
  | _, _, .fn operand move => .fn (operand.reindex sub) (Step.reindex sub move)
  | _, _, .arg function move => .arg (function.reindex sub) (Step.reindex sub move)
  | _, _, .cutArg body move => .cutArg (body.reindex sub) (Step.reindex sub move)
  | _, _, .cutBody operand move => .cutBody (operand.reindex sub) (Step.reindex sub move)
  | _, _, .pathLam move => .pathLam (Step.reindex sub.lift move)
  | _, _, .pathApp position move => .pathApp (position.subst sub) (Step.reindex sub move)
  | _, _, .full bottom active => by
    rw [Term.reindex_comp, ← CubeSub.lift_close, ← Term.reindex_comp]
    exact .full (bottom.reindex sub) (active.reindex sub)
  | _, _, .cap sides move => .cap (sides.reindex sub) (Step.reindex sub move)
  | _, _, .walls bottom move => .walls (bottom.reindex sub) (WallStep.reindex sub move)

theorem WallStep.reindex (sub : CubeSub d e) : {first next : Walls rank Γ d} →
    WallStep rank first next → WallStep rank (first.reindex sub) (next.reindex sub)
  | _, _, .head guard rest move => .head (guard.subst sub) (rest.reindex sub) (Step.reindex sub.lift move)
  | _, _, .tail guard line move => .tail (guard.subst sub) (line.reindex sub.lift) (WallStep.reindex sub move)
end

end NatCubical.RankedPathWalls
