import CubicalRankedFullFace

namespace NatCubical.RankedFiniteWalls

open BoundSides (CubeSub Dimension)
open SimpleFunctions (Ty Var Renaming ReductionPath)
open NatCubical.Glue.Sections

variable {rank : Ty}

mutual

/-- Every box has its own finite number of walls, all with the same
result rank. Each whole wall binds one fresh composition coordinate. -/
inductive Term (rank : Ty) : List Ty → Nat → Ty → Type
  | var : Var Γ A → Term rank Γ d A
  | lam : Term rank (A :: Γ) d B → Term rank Γ d (.arrow A B)
  | app : Term rank Γ d (.arrow A B) → Term rank Γ d A → Term rank Γ d B
  | cut : Term rank Γ d A → Term rank (A :: Γ) d B → Term rank Γ d B
  | box : Term rank Γ d rank → Walls rank Γ d → Term rank Γ d rank

inductive Walls (rank : Ty) : List Ty → Nat → Type
  | nil : Walls rank Γ d
  | cons : Dimension d → Term rank Γ (d+1) rank → Walls rank Γ d → Walls rank Γ d

end

mutual
def Term.reindex (sub : CubeSub d e) : Term rank Γ d A → Term rank Γ e A
  | .var name => .var name
  | .lam body => .lam (body.reindex sub)
  | .app fn arg => .app (fn.reindex sub) (arg.reindex sub)
  | .cut arg body => .cut (arg.reindex sub) (body.reindex sub)
  | .box cap walls => .box (cap.reindex sub) (walls.reindex sub)

def Walls.reindex (sub : CubeSub d e) : Walls rank Γ d → Walls rank Γ e
  | .nil => .nil
  | .cons guard side rest => .cons (guard.subst sub) (side.reindex sub.lift) (rest.reindex sub)
end

mutual
def Term.rename (names : Renaming Γ Δ) : Term rank Γ d A → Term rank Δ d A
  | .var name => .var (names name)
  | .lam body => .lam (body.rename names.lift)
  | .app fn arg => .app (fn.rename names) (arg.rename names)
  | .cut arg body => .cut (arg.rename names) (body.rename names.lift)
  | .box cap walls => .box (cap.rename names) (walls.rename names)

def Walls.rename (names : Renaming Γ Δ) : Walls rank Γ d → Walls rank Δ d
  | .nil => .nil
  | .cons guard side rest => .cons guard (side.rename names) (rest.rename names)
end

abbrev Environment (rank : Ty) (Γ Δ : List Ty) (d : Nat) :=
  ∀ {A}, Var Γ A → Term rank Δ d A

namespace Environment

def single (argument : Term rank Γ d A) : Environment rank (A :: Γ) Γ d :=
  fun {_} name => match name with
  | .here => argument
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
  | .box cap walls => .box (cap.subst env) (walls.subst env)

def Walls.subst (env : Environment rank Γ Δ d) : Walls rank Γ d → Walls rank Δ d
  | .nil => .nil
  | .cons guard side rest => .cons guard (side.subst (env.reindex CubeSub.weaken)) (rest.subst env)
end

/-- Availability is local to the selected written guard. Any available
wall may be read, including one producing an ordinary function. -/
inductive Active (rank : Ty) : {Γ : List Ty} → {d : Nat} →
    Walls rank Γ d → Term rank Γ (d+1) rank → Prop
  | here (guard : Dimension d) (side : Term rank Γ (d+1) rank) (rest : Walls rank Γ d) :
      (Extent.formula guard).holds CubeSub.identity → Active rank (.cons guard side rest) side
  | there (guard : Dimension d) (first : Term rank Γ (d+1) rank) {rest : Walls rank Γ d}
      {selected : Term rank Γ (d+1) rank} :
      Active rank rest selected → Active rank (.cons guard first rest) selected

mutual

inductive Step (rank : Ty) : {Γ : List Ty} → {d : Nat} → {A : Ty} →
    Term rank Γ d A → Term rank Γ d A → Prop
  | beta (arg : Term rank Γ d A) (body : Term rank (A :: Γ) d B) :
      Step rank (.app (.lam body) arg) (body.subst (Environment.single arg))
  | principal (arg : Term rank Γ d A) (body : Term rank (A :: Γ) d B) :
      Step rank (.cut arg body) (body.subst (Environment.single arg))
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
  | full (cap : Term rank Γ d rank) {walls : Walls rank Γ d} {selected : Term rank Γ (d+1) rank} :
      Active rank walls selected → Step rank (.box cap walls) (selected.reindex (CubeSub.close true))
  | cap (walls : Walls rank Γ d) {first next : Term rank Γ d rank} :
      Step rank first next → Step rank (.box first walls) (.box next walls)
  | walls (cap : Term rank Γ d rank) {first next : Walls rank Γ d} :
      WallStep rank first next → Step rank (.box cap first) (.box cap next)

inductive WallStep (rank : Ty) : {Γ : List Ty} → {d : Nat} →
    Walls rank Γ d → Walls rank Γ d → Prop
  | head (guard : Dimension d) (rest : Walls rank Γ d) {first next : Term rank Γ (d+1) rank} :
      Step rank first next → WallStep rank (.cons guard first rest) (.cons guard next rest)
  | tail (guard : Dimension d) (side : Term rank Γ (d+1) rank) {first next : Walls rank Γ d} :
      WallStep rank first next → WallStep rank (.cons guard side first) (.cons guard side next)

end

mutual
theorem Term.reindex_comp (sub : CubeSub d e) (next : CubeSub e f) :
    (term : Term rank Γ d A) → (term.reindex sub).reindex next = term.reindex (sub.thenDo next)
  | .var _ => rfl
  | .lam body => congrArg Term.lam (body.reindex_comp sub next)
  | .app fn arg => by simp [Term.reindex, fn.reindex_comp sub next, arg.reindex_comp sub next]
  | .cut arg body => by simp [Term.reindex, arg.reindex_comp sub next, body.reindex_comp sub next]
  | .box cap walls => by simp [Term.reindex, cap.reindex_comp sub next, walls.reindex_comp sub next]

theorem Walls.reindex_comp (sub : CubeSub d e) (next : CubeSub e f) :
    (walls : Walls rank Γ d) → (walls.reindex sub).reindex next = walls.reindex (sub.thenDo next)
  | .nil => rfl
  | .cons guard side rest => by
    simp only [Walls.reindex, guard.subst_compose sub next, side.reindex_comp sub.lift next.lift,
      CubeSub.lift_compose, rest.reindex_comp sub next]
end

mutual
theorem Term.reindex_rename (names : Renaming Γ Δ) (sub : CubeSub d e) :
    (term : Term rank Γ d A) → (term.rename names).reindex sub = (term.reindex sub).rename names
  | .var _ => rfl
  | .lam body => congrArg Term.lam (body.reindex_rename names.lift sub)
  | .app fn arg => by simp [Term.rename, Term.reindex, fn.reindex_rename names sub, arg.reindex_rename names sub]
  | .cut arg body => by simp [Term.rename, Term.reindex, arg.reindex_rename names sub, body.reindex_rename names.lift sub]
  | .box cap walls => by simp [Term.rename, Term.reindex, cap.reindex_rename names sub, walls.reindex_rename names sub]

theorem Walls.reindex_rename (names : Renaming Γ Δ) (sub : CubeSub d e) :
    (walls : Walls rank Γ d) → (walls.rename names).reindex sub = (walls.reindex sub).rename names
  | .nil => rfl
  | .cons _ side rest => by simp [Walls.rename, Walls.reindex, side.reindex_rename names sub.lift, rest.reindex_rename names sub]
end

private theorem Environment.reindex_lift (env : Environment rank Γ Δ d) (sub : CubeSub d e) :
    (Environment.reindex (Environment.lift (A := A) env) sub : Environment rank (A :: Γ) (A :: Δ) e) =
      (Environment.lift (env.reindex sub) : Environment rank (A :: Γ) (A :: Δ) e) := by
  funext T name
  cases name with
  | here => rfl
  | there old => exact (env old).reindex_rename Var.there sub

private theorem Environment.reindex_weaken (env : Environment rank Γ Δ d) (sub : CubeSub d e) :
    (Environment.reindex (env.reindex (CubeSub.weaken : CubeSub d (d+1))) sub.lift : Environment rank Γ Δ (e+1)) =
      (Environment.reindex (env.reindex sub) CubeSub.weaken : Environment rank Γ Δ (e+1)) := by
  funext T name
  change ((env name).reindex CubeSub.weaken).reindex sub.lift = ((env name).reindex sub).reindex CubeSub.weaken
  rw [Term.reindex_comp, Term.reindex_comp, weaken_lift]

mutual
theorem Term.reindex_subst (env : Environment rank Γ Δ d) (sub : CubeSub d e) :
    (term : Term rank Γ d A) → (term.subst env).reindex sub = (term.reindex sub).subst (env.reindex sub)
  | .var _ => rfl
  | .lam body => by simp [Term.subst, Term.reindex, body.reindex_subst env.lift sub, Environment.reindex_lift]
  | .app fn arg => by simp [Term.subst, Term.reindex, fn.reindex_subst env sub, arg.reindex_subst env sub]
  | .cut arg body => by
    simp [Term.subst, Term.reindex, arg.reindex_subst env sub, body.reindex_subst env.lift sub, Environment.reindex_lift]
  | .box cap walls => by simp [Term.subst, Term.reindex, cap.reindex_subst env sub, walls.reindex_subst env sub]

theorem Walls.reindex_subst (env : Environment rank Γ Δ d) (sub : CubeSub d e) :
    (walls : Walls rank Γ d) → (walls.subst env).reindex sub = (walls.reindex sub).subst (env.reindex sub)
  | .nil => rfl
  | .cons _ side rest => by
    simp only [Walls.reindex, Walls.subst, side.reindex_subst (env.reindex CubeSub.weaken) sub.lift,
      Environment.reindex_weaken, rest.reindex_subst env sub]
end

private theorem beta_reindex (body : Term rank (A :: Γ) d B) (arg : Term rank Γ d A) (sub : CubeSub d e) :
    (body.subst (Environment.single arg)).reindex sub =
      (body.reindex sub).subst (Environment.single (arg.reindex sub)) := by
  rw [Term.reindex_subst]
  apply congrArg (fun env : Environment rank (A :: Γ) Γ e => (body.reindex sub).subst env)
  funext T name
  cases name <;> rfl

private theorem stays_full (guard : Dimension d) (sub : CubeSub d e)
    (active : (Extent.formula guard).holds CubeSub.identity) :
    (Extent.formula (guard.subst sub)).holds CubeSub.identity := by
  rw [← Extent.formula_pull]
  change (Extent.formula guard).holds (sub.thenDo CubeSub.identity)
  rw [cube_right_identity, ← cube_left_identity sub]
  exact (Extent.formula guard).stable active sub

theorem Active.reindex (sub : CubeSub d e) {walls : Walls rank Γ d} {side : Term rank Γ (d+1) rank}
    (active : Active rank walls side) : Active rank (walls.reindex sub) (side.reindex sub.lift) := by
  induction active with
  | here guard side rest forced =>
    exact .here (guard.subst sub) (side.reindex sub.lift) (rest.reindex sub) (stays_full guard sub forced)
  | there guard side _ ih => exact .there (guard.subst sub) (side.reindex sub.lift) (ih sub)

mutual
theorem Step.reindex (sub : CubeSub d e) : {first next : Term rank Γ d A} →
    Step rank first next → Step rank (first.reindex sub) (next.reindex sub)
  | _, _, .beta operand body => by rw [beta_reindex]; exact .beta (operand.reindex sub) (body.reindex sub)
  | _, _, .principal operand body => by rw [beta_reindex]; exact .principal (operand.reindex sub) (body.reindex sub)
  | _, _, .lam move => .lam (Step.reindex sub move)
  | _, _, .fn operand move => .fn (operand.reindex sub) (Step.reindex sub move)
  | _, _, .arg function move => .arg (function.reindex sub) (Step.reindex sub move)
  | _, _, .cutArg body move => .cutArg (body.reindex sub) (Step.reindex sub move)
  | _, _, .cutBody operand move => .cutBody (operand.reindex sub) (Step.reindex sub move)
  | _, _, .full bottom present => by
    rw [Term.reindex_comp, ← CubeSub.lift_close, ← Term.reindex_comp]
    exact .full (bottom.reindex sub) (present.reindex sub)
  | _, _, .cap sides move => .cap (sides.reindex sub) (Step.reindex sub move)
  | _, _, .walls bottom move => .walls (bottom.reindex sub) (WallStep.reindex sub move)

theorem WallStep.reindex (sub : CubeSub d e) : {first next : Walls rank Γ d} →
    WallStep rank first next → WallStep rank (first.reindex sub) (next.reindex sub)
  | _, _, .head guard rest move => .head (guard.subst sub) (rest.reindex sub) (Step.reindex sub.lift move)
  | _, _, .tail guard side move => .tail (guard.subst sub) (side.reindex sub.lift) (WallStep.reindex sub move)
end

mutual
theorem Term.reindex_identity : (term : Term rank Γ d A) → term.reindex CubeSub.identity = term
  | .var _ => rfl
  | .lam body => congrArg Term.lam body.reindex_identity
  | .app fn arg => by simp only [Term.reindex, fn.reindex_identity, arg.reindex_identity]
  | .cut arg body => by simp only [Term.reindex, arg.reindex_identity, body.reindex_identity]
  | .box cap walls => by simp only [Term.reindex, cap.reindex_identity, walls.reindex_identity]

theorem Walls.reindex_identity : (walls : Walls rank Γ d) → walls.reindex CubeSub.identity = walls
  | .nil => rfl
  | .cons guard side rest => by
    simp only [Walls.reindex, guard.subst_identity, cube_lift_identity, side.reindex_identity, rest.reindex_identity]
end

namespace SingleWall

/-- The earlier one-wall ranked calculus embeds as actual syntax and
reduction, with one row at each native constructor. -/
def embed : RankedFullFace.Expr rank Γ d A → Term rank Γ d A
  | .var name => .var name
  | .lam body => .lam (embed body)
  | .app fn arg => .app (embed fn) (embed arg)
  | .cut arg body => .cut (embed arg) (embed body)
  | .native () guard (.cons cap (.cons side .nil)) => .box (embed cap) (.cons guard (embed side) .nil)

theorem embed_reindex (sub : CubeSub d e) : (term : RankedFullFace.Expr rank Γ d A) →
    embed (term.reindex sub) = (embed term).reindex sub
  | .var _ => rfl
  | .lam body => congrArg Term.lam (embed_reindex sub body)
  | .app fn arg => by simp only [RankedNativeBeta.Term.reindex, embed, Term.reindex, embed_reindex sub fn, embed_reindex sub arg]
  | .cut arg body => by simp only [RankedNativeBeta.Term.reindex, embed, Term.reindex, embed_reindex sub arg, embed_reindex sub body]
  | .native () guard (.cons bottom (.cons side .nil)) => by
    change Term.box (embed (bottom.reindex sub)) (.cons (guard.subst sub) (embed (side.reindex sub.lift)) .nil) = _
    rw [embed_reindex sub bottom, embed_reindex sub.lift side]
    rfl

theorem embed_rename (names : Renaming Γ Δ) : (term : RankedFullFace.Expr rank Γ d A) →
    embed (term.rename names) = (embed term).rename names
  | .var _ => rfl
  | .lam body => congrArg Term.lam (embed_rename names.lift body)
  | .app fn arg => by simp only [RankedNativeBeta.Term.rename, embed, Term.rename, embed_rename names fn, embed_rename names arg]
  | .cut arg body => by
    simp only [RankedNativeBeta.Term.rename, embed, Term.rename, embed_rename names arg, embed_rename names.lift body]
  | .native () guard (.cons bottom (.cons side .nil)) => by
    change Term.box (embed (bottom.rename names)) (.cons guard (embed (side.rename names)) .nil) = _
    rw [embed_rename names bottom, embed_rename names side]
    rfl

private def environment (env : RankedNativeBeta.Environment (RankedFullFace.signature rank) Γ Δ d) :
    Environment rank Γ Δ d :=
  fun {_} name => embed (env name)

private theorem environment_lift (env : RankedNativeBeta.Environment (RankedFullFace.signature rank) Γ Δ d) :
    (environment (RankedNativeBeta.Environment.lift (A := A) env) : Environment rank (A :: Γ) (A :: Δ) d) =
      (Environment.lift (environment env) : Environment rank (A :: Γ) (A :: Δ) d) := by
  funext T name
  cases name with
  | here => rfl
  | there old => exact embed_rename Var.there (env old)

private theorem environment_cap (env : RankedNativeBeta.Environment (RankedFullFace.signature rank) Γ Δ d) :
    (environment (env.forSlot (RankedFullFace.capSlot rank)) : Environment rank Γ Δ d) =
      (environment env : Environment rank Γ Δ d) := by
  funext T name
  exact (embed_reindex CubeSub.identity (env name)).trans (embed (env name)).reindex_identity

private theorem environment_wall (env : RankedNativeBeta.Environment (RankedFullFace.signature rank) Γ Δ d) :
    (environment (env.forSlot (RankedFullFace.wallSlot rank)) : Environment rank Γ Δ (d+1)) =
      (Environment.reindex (environment env) CubeSub.weaken : Environment rank Γ Δ (d+1)) := by
  funext T name
  change embed ((env name).reindex (RankedNativeBeta.weakenCube d 1)) = (embed (env name)).reindex CubeSub.weaken
  rw [embed_reindex, RankedNativeBeta.weakenCube, RankedNativeBeta.weakenCube, cube_left_identity]

theorem embed_subst (env : RankedNativeBeta.Environment (RankedFullFace.signature rank) Γ Δ d) :
    (term : RankedFullFace.Expr rank Γ d A) → embed (term.subst env) = (embed term).subst (environment env)
  | .var _ => rfl
  | .lam body => by
    simp only [RankedNativeBeta.Term.subst, embed, Term.subst, embed_subst, environment_lift]
  | .app fn arg => by
    simp only [RankedNativeBeta.Term.subst, embed, Term.subst, embed_subst env fn, embed_subst env arg]
  | .cut arg body => by
    simp only [RankedNativeBeta.Term.subst, embed, Term.subst, embed_subst env arg, embed_subst, environment_lift]
  | .native () guard (.cons bottom (.cons side .nil)) => by
    change Term.box (embed (bottom.subst (env.forSlot (RankedFullFace.capSlot rank))))
      (.cons guard (embed (side.subst (env.forSlot (RankedFullFace.wallSlot rank)))) .nil) = _
    rw [embed_subst _ bottom, embed_subst _ side, environment_cap, environment_wall]
    rfl

private theorem environment_single (arg : RankedFullFace.Expr rank Γ d A) :
    (environment (RankedNativeBeta.Environment.single arg) : Environment rank (A :: Γ) Γ d) =
      (Environment.single (embed arg) : Environment rank (A :: Γ) Γ d) := by
  funext T name
  cases name <;> rfl

theorem embed_step : {first next : RankedFullFace.Expr rank Γ d A} →
    RankedFullFace.Step rank first next → Step rank (embed first) (embed next)
  | _, _, .beta arg body => by
    rw [embed_subst, environment_single]
    exact .beta (embed arg) (embed body)
  | _, _, .principal arg body => by
    rw [embed_subst, environment_single]
    exact .principal (embed arg) (embed body)
  | _, _, .lam move => .lam (embed_step move)
  | _, _, .fn arg move => .fn (embed arg) (embed_step move)
  | _, _, .arg fn move => .arg (embed fn) (embed_step move)
  | _, _, .cutArg body move => .cutArg (embed body) (embed_step move)
  | _, _, .cutBody arg move => .cutBody (embed arg) (embed_step move)
  | _, _, .full guard bottom side forced => by
    rw [embed_reindex]
    exact .full (embed bottom) (.here guard (embed side) .nil forced)
  | _, _, .cap guard side move => .cap (.cons guard (embed side) .nil) (embed_step move)
  | _, _, .wall guard bottom move => .walls (embed bottom) (.head guard .nil (embed_step move))

end SingleWall

end NatCubical.RankedFiniteWalls
