import CubicalRankedPathWallPeaks
import CubicalGeneratedGuardCanonical

namespace NatCubical.RankedPathWalls

open BoundSides (CubeSub Dimension)
open SimpleFunctions (ReductionPath)
open NatCubical.Glue.Sections

variable {rank : Shape}

/-- Enumerate every active written line, including overlaps. -/
def Walls.activeRows : (walls : Walls rank Γ d) → List (Selected walls)
  | .nil => []
  | .cons guard side rest =>
    let restRows := rest.activeRows.map (fun row => ⟨row.val, .there guard side row.property⟩)
    if onGuard : (GeneratedGuard.face guard).check BoundSides.CubeSub.identity = true then
      ⟨side, .here guard side rest ((GeneratedGuard.check_iff _ _).mp onGuard)⟩ :: restRows
    else
      restRows

theorem Active.listed {walls : Walls rank Γ d} {side : Term rank Γ (d+1) rank}
    (active : Active rank walls side) : (⟨side, active⟩ : Selected walls) ∈ walls.activeRows := by
  induction active with
  | here guard side rest detected =>
    exact (by
      rw [Walls.activeRows, dite_eq_left ((GeneratedGuard.check_iff (.face guard) _).mpr detected)]
      exact List.mem_cons_self)
  | there guard side active ih =>
    unfold Walls.activeRows
    split
    · exact List.mem_cons_of_mem _ (List.mem_map_of_mem ih)
    · exact List.mem_map_of_mem ih

private def headMoves (argument : Term rank Γ d A) :
    (function : Term rank Γ d (.arrow A B)) → List (Reduct (Term.app function argument))
  | .lam body => [⟨_, .beta argument body⟩]
  | _ => []

private def pathMoves (position : Dimension d) :
    (path : Term rank Γ d (.path A)) → List (Reduct (Term.pathApp path position))
  | .pathLam body => [⟨_, .pathBeta body position⟩]
  | _ => []

mutual
/-- List every one-step reduction together with its actual proof.
Unlike priority search this retains the two alternatives at a fork. -/
def Term.reducts : (term : Term rank Γ d A) → List (Reduct term)
  | .var _ => []
  | .lam body => body.reducts.map (fun moved => ⟨.lam moved.val, .lam moved.property⟩)
  | .app fn arg =>
    headMoves arg fn ++
      fn.reducts.map (fun moved => ⟨.app moved.val arg, .fn arg moved.property⟩) ++
      arg.reducts.map (fun moved => ⟨.app fn moved.val, .arg fn moved.property⟩)
  | .cut arg body =>
    ⟨_, .principal arg body⟩ ::
      (arg.reducts.map (fun moved => ⟨.cut moved.val body, .cutArg body moved.property⟩) ++
        body.reducts.map (fun moved => ⟨.cut arg moved.val, .cutBody arg moved.property⟩))
  | .pathLam body => body.reducts.map (fun moved => ⟨.pathLam moved.val, .pathLam moved.property⟩)
  | .pathApp path position => pathMoves position path ++
      path.reducts.map (fun moved => ⟨.pathApp moved.val position, .pathApp position moved.property⟩)
  | .box cap walls =>
    walls.activeRows.map (fun selected => ⟨_, .full cap selected.property⟩) ++
      cap.reducts.map (fun moved => ⟨.box moved.val walls, .cap walls moved.property⟩) ++
      walls.reducts.map (fun moved => ⟨.box cap moved.val, .walls cap moved.property⟩)

def Walls.reducts : (walls : Walls rank Γ d) → List (WallReduct walls)
  | .nil => []
  | .cons guard side rest =>
    side.reducts.map (fun moved => ⟨.cons guard moved.val rest, .head guard rest moved.property⟩) ++
      rest.reducts.map (fun moved => ⟨.cons guard side moved.val, .tail guard side moved.property⟩)
end

mutual
theorem Step.in_reducts : {left right : Term rank Γ d A} → (move : Step rank left right) →
    (⟨right, move⟩ : Reduct left) ∈ left.reducts
  | _, _, .beta arg body => List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)
  | _, _, .principal _ _ => List.mem_cons_self
  | _, _, .pathBeta body position => List.mem_append_left _ List.mem_cons_self
  | _, _, .pathLam step => List.mem_map_of_mem step.in_reducts
  | _, _, .pathApp position step => List.mem_append_right _ (List.mem_map_of_mem step.in_reducts)
  | _, _, .lam step => List.mem_map_of_mem step.in_reducts
  | _, _, .fn arg step => List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem step.in_reducts))
  | _, _, .arg fn step => List.mem_append_right _ (List.mem_map_of_mem step.in_reducts)
  | _, _, .cutArg body step => List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem step.in_reducts))
  | _, _, .cutBody arg step => List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem step.in_reducts))
  | _, _, .full cap active =>
    List.mem_append_left _ (List.mem_append_left _
      (List.mem_map_of_mem active.listed))
  | _, _, .cap walls step =>
    List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem step.in_reducts))
  | _, _, .walls cap step =>
    List.mem_append_right _ (List.mem_map_of_mem step.in_reducts)

theorem WallStep.in_reducts : {left right : Walls rank Γ d} → (move : WallStep rank left right) →
    (⟨right, move⟩ : WallReduct left) ∈ left.reducts
  | _, _, .head _ _ step => List.mem_append_left _ (List.mem_map_of_mem step.in_reducts)
  | _, _, .tail _ _ step => List.mem_append_right _ (List.mem_map_of_mem step.in_reducts)
end

deriving instance DecidableEq for Shape

private def varIndex : Var Γ A → Nat
  | .here => 0
  | .there prior => varIndex prior + 1

private def readVar (A : Shape) : (Γ : List Shape) → Nat → Option (Var Γ A)
  | [], _ => none
  | binder :: _, 0 => if same : binder = A then some (same ▸ Var.here) else none
  | _ :: rest, n+1 => (readVar A rest n).map Var.there

private theorem read_varIndex (name : Var Γ A) : readVar A Γ (varIndex name) = some name := by
  induction name with
  | here => simp [varIndex, readVar]
  | there prior ih => simp [varIndex, readVar, ih]

-- Keep dimensions scoped and retain the hidden domain of applications and cuts.
private inductive Key : Nat → Type where
  | var (name : Nat) : Key d
  | lam (body : Key d) : Key d
  | app (input : Shape) (fn arg : Key d) : Key d
  | cut (input : Shape) (arg body : Key d) : Key d
  | pathLam (body : Key (d+1)) : Key d
  | pathApp (path : Key d) (position : Dimension d) : Key d
  | box (cap walls : Key d) : Key d
  | emptyWalls : Key d
  | wall (guard : Dimension d) (side : Key (d+1)) (rest : Key d) : Key d
deriving DecidableEq

mutual
private def Term.key : Term rank Γ d A → Key d
  | .var name => .var (varIndex name)
  | .lam body => .lam body.key
  | .app (A := A) fn arg => .app A fn.key arg.key
  | .cut (A := A) arg body => .cut A arg.key body.key
  | .pathLam body => .pathLam body.key
  | .pathApp path position => .pathApp path.key position
  | .box cap walls => .box cap.key walls.key

private def Walls.key : Walls rank Γ d → Key d
  | .nil => .emptyWalls
  | .cons guard side rest => .wall guard side.key rest.key
end

mutual
private def Key.term (rank : Shape) (Γ : List Shape) (A : Shape) : Key d → Option (Term rank Γ d A)
  | .var name => readVar A Γ name |>.map Term.var
  | .lam body =>
    match A with
    | .arrow binder result => (body.term rank (binder :: Γ) result).map Term.lam
    | _ => none
  | .app input fn arg => do
    return .app (← fn.term rank Γ (.arrow input A)) (← arg.term rank Γ input)
  | .cut input arg body => do
    return .cut (← arg.term rank Γ input) (← body.term rank (input :: Γ) A)
  | .pathLam body =>
    match A with
    | .path result => (body.term rank Γ result).map Term.pathLam
    | _ => none
  | .pathApp path position => (path.term rank Γ (.path A)).map (Term.pathApp · position)
  | .box cap walls =>
    if same : rank = A then
      do
        let base ← cap.term rank Γ rank
        let sides ← walls.walls rank Γ
        return same ▸ Term.box base sides
    else none
  | .emptyWalls | .wall _ _ _ => none

private def Key.walls (rank : Shape) (Γ : List Shape) : Key d → Option (Walls rank Γ d)
  | .emptyWalls => some .nil
  | .wall guard side rest => do return .cons guard (← side.term rank Γ rank) (← rest.walls rank Γ)
  | _ => none
end

mutual
private theorem Term.read_key : (term : Term rank Γ d A) → term.key.term rank Γ A = some term
  | .var name => by simp [Term.key, Key.term, read_varIndex name]
  | .lam body => by simp [Term.key, Key.term, body.read_key]
  | .app fn arg => by rw [Term.key, Key.term, fn.read_key, arg.read_key]; rfl
  | .cut arg body => by rw [Term.key, Key.term, body.read_key, arg.read_key]; rfl
  | .pathLam body => by simp [Term.key, Key.term, body.read_key]
  | .pathApp path _ => by simp [Term.key, Key.term, path.read_key]
  | .box cap walls => by simp [Term.key, Key.term, cap.read_key, walls.read_key]

private theorem Walls.read_key : (walls : Walls rank Γ d) → walls.key.walls rank Γ = some walls
  | .nil => rfl
  | .cons guard side rest => by simp [Walls.key, Key.walls, side.read_key, rest.read_key]
end

def Term.literalEqual (left right : Term rank Γ d A) : Bool :=
  decide (left.key = right.key)

theorem Term.literalEqual_iff (left right : Term rank Γ d A) : left.literalEqual right = true ↔ left = right := by
  rw [Term.literalEqual, decide_eq_true_eq]
  exact ⟨fun key =>
      Option.some.inj (left.read_key.symm.trans ((congrArg (Key.term rank Γ A) key).trans right.read_key)),
    congrArg Term.key⟩

def Terminal (term : Term rank Γ d A) : Prop :=
  ∀ other, ¬ Step rank term other

private theorem empty_terminal (term : Term rank Γ d A) (empty : term.reducts = []) : Terminal term := by
  intro other move
  have listed := move.in_reducts
  rw [empty] at listed
  cases listed

theorem Terminal.eq_of_steps {term final : Term rank Γ d A}
    (finished : Terminal term) (path : Steps term final) : term = final := by
  cases path with
  | refl => rfl
  | more step _ => exact (finished _ step).elim

structure Finish (origin : Term rank Γ d A) (accept : Term rank Γ d A → Bool) where
  result : Term rank Γ d A
  path : Steps origin result
  terminal : Terminal result
  accepted : accept result = true

/-- Finite exhaustive search. Every recursive call follows a genuine
step, so the typed cost measure supplies the termination proof. -/
def Term.findFinish (term : Term rank Γ d A) (accept : Term rank Γ d A → Bool) : Option (Finish term accept) :=
  match scan : term.reducts with
  | [] =>
    if accepted : accept term = true then some ⟨term, .refl term, empty_terminal term scan, accepted⟩
    else none
  | first :: rest =>
    (first :: rest).findSome? fun move =>
      (move.val.findFinish accept).map fun found =>
        ⟨found.result, .more move.property found.path, found.terminal, found.accepted⟩
termination_by term.measure
decreasing_by exact move.property.decreases

theorem Term.findFinish_complete (term : Term rank Γ d A) (accept : Term rank Γ d A → Bool)
    (finish : Finish term accept) : (term.findFinish accept).isSome = true := by
  rw [Term.findFinish]
  split
  · rename_i scan
    have equal := Terminal.eq_of_steps (empty_terminal term scan) finish.path
    have accepted : accept term = true := equal.symm ▸ finish.accepted
    rw [dite_eq_left accepted]
    rfl
  · rename_i first rest scan
    obtain ⟨final, path, terminal, accepted⟩ := finish
    cases path with
    | refl =>
      exact (terminal _ first.property).elim
    | more step tail =>
      let move : Reduct term := ⟨_, step⟩
      have listed := step.in_reducts
      rw [scan] at listed
      apply List.findSome?_isSome_iff.mpr
      refine ⟨move, listed, ?_⟩
      rw [Option.isSome_map]
      exact move.val.findFinish_complete accept ⟨final, tail, terminal, accepted⟩
termination_by term.measure
decreasing_by exact move.property.decreases

/-- Test a property at every reachable node, not only at the leaves. -/
def Term.checkReachable (term : Term rank Γ d A) (test : Term rank Γ d A → Bool) : Bool :=
  test term && term.reducts.all (fun move => move.val.checkReachable test)
termination_by term.measure
decreasing_by exact move.property.decreases

theorem Term.checkReachable_iff (term : Term rank Γ d A) (test : Term rank Γ d A → Bool) :
    term.checkReachable test = true ↔ ∀ reached, Steps term reached → test reached = true := by
  rw [Term.checkReachable, Bool.and_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨atRoot, atChildren⟩ reached path
    cases path with
    | refl => exact atRoot
    | more step tail =>
      let move : Reduct term := ⟨_, step⟩
      exact (move.val.checkReachable_iff test).mp (atChildren move step.in_reducts) _ tail
  · intro all
    refine ⟨all term (.refl _), ?_⟩
    intro move listed
    exact (move.val.checkReachable_iff test).mpr (fun reached path => all reached (.more move.property path))
termination_by term.measure
decreasing_by all_goals first | exact move.property.decreases | (apply Step.decreases; assumption)

end NatCubical.RankedPathWalls
