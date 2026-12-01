import CubicalRankedPathWalls

namespace NatCubical.RankedPathWalls

open BoundSides (CubeSub Dimension)
open NatCubical.Glue.Sections
open SimpleFunctions (Ty)

variable {rank : Shape}

abbrev Shape.erase : Shape → Ty
  | .nat => .nat
  | .arrow a b => .arrow a.erase b.erase
  | .path a => a.erase

abbrev erased (Γ : List Shape) := Γ.map Shape.erase

def Var.erase : Var Γ A → SimpleFunctions.Var (erased Γ) A.erase
  | .here => .here
  | .there old => .there old.erase

private def marker : RankedFiniteWalls.Term targetRank Γ d (.arrow .nat .nat) :=
  .lam (.var .here)

private def charge (term : RankedFiniteWalls.Term targetRank Γ d A) : RankedFiniteWalls.Term targetRank Γ d A :=
  .cut marker (term.rename SimpleFunctions.Var.there)

private theorem charge_rename (term : RankedFiniteWalls.Term targetRank Γ d A) (names : SimpleFunctions.Renaming Γ Δ) :
    (charge term).rename names = charge (term.rename names) := by
  change RankedFiniteWalls.Term.cut marker ((term.rename SimpleFunctions.Var.there).rename names.lift) =
    RankedFiniteWalls.Term.cut marker ((term.rename names).rename SimpleFunctions.Var.there)
  rw [RankedFiniteWalls.Term.rename_comp, RankedFiniteWalls.Term.rename_comp]
  rfl

private theorem charge_subst (term : RankedFiniteWalls.Term targetRank Γ d A) (env : RankedFiniteWalls.Environment targetRank Γ Δ d) :
    (charge term).subst env = charge (term.subst env) := by
  change RankedFiniteWalls.Term.cut marker ((term.rename SimpleFunctions.Var.there).subst env.lift) =
    RankedFiniteWalls.Term.cut marker ((term.subst env).rename SimpleFunctions.Var.there)
  rw [RankedFiniteWalls.Term.subst_rename, RankedFiniteWalls.Term.rename_subst]
  rfl

private theorem charge_reindex (term : RankedFiniteWalls.Term targetRank Γ d A) (sub : CubeSub d e) :
    (charge term).reindex sub = charge (term.reindex sub) := by
  change RankedFiniteWalls.Term.cut marker ((term.rename SimpleFunctions.Var.there).reindex sub) =
    RankedFiniteWalls.Term.cut marker ((term.reindex sub).rename SimpleFunctions.Var.there)
  rw [RankedFiniteWalls.Term.reindex_rename]

private theorem charge_step (term : RankedFiniteWalls.Term targetRank Γ d A) : RankedFiniteWalls.Step targetRank (charge term) term := by
  have moved := RankedFiniteWalls.Step.principal marker (term.rename SimpleFunctions.Var.there)
  have read : (term.rename SimpleFunctions.Var.there).subst (RankedFiniteWalls.Environment.single marker) = term := by
    rw [RankedFiniteWalls.Term.subst_rename]
    exact term.subst_identity
  exact Eq.mp (congrArg (fun result => RankedFiniteWalls.Step targetRank (charge term) result) read) moved

mutual
/-- Erasure forgets the dimension labels and charges an administrative
principal cut for every written path application. The auxiliary box
makes every written guard available without discarding any wall. -/
def Term.erase (atDimension : Nat) : Term rank Γ d A → RankedFiniteWalls.Term rank.erase (erased Γ) atDimension A.erase
  | .var name => .var name.erase
  | .lam body => .lam (body.erase atDimension)
  | .app fn arg => .app (fn.erase atDimension) (arg.erase atDimension)
  | .cut arg body => .cut (arg.erase atDimension) (body.erase atDimension)
  | .pathLam body => body.erase atDimension
  | .pathApp path _ => charge (path.erase atDimension)
  | .box cap sides => .box (cap.erase atDimension) (sides.erase atDimension)

def Walls.erase (atDimension : Nat) : Walls rank Γ d → RankedFiniteWalls.Walls rank.erase (erased Γ) atDimension
  | .nil => .nil
  | .cons _ wall rest => .cons .top (wall.erase (atDimension+1)) (rest.erase atDimension)
end

mutual
theorem Term.erase_source_reindex (t : Nat) (sub : CubeSub d e) :
    (term : Term rank Γ d A) → (term.reindex sub).erase t = term.erase t
  | .var _ => rfl
  | .lam body => congrArg RankedFiniteWalls.Term.lam (body.erase_source_reindex t sub)
  | .app fn arg => by simp only [Term.reindex, Term.erase, fn.erase_source_reindex, arg.erase_source_reindex]
  | .cut arg body => by simp only [Term.reindex, Term.erase, arg.erase_source_reindex, body.erase_source_reindex]
  | .pathLam body => body.erase_source_reindex t sub.lift
  | .pathApp path _ => congrArg charge (path.erase_source_reindex t sub)
  | .box cap sides => by simp only [Term.reindex, Term.erase, cap.erase_source_reindex, sides.erase_source_reindex]

theorem Walls.erase_source_reindex (t : Nat) (sub : CubeSub d e) :
    (sides : Walls rank Γ d) → (sides.reindex sub).erase t = sides.erase t
  | .nil => rfl
  | .cons _ wall rest => by
    simp only [Walls.reindex, Walls.erase, wall.erase_source_reindex, rest.erase_source_reindex]
end

mutual
theorem Term.erase_target_reindex (sub : CubeSub e f) :
    (term : Term rank Γ d A) → (term.erase e).reindex sub = term.erase f
  | .var _ => rfl
  | .lam body => congrArg RankedFiniteWalls.Term.lam (body.erase_target_reindex sub)
  | .app fn arg => by
    change RankedFiniteWalls.Term.app ((fn.erase e).reindex sub) ((arg.erase e).reindex sub) = _
    rw [fn.erase_target_reindex sub, arg.erase_target_reindex sub]
    rfl
  | .cut arg body => by
    simp only [Term.erase, RankedFiniteWalls.Term.reindex, arg.erase_target_reindex, body.erase_target_reindex]
  | .pathLam body => body.erase_target_reindex sub
  | .pathApp path _ =>
    (charge_reindex (path.erase e) sub).trans (congrArg charge (path.erase_target_reindex sub))
  | .box cap sides => by
    simp only [Term.erase, RankedFiniteWalls.Term.reindex, cap.erase_target_reindex, sides.erase_target_reindex]

theorem Walls.erase_target_reindex (sub : CubeSub e f) :
    (sides : Walls rank Γ d) → (sides.erase e).reindex sub = sides.erase f
  | .nil => rfl
  | .cons _ wall rest => by
    simp only [Walls.erase, RankedFiniteWalls.Walls.reindex, wall.erase_target_reindex, rest.erase_target_reindex]
    rfl
end

private theorem names_lift {first : Renaming Γ Δ} {next : SimpleFunctions.Renaming (erased Γ) (erased Δ)}
    (agrees : ∀ {A} (name : Var Γ A), (first name).erase = next name.erase) :
    ∀ {B} (name : Var (C :: Γ) B), (Renaming.lift first name).erase =
      (SimpleFunctions.Renaming.lift next) name.erase := by
  intro B name
  cases name with
  | here => rfl
  | there old => exact congrArg SimpleFunctions.Var.there (agrees old)

mutual
theorem Term.erase_rename (t : Nat) (first : Renaming Γ Δ) (next : SimpleFunctions.Renaming (erased Γ) (erased Δ))
    (agrees : ∀ {A} (name : Var Γ A), (first name).erase = next name.erase) :
    (term : Term rank Γ d A) → (term.rename first).erase t = (term.erase t).rename next
  | .var name => congrArg RankedFiniteWalls.Term.var (agrees name)
  | .lam body => congrArg RankedFiniteWalls.Term.lam (body.erase_rename t first.lift next.lift (names_lift agrees))
  | .app fn arg => by
    simp only [Term.rename, Term.erase, RankedFiniteWalls.Term.rename, fn.erase_rename t first next agrees, arg.erase_rename t first next agrees]
  | .cut arg body => by
    simp only [Term.rename, Term.erase, RankedFiniteWalls.Term.rename, arg.erase_rename t first next agrees,
      body.erase_rename t first.lift next.lift (names_lift agrees)]
  | .pathLam body => body.erase_rename t first next agrees
  | .pathApp path _ =>
    (congrArg charge (path.erase_rename t first next agrees)).trans (charge_rename (path.erase t) next).symm
  | .box cap sides => by
    simp only [Term.rename, Term.erase, RankedFiniteWalls.Term.rename, cap.erase_rename t first next agrees, sides.erase_rename t first next agrees]

theorem Walls.erase_rename (t : Nat) (first : Renaming Γ Δ) (next : SimpleFunctions.Renaming (erased Γ) (erased Δ))
    (agrees : ∀ {A} (name : Var Γ A), (first name).erase = next name.erase) :
    (sides : Walls rank Γ d) → (sides.rename first).erase t = (sides.erase t).rename next
  | .nil => rfl
  | .cons _ wall rest => by
    simp only [Walls.rename, Walls.erase, RankedFiniteWalls.Walls.rename, wall.erase_rename (t+1) first next agrees,
      rest.erase_rename t first next agrees]
end

private abbrev Matches (source : Environment rank Γ Δ d)
    (target : RankedFiniteWalls.Environment rank.erase (erased Γ) (erased Δ) t) :=
  ∀ {A} (name : Var Γ A), (source name).erase t = target name.erase

private theorem matches_lift {source : Environment rank Γ Δ d}
    {target : RankedFiniteWalls.Environment rank.erase (erased Γ) (erased Δ) t} (same : Matches source target) :
    Matches (Environment.lift (A := A) source) (RankedFiniteWalls.Environment.lift (A := Shape.erase A) target) := by
  intro T name
  cases name with
  | here => rfl
  | there old =>
    change ((source old).rename Var.there).erase t = (target old.erase).rename SimpleFunctions.Var.there
    rw [Term.erase_rename t Var.there SimpleFunctions.Var.there (fun _ => rfl), same old]

private theorem matches_path {source : Environment rank Γ Δ d}
    {target : RankedFiniteWalls.Environment rank.erase (erased Γ) (erased Δ) t} (same : Matches source target) :
    Matches (source.reindex CubeSub.weaken) target := by
  intro T name
  exact ((source name).erase_source_reindex t CubeSub.weaken).trans (same name)

private theorem matches_wall {source : Environment rank Γ Δ d}
    {target : RankedFiniteWalls.Environment rank.erase (erased Γ) (erased Δ) t} (same : Matches source target) :
    Matches (source.reindex CubeSub.weaken) (RankedFiniteWalls.Environment.reindex target CubeSub.weaken) := by
  intro T name
  have also := ((source name).erase_target_reindex (CubeSub.weaken : CubeSub t (t+1))).symm
  rw [same name] at also
  exact ((source name).erase_source_reindex (t+1) CubeSub.weaken).trans also

mutual
theorem Term.erase_subst (source : Environment rank Γ Δ d)
    (target : RankedFiniteWalls.Environment rank.erase (erased Γ) (erased Δ) t) (same : Matches source target) :
    (term : Term rank Γ d A) → (term.subst source).erase t = (term.erase t).subst target
  | .var name => same name
  | .lam body => congrArg RankedFiniteWalls.Term.lam (body.erase_subst source.lift target.lift (matches_lift same))
  | .app fn arg => by
    simp only [Term.subst, Term.erase, RankedFiniteWalls.Term.subst, fn.erase_subst source target same, arg.erase_subst source target same]
  | .cut arg body => by
    simp only [Term.subst, Term.erase, RankedFiniteWalls.Term.subst, arg.erase_subst source target same,
      body.erase_subst source.lift target.lift (matches_lift same)]
  | .pathLam body => body.erase_subst (source.reindex CubeSub.weaken) target (matches_path same)
  | .pathApp path _ =>
    (congrArg charge (path.erase_subst source target same)).trans (charge_subst (path.erase t) target).symm
  | .box cap walls => by
    simp only [Term.subst, Term.erase, RankedFiniteWalls.Term.subst, cap.erase_subst source target same, walls.erase_subst source target same]

theorem Walls.erase_subst (source : Environment rank Γ Δ d)
    (target : RankedFiniteWalls.Environment rank.erase (erased Γ) (erased Δ) t) (same : Matches source target) :
    (sides : Walls rank Γ d) → (sides.subst source).erase t = (sides.erase t).subst target
  | .nil => rfl
  | .cons _ wall rest => by
    simp only [Walls.subst, Walls.erase, RankedFiniteWalls.Walls.subst,
      wall.erase_subst (source.reindex CubeSub.weaken) (RankedFiniteWalls.Environment.reindex target CubeSub.weaken) (matches_wall same),
      rest.erase_subst source target same]
end

private theorem matches_single (arg : Term rank Γ d A) (t : Nat) :
    Matches (Environment.single arg) (RankedFiniteWalls.Environment.single (arg.erase t)) := by
  intro T name
  cases name <;> rfl

private theorem Active.erase (t : Nat) {sides : Walls rank Γ d} {side : Term rank Γ (d+1) rank}
    (active : Active rank sides side) :
    RankedFiniteWalls.Active rank.erase (sides.erase t) (side.erase (t+1)) := by
  induction active with
  | here guard wall rest original => exact .here .top (wall.erase (t+1)) (rest.erase t) (by rfl)
  | there guard wall underlying ih => exact .there .top (wall.erase (t+1)) ih

mutual
/-- Each source step strictly simulates one target step. The compiler
uses a principal cut to account for signed Path beta and preserves
every native choice in the finite list of enabled erased walls. -/
theorem Step.simulate (t : Nat) : {first next : Term rank Γ d A} →
    Step rank first next → RankedFiniteWalls.Step rank.erase (first.erase t) (next.erase t)
  | _, _, .beta operand body => by
    rw [body.erase_subst _ _ (matches_single operand t)]
    exact .beta (operand.erase t) (body.erase t)
  | _, _, .principal operand body => by
    rw [body.erase_subst _ _ (matches_single operand t)]
    exact .principal (operand.erase t) (body.erase t)
  | _, _, .pathBeta body position => by
    rw [Term.erase_source_reindex]
    exact charge_step (body.erase t)
  | _, _, .lam move => .lam (Step.simulate t move)
  | _, _, .fn operand move => .fn (operand.erase t) (Step.simulate t move)
  | _, _, .arg function move => .arg (function.erase t) (Step.simulate t move)
  | _, _, .cutArg body move => .cutArg (body.erase t) (Step.simulate t move)
  | _, _, .cutBody operand move => .cutBody (operand.erase t) (Step.simulate t move)
  | _, _, .pathLam (first := first) (next := next) move => by
    change RankedFiniteWalls.Step rank.erase (first.erase t) (next.erase t)
    exact Step.simulate t move
  | _, _, .pathApp _ move => .cutBody marker (NatCubical.RankedFiniteWalls.Step.rename SimpleFunctions.Var.there (Step.simulate t move))
  | _, _, .full bottom (wall := wall) active => by
    rw [Term.erase_source_reindex]
    have taken := RankedFiniteWalls.Step.full (bottom.erase t) (active.erase t)
    rw [wall.erase_target_reindex (CubeSub.close true)] at taken
    exact taken
  | _, _, .cap sides move => .cap (sides.erase t) (Step.simulate t move)
  | _, _, .walls bottom move => .walls (bottom.erase t) (WallStep.simulate t move)

theorem WallStep.simulate (t : Nat) : {first next : Walls rank Γ d} →
    WallStep rank first next → RankedFiniteWalls.WallStep rank.erase (first.erase t) (next.erase t)
  | _, _, .head _ rest move => .head .top (rest.erase t) (Step.simulate (t+1) move)
  | _, _, .tail _ wall move => .tail .top (wall.erase (t+1)) (WallStep.simulate t move)
end

def Term.measure (term : Term rank Γ d A) : Nat := (term.erase 0).measure

/-- A path application pays the cost of its operand and its marker cut. -/
theorem Term.measure_pathApp_lt (path : Term rank Γ d (.path A)) (position : Dimension d) :
    path.measure < (Term.pathApp path position).measure :=
  (charge_step (path.erase 0)).decreases

theorem Step.decreases {first next : Term rank Γ d A} (move : Step rank first next) :
    next.measure < first.measure := (move.simulate 0).decreases

theorem Term.measure_reindex (term : Term rank Γ d A) (sub : CubeSub d e) :
    (term.reindex sub).measure = term.measure :=
  congrArg NatCubical.RankedFiniteWalls.Term.measure (term.erase_source_reindex 0 sub)

theorem stronglyNormalizing (rank : Shape) (Γ : List Shape) (d : Nat) (A : Shape) :
    WellFounded (fun next first : Term rank Γ d A => Step rank first next) :=
  Subrelation.wf (fun move => Step.decreases move) (measure Term.measure).wf

abbrev Selected (sides : Walls rank Γ d) := {wall // Active rank sides wall}

def Walls.firstActive : (sides : Walls rank Γ d) → Option (Selected sides)
  | .nil => none
  | .cons guard wall rest =>
    if exposed : (GeneratedGuard.face guard).check CubeSub.identity = true then
      some ⟨wall, .here guard wall rest ((GeneratedGuard.check_iff _ _).mp exposed)⟩
    else rest.firstActive.map (fun selected => ⟨selected.val, .there guard wall selected.property⟩)

theorem Active.first_isSome {sides : Walls rank Γ d} {wall : Term rank Γ (d+1) rank}
    (active : Active rank sides wall) : sides.firstActive.isSome = true := by
  induction active with
  | here guard wall rest forced =>
    have test := (GeneratedGuard.check_iff (.face guard) _).mpr forced
    simp [Walls.firstActive, test]
  | there _ _ _ ih => simp only [Walls.firstActive]; split <;> simp [ih]

abbrev Reduct (term : Term rank Γ d A) := {out // Step rank term out}
abbrev WallReduct (sides : Walls rank Γ d) := {out // WallStep rank sides out}

private def appHead (arg : Term rank Γ d A) :
    (fn : Term rank Γ d (.arrow A B)) → Option (Reduct (.app fn arg))
  | .lam body => some ⟨_, .beta arg body⟩
  | _ => none

private def pathHead (r : Dimension d) :
    (path : Term rank Γ d (.path A)) → Option (Reduct (.pathApp path r))
  | .pathLam body => some ⟨_, .pathBeta body r⟩
  | _ => none

mutual
def Term.next : (term : Term rank Γ d A) → Option (Reduct term)
  | .var _ => none
  | .lam body => body.next.map (fun moved => ⟨.lam moved.val, .lam moved.property⟩)
  | .app fn arg => (appHead arg fn).orElse (fun _ =>
      (fn.next.map fun moved => ⟨.app moved.val arg, .fn arg moved.property⟩).orElse
        (fun _ => arg.next.map fun moved => ⟨.app fn moved.val, .arg fn moved.property⟩))
  | .cut arg body => some ⟨_, .principal arg body⟩
  | .pathLam body => body.next.map (fun moved => ⟨.pathLam moved.val, .pathLam moved.property⟩)
  | .pathApp path r => (pathHead r path).orElse (fun _ =>
      path.next.map (fun moved => ⟨.pathApp moved.val r, .pathApp r moved.property⟩))
  | .box cap sides =>
    (sides.firstActive.map fun selected => ⟨_, .full cap selected.property⟩).orElse (fun _ =>
      (cap.next.map fun moved => ⟨.box moved.val sides, .cap sides moved.property⟩).orElse
        (fun _ => sides.next.map fun moved => ⟨.box cap moved.val, .walls cap moved.property⟩))

def Walls.next : (sides : Walls rank Γ d) → Option (WallReduct sides)
  | .nil => none
  | .cons guard wall rest =>
    (wall.next.map fun moved => ⟨.cons guard moved.val rest, .head guard rest moved.property⟩).orElse
      (fun _ => rest.next.map fun moved => ⟨.cons guard wall moved.val, .tail guard wall moved.property⟩)
end

mutual
theorem Step.next_isSome : {first next : Term rank Γ d A} → Step rank first next → first.next.isSome = true
  | _, _, .beta _ _ | _, _, .principal _ _ | _, _, .pathBeta _ _ => rfl
  | _, _, .cutArg _ _ | _, _, .cutBody _ _ => rfl
  | _, _, .lam move => by simpa only [Term.next, Option.isSome_map] using Step.next_isSome move
  | _, _, .pathLam move => by simpa only [Term.next, Option.isSome_map] using Step.next_isSome move
  | _, _, .fn (first := first) operand move => by
    cases seen : appHead operand first <;> simp [Term.next, seen, Step.next_isSome move]
  | _, _, .arg function (first := first) move => by
    cases seen : appHead first function <;> simp [Term.next, seen, Step.next_isSome move]
  | _, _, .pathApp position (first := first) move => by
    cases seen : pathHead position first <;> simp [Term.next, seen, Step.next_isSome move]
  | _, _, .full bottom active => by simp [Term.next, active.first_isSome]
  | _, _, .cap sides move => by simp [Term.next, Step.next_isSome move]
  | _, _, .walls bottom change => by simp [Term.next, WallStep.next_isSome change]

theorem WallStep.next_isSome : {first next : Walls rank Γ d} →
    WallStep rank first next → first.next.isSome = true
  | _, _, .head _ _ move => by simp [Walls.next, Step.next_isSome move]
  | _, _, .tail _ _ move => by simp [Walls.next, WallStep.next_isSome move]
end

abbrev Steps {Γ : List Shape} {d : Nat} {A : Shape} :
    Term rank Γ d A → Term rank Γ d A → Prop := SimpleFunctions.ReductionPath (Step rank)

structure Normalization (term : Term rank Γ d A) where
  normal : Term rank Γ d A
  path : Steps term normal
  terminal : ∀ next, ¬ Step rank normal next

def Term.normalize (term : Term rank Γ d A) : Normalization term :=
  match read : term.next with
  | none => ⟨term, .refl term, by
      intro _ alternative
      have detected := alternative.next_isSome
      rw [read] at detected
      contradiction⟩
  | some moved =>
    let rest := moved.val.normalize
    ⟨rest.normal, .more moved.property rest.path, rest.terminal⟩
termination_by term.measure
decreasing_by exact moved.property.decreases

/-- The Path head and a simultaneous reduction inside its genuine
dimension-bound line give a commuting one-step peak. -/
theorem path_beta_body_peak {body moved : Term rank Γ (d+1) A} (step : Step rank body moved)
    (position : Dimension d) :
    Step rank (body.reindex (FibreAxes.specialize position)) (moved.reindex (FibreAxes.specialize position)) ∧
      Step rank (.pathApp (.pathLam moved) position) (moved.reindex (FibreAxes.specialize position)) :=
  ⟨step.reindex _, .pathBeta moved position⟩

namespace BoundGuard

private def a : Term .nat [.nat, .nat] d .nat := .var .here
private def b : Term .nat [.nat, .nat] d .nat := .var (.there .here)
private def high : CubeSub 1 0 := fun _ => .top
private def low : CubeSub 1 0 := fun _ => .bottom

private def innerBody : Term .nat [.nat, .nat] 2 .nat :=
  .box a (.cons (.literal 0 true) b .nil)

/-- The signed position flows into the guard on the actually bound
path dimension, enabling the wall at exactly one exterior vertex. -/
def source : Term .nat [.nat, .nat] 1 .nat :=
  .pathApp (.pathLam innerBody) (.literal 0 false)

theorem beta_moves_guard :
    Step .nat source (.box a (.cons (.literal 0 false) b .nil)) := by
  exact .pathBeta innerBody (.literal 0 false)

theorem activated_after_negative_specialization :
    (source.reindex low).normalize.normal = b := by
  rw [Term.normalize]
  change (Term.box a (.cons .top b .nil) : Term .nat [.nat, .nat] 0 .nat).normalize.normal = _
  rw [Term.normalize]
  change (b (d := 0)).normalize.normal = _
  rw [Term.normalize]
  rfl

theorem partial_after_positive_specialization :
    (source.reindex high).normalize.normal = .box a (.cons .bottom b .nil) := by
  rw [Term.normalize]
  change (Term.box a (.cons .bottom b .nil) : Term .nat [.nat, .nat] 0 .nat).normalize.normal = _
  rw [Term.normalize]
  rfl

end BoundGuard

namespace PathValued

private abbrev pathRank := Shape.path .nat
private def cap : Term pathRank [.nat] d pathRank := .pathLam (.var .here)
private def wall : Term pathRank [.nat] d pathRank := .pathLam (.cut (.var .here) (.var .here))

def source : Term pathRank [.nat] 1 .nat :=
  .pathApp (.box cap (.cons .bottom cap (.cons .top wall .nil))) (.literal 0 false)

/-- The second wall supplies an actual abstraction. The source then
performs signed Path beta and a principal cut before returning. -/
theorem normalize_full_path_wall : source.normalize.normal = .var .here := by
  rw [Term.normalize]
  change (Term.pathApp (wall (d := 1)) (.literal 0 false)).normalize.normal = _
  rw [Term.normalize]
  change (Term.cut (.var .here) (.var .here) : Term pathRank [.nat] 1 .nat).normalize.normal = _
  rw [Term.normalize]
  change (Term.var .here : Term pathRank [.nat] 1 .nat).normalize.normal = _
  rw [Term.normalize]
  rfl

end PathValued

end NatCubical.RankedPathWalls
