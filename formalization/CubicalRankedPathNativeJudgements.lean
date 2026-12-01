import CubicalRankedPathNativeBoundaries

namespace NatCubical.RankedPathWalls

open BoundSides (CubeSub Dimension)
open NatCubical.Glue.Sections
open FibreAxes (specialize)

mutual
/-- A formed native box checks the lower ends against its cap and
    compares the whole lines of all overlapping walls. -/
inductive NativeFormed (rank : Shape) : {Γ : List Shape} → {d : Nat} → {A : Shape} →
    Term rank Γ d A → Prop
  | var (name : Var Γ A) : NativeFormed rank (.var name : Term rank Γ d A)
  | lam {body : Term rank (A :: Γ) d B} : NativeFormed rank body → NativeFormed rank (.lam body)
  | app {fn : Term rank Γ d (.arrow A B)} {arg : Term rank Γ d A} :
      NativeFormed rank fn → NativeFormed rank arg → NativeFormed rank (.app fn arg)
  | cut {arg : Term rank Γ d A} {body : Term rank (A :: Γ) d B} :
      NativeFormed rank arg → NativeFormed rank body → NativeFormed rank (.cut arg body)
  | pathLam {body : Term rank Γ (d+1) A} : NativeFormed rank body → NativeFormed rank (.pathLam body)
  | pathApp {path : Term rank Γ d (.path A)} (position : Dimension d) :
      NativeFormed rank path → NativeFormed rank (.pathApp path position)
  | box {cap : Term rank Γ d rank} {walls : Walls rank Γ d} :
      NativeFormed rank cap → NativeWallsFormed rank walls → Boundary cap walls → NativeFormed rank (.box cap walls)

inductive NativeWallsFormed (rank : Shape) : {Γ : List Shape} → {d : Nat} → Walls rank Γ d → Prop
  | nil (Γ : List Shape) (d : Nat) : NativeWallsFormed rank (.nil : Walls rank Γ d)
  | cons (guard : Dimension d) {side : Term rank Γ (d+1) rank} {tail : Walls rank Γ d} :
      NativeFormed rank side → NativeWallsFormed rank tail → NativeWallsFormed rank (.cons guard side tail)
end

variable {rank : Shape}

mutual
theorem NativeFormed.formed : {term : Term rank Γ d A} → NativeFormed rank term → Formed rank term
  | _, .var name => .var name
  | _, .lam body => .lam (NativeFormed.formed body)
  | _, .app fn arg => .app (NativeFormed.formed fn) (NativeFormed.formed arg)
  | _, .cut arg body => .cut (NativeFormed.formed arg) (NativeFormed.formed body)
  | _, .pathLam body => .pathLam (NativeFormed.formed body)
  | _, .pathApp position path => .pathApp position (NativeFormed.formed path)
  | _, .box cap walls boundary => boundary.form_box (NativeFormed.formed cap) (NativeWallsFormed.formed walls)

theorem NativeWallsFormed.formed : {walls : Walls rank Γ d} → NativeWallsFormed rank walls → FormedWalls rank walls
  | _, .nil _ _ => .nil _ _
  | _, .cons guard line tail => .cons guard (NativeFormed.formed line) (NativeWallsFormed.formed tail)
end

mutual
/-- Check the upper-rank syntax before testing the exact native
    boundary condition of each written box. -/
def Term.checkNative : Term rank Γ d A → Bool
  | .var _ => true
  | .lam body => body.checkNative
  | .app fn arg => fn.checkNative && arg.checkNative
  | .cut arg body => arg.checkNative && body.checkNative
  | .pathLam body => body.checkNative
  | .pathApp path _ => path.checkNative
  | .box cap walls => cap.checkNative && (walls.checkNative && Boundary.check cap walls)

def Walls.checkNative : Walls rank Γ d → Bool
  | .nil => true
  | .cons _ side tail => side.checkNative && tail.checkNative
end

mutual
theorem NativeFormed.check_iff : (term : Term rank Γ d A) → term.checkNative = true ↔ NativeFormed rank term
  | .var name => ⟨fun _ => .var name, fun _ => rfl⟩
  | .lam body => ⟨fun h => .lam ((NativeFormed.check_iff body).mp h), fun h => by
      cases h with | lam formed => exact (NativeFormed.check_iff body).mpr formed⟩
  | .app fn arg => by
    simp only [Term.checkNative, Bool.and_eq_true, NativeFormed.check_iff fn, NativeFormed.check_iff arg]
    exact ⟨fun ⟨f, a⟩ => .app f a, fun | .app f a => ⟨f, a⟩⟩
  | .cut arg body => by
    simp only [Term.checkNative, Bool.and_eq_true, NativeFormed.check_iff arg, NativeFormed.check_iff body]
    exact ⟨fun ⟨a, b⟩ => .cut a b, fun | .cut a b => ⟨a, b⟩⟩
  | .pathLam body => ⟨fun h => .pathLam ((NativeFormed.check_iff body).mp h), fun h => by
      cases h with | pathLam formed => exact (NativeFormed.check_iff body).mpr formed⟩
  | .pathApp path position => ⟨fun h => .pathApp position ((NativeFormed.check_iff path).mp h), fun h => by
      cases h with | pathApp _ formed => exact (NativeFormed.check_iff path).mpr formed⟩
  | .box cap walls => by
    change (cap.checkNative && (walls.checkNative && Boundary.check cap walls)) = true ↔ _
    constructor
    · intro passes
      obtain ⟨capReady, outer⟩ := (Bool.and_eq_true _ _).mp passes
      obtain ⟨wallsReady, checked⟩ := (Bool.and_eq_true _ _).mp outer
      have capFormed := (NativeFormed.check_iff cap).mp capReady
      have wallsFormed := (NativeWallsFormed.check_iff walls).mp wallsReady
      exact .box capFormed wallsFormed ((Boundary.check_iff capFormed.formed wallsFormed.formed).mp checked)
    · intro formed
      cases formed with
      | box capFormed wallsFormed boundary =>
        exact (Bool.and_eq_true _ _).mpr ⟨(NativeFormed.check_iff cap).mpr capFormed,
          (Bool.and_eq_true _ _).mpr ⟨(NativeWallsFormed.check_iff walls).mpr wallsFormed,
            (Boundary.check_iff capFormed.formed wallsFormed.formed).mpr boundary⟩⟩

theorem NativeWallsFormed.check_iff : (walls : Walls rank Γ d) → walls.checkNative = true ↔ NativeWallsFormed rank walls
  | .nil => ⟨fun _ => .nil _ _, fun _ => rfl⟩
  | .cons guard side tail => by
    simp only [Walls.checkNative, Bool.and_eq_true, NativeFormed.check_iff side, NativeWallsFormed.check_iff tail]
    exact ⟨fun ⟨head, rest⟩ => .cons guard head rest, fun | .cons _ head rest => ⟨head, rest⟩⟩
end

mutual
theorem NativeFormed.reindex : {term : Term rank Γ d A} → NativeFormed rank term →
    (sub : CubeSub d e) → NativeFormed rank (term.reindex sub)
  | _, .var name, _ => .var name
  | _, .lam body, sub => .lam (NativeFormed.reindex body sub)
  | _, .app fn arg, sub => .app (NativeFormed.reindex fn sub) (NativeFormed.reindex arg sub)
  | _, .cut arg body, sub => .cut (NativeFormed.reindex arg sub) (NativeFormed.reindex body sub)
  | _, .pathLam body, sub => .pathLam (NativeFormed.reindex body sub.lift)
  | _, .pathApp position path, sub => .pathApp (position.subst sub) (NativeFormed.reindex path sub)
  | _, .box cap walls boundary, sub =>
    .box (NativeFormed.reindex cap sub) (NativeWallsFormed.reindex walls sub) (boundary.reindex sub)

theorem NativeWallsFormed.reindex : {walls : Walls rank Γ d} → NativeWallsFormed rank walls →
    (sub : CubeSub d e) → NativeWallsFormed rank (walls.reindex sub)
  | _, .nil _ _, _ => .nil _ _
  | _, .cons guard side tail, sub =>
    .cons (guard.subst sub) (NativeFormed.reindex side sub.lift) (NativeWallsFormed.reindex tail sub)
end

mutual
theorem NativeFormed.rename : {term : Term rank Γ d A} → NativeFormed rank term →
    (names : Renaming Γ Δ) → NativeFormed rank (term.rename names)
  | _, .var name, names => .var (names name)
  | _, .lam body, names => .lam (NativeFormed.rename body names.lift)
  | _, .app fn arg, names => .app (NativeFormed.rename fn names) (NativeFormed.rename arg names)
  | _, .cut arg body, names => .cut (NativeFormed.rename arg names) (NativeFormed.rename body names.lift)
  | _, .pathLam body, names => .pathLam (NativeFormed.rename body names)
  | _, .pathApp position path, names => .pathApp position (NativeFormed.rename path names)
  | _, .box cap walls boundary, names =>
    .box (NativeFormed.rename cap names) (NativeWallsFormed.rename walls names) (boundary.rename names)

theorem NativeWallsFormed.rename : {walls : Walls rank Γ d} → NativeWallsFormed rank walls →
    (names : Renaming Γ Δ) → NativeWallsFormed rank (walls.rename names)
  | _, .nil _ _, _ => .nil _ _
  | _, .cons guard side tail, names =>
    .cons guard (NativeFormed.rename side names) (NativeWallsFormed.rename tail names)
end

mutual
/-- Native formation only depends on the actual cubical positions
    and guard extents written in the term. -/
theorem NativeFormed.cube : {left right : Term rank Γ d A} → NativeFormed rank left →
    SameCube rank left right → NativeFormed rank right
  | _, _, .var name, .var _ => .var name
  | _, _, .lam body, .lam same => .lam (NativeFormed.cube body same)
  | _, _, .app fn arg, .app first next => .app (NativeFormed.cube fn first) (NativeFormed.cube arg next)
  | _, _, .cut arg body, .cut first next => .cut (NativeFormed.cube arg first) (NativeFormed.cube body next)
  | _, _, .pathLam body, .pathLam same => .pathLam (NativeFormed.cube body same)
  | _, _, .pathApp _ path, .pathApp (newPosition := pos) same _ => .pathApp pos (NativeFormed.cube path same)
  | _, _, .box cap walls boundary, .box capEqual wallEqual =>
    .box (NativeFormed.cube cap capEqual) (NativeWallsFormed.cube walls wallEqual) (boundary.cube capEqual wallEqual)

theorem NativeWallsFormed.cube : {left right : Walls rank Γ d} → NativeWallsFormed rank left →
    WallCube rank left right → NativeWallsFormed rank right
  | _, _, .nil _ _, .nil _ _ => .nil _ _
  | _, _, .cons _ side tail, .cons (newGuard := guard) _ first next =>
    .cons guard (NativeFormed.cube side first) (NativeWallsFormed.cube tail next)
end

theorem NativeFormed.cube_iff {left right : Term rank Γ d A} (same : SameCube rank left right) :
    NativeFormed rank left ↔ NativeFormed rank right :=
  ⟨fun formed => formed.cube same, fun formed => formed.cube same.symm⟩

private theorem native_lift {env : Environment rank Γ Δ d}
    (formed : ∀ {B} (name : Var Γ B), NativeFormed rank (env name)) :
    ∀ {B} (name : Var (A :: Γ) B), NativeFormed rank (env.lift name) := by
  intro B name
  cases name with
  | here => exact .var .here
  | there old => exact (formed old).rename Var.there

mutual
theorem NativeFormed.subst : {term : Term rank Γ d A} → NativeFormed rank term →
    (env : Environment rank Γ Δ d) → (∀ {B} (name : Var Γ B), NativeFormed rank (env name)) →
    NativeFormed rank (term.subst env)
  | _, .var name, _, all => all name
  | _, .lam body, env, all => .lam (NativeFormed.subst body env.lift (native_lift all))
  | _, .app fn arg, env, all => .app (NativeFormed.subst fn env all) (NativeFormed.subst arg env all)
  | _, .cut arg body, env, all => .cut (NativeFormed.subst arg env all) (NativeFormed.subst body env.lift (native_lift all))
  | _, .pathLam body, env, all =>
    .pathLam (NativeFormed.subst body (env.reindex CubeSub.weaken) (fun name => (all name).reindex CubeSub.weaken))
  | _, .pathApp position path, env, all => .pathApp position (NativeFormed.subst path env all)
  | _, .box cap walls boundary, env, all =>
    .box (NativeFormed.subst cap env all) (NativeWallsFormed.subst walls env all)
      (boundary.subst env (fun name => (all name).formed))

theorem NativeWallsFormed.subst : {walls : Walls rank Γ d} → NativeWallsFormed rank walls →
    (env : Environment rank Γ Δ d) → (∀ {B} (name : Var Γ B), NativeFormed rank (env name)) →
    NativeWallsFormed rank (walls.subst env)
  | _, .nil _ _, _, _ => .nil _ _
  | _, .cons guard side tail, env, all =>
    .cons guard (NativeFormed.subst side (env.reindex CubeSub.weaken) (fun name => (all name).reindex CubeSub.weaken))
      (NativeWallsFormed.subst tail env all)
end

private theorem native_single {arg : Term rank Γ d A} (formed : NativeFormed rank arg) :
    ∀ {B} (name : Var (A :: Γ) B), NativeFormed rank (Environment.single arg name) := by
  intro B name
  cases name with
  | here => exact formed
  | there old => exact .var old

theorem NativeWallsFormed.at_entry {row : Dimension d × Term rank Γ (d+1) rank} :
    {walls : Walls rank Γ d} → NativeWallsFormed rank walls → row ∈ walls.entries → NativeFormed rank row.2
  | _, .nil _ _, listed => by simp [Walls.entries] at listed
  | _, .cons guard side tail, listed => by
    simp only [Walls.entries, List.mem_cons] at listed
    rcases listed with same | found
    · cases same
      exact side
    · exact NativeWallsFormed.at_entry tail found

mutual
theorem Step.preserves_native : {left right : Term rank Γ d A} → Step rank left right →
    NativeFormed rank left → NativeFormed rank right
  | _, _, .beta arg _, .app (.lam body) operand => body.subst (Environment.single arg) (native_single operand)
  | _, _, .principal arg _, .cut operand body => body.subst (Environment.single arg) (native_single operand)
  | _, _, .pathBeta _ position, .pathApp _ (.pathLam body) => body.reindex (specialize position)
  | _, _, .lam move, .lam body => .lam (Step.preserves_native move body)
  | _, _, .fn _ move, .app fn arg => .app (Step.preserves_native move fn) arg
  | _, _, .arg _ move, .app fn arg => .app fn (Step.preserves_native move arg)
  | _, _, .cutArg _ move, .cut arg body => .cut (Step.preserves_native move arg) body
  | _, _, .cutBody _ move, .cut arg body => .cut arg (Step.preserves_native move body)
  | _, _, .pathLam move, .pathLam body => .pathLam (Step.preserves_native move body)
  | _, _, .pathApp position move, .pathApp _ path => .pathApp position (Step.preserves_native move path)
  | _, _, .full _ active, .box _ walls _ => by
    obtain ⟨guard, listed, _⟩ := active.in_entries
    exact (walls.at_entry (row := (guard, _)) listed).reindex (CubeSub.close true)
  | _, _, .cap _ move, .box cap walls boundary =>
    .box (Step.preserves_native move cap) walls (boundary.advance_cap (.single move))
  | _, _, .walls _ move, .box cap walls boundary =>
    .box cap (WallStep.preserves_native move walls) (boundary.advance_walls move)

theorem WallStep.preserves_native : {left right : Walls rank Γ d} → WallStep rank left right →
    NativeWallsFormed rank left → NativeWallsFormed rank right
  | _, _, .head guard _ move, .cons _ side tail => .cons guard (Step.preserves_native move side) tail
  | _, _, .tail guard _ move, .cons _ side tail => .cons guard side (WallStep.preserves_native move tail)
end

theorem NativeFormed.reduce {left right : Term rank Γ d A} (formed : NativeFormed rank left) (path : Steps left right) :
    NativeFormed rank right := by
  induction path with
  | refl => exact formed
  | more move _ later => exact later (move.preserves_native formed)

theorem NativeFormed.normalize_formed {term : Term rank Γ d A} (formed : NativeFormed rank term) :
    NativeFormed rank term.normalize.normal :=
  formed.reduce term.normalize.path

theorem NativeFormed.normalize_cutFree {term : Term rank Γ d A} (formed : NativeFormed rank term) :
    NativeFormed rank term.normalize.normal ∧ CubeQuotient.CutFree term.normalize.normal :=
  ⟨formed.normalize_formed, CubeQuotient.cutFree_of_terminal _ term.normalize.terminal⟩

theorem NativeFormed.confluent {term : Term rank Γ d A} (formed : NativeFormed rank term) :
    CubeConfluentFrom term :=
  term.checked_chart_confluent formed.formed.sound

/-- The executable quotient normalizer admits a native, cut-free
    representative at every native source. -/
theorem NativeFormed.quotient_normalize_cutFree {term : Term rank Γ d A} (formed : NativeFormed rank term) :
    ∃ representative : Term rank Γ d A,
      CubeQuotient.quote representative = CubeQuotient.normalize (CubeQuotient.quote term) ∧
        NativeFormed rank representative ∧ CubeQuotient.CutFree representative :=
  ⟨term.canonicalCube.normalize.normal, rfl, (formed.cube term.same_canonicalCube).normalize_cutFree⟩

end NatCubical.RankedPathWalls
