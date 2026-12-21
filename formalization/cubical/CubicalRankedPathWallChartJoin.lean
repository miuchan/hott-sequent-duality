import CubicalRankedPathWallSearch
import CubicalDimensionDescent
import CubicalCanonicalFaceFactorization

namespace NatCubical.RankedPathWalls

open BoundSides (CubeSub Dimension profileDimension)
open NatCubical.Glue.Sections
open GeneratedGuard (clampClause)
open FibreAxes (specialize)

variable {rank : Shape}

mutual
/-- The structural equality uses the face lattice for guards, and
the full free De Morgan algebra for positions in path applications. -/
inductive SameCube (rank : Shape) : {Γ : List Shape} → {d : Nat} → {A : Shape} →
    Term rank Γ d A → Term rank Γ d A → Prop
  | var (name : Var Γ A) : SameCube rank (.var name : Term rank Γ d A) (.var name)
  | lam {first next : Term rank (A :: Γ) d B} :
      SameCube rank first next → SameCube rank (.lam first) (.lam next)
  | app {first next : Term rank Γ d (.arrow A B)} {arg newArg : Term rank Γ d A} :
      SameCube rank first next → SameCube rank arg newArg → SameCube rank (.app first arg) (.app next newArg)
  | cut {arg newArg : Term rank Γ d A} {first next : Term rank (A :: Γ) d B} :
      SameCube rank arg newArg → SameCube rank first next → SameCube rank (.cut arg first) (.cut newArg next)
  | pathLam {first next : Term rank Γ (d+1) A} :
      SameCube rank first next → SameCube rank (.pathLam first) (.pathLam next)
  | pathApp {first next : Term rank Γ d (.path A)} {position newPosition : Dimension d} :
      SameCube rank first next →
      (∀ valuation, position.erase.eval valuation = newPosition.erase.eval valuation) →
      SameCube rank (.pathApp first position) (.pathApp next newPosition)
  | box {first next : Term rank Γ d rank} {left right : Walls rank Γ d} :
      SameCube rank first next → WallCube rank left right → SameCube rank (.box first left) (.box next right)

inductive WallCube (rank : Shape) : {Γ : List Shape} → {d : Nat} → Walls rank Γ d → Walls rank Γ d → Prop
  | nil (Γ : List Shape) (d : Nat) : WallCube rank (.nil : Walls rank Γ d) .nil
  | cons {guard newGuard : Dimension d} {side newSide : Term rank Γ (d+1) rank} {rest newRest : Walls rank Γ d} :
      Extent.formula guard = Extent.formula newGuard →
      SameCube rank side newSide → WallCube rank rest newRest →
      WallCube rank (.cons guard side rest) (.cons newGuard newSide newRest)
end

mutual
theorem SameCube.refl : (term : Term rank Γ d A) → SameCube rank term term
  | .var name => .var name
  | .lam body => .lam (SameCube.refl body)
  | .app fn arg => .app (SameCube.refl fn) (SameCube.refl arg)
  | .cut arg body => .cut (SameCube.refl arg) (SameCube.refl body)
  | .pathLam body => .pathLam (SameCube.refl body)
  | .pathApp path _ => .pathApp (SameCube.refl path) (fun _ => rfl)
  | .box cap walls => .box (SameCube.refl cap) (WallCube.refl walls)

theorem WallCube.refl : (walls : Walls rank Γ d) → WallCube rank walls walls
  | .nil => .nil _ _
  | .cons _ side rest => .cons rfl (SameCube.refl side) (WallCube.refl rest)
end

mutual
theorem SameCube.symm : {left right : Term rank Γ d A} → SameCube rank left right → SameCube rank right left
  | _, _, .var name => .var name
  | _, _, .lam body => .lam (SameCube.symm body)
  | _, _, .app fn arg => .app (SameCube.symm fn) (SameCube.symm arg)
  | _, _, .cut arg body => .cut (SameCube.symm arg) (SameCube.symm body)
  | _, _, .pathLam body => .pathLam (SameCube.symm body)
  | _, _, .pathApp path position => .pathApp (SameCube.symm path) (fun valuation => (position valuation).symm)
  | _, _, .box cap walls => .box (SameCube.symm cap) (WallCube.symm walls)

theorem WallCube.symm : {left right : Walls rank Γ d} → WallCube rank left right → WallCube rank right left
  | _, _, .nil _ _ => .nil _ _
  | _, _, .cons extent side rest => .cons extent.symm (SameCube.symm side) (WallCube.symm rest)
end

mutual
theorem SameCube.trans : {left middle right : Term rank Γ d A} →
    SameCube rank left middle → SameCube rank middle right → SameCube rank left right
  | _, _, _, .var _, .var name => .var name
  | _, _, _, .lam one, .lam next => .lam (SameCube.trans one next)
  | _, _, _, .app oneFn oneArg, .app nextFn nextArg =>
    .app (SameCube.trans oneFn nextFn) (SameCube.trans oneArg nextArg)
  | _, _, _, .cut oneArg oneBody, .cut nextArg nextBody =>
    .cut (SameCube.trans oneArg nextArg) (SameCube.trans oneBody nextBody)
  | _, _, _, .pathLam body, .pathLam next => .pathLam (SameCube.trans body next)
  | _, _, _, .pathApp path position, .pathApp next moved =>
    .pathApp (SameCube.trans path next) (fun valuation => (position valuation).trans (moved valuation))
  | _, _, _, .box oneCap oneWall, .box nextCap nextWall =>
    .box (SameCube.trans oneCap nextCap) (WallCube.trans oneWall nextWall)

theorem WallCube.trans : {left middle right : Walls rank Γ d} →
    WallCube rank left middle → WallCube rank middle right → WallCube rank left right
  | _, _, _, .nil _ _, .nil _ _ => .nil _ _
  | _, _, _, .cons one side rest, .cons next newSide newRest =>
    .cons (one.trans next) (SameCube.trans side newSide) (WallCube.trans rest newRest)
end

private theorem guard_reindex {guard newGuard : Dimension d}
    (same : Extent.formula guard = Extent.formula newGuard) {first next : CubeSub d e}
    (signed : CubeEquivalent first next) :
    Extent.formula (guard.subst first) = Extent.formula (newGuard.subst next) := by
  rw [← Extent.formula_pull, ← Extent.formula_pull, same]
  apply Extent.ext_holds
  intro f sub
  exact (Extent.formula newGuard).congruent (signed.after sub)

private theorem position_reindex {position newPosition : Dimension d}
    (equal : ∀ valuation, position.erase.eval valuation = newPosition.erase.eval valuation)
    {first next : CubeSub d e} (signed : CubeEquivalent first next) :
    ∀ valuation, (position.subst first).erase.eval valuation = (newPosition.subst next).erase.eval valuation := by
  let left : CubeSub 1 d := fun _ => position
  let right : CubeSub 1 d := fun _ => newPosition
  have pointwise : CubeEquivalent left right := fun _ => equal
  intro valuation
  exact (pointwise.after first 0 valuation).trans (signed.before right 0 valuation)

private theorem specialize_equivalent {position target : Dimension d}
    (equal : ∀ valuation, position.erase.eval valuation = target.erase.eval valuation) :
    CubeEquivalent (specialize position) (specialize target) :=
  Fin.cases equal (fun _ _ => rfl)

mutual
theorem SameCube.reindex {first next : CubeSub d e} (signed : CubeEquivalent first next) :
    {left right : Term rank Γ d A} → SameCube rank left right →
    SameCube rank (left.reindex first) (right.reindex next)
  | _, _, .var name => .var name
  | _, _, .lam body => .lam (SameCube.reindex signed body)
  | _, _, .app fn arg => .app (SameCube.reindex signed fn) (SameCube.reindex signed arg)
  | _, _, .cut arg body => .cut (SameCube.reindex signed arg) (SameCube.reindex signed body)
  | _, _, .pathLam body => .pathLam (SameCube.reindex signed.lift body)
  | _, _, .pathApp path position => .pathApp (SameCube.reindex signed path) (position_reindex position signed)
  | _, _, .box cap walls => .box (SameCube.reindex signed cap) (WallCube.reindex signed walls)

theorem WallCube.reindex {first next : CubeSub d e} (signed : CubeEquivalent first next) :
    {left right : Walls rank Γ d} → WallCube rank left right →
    WallCube rank (left.reindex first) (right.reindex next)
  | _, _, .nil _ _ => .nil _ _
  | _, _, .cons same side rest =>
    .cons (guard_reindex same signed) (SameCube.reindex signed.lift side) (WallCube.reindex signed rest)
end

mutual
theorem SameCube.rename (names : Renaming Γ Δ) :
    {left right : Term rank Γ d A} → SameCube rank left right →
    SameCube rank (left.rename names) (right.rename names)
  | _, _, .var name => .var (names name)
  | _, _, .lam body => .lam (SameCube.rename names.lift body)
  | _, _, .app fn arg => .app (SameCube.rename names fn) (SameCube.rename names arg)
  | _, _, .cut arg body => .cut (SameCube.rename names arg) (SameCube.rename names.lift body)
  | _, _, .pathLam body => .pathLam (SameCube.rename names body)
  | _, _, .pathApp path position => .pathApp (SameCube.rename names path) position
  | _, _, .box cap walls => .box (SameCube.rename names cap) (WallCube.rename names walls)

theorem WallCube.rename (names : Renaming Γ Δ) :
    {left right : Walls rank Γ d} → WallCube rank left right → WallCube rank (left.rename names) (right.rename names)
  | _, _, .nil _ _ => .nil _ _
  | _, _, .cons same side rest => .cons same (SameCube.rename names side) (WallCube.rename names rest)
end

private def EnvCube (first next : Environment rank Γ Δ d) : Prop :=
  ∀ {A} (name : Var Γ A), SameCube rank (first name) (next name)

private theorem EnvCube.lift {first next : Environment rank Γ Δ d} (related : EnvCube first next) :
    EnvCube (first.lift (A := A)) (next.lift (A := A)) := by
  intro T name
  cases name with
  | here => exact .var .here
  | there old => exact (related old).rename Var.there

private theorem EnvCube.single {first next : Term rank Γ d A} (related : SameCube rank first next) :
    EnvCube (Environment.single first) (Environment.single next) := by
  intro T name
  cases name with
  | here => exact related
  | there old => exact .var old

mutual
theorem SameCube.subst (first next : Environment rank Γ Δ d) (assigned : EnvCube first next) :
    {left right : Term rank Γ d A} → SameCube rank left right → SameCube rank (left.subst first) (right.subst next)
  | _, _, .var name => assigned name
  | _, _, .lam body => .lam (SameCube.subst first.lift next.lift assigned.lift body)
  | _, _, .app fn arg => .app (SameCube.subst first next assigned fn) (SameCube.subst first next assigned arg)
  | _, _, .cut arg body => .cut (SameCube.subst first next assigned arg)
    (SameCube.subst first.lift next.lift assigned.lift body)
  | _, _, .pathLam body => .pathLam
      (SameCube.subst (first.reindex CubeSub.weaken) (next.reindex CubeSub.weaken)
        (fun name => (assigned name).reindex (fun _ _ => rfl)) body)
  | _, _, .pathApp path position => .pathApp (SameCube.subst first next assigned path) position
  | _, _, .box cap walls => .box (SameCube.subst first next assigned cap) (WallCube.subst first next assigned walls)

theorem WallCube.subst (first next : Environment rank Γ Δ d) (assigned : EnvCube first next) :
    {left right : Walls rank Γ d} → WallCube rank left right → WallCube rank (left.subst first) (right.subst next)
  | _, _, .nil _ _ => .nil _ _
  | _, _, .cons same side rest => .cons same
    (SameCube.subst (first.reindex CubeSub.weaken) (next.reindex CubeSub.weaken)
      (fun name => (assigned name).reindex (fun _ _ => rfl)) side)
    (WallCube.subst first next assigned rest)
end

theorem Active.cube_transport {first next : Walls rank Γ d} {wall : Term rank Γ (d+1) rank}
    (active : Active rank first wall) (compatible : WallCube rank first next) :
    ∃ selected, Active rank next selected ∧ SameCube rank wall selected := by
  induction active with
  | here guard side rest available =>
    cases compatible with
    | cons same line _ =>
      exact ⟨_, .here _ _ _ (same ▸ available), line⟩
  | there guard side active ih =>
    cases compatible with
    | cons _ _ tail =>
      obtain ⟨selected, corresponding, reading⟩ := ih tail
      exact ⟨selected, .there _ _ corresponding, reading⟩

mutual
/-- Each actual source step can be replayed with extensionally equal
guards and equivalent path positions, retaining every native step. -/
theorem Step.cube_transport : {source result : Term rank Γ d A} → Step rank source result →
    ∀ {next}, SameCube rank source next →
      ∃ after, Step rank next after ∧ SameCube rank result after
  | _, _, .beta arg body, _, related => by
    cases related with
    | app fn arguments =>
      cases fn with
      | lam bodies =>
        exact ⟨_, .beta _ _, SameCube.subst _ _ (EnvCube.single arguments) bodies⟩
  | _, _, .principal arg body, _, related => by
    cases related with
    | cut arguments bodies =>
      exact ⟨_, .principal _ _, SameCube.subst _ _ (EnvCube.single arguments) bodies⟩
  | _, _, .lam move, _, related => by
    cases related with
    | lam bodies =>
      obtain ⟨_, step, reading⟩ := Step.cube_transport move bodies
      exact ⟨_, .lam step, .lam reading⟩
  | _, _, .fn arg move, _, related => by
    cases related with
    | app functions arguments =>
      obtain ⟨_, step, reading⟩ := Step.cube_transport move functions
      exact ⟨_, .fn _ step, .app reading arguments⟩
  | _, _, .arg fn move, _, related => by
    cases related with
    | app functions arguments =>
      obtain ⟨_, step, reading⟩ := Step.cube_transport move arguments
      exact ⟨_, .arg _ step, .app functions reading⟩
  | _, _, .cutArg body move, _, related => by
    cases related with
    | cut arguments bodies =>
      obtain ⟨_, step, reading⟩ := Step.cube_transport move arguments
      exact ⟨_, .cutArg _ step, .cut reading bodies⟩
  | _, _, .cutBody arg move, _, related => by
    cases related with
    | cut arguments bodies =>
      obtain ⟨_, step, reading⟩ := Step.cube_transport move bodies
      exact ⟨_, .cutBody _ step, .cut arguments reading⟩
  | _, _, .pathBeta body position, _, related => by
    cases related with
    | pathApp path arguments =>
      cases path with
      | pathLam bodies =>
        exact ⟨_, .pathBeta _ _, bodies.reindex (specialize_equivalent arguments)⟩
  | _, _, .pathLam move, _, related => by
    cases related with
    | pathLam bodies =>
      obtain ⟨_, step, reading⟩ := Step.cube_transport move bodies
      exact ⟨_, .pathLam step, .pathLam reading⟩
  | _, _, .pathApp position move, _, related => by
    cases related with
    | pathApp paths arguments =>
      obtain ⟨_, step, reading⟩ := Step.cube_transport move paths
      exact ⟨_, .pathApp _ step, .pathApp reading arguments⟩
  | _, _, .full cap active, _, related => by
    cases related with
    | box _ walls =>
      obtain ⟨_, active', reading⟩ := active.cube_transport walls
      exact ⟨_, .full _ active', reading.reindex (fun _ _ => rfl)⟩
  | _, _, .cap walls move, _, related => by
    cases related with
    | box caps sides =>
      obtain ⟨_, step, reading⟩ := Step.cube_transport move caps
      exact ⟨_, .cap _ step, .box reading sides⟩
  | _, _, .walls cap move, _, related => by
    cases related with
    | box caps sides =>
      obtain ⟨_, step, reading⟩ := WallStep.cube_transport move sides
      exact ⟨_, .walls _ step, .box caps reading⟩

theorem WallStep.cube_transport : {source result : Walls rank Γ d} → WallStep rank source result →
    ∀ {next}, WallCube rank source next →
      ∃ after, WallStep rank next after ∧ WallCube rank result after
  | _, _, .head guard tail move, _, related => by
    cases related with
    | cons extent side rest =>
      obtain ⟨_, step, reading⟩ := Step.cube_transport move side
      exact ⟨_, .head _ _ step, .cons extent reading rest⟩
  | _, _, .tail guard side move, _, related => by
    cases related with
    | cons extent current rest =>
      obtain ⟨_, step, reading⟩ := WallStep.cube_transport move rest
      exact ⟨_, .tail _ _ step, .cons extent current reading⟩
end

theorem Steps.cube_transport {source result next : Term rank Γ d A}
    (path : Steps source result) (related : SameCube rank source next) :
    ∃ after, Steps next after ∧ SameCube rank result after := by
  induction path generalizing next with
  | refl => exact ⟨next, .refl _, related⟩
  | more step _ rest =>
    obtain ⟨_, moved, same⟩ := step.cube_transport related
    obtain ⟨after, later, reading⟩ := rest same
    exact ⟨after, .more moved later, reading⟩

def CubeJoin (left right : Term rank Γ d A) : Prop :=
  ∃ leftEnd rightEnd, Steps left leftEnd ∧ Steps right rightEnd ∧ SameCube rank leftEnd rightEnd

theorem Joinable.cubeJoin {left right : Term rank Γ d A} (joined : Joinable left right) : CubeJoin left right := by
  obtain ⟨common, a, b⟩ := joined
  exact ⟨common, common, a, b, SameCube.refl common⟩

theorem CubeJoin.transport {left right newLeft newRight : Term rank Γ d A} (joined : CubeJoin left right)
    (first : SameCube rank left newLeft) (next : SameCube rank right newRight) : CubeJoin newLeft newRight := by
  obtain ⟨_, _, fromLeft, fromRight, meet⟩ := joined
  obtain ⟨a, replayedLeft, sameLeft⟩ := fromLeft.cube_transport first
  obtain ⟨b, replayedRight, sameRight⟩ := fromRight.cube_transport next
  exact ⟨a, b, replayedLeft, replayedRight, sameLeft.symm.trans (meet.trans sameRight)⟩

theorem CubeJoin.reindex {left right : Term rank Γ d A} (joined : CubeJoin left right)
    (sub : CubeSub d e) : CubeJoin (left.reindex sub) (right.reindex sub) := by
  obtain ⟨a, b, fromLeft, fromRight, meet⟩ := joined
  exact ⟨a.reindex sub, b.reindex sub, fromLeft.reindex sub, fromRight.reindex sub,
    meet.reindex (fun _ _ => rfl)⟩

/-- Canonical chart proofs cover all generalized cubes of an overlap.
Chart factorization uses the signed De Morgan equations, including
at any path position written in a restricted endpoint. -/
theorem chart_join_iff (left right : Term rank Γ d A) (overlap : Dimension d) :
    (∀ chart ∈ FaceCharts.canonical overlap, CubeJoin (left.reindex (clampClause chart))
      (right.reindex (clampClause chart))) ↔
    ∀ {e} (sub : CubeSub d e), (Extent.formula overlap).holds sub →
      CubeJoin (left.reindex sub) (right.reindex sub) := by
  constructor
  · intro checked e sub active
    obtain ⟨chart, listed, onChart⟩ := (FaceCharts.covers_iff overlap sub).mp active
    have observed := (checked chart listed).reindex sub
    rw [Term.reindex_comp, Term.reindex_comp] at observed
    exact observed.transport ((SameCube.refl left).reindex (FaceCharts.chart_absorbs onChart))
      ((SameCube.refl right).reindex (FaceCharts.chart_absorbs onChart))
  · intro evaluated chart listed
    exact evaluated _ (FaceCharts.canonical_active listed)

private def canonicalGuard (guard : Dimension d) : Dimension d :=
  FaceCharts.render (FaceCharts.canonical guard)

private def canonicalPosition (position : Dimension d) : Dimension d :=
  FiniteCubeEnumeration.joinClauses (DimensionDescent.canonical position)

mutual
def Term.canonicalCube : Term rank Γ d A → Term rank Γ d A
  | .var name => .var name
  | .lam body => .lam body.canonicalCube
  | .app fn arg => .app fn.canonicalCube arg.canonicalCube
  | .cut arg body => .cut arg.canonicalCube body.canonicalCube
  | .pathLam body => .pathLam body.canonicalCube
  | .pathApp path position => .pathApp path.canonicalCube (canonicalPosition position)
  | .box cap walls => .box cap.canonicalCube walls.canonicalCube

def Walls.canonicalCube : Walls rank Γ d → Walls rank Γ d
  | .nil => .nil
  | .cons guard side rest => .cons (canonicalGuard guard) side.canonicalCube rest.canonicalCube
end

mutual
theorem Term.same_canonicalCube : (term : Term rank Γ d A) → SameCube rank term term.canonicalCube
  | .var name => .var name
  | .lam body => .lam body.same_canonicalCube
  | .app fn arg => .app fn.same_canonicalCube arg.same_canonicalCube
  | .cut arg body => .cut arg.same_canonicalCube body.same_canonicalCube
  | .pathLam body => .pathLam body.same_canonicalCube
  | .pathApp path position => .pathApp path.same_canonicalCube
      (fun valuation => (DimensionDescent.canonical_sound position valuation).symm)
  | .box cap walls => .box cap.same_canonicalCube walls.same_canonicalCube

theorem Walls.same_canonicalCube : (walls : Walls rank Γ d) → WallCube rank walls walls.canonicalCube
  | .nil => .nil _ _
  | .cons guard side rest =>
    .cons (FaceCharts.render_canonical guard).symm side.same_canonicalCube rest.same_canonicalCube
end

mutual
theorem SameCube.canonical_eq : {left right : Term rank Γ d A} → SameCube rank left right →
    left.canonicalCube = right.canonicalCube
  | _, _, .var _ => rfl
  | _, _, .lam body => congrArg Term.lam (SameCube.canonical_eq body)
  | _, _, .app fn arg => by simp only [Term.canonicalCube, SameCube.canonical_eq fn, SameCube.canonical_eq arg]
  | _, _, .cut arg body => by simp only [Term.canonicalCube, SameCube.canonical_eq arg, SameCube.canonical_eq body]
  | _, _, .pathLam body => congrArg Term.pathLam (SameCube.canonical_eq body)
  | _, _, .pathApp path position => by
    simp only [Term.canonicalCube, SameCube.canonical_eq path, canonicalPosition,
      (DimensionDescent.canonical_eq_iff _ _).mpr position]
  | _, _, .box cap walls => by simp only [Term.canonicalCube, SameCube.canonical_eq cap, WallCube.canonical_eq walls]

theorem WallCube.canonical_eq : {left right : Walls rank Γ d} → WallCube rank left right →
    left.canonicalCube = right.canonicalCube
  | _, _, .nil _ _ => rfl
  | _, _, .cons extent line rest => by
    simp only [Walls.canonicalCube, canonicalGuard, (FaceCharts.canonical_eq_iff _ _).mpr extent,
      SameCube.canonical_eq line, WallCube.canonical_eq rest]
end

theorem Term.canonicalCube_eq_iff (left right : Term rank Γ d A) :
    left.canonicalCube = right.canonicalCube ↔ SameCube rank left right :=
  ⟨fun same => left.same_canonicalCube.trans (same.symm ▸ right.same_canonicalCube.symm), SameCube.canonical_eq⟩

theorem CubeJoin.terminal_forms {left right : Term rank Γ d A} (join : CubeJoin left right) :
    ∃ first next, Steps left first ∧ Steps right next ∧ Terminal first ∧ Terminal next ∧
      SameCube rank first next := by
  obtain ⟨a, b, fromLeft, fromRight, meet⟩ := join
  let finished := a.normalize
  obtain ⟨next, compared, reading⟩ := finished.path.cube_transport meet
  have done : Terminal next := by
    intro more step
    obtain ⟨other, replayed, _⟩ := step.cube_transport reading.symm
    exact finished.terminal other replayed
  exact ⟨finished.normal, next, fromLeft.trans finished.path, fromRight.trans compared, finished.terminal, done, reading⟩

/-- Compare the canonical geometry of all reachable terminal forms. -/
def Term.checkCubeJoin (left right : Term rank Γ d A) : Bool :=
  (left.findFinish (fun leaf => (right.findFinish
    (fun other => other.canonicalCube.literalEqual leaf.canonicalCube)).isSome)).isSome

theorem Term.checkCubeJoin_iff (left right : Term rank Γ d A) :
    left.checkCubeJoin right = true ↔ CubeJoin left right := by
  let accept := fun leaf : Term rank Γ d A =>
    (right.findFinish (fun other => other.canonicalCube.literalEqual leaf.canonicalCube)).isSome
  constructor
  · intro accepted
    let first := (left.findFinish accept).get accepted
    have nextRead : (right.findFinish (fun other => other.canonicalCube.literalEqual first.result.canonicalCube)).isSome = true :=
      first.accepted
    let next := (right.findFinish (fun other => other.canonicalCube.literalEqual first.result.canonicalCube)).get nextRead
    have same := (next.result.canonicalCube.literalEqual_iff _).mp next.accepted
    exact ⟨first.result, next.result, first.path, next.path, (first.result.canonicalCube_eq_iff _).mp same.symm⟩
  · intro joined
    obtain ⟨a, b, fromLeft, fromRight, leftDone, rightDone, same⟩ := joined.terminal_forms
    apply left.findFinish_complete accept
    refine ⟨a, fromLeft, leftDone, ?_⟩
    apply right.findFinish_complete
    exact ⟨b, fromRight, rightDone, (b.canonicalCube.literalEqual_iff _).mpr same.canonical_eq.symm⟩

def checkChartJoin (left right : Term rank Γ d A) (overlap : Dimension d) : Bool :=
  (FaceCharts.canonical overlap).all (fun chart =>
    (left.reindex (clampClause chart)).checkCubeJoin (right.reindex (clampClause chart)))

/-- An executable test at finitely many source-dimensional charts
decides endpoint joinability modulo guard and position equations after
all signed substitutions that force the overlap. -/
theorem checkChartJoin_iff (left right : Term rank Γ d A) (overlap : Dimension d) :
    checkChartJoin left right overlap = true ↔
      ∀ {e} (sub : CubeSub d e), (Extent.formula overlap).holds sub →
        CubeJoin (left.reindex sub) (right.reindex sub) := by
  simp only [checkChartJoin, List.all_eq_true, Term.checkCubeJoin_iff]
  exact chart_join_iff left right overlap

def Walls.entries : Walls rank Γ d → List (Dimension d × Term rank Γ (d+1) rank)
  | .nil => []
  | .cons guard side rest => (guard, side) :: rest.entries

theorem Active.in_entries {walls : Walls rank Γ d} {side : Term rank Γ (d+1) rank}
    (active : Active rank walls side) :
    ∃ guard, (guard, side) ∈ walls.entries ∧ (Extent.formula guard).holds CubeSub.identity := by
  induction active with
  | here guard side rest onGuard => exact ⟨guard, List.mem_cons_self, onGuard⟩
  | there guard side step ih =>
    obtain ⟨found, listed, onGuard⟩ := ih
    exact ⟨found, List.mem_cons_of_mem _ listed, onGuard⟩

theorem Walls.entries_reindex (walls : Walls rank Γ d) (sub : CubeSub d e) :
    (walls.reindex sub).entries = walls.entries.map (fun row => (row.1.subst sub, row.2.reindex sub.lift)) :=
  match walls with
  | .nil => rfl
  | .cons guard side rest => congrArg ((guard.subst sub, side.reindex sub.lift) :: ·) (rest.entries_reindex sub)

def Walls.checkEndpointCharts (walls : Walls rank Γ d) : Bool :=
  walls.entries.all fun first => walls.entries.all fun next =>
    checkChartJoin (first.2.reindex (CubeSub.close true)) (next.2.reindex (CubeSub.close true))
      (.meet first.1 next.1)

theorem Walls.checkEndpointCharts_iff (walls : Walls rank Γ d) :
    walls.checkEndpointCharts = true ↔
      ∀ first ∈ walls.entries, ∀ next ∈ walls.entries, ∀ {e} (sub : CubeSub d e),
        (Extent.formula first.1).holds sub → (Extent.formula next.1).holds sub →
        CubeJoin ((first.2.reindex sub.lift).reindex (CubeSub.close true))
          ((next.2.reindex sub.lift).reindex (CubeSub.close true)) := by
  simp only [Walls.checkEndpointCharts, List.all_eq_true, checkChartJoin_iff]
  constructor
  · intro all left inLeft right inRight e sub onLeft onRight
    have overlap : (Extent.formula (.meet left.1 right.1)).holds sub := by
      rw [← Extent.formula_intersection]
      exact ⟨onLeft, onRight⟩
    have found := all left inLeft right inRight sub overlap
    simpa only [Term.reindex_comp, CubeSub.lift_close] using found
  · intro all left inLeft right inRight e sub overlap
    rw [← Extent.formula_intersection] at overlap
    have found := all left inLeft right inRight sub overlap.1 overlap.2
    simpa only [Term.reindex_comp, CubeSub.lift_close] using found

/-- A successful finite check rules out competing full-rule results at
every signed image of the original box, modulo the cubical equations. -/
theorem Walls.checked_full_peak (walls : Walls rank Γ d) (ready : walls.checkEndpointCharts = true)
    (sub : CubeSub d e) {left right : Term rank Γ (e+1) rank}
    (first : Active rank (walls.reindex sub) left) (next : Active rank (walls.reindex sub) right) :
    CubeJoin (left.reindex (CubeSub.close true)) (right.reindex (CubeSub.close true)) := by
  obtain ⟨leftGuard, leftMember, leftActive⟩ := first.in_entries
  obtain ⟨rightGuard, rightMember, rightActive⟩ := next.in_entries
  rw [walls.entries_reindex sub] at leftMember rightMember
  obtain ⟨⟨firstGuard, firstWall⟩, firstIn, leftEq⟩ := List.mem_map.mp leftMember
  obtain ⟨⟨nextGuard, nextWall⟩, nextIn, rightEq⟩ := List.mem_map.mp rightMember
  cases leftEq
  cases rightEq
  rw [← Extent.formula_pull] at leftActive rightActive
  change (Extent.formula firstGuard).holds (sub.thenDo CubeSub.identity) at leftActive
  change (Extent.formula nextGuard).holds (sub.thenDo CubeSub.identity) at rightActive
  rw [cube_right_identity] at leftActive rightActive
  exact walls.checkEndpointCharts_iff.mp ready _ firstIn _ nextIn sub leftActive rightActive

theorem Active.of_entry {guard : Dimension d} {line : Term rank Γ (d+1) rank} :
    (walls : Walls rank Γ d) → (guard, line) ∈ walls.entries →
    (Extent.formula guard).holds CubeSub.identity → Active rank walls line
  | .nil, listed, _ => by simp [Walls.entries] at listed
  | .cons written side rest, listed, forced => by
    simp only [Walls.entries, List.mem_cons] at listed
    rcases listed with equal | earlier
    · cases equal
      exact .here _ _ _ forced
    · exact .there written side (Active.of_entry rest earlier forced)

/-- Chart success is equivalent to joining every pair of actual
full-wall contractions at every signed instance of the box. -/
theorem Walls.checkEndpointCharts_iff_full_peaks (walls : Walls rank Γ d) :
    walls.checkEndpointCharts = true ↔
      ∀ {e} (sub : CubeSub d e) {left right : Term rank Γ (e+1) rank},
        Active rank (walls.reindex sub) left → Active rank (walls.reindex sub) right →
        CubeJoin (left.reindex (CubeSub.close true)) (right.reindex (CubeSub.close true)) := by
  refine ⟨fun ready _ sub _ _ first next => walls.checked_full_peak ready sub first next, ?_⟩
  intro all
  apply walls.checkEndpointCharts_iff.mpr
  intro left inLeft right inRight e sub onLeft onRight
  have active (row : Dimension d × Term rank Γ (d+1) rank) (listed : row ∈ walls.entries)
      (forced : (Extent.formula row.1).holds sub) :
      Active rank (walls.reindex sub) (row.2.reindex sub.lift) := by
    apply Active.of_entry (walls.reindex sub) (guard := row.1.subst sub)
    · rw [walls.entries_reindex]
      exact List.mem_map_of_mem listed
    · rw [← Extent.formula_pull]
      change (Extent.formula row.1).holds (sub.thenDo CubeSub.identity)
      rw [cube_right_identity]
      exact forced
  exact all sub (active left inLeft onLeft) (active right inRight onRight)

theorem Walls.checkEndpointCharts_reindex (walls : Walls rank Γ d)
    (ready : walls.checkEndpointCharts = true) (sub : CubeSub d e) :
    (walls.reindex sub).checkEndpointCharts = true := by
  apply (walls.reindex sub).checkEndpointCharts_iff_full_peaks.mpr
  intro f further left right first next
  rw [Walls.reindex_comp] at first next
  exact walls.checked_full_peak ready _ first next

theorem CubeJoin.subst {left right : Term rank Γ d A} (join : CubeJoin left right)
    (env : Environment rank Γ Δ d) : CubeJoin (left.subst env) (right.subst env) := by
  obtain ⟨_, _, fromLeft, fromRight, same⟩ := join
  exact ⟨_, _, fromLeft.subst env, fromRight.subst env,
    same.subst env env (fun name => SameCube.refl (env name))⟩

theorem Walls.entries_subst (walls : Walls rank Γ d) (env : Environment rank Γ Δ d) :
    (walls.subst env).entries = walls.entries.map (fun row =>
      (row.1, row.2.subst (env.reindex CubeSub.weaken))) :=
  match walls with
  | .nil => rfl
  | .cons guard side rest =>
    congrArg ((guard, side.subst (env.reindex CubeSub.weaken)) :: ·) (rest.entries_subst env)

private theorem substitute_upper (line : Term rank Γ (d+1) A)
    (env : Environment rank Γ Δ d) (sub : CubeSub d e) :
    ((line.subst (env.reindex CubeSub.weaken)).reindex sub.lift).reindex (CubeSub.close true) =
      ((line.reindex sub.lift).reindex (CubeSub.close true)).subst (env.reindex sub) := by
  calc
    _ = ((line.subst (env.reindex CubeSub.weaken)).reindex (CubeSub.close true)).reindex sub := by
      rw [Term.reindex_comp, Term.reindex_comp, CubeSub.lift_close]
    _ = ((line.reindex (CubeSub.close true)).subst env).reindex sub := by
      change ((line.subst (env.reindex CubeSub.weaken)).reindex (specialize .top)).reindex sub = _
      rw [← specialize_subst]
      rfl
    _ = ((line.reindex (CubeSub.close true)).reindex sub).subst (env.reindex sub) :=
      Term.reindex_subst _ _ _
    _ = _ := by rw [Term.reindex_comp, Term.reindex_comp, CubeSub.lift_close]

theorem Walls.checkEndpointCharts_subst (walls : Walls rank Γ d) (ready : walls.checkEndpointCharts = true)
    (env : Environment rank Γ Δ d) : (walls.subst env).checkEndpointCharts = true := by
  apply (walls.subst env).checkEndpointCharts_iff.mpr
  intro left inLeft right inRight e sub onLeft onRight
  rw [walls.entries_subst] at inLeft inRight
  obtain ⟨first, firstIn, rfl⟩ := List.mem_map.mp inLeft
  obtain ⟨next, nextIn, rfl⟩ := List.mem_map.mp inRight
  simp only [substitute_upper]
  exact (walls.checkEndpointCharts_iff.mp ready first firstIn next nextIn sub onLeft onRight).subst (env.reindex sub)

end NatCubical.RankedPathWalls
