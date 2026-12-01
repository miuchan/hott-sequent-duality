import CubicalRankedFiniteWallCertification
import CubicalCanonicalFaceFactorization

namespace NatCubical.RankedFiniteWalls

open BoundSides (CubeSub Dimension profileDimension)
open SimpleFunctions (Ty Var Renaming ReductionPath)
open NatCubical.Glue.Sections
open GeneratedGuard (clampClause)

variable {rank : Ty}

mutual
/-- The equation here changes only a written guard, preserving its
actual extent. Branch order and every whole-line operand stay visible. -/
inductive SameFaces (rank : Ty) : {Γ : List Ty} → {d : Nat} → {A : Ty} →
    Term rank Γ d A → Term rank Γ d A → Prop
  | var (name : Var Γ A) : SameFaces rank (.var name : Term rank Γ d A) (.var name)
  | lam {first next : Term rank (A :: Γ) d B} :
      SameFaces rank first next → SameFaces rank (.lam first) (.lam next)
  | app {first next : Term rank Γ d (.arrow A B)} {arg newArg : Term rank Γ d A} :
      SameFaces rank first next → SameFaces rank arg newArg → SameFaces rank (.app first arg) (.app next newArg)
  | cut {arg newArg : Term rank Γ d A} {first next : Term rank (A :: Γ) d B} :
      SameFaces rank arg newArg → SameFaces rank first next → SameFaces rank (.cut arg first) (.cut newArg next)
  | box {first next : Term rank Γ d rank} {left right : Walls rank Γ d} :
      SameFaces rank first next → WallFaces rank left right → SameFaces rank (.box first left) (.box next right)

inductive WallFaces (rank : Ty) : {Γ : List Ty} → {d : Nat} → Walls rank Γ d → Walls rank Γ d → Prop
  | nil (Γ : List Ty) (d : Nat) : WallFaces rank (.nil : Walls rank Γ d) .nil
  | cons {guard newGuard : Dimension d} {side newSide : Term rank Γ (d+1) rank} {rest newRest : Walls rank Γ d} :
      Extent.formula guard = Extent.formula newGuard →
      SameFaces rank side newSide → WallFaces rank rest newRest →
      WallFaces rank (.cons guard side rest) (.cons newGuard newSide newRest)
end

mutual
theorem SameFaces.refl : (term : Term rank Γ d A) → SameFaces rank term term
  | .var name => .var name
  | .lam body => .lam (SameFaces.refl body)
  | .app fn arg => .app (SameFaces.refl fn) (SameFaces.refl arg)
  | .cut arg body => .cut (SameFaces.refl arg) (SameFaces.refl body)
  | .box cap walls => .box (SameFaces.refl cap) (WallFaces.refl walls)

theorem WallFaces.refl : (walls : Walls rank Γ d) → WallFaces rank walls walls
  | .nil => .nil _ _
  | .cons _ side rest => .cons rfl (SameFaces.refl side) (WallFaces.refl rest)
end

mutual
theorem SameFaces.symm : {left right : Term rank Γ d A} → SameFaces rank left right → SameFaces rank right left
  | _, _, .var name => .var name
  | _, _, .lam body => .lam (SameFaces.symm body)
  | _, _, .app fn arg => .app (SameFaces.symm fn) (SameFaces.symm arg)
  | _, _, .cut arg body => .cut (SameFaces.symm arg) (SameFaces.symm body)
  | _, _, .box cap walls => .box (SameFaces.symm cap) (WallFaces.symm walls)

theorem WallFaces.symm : {left right : Walls rank Γ d} → WallFaces rank left right → WallFaces rank right left
  | _, _, .nil _ _ => .nil _ _
  | _, _, .cons extent side rest => .cons extent.symm (SameFaces.symm side) (WallFaces.symm rest)
end

mutual
theorem SameFaces.trans : {left middle right : Term rank Γ d A} →
    SameFaces rank left middle → SameFaces rank middle right → SameFaces rank left right
  | _, _, _, .var _, .var name => .var name
  | _, _, _, .lam one, .lam next => .lam (SameFaces.trans one next)
  | _, _, _, .app oneFn oneArg, .app nextFn nextArg =>
    .app (SameFaces.trans oneFn nextFn) (SameFaces.trans oneArg nextArg)
  | _, _, _, .cut oneArg oneBody, .cut nextArg nextBody =>
    .cut (SameFaces.trans oneArg nextArg) (SameFaces.trans oneBody nextBody)
  | _, _, _, .box oneCap oneWall, .box nextCap nextWall =>
    .box (SameFaces.trans oneCap nextCap) (WallFaces.trans oneWall nextWall)

theorem WallFaces.trans : {left middle right : Walls rank Γ d} →
    WallFaces rank left middle → WallFaces rank middle right → WallFaces rank left right
  | _, _, _, .nil _ _, .nil _ _ => .nil _ _
  | _, _, _, .cons one side rest, .cons next newSide newRest =>
    .cons (one.trans next) (SameFaces.trans side newSide) (WallFaces.trans rest newRest)
end

private theorem guard_reindex {guard newGuard : Dimension d}
    (same : Extent.formula guard = Extent.formula newGuard) {first next : CubeSub d e}
    (signed : CubeEquivalent first next) :
    Extent.formula (guard.subst first) = Extent.formula (newGuard.subst next) := by
  rw [← Extent.formula_pull, ← Extent.formula_pull, same]
  apply Extent.ext_holds
  intro f sub
  exact (Extent.formula newGuard).congruent (signed.after sub)

mutual
theorem SameFaces.reindex {first next : CubeSub d e} (signed : CubeEquivalent first next) :
    {left right : Term rank Γ d A} → SameFaces rank left right →
    SameFaces rank (left.reindex first) (right.reindex next)
  | _, _, .var name => .var name
  | _, _, .lam body => .lam (SameFaces.reindex signed body)
  | _, _, .app fn arg => .app (SameFaces.reindex signed fn) (SameFaces.reindex signed arg)
  | _, _, .cut arg body => .cut (SameFaces.reindex signed arg) (SameFaces.reindex signed body)
  | _, _, .box cap walls => .box (SameFaces.reindex signed cap) (WallFaces.reindex signed walls)

theorem WallFaces.reindex {first next : CubeSub d e} (signed : CubeEquivalent first next) :
    {left right : Walls rank Γ d} → WallFaces rank left right →
    WallFaces rank (left.reindex first) (right.reindex next)
  | _, _, .nil _ _ => .nil _ _
  | _, _, .cons same side rest =>
    .cons (guard_reindex same signed) (SameFaces.reindex signed.lift side) (WallFaces.reindex signed rest)
end

mutual
theorem SameFaces.rename (names : Renaming Γ Δ) :
    {left right : Term rank Γ d A} → SameFaces rank left right →
    SameFaces rank (left.rename names) (right.rename names)
  | _, _, .var name => .var (names name)
  | _, _, .lam body => .lam (SameFaces.rename names.lift body)
  | _, _, .app fn arg => .app (SameFaces.rename names fn) (SameFaces.rename names arg)
  | _, _, .cut arg body => .cut (SameFaces.rename names arg) (SameFaces.rename names.lift body)
  | _, _, .box cap walls => .box (SameFaces.rename names cap) (WallFaces.rename names walls)

theorem WallFaces.rename (names : Renaming Γ Δ) :
    {left right : Walls rank Γ d} → WallFaces rank left right → WallFaces rank (left.rename names) (right.rename names)
  | _, _, .nil _ _ => .nil _ _
  | _, _, .cons same side rest => .cons same (SameFaces.rename names side) (WallFaces.rename names rest)
end

private def EnvFaces (first next : Environment rank Γ Δ d) : Prop :=
  ∀ {A} (name : Var Γ A), SameFaces rank (first name) (next name)

private theorem EnvFaces.lift {first next : Environment rank Γ Δ d} (related : EnvFaces first next) :
    EnvFaces (first.lift (A := A)) (next.lift (A := A)) := by
  intro T name
  cases name with
  | here => exact .var .here
  | there old => exact (related old).rename Var.there

private theorem EnvFaces.single {first next : Term rank Γ d A} (related : SameFaces rank first next) :
    EnvFaces (Environment.single first) (Environment.single next) := by
  intro T name
  cases name with
  | here => exact related
  | there old => exact .var old

mutual
theorem SameFaces.subst (first next : Environment rank Γ Δ d) (assigned : EnvFaces first next) :
    {left right : Term rank Γ d A} → SameFaces rank left right → SameFaces rank (left.subst first) (right.subst next)
  | _, _, .var name => assigned name
  | _, _, .lam body => .lam (SameFaces.subst first.lift next.lift assigned.lift body)
  | _, _, .app fn arg => .app (SameFaces.subst first next assigned fn) (SameFaces.subst first next assigned arg)
  | _, _, .cut arg body => .cut (SameFaces.subst first next assigned arg)
    (SameFaces.subst first.lift next.lift assigned.lift body)
  | _, _, .box cap walls => .box (SameFaces.subst first next assigned cap) (WallFaces.subst first next assigned walls)

theorem WallFaces.subst (first next : Environment rank Γ Δ d) (assigned : EnvFaces first next) :
    {left right : Walls rank Γ d} → WallFaces rank left right → WallFaces rank (left.subst first) (right.subst next)
  | _, _, .nil _ _ => .nil _ _
  | _, _, .cons same side rest => .cons same
    (SameFaces.subst (first.reindex CubeSub.weaken) (next.reindex CubeSub.weaken)
      (fun name => (assigned name).reindex (fun _ _ => rfl)) side)
    (WallFaces.subst first next assigned rest)
end

theorem Active.faces_transport {first next : Walls rank Γ d} {wall : Term rank Γ (d+1) rank}
    (active : Active rank first wall) (compatible : WallFaces rank first next) :
    ∃ selected, Active rank next selected ∧ SameFaces rank wall selected := by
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
guards. No change in branch order or native computation is needed. -/
theorem Step.faces_transport : {source result : Term rank Γ d A} → Step rank source result →
    ∀ {next}, SameFaces rank source next →
      ∃ after, Step rank next after ∧ SameFaces rank result after
  | _, _, .beta arg body, _, related => by
    cases related with
    | app fn arguments =>
      cases fn with
      | lam bodies =>
        exact ⟨_, .beta _ _, SameFaces.subst _ _ (EnvFaces.single arguments) bodies⟩
  | _, _, .principal arg body, _, related => by
    cases related with
    | cut arguments bodies =>
      exact ⟨_, .principal _ _, SameFaces.subst _ _ (EnvFaces.single arguments) bodies⟩
  | _, _, .lam move, _, related => by
    cases related with
    | lam bodies =>
      obtain ⟨_, step, reading⟩ := Step.faces_transport move bodies
      exact ⟨_, .lam step, .lam reading⟩
  | _, _, .fn arg move, _, related => by
    cases related with
    | app functions arguments =>
      obtain ⟨_, step, reading⟩ := Step.faces_transport move functions
      exact ⟨_, .fn _ step, .app reading arguments⟩
  | _, _, .arg fn move, _, related => by
    cases related with
    | app functions arguments =>
      obtain ⟨_, step, reading⟩ := Step.faces_transport move arguments
      exact ⟨_, .arg _ step, .app functions reading⟩
  | _, _, .cutArg body move, _, related => by
    cases related with
    | cut arguments bodies =>
      obtain ⟨_, step, reading⟩ := Step.faces_transport move arguments
      exact ⟨_, .cutArg _ step, .cut reading bodies⟩
  | _, _, .cutBody arg move, _, related => by
    cases related with
    | cut arguments bodies =>
      obtain ⟨_, step, reading⟩ := Step.faces_transport move bodies
      exact ⟨_, .cutBody _ step, .cut arguments reading⟩
  | _, _, .full cap active, _, related => by
    cases related with
    | box _ walls =>
      obtain ⟨_, active', reading⟩ := active.faces_transport walls
      exact ⟨_, .full _ active', reading.reindex (fun _ _ => rfl)⟩
  | _, _, .cap walls move, _, related => by
    cases related with
    | box caps sides =>
      obtain ⟨_, step, reading⟩ := Step.faces_transport move caps
      exact ⟨_, .cap _ step, .box reading sides⟩
  | _, _, .walls cap move, _, related => by
    cases related with
    | box caps sides =>
      obtain ⟨_, step, reading⟩ := WallStep.faces_transport move sides
      exact ⟨_, .walls _ step, .box caps reading⟩

theorem WallStep.faces_transport : {source result : Walls rank Γ d} → WallStep rank source result →
    ∀ {next}, WallFaces rank source next →
      ∃ after, WallStep rank next after ∧ WallFaces rank result after
  | _, _, .head guard tail move, _, related => by
    cases related with
    | cons extent side rest =>
      obtain ⟨_, step, reading⟩ := Step.faces_transport move side
      exact ⟨_, .head _ _ step, .cons extent reading rest⟩
  | _, _, .tail guard side move, _, related => by
    cases related with
    | cons extent current rest =>
      obtain ⟨_, step, reading⟩ := WallStep.faces_transport move rest
      exact ⟨_, .tail _ _ step, .cons extent current reading⟩
end

theorem Steps.faces_transport {source result next : Term rank Γ d A}
    (path : Steps source result) (related : SameFaces rank source next) :
    ∃ after, Steps next after ∧ SameFaces rank result after := by
  induction path generalizing next with
  | refl => exact ⟨next, .refl _, related⟩
  | more step _ rest =>
    obtain ⟨_, moved, same⟩ := step.faces_transport related
    obtain ⟨after, later, reading⟩ := rest same
    exact ⟨after, .more moved later, reading⟩

def FaceJoin (left right : Term rank Γ d A) : Prop :=
  ∃ leftEnd rightEnd, Steps left leftEnd ∧ Steps right rightEnd ∧ SameFaces rank leftEnd rightEnd

theorem Joinable.faceJoin {left right : Term rank Γ d A} (joined : Joinable left right) : FaceJoin left right := by
  obtain ⟨common, a, b⟩ := joined
  exact ⟨common, common, a, b, SameFaces.refl common⟩

theorem FaceJoin.transport {left right newLeft newRight : Term rank Γ d A} (joined : FaceJoin left right)
    (first : SameFaces rank left newLeft) (next : SameFaces rank right newRight) : FaceJoin newLeft newRight := by
  obtain ⟨_, _, fromLeft, fromRight, meet⟩ := joined
  obtain ⟨a, replayedLeft, sameLeft⟩ := fromLeft.faces_transport first
  obtain ⟨b, replayedRight, sameRight⟩ := fromRight.faces_transport next
  exact ⟨a, b, replayedLeft, replayedRight, sameLeft.symm.trans (meet.trans sameRight)⟩

theorem FaceJoin.reindex {left right : Term rank Γ d A} (joined : FaceJoin left right)
    (sub : CubeSub d e) : FaceJoin (left.reindex sub) (right.reindex sub) := by
  obtain ⟨a, b, fromLeft, fromRight, meet⟩ := joined
  exact ⟨a.reindex sub, b.reindex sub, fromLeft.reindex sub, fromRight.reindex sub,
    meet.reindex (fun _ _ => rfl)⟩

/-- Canonical chart proofs cover all generalized cubes of an overlap.
Using guard equality, rather than literal syntax, is essential when
the chart factorization uses the signed De Morgan equations. -/
theorem chart_join_iff (left right : Term rank Γ d A) (overlap : Dimension d) :
    (∀ chart ∈ FaceCharts.canonical overlap, FaceJoin (left.reindex (clampClause chart))
      (right.reindex (clampClause chart))) ↔
    ∀ {e} (sub : CubeSub d e), (Extent.formula overlap).holds sub →
      FaceJoin (left.reindex sub) (right.reindex sub) := by
  constructor
  · intro checked e sub active
    obtain ⟨chart, listed, onChart⟩ := (FaceCharts.covers_iff overlap sub).mp active
    have observed := (checked chart listed).reindex sub
    rw [Term.reindex_comp, Term.reindex_comp] at observed
    exact observed.transport ((SameFaces.refl left).reindex (FaceCharts.chart_absorbs onChart))
      ((SameFaces.refl right).reindex (FaceCharts.chart_absorbs onChart))
  · intro evaluated chart listed
    exact evaluated _ (FaceCharts.canonical_active listed)

private def canonicalGuard (guard : Dimension d) : Dimension d :=
  FaceCharts.render (FaceCharts.canonical guard)

mutual
def Term.canonicalFaces : Term rank Γ d A → Term rank Γ d A
  | .var name => .var name
  | .lam body => .lam body.canonicalFaces
  | .app fn arg => .app fn.canonicalFaces arg.canonicalFaces
  | .cut arg body => .cut arg.canonicalFaces body.canonicalFaces
  | .box cap walls => .box cap.canonicalFaces walls.canonicalFaces

def Walls.canonicalFaces : Walls rank Γ d → Walls rank Γ d
  | .nil => .nil
  | .cons guard side rest => .cons (canonicalGuard guard) side.canonicalFaces rest.canonicalFaces
end

mutual
theorem Term.same_canonicalFaces : (term : Term rank Γ d A) → SameFaces rank term term.canonicalFaces
  | .var name => .var name
  | .lam body => .lam body.same_canonicalFaces
  | .app fn arg => .app fn.same_canonicalFaces arg.same_canonicalFaces
  | .cut arg body => .cut arg.same_canonicalFaces body.same_canonicalFaces
  | .box cap walls => .box cap.same_canonicalFaces walls.same_canonicalFaces

theorem Walls.same_canonicalFaces : (walls : Walls rank Γ d) → WallFaces rank walls walls.canonicalFaces
  | .nil => .nil _ _
  | .cons guard side rest =>
    .cons (FaceCharts.render_canonical guard).symm side.same_canonicalFaces rest.same_canonicalFaces
end

mutual
theorem SameFaces.canonical_eq : {left right : Term rank Γ d A} → SameFaces rank left right →
    left.canonicalFaces = right.canonicalFaces
  | _, _, .var _ => rfl
  | _, _, .lam body => congrArg Term.lam (SameFaces.canonical_eq body)
  | _, _, .app fn arg => by simp only [Term.canonicalFaces, SameFaces.canonical_eq fn, SameFaces.canonical_eq arg]
  | _, _, .cut arg body => by simp only [Term.canonicalFaces, SameFaces.canonical_eq arg, SameFaces.canonical_eq body]
  | _, _, .box cap walls => by simp only [Term.canonicalFaces, SameFaces.canonical_eq cap, WallFaces.canonical_eq walls]

theorem WallFaces.canonical_eq : {left right : Walls rank Γ d} → WallFaces rank left right →
    left.canonicalFaces = right.canonicalFaces
  | _, _, .nil _ _ => rfl
  | _, _, .cons extent line rest => by
    simp only [Walls.canonicalFaces, canonicalGuard, (FaceCharts.canonical_eq_iff _ _).mpr extent,
      SameFaces.canonical_eq line, WallFaces.canonical_eq rest]
end

theorem Term.canonicalFaces_eq_iff (left right : Term rank Γ d A) :
    left.canonicalFaces = right.canonicalFaces ↔ SameFaces rank left right :=
  ⟨fun same => left.same_canonicalFaces.trans (same.symm ▸ right.same_canonicalFaces.symm), SameFaces.canonical_eq⟩

theorem FaceJoin.terminal_forms {left right : Term rank Γ d A} (join : FaceJoin left right) :
    ∃ first next, Steps left first ∧ Steps right next ∧ Terminal first ∧ Terminal next ∧
      SameFaces rank first next := by
  obtain ⟨a, b, fromLeft, fromRight, meet⟩ := join
  let finished := a.normalize
  obtain ⟨next, compared, reading⟩ := finished.path.faces_transport meet
  have done : Terminal next := by
    intro more step
    obtain ⟨other, replayed, _⟩ := step.faces_transport reading.symm
    exact finished.terminal other replayed
  exact ⟨finished.normal, next, fromLeft.trans finished.path, fromRight.trans compared, finished.terminal, done, reading⟩

/-- Compare terminal forms using literal equality after canonicalizing
only their guards. The complete finite search is the same source
search used for literal joinability. -/
def Term.checkFaceJoin (left right : Term rank Γ d A) : Bool :=
  (left.findFinish (fun leaf => (right.findFinish
    (fun other => other.canonicalFaces.literalEqual leaf.canonicalFaces)).isSome)).isSome

theorem Term.checkFaceJoin_iff (left right : Term rank Γ d A) :
    left.checkFaceJoin right = true ↔ FaceJoin left right := by
  let accept := fun leaf : Term rank Γ d A =>
    (right.findFinish (fun other => other.canonicalFaces.literalEqual leaf.canonicalFaces)).isSome
  constructor
  · intro accepted
    let first := (left.findFinish accept).get accepted
    have nextRead : (right.findFinish (fun other => other.canonicalFaces.literalEqual first.result.canonicalFaces)).isSome = true :=
      first.accepted
    let next := (right.findFinish (fun other => other.canonicalFaces.literalEqual first.result.canonicalFaces)).get nextRead
    have same := (next.result.canonicalFaces.literalEqual_iff _).mp next.accepted
    exact ⟨first.result, next.result, first.path, next.path, (first.result.canonicalFaces_eq_iff _).mp same.symm⟩
  · intro joined
    obtain ⟨a, b, fromLeft, fromRight, leftDone, rightDone, same⟩ := joined.terminal_forms
    apply left.findFinish_complete accept
    refine ⟨a, fromLeft, leftDone, ?_⟩
    apply right.findFinish_complete
    exact ⟨b, fromRight, rightDone, (b.canonicalFaces.literalEqual_iff _).mpr same.canonical_eq.symm⟩

def checkChartJoin (left right : Term rank Γ d A) (overlap : Dimension d) : Bool :=
  (FaceCharts.canonical overlap).all (fun chart =>
    (left.reindex (clampClause chart)).checkFaceJoin (right.reindex (clampClause chart)))

/-- An executable test at finitely many source-dimensional charts
decides the existence of endpoint joins modulo guard equations after
all signed substitutions that force the overlap. -/
theorem checkChartJoin_iff (left right : Term rank Γ d A) (overlap : Dimension d) :
    checkChartJoin left right overlap = true ↔
      ∀ {e} (sub : CubeSub d e), (Extent.formula overlap).holds sub →
        FaceJoin (left.reindex sub) (right.reindex sub) := by
  simp only [checkChartJoin, List.all_eq_true, Term.checkFaceJoin_iff]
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
        FaceJoin ((first.2.reindex sub.lift).reindex (CubeSub.close true))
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
every signed image of the original box, modulo precisely guard data. -/
theorem Walls.checked_full_peak (walls : Walls rank Γ d) (ready : walls.checkEndpointCharts = true)
    (sub : CubeSub d e) {left right : Term rank Γ (e+1) rank}
    (first : Active rank (walls.reindex sub) left) (next : Active rank (walls.reindex sub) right) :
    FaceJoin (left.reindex (CubeSub.close true)) (right.reindex (CubeSub.close true)) := by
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

end NatCubical.RankedFiniteWalls
