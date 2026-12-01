import NatBoundSubstitution
import NatBoundDeMorgan

namespace NatCubical.BoundSides

def liftEnv (env : Fin source → Expr target d) (x : Fin source) : Expr target (d+1) :=
  weaken (env x)

theorem weaken_cube_natural (sub : CubeSub d e) (term : Expr variables d) :
    substituteCube sub.lift (weaken term) = weaken (substituteCube sub term) := by
  unfold weaken
  rw [substitute_cube_afterBasic, substitute_basic_afterCube]
  rfl

theorem replaceSystem_entries (env : Fin source → Expr target d) (side : System source d) :
    (replaceSystem env side).entries =
      side.entries.map (fun branch => (branch.1, replace (liftEnv env) branch.2)) := by
  refine System.rec (motive_1 := fun _ _ => True)
    (motive_2 := fun d side => ∀ {target} (env : Fin source → Expr target d),
      (replaceSystem env side).entries =
        side.entries.map (fun branch => (branch.1, replace (liftEnv env) branch.2)))
    trivial (fun _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial)
    (fun _ _ _ _ => trivial) ?_ ?_ side env
  · intros
    rfl
  · intro _ _ _ _ _ ih _ env
    simp only [replaceSystem, System.entries, List.map_cons, ih env]
    rfl

theorem System.entries_injective {left right : System v d}
    (equal : left.entries = right.entries) : left = right := by
  refine System.rec (motive_1 := fun _ _ => True)
    (motive_2 := fun d left => ∀ right : System v d, left.entries = right.entries → left = right)
    trivial (fun _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial)
    (fun _ _ _ _ => trivial) ?_ ?_ left right equal
  · intro _ right equal
    cases right with
    | empty => rfl
    | cons => simp [System.entries] at equal
  · intro _ _ _ _ _ ih right equal
    cases right with
    | empty => simp [System.entries] at equal
    | cons _ _ next =>
      simp only [System.entries, List.cons.injEq, Prod.mk.injEq] at equal
      rcases equal with ⟨⟨face, line⟩, tails⟩
      rw [face, line, ih next tails]

/-- Dimensional action commutes with term replacement after its environment
    is reindexed. Under a side binder the weakened environment stays free
    of the new composition dimension. -/
theorem replace_substituteCube (term : Expr source d)
    (env : Fin source → Expr target d) (sub : CubeSub d e) :
    substituteCube sub (replace env term) =
      replace (fun x => substituteCube sub (env x)) (substituteCube sub term) := by
  refine Expr.rec
    (motive_1 := fun d t => ∀ {target e} (env : Fin source → Expr target d) (sub : CubeSub d e),
      substituteCube sub (replace env t) =
        replace (fun x => substituteCube sub (env x)) (substituteCube sub t))
    (motive_2 := fun d side => ∀ {target e} (env : Fin source → Expr target d) (sub : CubeSub d e),
      substituteCubeSide sub (replaceSystem env side) =
        replaceSystem (fun x => substituteCube sub (env x)) (substituteCubeSide sub side))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ term env sub
  · intros; rfl
  · intros; rfl
  · intro _ _ ih _ _ env sub
    simp only [substituteCube, replace, ih env sub]
  · intro _ _ ih _ _ env sub
    simp only [substituteCube, replace, ih env sub]
  · intro _ cap side capIH sideIH _ _ env sub
    simp only [substituteCube, replace, capIH env sub, sideIH env sub]
  · intros; rfl
  · intro _ profile line tail lineIH tailIH _ _ env sub
    apply System.entries_injective
    have tailEq := congrArg System.entries (tailIH env sub)
    simp only [replaceSystem_entries, substituteCubeSide_entries, List.map_flatMap, List.map_map,
      Function.comp_def] at tailEq ⊢
    simp only [System.entries, List.map_cons, List.flatMap_cons, tailEq]
    have envEq : (fun x => substituteCube sub.lift (liftEnv env x)) =
        liftEnv (fun x => substituteCube sub (env x)) := by
      funext x
      exact weaken_cube_natural sub (env x)
    rw [lineIH (liftEnv env) sub.lift, envEq]

/-- A mixed substitution maps outer dimensions and supplies term values
    in the actual target dimension context. -/
def mixed (sub : CubeSub d e) (env : Fin source → Expr target e) (term : Expr source d) :
    Expr target e :=
  replace env (substituteCube sub term)

/-- The new dimension is fresh for both the term and its replacement values. -/
theorem weaken_mixed (sub : CubeSub d e) (env : Fin source → Expr target e) (term : Expr source d) :
    weaken (mixed sub env term) = mixed sub.lift (liftEnv env) (weaken term) := by
  change substitute weakenNames (replace env (substituteCube sub term)) =
    replace (liftEnv env) (substituteCube sub.lift (weaken term))
  rw [replace_substitute, weaken_cube_natural]
  rfl

theorem closeAt_weaken (endpoint : Bool) (term : Expr variables d) :
    closeAt endpoint (weaken term) = term := by
  unfold closeAt weaken
  rw [substitute_compose]
  exact substitute_identity term

/-- A face of the fresh dimension over an unchanged exterior chart. -/
def endpointChart (endpoint : Bool) (profile : Profile d) : Profile (d+1) :=
  (0, endpoint) :: liftProfile profile

theorem pull_close_endpointChart (endpoint : Bool) (profile : Profile d) :
    pull (Sub.close endpoint) (endpointChart endpoint profile) = some profile := by
  change (if endpoint = endpoint then pull (Sub.close endpoint) (liftProfile profile) else none) = _
  simp only [ite_true, pull_close_liftProfile]

theorem pull_close_oppositeChart (endpoint : Bool) (profile : Profile d) :
    pull (Sub.close (!endpoint)) (endpointChart endpoint profile) = none := by
  cases endpoint <;> rfl

theorem pullCube_endpointChart (sub : CubeSub d e) (endpoint : Bool) (profile : Profile d) :
    pullCube sub.lift (endpointChart endpoint profile) =
      (pullCube sub profile).map (endpointChart endpoint) := by
  change pullCube sub.lift ([(0, endpoint)] ++ liftProfile profile) = _
  rw [pullCube_append, pullCube_liftProfile]
  have unchanged : pullCube sub.lift [(0, endpoint)] = [[(0, endpoint)]] := by
    cases endpoint <;> rfl
  rw [unchanged]
  simp [endpointChart, List.map_map, Function.comp_def]

private theorem signed_endpointChart (endpoint : Bool) (profile : Profile d) :
    signed (endpointChart endpoint profile) =
      (0, endpoint) :: (signed profile).map (fun l => (l.1 + 1, l.2)) := by
  simp only [signed, endpointChart, liftProfile, List.map_cons, List.map_map, Function.comp_def]
  rfl

theorem endpointChart_consistent (endpoint : Bool) (profile : Profile d) :
    CCHMGeometry.Consistent (signed (endpointChart endpoint profile)) ↔
      CCHMGeometry.Consistent (signed profile) := by
  rw [signed_endpointChart]
  constructor
  · intro valid literal member oppositeMember
    exact valid (literal.1 + 1, literal.2)
      (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨literal, member, rfl⟩))
      (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, oppositeMember, rfl⟩))
  · intro valid literal member oppositeMember
    rcases List.mem_cons.mp member with rfl | inTail
    · rcases List.mem_cons.mp oppositeMember with atZero | inTail
      · cases endpoint <;> simp [CCHMGeometry.opposite] at atZero
      · obtain ⟨original, _, equal⟩ := List.mem_map.mp inTail
        exact Nat.succ_ne_zero _ (congrArg Prod.fst equal)
    · obtain ⟨original, inProfile, rfl⟩ := List.mem_map.mp inTail
      rcases List.mem_cons.mp oppositeMember with atZero | inTail
      · exact Nat.succ_ne_zero _ (congrArg Prod.fst atZero)
      · obtain ⟨other, member, equal⟩ := List.mem_map.mp inTail
        have same : other = CCHMGeometry.opposite original := by
          apply Prod.ext
          · have values := congrArg Prod.fst equal
            change other.1 + 1 = original.1 + 1 at values
            exact Nat.add_right_cancel values
          · have flags := congrArg Prod.snd equal
            exact flags
        exact valid _ inProfile (same ▸ member)

theorem endpointCharts_disjoint (left right : Profile d) :
    ¬CCHMGeometry.Consistent (signed (endpointChart false left ++ endpointChart true right)) := by
  intro consistent
  have containsFalse : (0, false) ∈ signed (endpointChart false left ++ endpointChart true right) := by
    simp [signed, endpointChart, List.map_append]
  have containsTrue : (0, true) ∈ signed (endpointChart false left ++ endpointChart true right) := by
    simp [signed, endpointChart, List.map_append]
  exact consistent _ containsFalse containsTrue

def mixedSide (sub : CubeSub d e) (env : Fin source → Expr target e) (side : System source d) :
    System target e :=
  replaceSystem env (substituteCubeSide sub side)

theorem mixedSide_entries (sub : CubeSub d e) (env : Fin source → Expr target e)
    (side : System source d) :
    (mixedSide sub env side).entries =
      side.entries.flatMap (fun branch => (pullCube sub branch.1).map
        (fun profile => (profile, mixed sub.lift (liftEnv env) branch.2))) := by
  simp only [mixedSide, replaceSystem_entries, substituteCubeSide_entries, List.map_flatMap,
    List.map_map, Function.comp_def, mixed]

theorem mixedSide_origin {sub : CubeSub d e} {env : Fin source → Expr target e}
    {side : System source d} {branch : Profile e × Expr target (e+1)}
    (member : branch ∈ (mixedSide sub env side).entries) :
    ∃ old ∈ side.entries, branch.1 ∈ pullCube sub old.1 ∧
      mixed sub.lift (liftEnv env) old.2 = branch.2 := by
  rw [mixedSide_entries, List.mem_flatMap] at member
  obtain ⟨old, inSide, member⟩ := member
  obtain ⟨clause, inPull, rfl⟩ := List.mem_map.mp member
  exact ⟨old, inSide, inPull, rfl⟩

theorem mixedSide_branch (sub : CubeSub d e) (env : Fin source → Expr target e)
    {side : System source d} {old : Profile d × Expr source (d+1)}
    (member : old ∈ side.entries) {clause : Profile e} (inPull : clause ∈ pullCube sub old.1) :
    (clause, mixed sub.lift (liftEnv env) old.2) ∈ (mixedSide sub env side).entries := by
  rw [mixedSide_entries]
  exact List.mem_flatMap.mpr ⟨old, member, List.mem_map.mpr ⟨clause, inPull, rfl⟩⟩

theorem closeAt_mixed (endpoint : Bool) (sub : CubeSub d e) (env : Fin source → Expr target e)
    (line : Expr source (d+1)) :
    closeAt endpoint (mixed sub.lift (liftEnv env) line) = mixed sub env (closeAt endpoint line) := by
  change closeAt endpoint (replace (fun x => weaken (env x)) (substituteCube sub.lift line)) =
    replace env (substituteCube sub (closeAt endpoint line))
  rw [closeAt_replace, closeAt_cube]

theorem replaceSystem_successors (env : Fin source → Expr target d) (side : System source d) :
    replaceSystem env (side.mapLines Expr.succ) =
      (replaceSystem env side).mapLines Expr.succ := by
  apply System.entries_injective
  simp only [replaceSystem_entries, System.map_entries, List.map_map, Function.comp_def, replace]

theorem mixedSide_successors (sub : CubeSub d e) (env : Fin source → Expr target e)
    (side : System source d) :
    mixedSide sub env (side.mapLines Expr.succ) = (mixedSide sub env side).mapLines Expr.succ := by
  simp only [mixedSide, substituteCubeSide_successors, replaceSystem_successors]

/-- Transport a typed source equation under a mixed substitution at every
    chart where its reindexed face holds. The environment is chosen in the
    target context, including when an equation ends in a basic dimensional
    substitution whose source context differs from its target. -/
theorem Eqn.mixedSubstitution {a b : Expr source d} {profile : Profile d}
    (eq : Eqn profile a b) (sub : CubeSub d e) (env : Fin source → Expr target e)
    (envTyped : ∀ x, Typed (env x)) {chart : Profile e}
    (forced : ∃ p ∈ pullCube sub profile, Covers chart p) :
    Eqn chart (mixed sub env a) (mixed sub env b) := by
  refine Eqn.rec
    (motive_1 := fun {d} term _ => ∀ {target e} (sub : CubeSub d e)
      (env : Fin source → Expr target e),
      (∀ x, Typed (env x)) → Typed (mixed sub env term))
    (motive_2 := fun {d} profile a b _ => ∀ {target e} (sub : CubeSub d e)
      (env : Fin source → Expr target e), (∀ x, Typed (env x)) → ∀ {chart : Profile e},
      (∃ p ∈ pullCube sub profile, Covers chart p) → Eqn chart (mixed sub env a) (mixed sub env b))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ eq sub env envTyped forced
  · intros
    exact .zero
  · intro _ name _ _ _ _ envTyped
    exact envTyped name
  · intro _ _ _ ih _ _ next env envTyped
    exact .succ (ih next env envTyped)
  · intro _ _ _ ih _ _ next env envTyped
    exact .pred (ih next env envTyped)
  · intro _ cap side _ _ _ _ _ _ capIH lineIH lowerIH upperIH lowerEq overlapEq _ _ next env envTyped
    change Typed (.box (mixed next env cap) (mixedSide next env side))
    have weakened : ∀ x, Typed (liftEnv env x) :=
      fun x => (envTyped x).substitute weakenNames
    refine .box (capIH next env envTyped) ?_ ?_ ?_ ?_ ?_
    · intro branch member
      obtain ⟨original, inSide, _, lineEq⟩ := mixedSide_origin member
      rw [← lineEq]
      exact lineIH original inSide next.lift (liftEnv env) weakened
    · intro branch member
      obtain ⟨original, inSide, _, lineEq⟩ := mixedSide_origin member
      rw [← lineEq, closeAt_mixed]
      exact lowerIH original inSide next env envTyped
    · intro branch member
      obtain ⟨original, inSide, _, lineEq⟩ := mixedSide_origin member
      rw [← lineEq, closeAt_mixed]
      exact upperIH original inSide next env envTyped
    · intro branch member
      obtain ⟨original, inSide, hit, lineEq⟩ := mixedSide_origin member
      rw [← lineEq, closeAt_mixed]
      exact lowerEq original inSide next env envTyped ⟨branch.1, hit, fun _ h => h⟩
    · intro left hl right hr
      obtain ⟨oldL, inLeft, pulledL, lineEqL⟩ := mixedSide_origin hl
      obtain ⟨oldR, inRight, pulledR, lineEqR⟩ := mixedSide_origin hr
      rw [← lineEqL, ← lineEqR]
      exact overlapEq oldL inLeft oldR inRight next.lift (liftEnv env) weakened
        ⟨_, pullCube_overlap next pulledL pulledR, fun _ h => h⟩
  · intro _ _ _ _ ih _ _ next env envTyped _ _
    exact .refl (ih next env envTyped)
  · intro _ _ _ _ _ ih _ _ next env envTyped _ held
    exact .symm (ih next env envTyped held)
  · intro _ _ _ _ _ _ _ leftIH rightIH _ _ next env envTyped _ held
    exact .trans (leftIH next env envTyped held) (rightIH next env envTyped held)
  · intro _ _ _ _ _ included _ ih _ _ next env envTyped _ held
    exact ih next env envTyped (pullCube_restrict next included held)
  · intro _ _ _ _ invalid _ _ leftIH rightIH _ _ next env envTyped _ held
    exact .empty (pullCube_inconsistent next invalid held) (leftIH next env envTyped)
      (rightIH next env envTyped)
  · intro _ _ _ _ _ ih _ _ next env envTyped _ held
    exact .succ (ih next env envTyped held)
  · intro _ _ _ _ _ ih _ _ next env envTyped _ held
    exact .pred (ih next env envTyped held)
  · intros
    exact .predZero
  · intro _ _ _ _ ih _ _ next env envTyped _ _
    exact .predSucc (ih next env envTyped)
  · intro _ _ _ _ _ _ _ _ leftIH rightIH capIH _ _ next env envTyped _ held
    exact .boxCap (leftIH next env envTyped) (rightIH next env envTyped) (capIH next env envTyped held)
  · intro _ cap side branch source _ member included ih _ _ next env envTyped chart held
    obtain ⟨clause, inPull, covers⟩ := pullCube_restrict next included held
    have full := Eqn.full (profile := chart) (ih next env envTyped)
      (mixedSide_branch next env member inPull) covers
    rw [closeAt_mixed] at full
    exact full
  · intro _ _ _ _ zeroLines ih _ _ next env envTyped _ _
    apply Eqn.zero (ih next env envTyped)
    intro branch member
    obtain ⟨original, inSide, _, lineEq⟩ := mixedSide_origin member
    rw [← lineEq, zeroLines original inSide]
    rfl
  · intro _ cap side profile _ _ leftIH rightIH _ _ next env envTyped targetChart _
    have left := leftIH next env envTyped
    change Typed (.box (.succ (mixed next env cap)) (mixedSide next env (side.mapLines Expr.succ)))
      at left
    change Eqn targetChart
      (.box (.succ (mixed next env cap)) (mixedSide next env (side.mapLines Expr.succ)))
      (.succ (.box (mixed next env cap) (mixedSide next env side)))
    rw [mixedSide_successors] at left ⊢
    exact .successor left (rightIH next env envTyped)
  · intro _ _ _ a b restricted previous _ hit _ _ eqIH _ _ _ _ next env envTyped _ held
    unfold mixed
    rw [substitute_cube_afterBasic a, substitute_cube_afterBasic b]
    apply eqIH ((CubeSub.fromBasic previous).thenDo next) env envTyped
    simpa only [← pullCube_after_basic, hit, Option.toList_some, List.flatMap_cons,
      List.flatMap_nil, List.append_nil] using held
  · intro _ _ _ _ _ _ _ _ _ forward backward _ _ leftIH rightIH capIH forwardIH backwardIH _ _ next env envTyped _ held
    have weakened : ∀ x, Typed (liftEnv env x) :=
      fun x => (envTyped x).substitute weakenNames
    refine Eqn.boxScopedRows_of_matches (leftIH next env envTyped) (rightIH next env envTyped)
      (capIH next env envTyped held) ?_ ?_
    · intro target member valid
      obtain ⟨old, inOld, hit, lineEq⟩ := mixedSide_origin member
      have heldOnRow := pullCube_append_coverage next held hit
      have oldValid := pullCube_coverage_consistent_origin next heldOnRow valid
      let other := forward old inOld oldValid
      obtain ⟨face, inPull, covered⟩ := pullCube_restrict next other.covers heldOnRow
      refine ⟨⟨face, mixed next.lift (liftEnv env) other.line,
        mixedSide_branch next env other.member inPull, covered⟩, ?_⟩
      rw [← lineEq]
      exact forwardIH old inOld oldValid next.lift (liftEnv env) weakened
        (pullCube_lift_coverage next heldOnRow)
    · intro target member valid
      obtain ⟨old, inOld, hit, lineEq⟩ := mixedSide_origin member
      have heldOnRow := pullCube_append_coverage next held hit
      have oldValid := pullCube_coverage_consistent_origin next heldOnRow valid
      let other := backward old inOld oldValid
      obtain ⟨face, inPull, covered⟩ := pullCube_restrict next other.covers heldOnRow
      refine ⟨⟨face, mixed next.lift (liftEnv env) other.line,
        mixedSide_branch next env other.member inPull, covered⟩, ?_⟩
      rw [← lineEq]
      exact backwardIH old inOld oldValid next.lift (liftEnv env) weakened
        (pullCube_lift_coverage next heldOnRow)

theorem Typed.mixedSubstitution {term : Expr source d} (typed : Typed term)
    (sub : CubeSub d e) (env : Fin source → Expr target e) (envTyped : ∀ x, Typed (env x)) :
    Typed (mixed sub env term) := by
  have forced : ∃ p ∈ pullCube sub [], Covers ([] : Profile e) p :=
    ⟨[], List.mem_cons_self, covers_empty []⟩
  exact ((Eqn.refl (profile := []) typed).mixedSubstitution sub env envTyped forced).typed.1

private theorem pull_weakenNames (profile : Profile d) :
    pull weakenNames profile = some (liftProfile profile) := by
  induction profile with
  | nil => rfl
  | cons literal rest ih =>
    rcases literal with ⟨name, endpoint⟩
    simp only [pull, weakenNames, ih, Option.map_some, liftProfile, List.map_cons]

/-- A source equation is independent of the fresh dimension. It remains
    valid on any chart covering the lifted original chart. -/
theorem Eqn.weakenFresh {left right : Expr v d} {profile : Profile d} (eq : Eqn profile left right)
    {chart : Profile (d+1)} (covered : Covers chart (liftProfile profile)) :
    Eqn chart (weaken left) (weaken right) := by
  have lifted : Eqn (liftProfile profile) (weaken left) (weaken right) :=
    .substitution weakenNames eq (pull_weakenNames profile)
      (eq.typed.left.substitute weakenNames) (eq.typed.right.substitute weakenNames)
  exact lifted.restrict covered

theorem Eqn.weaken_mixed {left right : Expr source d} {profile : Profile d}
    (eq : Eqn profile left right) (sub : CubeSub d e) (env : Fin source → Expr target e)
    (envTyped : ∀ x, Typed (env x)) {chart : Profile (e+1)}
    (forced : ∃ p ∈ pullCube sub profile, Covers chart (liftProfile p)) :
    Eqn chart (weaken (mixed sub env left)) (weaken (mixed sub env right)) := by
  have lifted := eq.weakenFresh (chart := liftProfile profile) (fun _ h => h)
  have held : ∃ p ∈ pullCube sub.lift (liftProfile profile), Covers chart p := by
    obtain ⟨pulled, member, covered⟩ := forced
    rw [pullCube_liftProfile]
    exact ⟨liftProfile pulled, List.mem_map.mpr ⟨pulled, member, rfl⟩, covered⟩
  simpa only [← BoundSides.weaken_mixed] using lifted.mixedSubstitution sub.lift (liftEnv env)
    (fun x => (envTyped x).substitute weakenNames) held

theorem Eqn.closeAt_endpointChart {left right : Expr v (d+1)} {profile : Profile d}
    {endpoint : Bool} (eq : Eqn (endpointChart endpoint profile) left right) :
    Eqn profile (BoundSides.closeAt endpoint left) (BoundSides.closeAt endpoint right) :=
  .substitution (Sub.close endpoint) eq (pull_close_endpointChart endpoint profile)
    (eq.typed.left.substitute _) (eq.typed.right.substitute _)

/-- Transport an equation of moving lines known only at a specified new
    endpoint, then close that endpoint in the reindexed exterior chart. -/
theorem Eqn.mixedSubstitution_atEndpoint {left right : Expr source (d+1)} {profile : Profile d}
    {endpoint : Bool} (eq : Eqn (endpointChart endpoint profile) left right)
    (sub : CubeSub d e) (env : Fin source → Expr target e) (envTyped : ∀ x, Typed (env x))
    {chart : Profile e} (forced : ∃ p ∈ pullCube sub profile, Covers chart p) :
    Eqn chart (mixed sub env (BoundSides.closeAt endpoint left))
      (mixed sub env (BoundSides.closeAt endpoint right)) := by
  have held : ∃ p ∈ pullCube sub.lift (endpointChart endpoint profile),
      Covers (endpointChart endpoint chart) p := by
    obtain ⟨pulled, member, covered⟩ := forced
    rw [pullCube_endpointChart]
    refine ⟨endpointChart endpoint pulled, List.mem_map.mpr ⟨pulled, member, rfl⟩, ?_⟩
    intro literal included
    rcases List.mem_cons.mp included with rfl | onExterior
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (covered.lift literal onExterior)
  have moved := eq.mixedSubstitution sub.lift (liftEnv env)
    (fun x => (envTyped x).substitute weakenNames) held
  simpa only [closeAt_mixed] using moved.closeAt_endpointChart

private theorem mixed_identityCube (env : Fin source → Expr target d) (term : Expr source d) :
    mixed (CubeSub.fromBasic Image.name) env term = replace env term := by
  simp only [mixed, substituteCube_fromBasic, substitute_identity]

private theorem pullCube_identity_profile (profile : Profile d) :
    pullCube (CubeSub.fromBasic Image.name) profile = [profile] := by
  have survives : pull Image.name profile = some profile := by
    induction profile with
    | nil => rfl
    | cons h t ih => rcases h with ⟨name, endpoint⟩; simp only [pull, ih, Option.map_some]
  rw [pullCube_basic, survives]
  rfl

theorem Typed.replaceTerms {term : Expr source d} (typed : Typed term)
    (env : Fin source → Expr target d) (envTyped : ∀ x, Typed (env x)) :
    Typed (replace env term) := by
  simpa only [mixed_identityCube] using typed.mixedSubstitution (CubeSub.fromBasic Image.name)
    env envTyped

theorem Eqn.replaceTerms {a b : Expr source d} {profile : Profile d} (eq : Eqn profile a b)
    (env : Fin source → Expr target d) (envTyped : ∀ x, Typed (env x)) :
    Eqn profile (replace env a) (replace env b) := by
  have forces : ∃ p ∈ pullCube (CubeSub.fromBasic Image.name) profile, Covers profile p := by
    rw [pullCube_identity_profile]
    exact ⟨profile, List.mem_cons_self, fun _ h => h⟩
  simpa only [mixed_identityCube] using eq.mixedSubstitution (CubeSub.fromBasic Image.name)
    env envTyped forces

/-- Sequential mixed substitution and its composite agree by a source
    equation. Only the cube component can reorder a DNF side table. -/
theorem mixed_compose_eqn {term : Expr source d} (typed : Typed term)
    (first : CubeSub d e) (env : Fin source → Expr intermediate e) (envTyped : ∀ x, Typed (env x))
    (next : CubeSub e f) (nextEnv : Fin intermediate → Expr target f)
    (nextTyped : ∀ x, Typed (nextEnv x)) (profile : Profile f) :
    Eqn profile (mixed next nextEnv (mixed first env term))
      (mixed (first.thenDo next) (fun x => mixed next nextEnv (env x)) term) := by
  unfold mixed
  rw [replace_substituteCube, replace_compose]
  exact (substituteCube_compose_eqn term typed first next profile).replaceTerms
    (fun x => mixed next nextEnv (env x))
    (fun x => (envTyped x).mixedSubstitution next nextEnv nextTyped)

theorem mixed_evaluate_eqn {term : Expr source d} (typed : Typed term)
    (sub : CubeSub d e) (env : Fin source → Expr target e) (envTyped : ∀ x, Typed (env x))
    (profile : Profile e) :
    Eqn profile (mixed sub env (evaluate term)) (evaluate (mixed sub env term)) :=
  ((evaluate_sound term typed []).mixedSubstitution sub env envTyped
      (chart := profile) ⟨[], List.mem_cons_self, covers_empty profile⟩).symm.trans
    (evaluate_sound _ (typed.mixedSubstitution sub env envTyped) profile)

private theorem liftEnv_eqn {left right : Fin source → Expr target d} {profile row : Profile d}
    (eq : ∀ x, Eqn profile (left x) (right x)) (x : Fin source) :
    Eqn (liftProfile (profile ++ row)) (liftEnv left x) (liftEnv right x) :=
  (eq x).weakenFresh (covers_append_left profile row).lift

/-- Pointwise agreement on a chart suffices for ordinary substitution on that
    chart. Inside a box the line is compared on the lifted intersection with
    its row, while the two substituted boxes keep independent typing proofs. -/
theorem replaceEnv_chart_eqn (term : Expr source d) (typed : Typed term)
    (left right : Fin source → Expr target d) (profile : Profile d)
    (envEq : ∀ x, Eqn profile (left x) (right x)) :
    Eqn profile (replace left term) (replace right term) := by
  refine Expr.rec
    (motive_1 := fun d t => ∀ {target} (left right : Fin source → Expr target d)
      (profile : Profile d), (∀ x, Eqn profile (left x) (right x)) → Typed t →
      Eqn profile (replace left t) (replace right t))
    (motive_2 := fun d side => ∀ branch ∈ side.entries,
      ∀ {target} (left right : Fin source → Expr target (d+1)) (profile : Profile (d+1)),
        (∀ x, Eqn profile (left x) (right x)) → Typed branch.2 →
        Eqn profile (replace left branch.2) (replace right branch.2))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ term left right profile envEq typed
  · intros
    exact .refl .zero
  · intro _ name _ _ _ _ envEq _
    exact envEq name
  · intro _ _ ih _ left right profile envEq typed
    exact .succ (ih left right profile envEq typed.unSucc)
  · intro _ _ ih _ left right profile envEq typed
    cases typed with
    | pred t => exact .pred (ih left right profile envEq t)
  · intro _ cap side capIH sideIH _ left right profile envEq typed
    have linesTyped (branch : _ × _) (member : branch ∈ side.entries) : Typed branch.2 := by
      cases typed with
      | box _ lines _ _ _ _ => exact lines branch member
    have leftTyped : Typed (.box (replace left cap) (replaceSystem left side)) :=
      typed.replaceTerms left (fun x => (envEq x).typed.left)
    have rightTyped : Typed (.box (replace right cap) (replaceSystem right side)) :=
      typed.replaceTerms right (fun x => (envEq x).typed.right)
    refine Eqn.boxScopedRows_of_matches leftTyped rightTyped (capIH left right profile envEq typed.cap) ?_ ?_
    · intro branch member _
      rw [replaceSystem_entries] at member
      obtain ⟨origin, originalMember, rfl⟩ := List.mem_map.mp member
      refine ⟨⟨origin.1, replace (liftEnv right) origin.2, ?_, covers_append_right profile origin.1⟩, ?_⟩
      · rw [replaceSystem_entries]
        exact List.mem_map.mpr ⟨origin, originalMember, rfl⟩
      · exact sideIH origin originalMember (liftEnv left) (liftEnv right) _
          (liftEnv_eqn envEq) (linesTyped origin originalMember)
    · intro branch member _
      rw [replaceSystem_entries] at member
      obtain ⟨origin, originalMember, rfl⟩ := List.mem_map.mp member
      refine ⟨⟨origin.1, replace (liftEnv left) origin.2, ?_, covers_append_right profile origin.1⟩, ?_⟩
      · rw [replaceSystem_entries]
        exact List.mem_map.mpr ⟨origin, originalMember, rfl⟩
      · exact sideIH origin originalMember (liftEnv left) (liftEnv right) _
          (liftEnv_eqn envEq) (linesTyped origin originalMember)
  · intro _ _ impossible
    cases impossible
  · intro _ _ _ _ lineIH tailIH branch member
    rcases List.mem_cons.mp member with h | h
    · subst branch
      exact lineIH
    · exact tailIH branch h

theorem replaceEnv_eqn (term : Expr source d) (typed : Typed term)
    (left right : Fin source → Expr target d) (envEq : ∀ x, Eqn [] (left x) (right x))
    (profile : Profile d) : Eqn profile (replace left term) (replace right term) :=
  replaceEnv_chart_eqn term typed left right profile (fun x => (envEq x).restrict (covers_empty profile))

theorem mixedEnv_eqn {term : Expr source d} (typed : Typed term) (sub : CubeSub d e)
    (left right : Fin source → Expr target e)
    (envEq : ∀ x, Eqn [] (left x) (right x)) (profile : Profile e) :
    Eqn profile (mixed sub left term) (mixed sub right term) :=
  replaceEnv_eqn _ (typed.substituteCube sub) left right envEq profile

/-- Both the intermediate term and the composite environment can be
    evaluated eagerly in hereditary mixed substitution. -/
theorem hereditaryMixed_compose_eqn {term : Expr source d} (typed : Typed term)
    (first : CubeSub d e) (env : Fin source → Expr intermediate e) (envTyped : ∀ x, Typed (env x))
    (next : CubeSub e f) (nextEnv : Fin intermediate → Expr target f)
    (nextTyped : ∀ x, Typed (nextEnv x)) (profile : Profile f) :
    Eqn profile (evaluate (mixed next nextEnv (evaluate (mixed first env term))))
      (evaluate (mixed (first.thenDo next) (fun x => evaluate (mixed next nextEnv (env x))) term)) := by
  have intermediate := typed.mixedSubstitution first env envTyped
  have inner := evaluate_sound _ intermediate []
  have moved := inner.mixedSubstitution next nextEnv nextTyped
    (chart := profile) ⟨[], List.mem_cons_self, covers_empty profile⟩
  have leftEvaluation := evaluate_sound _ moved.typed.right profile
  have comp := mixed_compose_eqn typed first env envTyped next nextEnv nextTyped profile
  have changed := mixedEnv_eqn typed (first.thenDo next) (fun x => mixed next nextEnv (env x))
    (fun x => evaluate (mixed next nextEnv (env x)))
    (fun x => evaluate_sound _ ((envTyped x).mixedSubstitution next nextEnv nextTyped) []) profile
  exact leftEvaluation.symm.trans
    (moved.symm.trans (comp.trans (changed.trans (evaluate_sound _ changed.typed.right profile))))

section Examples

private def outerGuard (name : Fin d) : Expr 1 d :=
  .box (.var 0) (.cons [(name, true)] (.var 0) .empty)

private theorem outerGuard_typed (name : Fin d) : Typed (outerGuard name) :=
  Typed.singletonBox [(name, true)] (.var 0) (.var 0) (.var 0) (.var 0) (.refl (.var 0))

-- The replacement refers to the old outer name 0. Inside the new side
-- line it must refer to name 1 while the composition name stays 0.
example :
    replace (fun (_ : Fin 1) => outerGuard (0 : Fin 1))
        (.box (.var 0) (.cons [] (.var 0) .empty) : Expr 1 1) =
      .box (outerGuard 0) (.cons [] (outerGuard (1 : Fin 2)) .empty) := by
  rfl

private def splitOuter : CubeSub 1 3 := fun _ =>
  .join (.meet (.literal 0 true) (.literal 1 true)) (.literal 2 true)

private def replaceValue (_ : Fin 1) : Expr 1 3 := .succ (.var 0)

-- One of the two pulled clauses is selected by the third dimension. Both
-- the actual cap and the value in that whole side line are replaced.
example : Eqn [(2, true)] (mixed splitOuter replaceValue (outerGuard 0)) (.succ (.var 0)) := by
  have typed := (outerGuard_typed (0 : Fin 1)).mixedSubstitution splitOuter replaceValue
    (fun _ => .succ (.var 0))
  change Typed (.box (.succ (.var 0)) (.cons [(0, true), (1, true)] (.succ (.var 0))
    (.cons [(2, true)] (.succ (.var 0)) .empty))) at typed
  apply Eqn.full (branch := ([(2, true)], .succ (.var 0))) typed
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · intro literal member
    exact member

private def guardedValue (_ : Fin 1) : Expr 1 3 :=
  outerGuard 1

private theorem guardedValue_typed : ∀ x, Typed (guardedValue x) :=
  fun _ => outerGuard_typed 1

private theorem splitThirdForces :
    ∃ p ∈ pullCube splitOuter [(0, true)], Covers [(2, true)] p :=
  ⟨[(2, true)], by decide, fun _ h => h⟩

-- The outer faces move from names 0,1 and 2 to 1,2 and 3. The
-- replacement is itself a guarded box, including under the side binder.
example : mixed splitOuter.lift (liftEnv guardedValue) (weaken (outerGuard (0 : Fin 1))) =
    .box (weaken (guardedValue 0))
      (.cons [(1, true), (2, true)] (weaken (weaken (guardedValue 0)))
        (.cons [(3, true)] (weaken (weaken (guardedValue 0))) .empty)) := by
  rfl

example (endpoint : Bool) :
    closeAt endpoint (mixed splitOuter.lift (liftEnv guardedValue) (weaken (outerGuard (0 : Fin 1)))) =
      mixed splitOuter guardedValue (outerGuard 0) := by
  rw [← weaken_mixed, closeAt_weaken]

private def noSide (d : Nat) : Expr 1 d :=
  .box (.var 0) .empty

private theorem noSide_typed (d : Nat) : Typed (noSide d) := by
  refine .box (.var 0) ?_ ?_ ?_ ?_ ?_
  all_goals intro _ member; cases member

-- In this line, name 0 is the actual independent dimension. Its guard is
-- absent on the lower face and full on the upper face.
private theorem movingLower :
    Eqn (endpointChart false [(0, true)]) (outerGuard (0 : Fin 2)) (noSide 2) := by
  refine Eqn.boxScopedRows_of_matches (outerGuard_typed 0) (noSide_typed 2) (.refl (.var 0)) ?_ ?_
  · intro row member valid
    simp only [System.entries, List.mem_singleton] at member
    subst row
    exact (valid (0, false) (by decide) (by decide)).elim
  · intro row member
    cases member

private theorem movingUpper :
    Eqn (endpointChart true [(0, true)]) (outerGuard (0 : Fin 2)) (.var 0) := by
  change Eqn (endpointChart true ([(0, true)] : Profile 1)) (outerGuard (0 : Fin 2))
    (closeAt true (.var 0 : Expr 1 3))
  refine Eqn.full (branch := ([(0, true)], .var 0)) (outerGuard_typed 0) List.mem_cons_self ?_
  intro literal member
  obtain rfl := List.mem_singleton.mp member
  exact List.mem_cons_self

example : Eqn [(2, true)] (closeAt false (mixed splitOuter.lift (liftEnv guardedValue)
    (outerGuard (0 : Fin 2)))) (.box (guardedValue 0) .empty) := by
  rw [closeAt_mixed]
  exact movingLower.mixedSubstitution_atEndpoint splitOuter guardedValue guardedValue_typed splitThirdForces

example : Eqn [(2, true)] (closeAt true (mixed splitOuter.lift (liftEnv guardedValue)
    (outerGuard (0 : Fin 2)))) (guardedValue 0) := by
  rw [closeAt_mixed]
  exact movingUpper.mixedSubstitution_atEndpoint splitOuter guardedValue guardedValue_typed splitThirdForces

end Examples

end NatCubical.BoundSides
