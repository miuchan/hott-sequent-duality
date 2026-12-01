import CubicalRankedFiniteWallPeaks

namespace NatCubical.RankedFiniteWalls

open BoundSides (CubeSub Dimension)
open SimpleFunctions (Ty Var)
open NatCubical.Glue.Sections

variable {rank : Ty}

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

-- The keys retain the syntax of guards. Equivalent De Morgan formulas
-- may still differ in this *raw* decision test.
private inductive RankKey
  | nat
  | arrow (domain codomain : RankKey)
deriving DecidableEq

private def rankKey : Ty → RankKey
  | .nat => .nat
  | .arrow a b => .arrow (rankKey a) (rankKey b)

private def RankKey.read : RankKey → Ty
  | .nat => .nat
  | .arrow a b => .arrow a.read b.read

private theorem read_rankKey : ∀ rank : Ty, (rankKey rank).read = rank
  | .nat => rfl
  | .arrow a b => by simp only [rankKey, RankKey.read, read_rankKey a, read_rankKey b]

local instance : DecidableEq Ty :=
  fun left right => decidable_of_iff (rankKey left = rankKey right)
    ⟨fun same => (read_rankKey left).symm.trans ((congrArg RankKey.read same).trans (read_rankKey right)),
      congrArg rankKey⟩

private inductive GuardKey
  | bottom
  | top
  | literal (name : Nat) (positive : Bool)
  | meet (left right : GuardKey)
  | join (left right : GuardKey)
deriving DecidableEq

private def guardKey : Dimension d → GuardKey
  | .bottom => .bottom
  | .top => .top
  | .literal name sign => .literal name.val sign
  | .meet left right => .meet (guardKey left) (guardKey right)
  | .join left right => .join (guardKey left) (guardKey right)

private def GuardKey.read (d : Nat) : GuardKey → Option (Dimension d)
  | .bottom => some .bottom
  | .top => some .top
  | .literal name sign => if inScope : name < d then some (.literal ⟨name, inScope⟩ sign) else none
  | .meet left right => do return .meet (← left.read d) (← right.read d)
  | .join left right => do return .join (← left.read d) (← right.read d)

private theorem read_guardKey : ∀ guard : Dimension d, (guardKey guard).read d = some guard
  | .bottom => rfl
  | .top => rfl
  | .literal name sign => by rw [guardKey, GuardKey.read, dite_eq_left name.isLt]
  | .meet left right => by simp [guardKey, GuardKey.read, read_guardKey left, read_guardKey right]
  | .join left right => by simp [guardKey, GuardKey.read, read_guardKey left, read_guardKey right]

private def varIndex : Var Γ A → Nat
  | .here => 0
  | .there prior => varIndex prior + 1

private def readVar (A : Ty) : (Γ : List Ty) → Nat → Option (Var Γ A)
  | [], _ => none
  | binder :: _rest, 0 => if same : binder = A then some (same ▸ Var.here) else none
  | _ :: rest, n+1 => (readVar A rest n).map Var.there

private theorem read_varIndex (name : Var Γ A) : readVar A Γ (varIndex name) = some name := by
  induction name with
  | here => simp [varIndex, readVar]
  | there prior ih => simp [varIndex, readVar, ih]

private inductive Key
  | var (name : Nat)
  | lam (body : Key)
  | app (input : RankKey) (fn arg : Key)
  | cut (input : RankKey) (arg body : Key)
  | box (cap walls : Key)
  | emptyWalls
  | wall (guard : GuardKey) (side rest : Key)
deriving DecidableEq

mutual
private def Term.key : Term rank Γ d A → Key
  | .var name => .var (varIndex name)
  | .lam body => .lam body.key
  | .app (A := A) fn arg => .app (rankKey A) fn.key arg.key
  | .cut (A := A) arg body => .cut (rankKey A) arg.key body.key
  | .box cap walls => .box cap.key walls.key

private def Walls.key : Walls rank Γ d → Key
  | .nil => .emptyWalls
  | .cons guard side rest => .wall (guardKey guard) side.key rest.key
end

mutual
private def Key.term (rank : Ty) (Γ : List Ty) (d : Nat) (A : Ty) : Key → Option (Term rank Γ d A)
  | .var name => (readVar A Γ name).map Term.var
  | .lam body =>
    match A with
    | .nat => none
    | .arrow binder result => (body.term rank (binder :: Γ) d result).map Term.lam
  | .app input fn arg => do
    return .app (← fn.term rank Γ d (.arrow input.read A)) (← arg.term rank Γ d input.read)
  | .cut input arg body => do
    return .cut (← arg.term rank Γ d input.read) (← body.term rank (input.read :: Γ) d A)
  | .box cap walls =>
    if same : rank = A then
      do
        let cap ← cap.term rank Γ d rank
        let sides ← walls.walls rank Γ d
        return same ▸ Term.box cap sides
    else
      none
  | .emptyWalls | .wall _ _ _ => none

private def Key.walls (rank : Ty) (Γ : List Ty) (d : Nat) : Key → Option (Walls rank Γ d)
  | .emptyWalls => some .nil
  | .wall guard side rest => do return .cons (← guard.read d) (← side.term rank Γ (d+1) rank) (← rest.walls rank Γ d)
  | _ => none
end

mutual
private theorem Term.read_key : (term : Term rank Γ d A) → term.key.term rank Γ d A = some term
  | .var name => by simp [Term.key, Key.term, read_varIndex name]
  | .lam body => by simp [Term.key, Key.term, body.read_key]
  | .app fn arg => by rw [Term.key, Key.term, read_rankKey, fn.read_key, arg.read_key]; rfl
  | .cut arg body => by rw [Term.key, Key.term, read_rankKey, body.read_key, arg.read_key]; rfl
  | .box cap walls => by simp [Term.key, Key.term, cap.read_key, walls.read_key]

private theorem Walls.read_key : (walls : Walls rank Γ d) → walls.key.walls rank Γ d = some walls
  | .nil => rfl
  | .cons guard side rest => by simp [Walls.key, Key.walls, read_guardKey guard, side.read_key, rest.read_key]
end

def Term.literalEqual (left right : Term rank Γ d A) : Bool :=
  decide (left.key = right.key)

theorem Term.literalEqual_iff (left right : Term rank Γ d A) : left.literalEqual right = true ↔ left = right := by
  rw [Term.literalEqual, decide_eq_true_eq]
  exact ⟨fun key =>
      Option.some.inj (left.read_key.symm.trans ((congrArg (Key.term rank Γ d A) key).trans right.read_key)),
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

/-- A different terminal form comes with its original reduction path,
proof of termination at that node, and inequality to the reference. -/
structure Alternative (origin reference : Term rank Γ d A) where
  result : Term rank Γ d A
  path : Steps origin result
  terminal : Terminal result
  different : result ≠ reference

def Term.findAlternative (term reference : Term rank Γ d A) : Option (Alternative term reference) :=
  (term.findFinish (fun final => !final.literalEqual reference)).map fun found =>
    ⟨found.result, found.path, found.terminal, fun same => by
      have accepted := found.accepted
      change (!found.result.literalEqual reference) = true at accepted
      rw [(found.result.literalEqual_iff _).mpr same] at accepted
      contradiction⟩

theorem Term.findAlternative_complete (term reference : Term rank Γ d A) (alternative : Alternative term reference) :
    (term.findAlternative reference).isSome = true := by
  rw [Term.findAlternative, Option.isSome_map]
  apply term.findFinish_complete
  refine ⟨alternative.result, alternative.path, alternative.terminal, ?_⟩
  change (!alternative.result.literalEqual reference) = true
  cases same : alternative.result.literalEqual reference
  · rfl
  · exact False.elim (alternative.different ((alternative.result.literalEqual_iff _).mp same))

theorem Term.findAlternative_iff (term reference : Term rank Γ d A) :
    (term.findAlternative reference).isSome = true ↔ Nonempty (Alternative term reference) := by
  constructor
  · intro found
    exact ⟨(term.findAlternative reference).get found⟩
  · rintro ⟨alternative⟩
    exact term.findAlternative_complete reference alternative

def Term.checkJoin (left right : Term rank Γ d A) : Bool :=
  (left.findFinish (fun terminal => (right.findFinish (fun other => other.literalEqual terminal)).isSome)).isSome

theorem Term.checkJoin_iff (left right : Term rank Γ d A) :
    left.checkJoin right = true ↔ Joinable left right := by
  let accept := fun terminal : Term rank Γ d A => (right.findFinish (fun other => other.literalEqual terminal)).isSome
  constructor
  · intro found
    let fromLeft := (left.findFinish accept).get found
    have rightReady : (right.findFinish (fun other => other.literalEqual fromLeft.result)).isSome = true :=
      fromLeft.accepted
    let fromRight := (right.findFinish (fun other => other.literalEqual fromLeft.result)).get rightReady
    have equal : fromRight.result = fromLeft.result := (fromRight.result.literalEqual_iff _).mp fromRight.accepted
    exact ⟨fromLeft.result, fromLeft.path, equal ▸ fromRight.path⟩
  · rintro ⟨common, fromLeft, fromRight⟩
    let final := common.normalize
    apply left.findFinish_complete accept
    refine ⟨final.normal, fromLeft.trans final.path, final.terminal, ?_⟩
    apply right.findFinish_complete
    exact ⟨final.normal, fromRight.trans final.path, final.terminal, (final.normal.literalEqual_iff _).mpr rfl⟩

def ConfluentFrom (term : Term rank Γ d A) : Prop :=
  ∀ {left right}, Steps term left → Steps term right →
    ∃ common, Steps left common ∧ Steps right common

def Term.counterexample (term : Term rank Γ d A) :
    Option (Alternative term term.normalize.normal) :=
  term.findAlternative term.normalize.normal

def Term.checkConfluence (term : Term rank Γ d A) : Bool :=
  term.counterexample.isNone

theorem Alternative.unjoinable {origin reference : Term rank Γ d A}
    (alternative : Alternative origin reference) (terminal : Terminal reference) :
    ¬ ∃ common, Steps alternative.result common ∧ Steps reference common := by
  rintro ⟨_, left, right⟩
  exact alternative.different ((Terminal.eq_of_steps alternative.terminal left).trans
    (Terminal.eq_of_steps terminal right).symm)

/-- The executable test characterizes joinability of every pair of
finite paths below the given raw source term. A negative outcome
returns two certified leaves through the counterexample interface. -/
theorem Term.checkConfluence_iff (term : Term rank Γ d A) :
    term.checkConfluence = true ↔ ConfluentFrom term := by
  constructor
  · intro checked left right fromLeft fromRight
    have unique {final : Term rank Γ d A} (path : Steps term final) (terminal : Terminal final) :
        final = term.normalize.normal := by
      by_cases same : final = term.normalize.normal
      · exact same
      · have alt : Alternative term term.normalize.normal := ⟨final, path, terminal, same⟩
        have found := term.findAlternative_complete term.normalize.normal alt
        change term.counterexample.isSome = true at found
        cases read : term.counterexample with
        | none => simp [read] at found
        | some alternate =>
          change term.counterexample.isNone = true at checked
          simp [read] at checked
    have sameLeft := unique (fromLeft.trans left.normalize.path) left.normalize.terminal
    have sameRight := unique (fromRight.trans right.normalize.path) right.normalize.terminal
    exact ⟨term.normalize.normal, sameLeft ▸ left.normalize.path, sameRight ▸ right.normalize.path⟩
  · intro confluent
    change term.counterexample.isNone = true
    cases found : term.counterexample with
    | none => rfl
    | some alternative =>
      exact (alternative.unjoinable term.normalize.terminal (confluent alternative.path term.normalize.path)).elim

def Walls.checkOverlaps (walls : Walls rank Γ d) : Bool :=
  walls.activeRows.all fun left => walls.activeRows.all fun right =>
    (left.val.reindex (CubeSub.close true)).checkJoin (right.val.reindex (CubeSub.close true))

theorem Walls.checkOverlaps_iff (walls : Walls rank Γ d) :
    walls.checkOverlaps = true ↔ walls.Overlaps := by
  simp only [Walls.checkOverlaps, List.all_eq_true, Term.checkJoin_iff]
  constructor
  · intro checked _ _ first next
    exact checked _ first.listed _ next.listed
  · intro coherent left _ right _
    exact coherent left.property right.property

mutual
def Term.checkCoherence : Term rank Γ d A → Bool
  | .var _ => true
  | .lam body => body.checkCoherence
  | .app fn arg => fn.checkCoherence && arg.checkCoherence
  | .cut arg body => arg.checkCoherence && body.checkCoherence
  | .box cap walls => cap.checkCoherence && (walls.checkCoherence && walls.checkOverlaps)

def Walls.checkCoherence : Walls rank Γ d → Bool
  | .nil => true
  | .cons _ side rest => side.checkCoherence && rest.checkCoherence
end

mutual
theorem Term.checkCoherence_iff : (term : Term rank Γ d A) → term.checkCoherence = true ↔ term.Coherent
  | .var _ => by simp [Term.checkCoherence, Term.Coherent]
  | .lam body => body.checkCoherence_iff
  | .app fn arg => by simp only [Term.checkCoherence, Term.Coherent, Bool.and_eq_true,
      fn.checkCoherence_iff, arg.checkCoherence_iff]
  | .cut arg body => by simp only [Term.checkCoherence, Term.Coherent, Bool.and_eq_true,
      arg.checkCoherence_iff, body.checkCoherence_iff]
  | .box cap walls => by simp only [Term.checkCoherence, Term.Coherent, Bool.and_eq_true,
      cap.checkCoherence_iff, walls.checkCoherence_iff, walls.checkOverlaps_iff]

theorem Walls.checkCoherence_iff : (walls : Walls rank Γ d) → walls.checkCoherence = true ↔ walls.Coherent
  | .nil => by simp [Walls.checkCoherence, Walls.Coherent]
  | .cons _ side rest => by simp only [Walls.checkCoherence, Walls.Coherent, Bool.and_eq_true,
      side.checkCoherence_iff, rest.checkCoherence_iff]
end

def HereditaryCoherence (term : Term rank Γ d A) : Prop :=
  ∀ reached, Steps term reached → reached.Coherent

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

def Term.checkHereditaryCoherence (term : Term rank Γ d A) : Bool :=
  term.checkReachable Term.checkCoherence

theorem Term.checkHereditaryCoherence_iff (term : Term rank Γ d A) :
    term.checkHereditaryCoherence = true ↔ HereditaryCoherence term := by
  rw [Term.checkHereditaryCoherence, Term.checkReachable_iff]
  exact ⟨fun checked reached path => reached.checkCoherence_iff.mp (checked reached path),
    fun coherent reached path => reached.checkCoherence_iff.mpr (coherent reached path)⟩

private theorem HereditaryCoherence.descend {term next : Term rank Γ d A}
    (stable : HereditaryCoherence term) (step : Step rank term next) : HereditaryCoherence next :=
  fun reached path => stable reached (.more step path)

/-- A localized Newman argument. No condition is needed on terms
unreachable from the input, or on any choice of reduction strategy. -/
theorem HereditaryCoherence.confluentFrom {term : Term rank Γ d A} (stable : HereditaryCoherence term) :
    ConfluentFrom term := by
  induction term using (stronglyNormalizing rank Γ d A).induction with
  | h term earlier =>
    intro left right leftPath rightPath
    cases leftPath with
    | refl => exact ⟨right, rightPath, .refl right⟩
    | more leftStep tailLeft =>
      cases rightPath with
      | refl => exact ⟨left, .refl left, .more leftStep tailLeft⟩
      | more rightStep tailRight =>
        obtain ⟨cross, fromFirst, fromSecond⟩ :=
          term.coherent_local (stable _ (.refl _)) leftStep rightStep
        obtain ⟨middle, fromLeft, fromCross⟩ :=
          earlier _ leftStep (stable.descend leftStep) tailLeft fromFirst
        obtain ⟨common, fromMiddle, fromRight⟩ :=
          earlier _ rightStep (stable.descend rightStep) (fromSecond.trans fromCross) tailRight
        exact ⟨common, fromLeft.trans fromMiddle, fromRight⟩

theorem Term.checkHereditary_sound (term : Term rank Γ d A)
    (accepted : term.checkHereditaryCoherence = true) : term.checkConfluence = true :=
  term.checkConfluence_iff.mpr ((term.checkHereditaryCoherence_iff.mp accepted).confluentFrom)

/-- A positive certificate in the target cube permits resuming an old
normalization after restriction, even when restriction exposes new
walls, with the same literal result as starting again there. -/
theorem Term.checked_reindex_resume (term : Term rank Γ d A) (sub : CubeSub d e)
    (accepted : (term.reindex sub).checkConfluence = true) :
    (term.normalize.normal.reindex sub).normalize.normal = (term.reindex sub).normalize.normal := by
  let resumed := (term.normalize.normal.reindex sub).normalize
  let direct := (term.reindex sub).normalize
  have fromPrior := (term.pulledNormalization sub).trans resumed.path
  have confluent : ConfluentFrom (term.reindex sub) := (term.reindex sub).checkConfluence_iff.mp accepted
  obtain ⟨_, left, right⟩ := confluent fromPrior direct.path
  exact (Terminal.eq_of_steps resumed.terminal left).trans (Terminal.eq_of_steps direct.terminal right).symm

namespace CertificationExamples

-- The same written syntax passes at its original generic cube but
-- fails after activating the earlier, conflicting full wall.
#guard ConflictingWalls.source.checkConfluence
#guard !(ConflictingWalls.source.reindex (CubeSub.close true)).checkConfluence
#guard ((ConflictingWalls.source.reindex (CubeSub.close true)).counterexample).isSome
#guard FunctionalWall.program.checkConfluence
#guard ConflictingWalls.source.checkHereditaryCoherence
#guard !(ConflictingWalls.source.reindex (CubeSub.close true)).checkHereditaryCoherence

private def latent : Term .nat [.nat, .nat] 0 .nat :=
  .box (.var .here) (.cons .top ConflictingWalls.source .nil)

/-- A native reduction itself can expose a conflicting face. Checking
all subterms only before reduction cannot certify confluence. -/
theorem initial_coherence_is_insufficient : latent.Coherent ∧ ¬ ConfluentFrom latent := by
  refine ⟨latent.checkCoherence_iff.mp (by cbv), ?_⟩
  intro confluent
  have rejected : latent.checkConfluence = false := by cbv
  exact Bool.noConfusion (rejected.symm.trans (latent.checkConfluence_iff.mpr confluent))

private def erasedConflict : Term .nat [.nat, .nat] 0 .nat :=
  .app (.lam (.var (.there .here))) (ConflictingWalls.source.reindex (CubeSub.close true))

/-- Hereditary coherence is sufficient. It can fail for a confluent
whole term whose head beta discards a conflicting argument. -/
theorem hereditary_coherence_is_not_necessary :
    ConfluentFrom erasedConflict ∧ ¬ HereditaryCoherence erasedConflict := by
  refine ⟨erasedConflict.checkConfluence_iff.mp (by cbv), ?_⟩
  intro coherence
  have rejected : erasedConflict.checkHereditaryCoherence = false := by cbv
  exact Bool.noConfusion (rejected.symm.trans (erasedConflict.checkHereditaryCoherence_iff.mpr coherence))

end CertificationExamples

end NatCubical.RankedFiniteWalls
