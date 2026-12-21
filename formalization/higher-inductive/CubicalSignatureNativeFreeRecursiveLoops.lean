import CubicalSignatureAlgebraMapCubes

namespace NatCubical.Glue.Sections.SignatureNativeFreeRecursiveLoops

open BoundSides (CubeSub)
open RelativeMapHomotopy (endPosition)
open SignatureAlgebraMapCubes (Parameters forget)

universe u v w

noncomputable section

abbrev Clock (d : Nat) := (representable 1).At d

/-- The boundary equations identify the two endpoint operations with the
    identity. All other generalized clock names remain distinct letters. -/
def Interior {d : Nat} (clock : Clock d) : Prop := ∀ side, clock ≠ endPosition side

abbrev Letter (d : Nat) := {clock : Clock d // Interior clock}
abbrev Word (d : Nat) := List (Letter d)

private theorem endpoint_of_not_interior {d : Nat} {clock : Clock d} (h : ¬ Interior clock) :
    ∃ side, clock = endPosition side := by
  classical
  apply Classical.byContradiction
  intro notFound
  exact h (fun side same => notFound ⟨side, same⟩)

theorem endpoint_restrict {d e : Nat} (side : Bool) (sub : CubeSub d e) :
    (representable 1).restrict (endPosition side) sub = endPosition side := by
  cases side <;> rfl

/-- Delete a clock precisely when it names one of the two signed endpoints. -/
def reduce {d : Nat} (clock : Clock d) : Option (Letter d) :=
  @dite _ (Interior clock) (Classical.propDecidable _) (fun inside => some ⟨clock, inside⟩) (fun _ => none)

theorem reduce_interior {d : Nat} {clock : Clock d} (inside : Interior clock) :
    reduce clock = some ⟨clock, inside⟩ := by
  unfold reduce
  rw [dite_eq_left inside]

theorem reduce_end {d : Nat} (side : Bool) : reduce (endPosition (e := d) side) = none := by
  unfold reduce
  exact dite_eq_right fun inside => inside side rfl

private theorem reduce_restrict {d e : Nat} (clock : Clock d) (sub : CubeSub d e) :
    (reduce clock).bind (fun letter => reduce ((representable 1).restrict letter.val sub)) =
      reduce ((representable 1).restrict clock sub) := by
  classical
  by_cases inside : Interior clock
  · rw [reduce_interior inside]
    rfl
  · obtain ⟨side, same⟩ := endpoint_of_not_interior inside
    rw [same, endpoint_restrict, reduce_end, reduce_end]
    rfl

/-- Restrict a reduced word and delete letters sent to either endpoint. -/
def restrictWord {d e : Nat} (word : Word d) (sub : CubeSub d e) : Word e :=
  word.filterMap (fun letter => reduce ((representable 1).restrict letter.val sub))

theorem restrictWord_identity {d : Nat} (word : Word d) :
    restrictWord word CubeSub.identity = word := by
  have letters : (fun letter : Letter d => reduce ((representable 1).restrict letter.val CubeSub.identity)) = some := by
    funext letter
    rw [(representable 1).identity]
    exact reduce_interior letter.property
  exact (congrArg (fun f => word.filterMap f) letters).trans List.filterMap_some

theorem restrictWord_compose {d e k : Nat} (word : Word d) (first : CubeSub d e) (next : CubeSub e k) :
    restrictWord (restrictWord word first) next = restrictWord word (first.thenDo next) := by
  simp only [restrictWord, List.filterMap_filterMap]
  apply congrArg (fun f => word.filterMap f)
  funext letter
  exact (reduce_restrict ((representable 1).restrict letter.val first) next).trans
    (congrArg reduce ((representable 1).compose letter.val first next))

theorem restrictWord_congruent {d e : Nat} (word : Word d) {first next : CubeSub d e} (same : CubeEquivalent first next) :
    restrictWord word first = restrictWord word next := by
  unfold restrictWord
  apply congrArg (fun f => word.filterMap f)
  funext letter
  exact congrArg reduce ((representable 1).congruent letter.val same)

def push {d : Nat} (word : Word d) (clock : Clock d) : Word d :=
  (reduce clock).elim word (fun letter => letter :: word)

theorem push_interior {d : Nat} (word : Word d) {clock : Clock d} (inside : Interior clock) :
    push word clock = ⟨clock, inside⟩ :: word := by
  unfold push
  rw [reduce_interior inside]
  rfl

theorem push_end {d : Nat} (word : Word d) (side : Bool) : push word (endPosition side) = word := by
  unfold push
  rw [reduce_end]
  rfl

theorem restrictWord_cons {d e : Nat} (letter : Letter d) (word : Word d) (sub : CubeSub d e) :
    restrictWord (letter :: word) sub = push (restrictWord word sub) ((representable 1).restrict letter.val sub) := by
  unfold restrictWord push
  rw [List.filterMap_cons]
  cases reduce ((representable 1).restrict letter.val sub) <;> rfl

theorem push_restrict {d e : Nat} (word : Word d) (clock : Clock d) (sub : CubeSub d e) :
    restrictWord (push word clock) sub = push (restrictWord word sub) ((representable 1).restrict clock sub) := by
  classical
  by_cases inside : Interior clock
  · rw [push_interior word inside]
    exact restrictWord_cons ⟨clock, inside⟩ word sub
  · obtain ⟨side, same⟩ := endpoint_of_not_interior inside
    rw [same, push_end, endpoint_restrict, push_end]

/-- A raw cubical recursive-loop algebra, with the two literal endpoint laws. -/
structure Algebra where
  carrier : Presheaf.{u}
  action : Map (Parameters carrier 1) carrier
  ends : ∀ {d : Nat} (point : carrier.At d) (side : Bool), action.apply (point, endPosition side) = point

structure Arrow (source : Algebra.{u}) (target : Algebra.{v}) where
  value : Map source.carrier target.carrier
  preserves : ∀ {d : Nat} (point : source.carrier.At d) (clock : Clock d),
    value.apply (source.action.apply (point, clock)) = target.action.apply (value.apply point, clock)

theorem Arrow.ext {source : Algebra.{u}} {target : Algebra.{v}} {first next : Arrow source target}
    (same : first.value = next.value) : first = next := by
  cases first
  cases next
  cases same
  rfl

variable (seed : Presheaf.{u})

/-- A seed value and a reduced finite sequence of clock operations. -/
def words : Presheaf.{u} where
  At d := seed.At d × Word d
  restrict point sub := (seed.restrict point.1 sub, restrictWord point.2 sub)
  identity point := Prod.ext (seed.identity point.1) (restrictWord_identity point.2)
  compose point first next := Prod.ext (seed.compose point.1 first next) (restrictWord_compose point.2 first next)
  congruent point _ _ same := Prod.ext (seed.congruent point.1 same) (restrictWord_congruent point.2 same)

def free : Algebra.{u} where
  carrier := words seed
  action := ⟨fun point => (point.1.1, push point.1.2 point.2),
    fun point sub => Prod.ext rfl (push_restrict point.1.2 point.2 sub)⟩
  ends point side := Prod.ext rfl (push_end point.2 side)

def unit : Map seed (free seed).carrier := ⟨fun point => (point, []), fun _ _ => rfl⟩

def root : Map (free seed).carrier seed := ⟨Prod.fst, fun _ _ => rfl⟩

theorem unit_root : (unit seed).thenMap (root seed) = Map.identityMap seed := rfl

private def readClock {d : Nat} (bit : Bool) : Clock d → Bool :=
  Quot.lift (fun name : CubeSub 1 d => (name 0).erase.eval (fun _ => bit))
    (fun _ _ same => same 0 (fun _ => bit))

theorem genericClock_interior : Interior (genericCube 1) := by
  intro side assumed
  cases side
  · have impossible := congrArg (readClock true) assumed
    change true = false at impossible
    cases impossible
  · have impossible := congrArg (readClock false) assumed
    change false = true at impossible
    cases impossible

private theorem genericClock_endpoint (side : Bool) :
    (representable 1).restrict (genericCube 1) (CubeSub.close side) = endPosition side := by
  change Quot.mk CubeEquivalent (CubeSub.identity.thenDo (CubeSub.close side : CubeSub 1 0)) = endPosition side
  rw [cube_left_identity]
  apply congrArg (Quot.mk _)
  funext axis
  have only : axis = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ axis.isLt))
  subst axis
  cases side <;> rfl

/-- At any actual seed vertex the generic clock adjoins a nondegenerate
    word with both signed faces the prescribed seed vertex. -/
def genericLoop (point : seed.At 0) : (free seed).carrier.At 1 :=
  (free seed).action.apply ((unit seed).apply (seed.restrict point CubeSub.weaken), genericCube 1)

theorem genericLoop_end (point : seed.At 0) (side : Bool) :
    (free seed).carrier.restrict (genericLoop seed point) (CubeSub.close side) = (unit seed).apply point :=
  ((free seed).action.natural ((unit seed).apply (seed.restrict point CubeSub.weaken), genericCube 1)
    (CubeSub.close side)).trans
    ((congrArg (free seed).action.apply (Prod.ext
      (((unit seed).natural (seed.restrict point CubeSub.weaken) (CubeSub.close side)).trans
        (congrArg (unit seed).apply (restrict_weaken_close seed point side)))
      (genericClock_endpoint side))).trans ((free seed).ends ((unit seed).apply point) side))

theorem genericLoop_nonconstant (point : seed.At 0) :
    genericLoop seed point ≠ (free seed).carrier.restrict ((unit seed).apply point) CubeSub.weaken := by
  intro assumed
  have words := congrArg Prod.snd assumed
  change push [] (genericCube 1) = [] at words
  rw [push_interior [] genericClock_interior] at words
  cases words

section Evaluation

variable (target : Algebra.{v})

/-- Evaluate the innermost operation first, leaving the most recently
    prepended letter as the outermost application. -/
def evaluate {d : Nat} (point : target.carrier.At d) : Word d → target.carrier.At d
  | [] => point
  | letter :: tail => target.action.apply (evaluate point tail, letter.val)

theorem evaluate_push {d : Nat} (point : target.carrier.At d) (word : Word d) (clock : Clock d) :
    evaluate target point (push word clock) = target.action.apply (evaluate target point word, clock) := by
  classical
  by_cases inside : Interior clock
  · rw [push_interior word inside]
    rfl
  · obtain ⟨side, same⟩ := endpoint_of_not_interior inside
    rw [same, push_end]
    exact (target.ends (evaluate target point word) side).symm

theorem evaluate_restrict {d e : Nat} (point : target.carrier.At d) (word : Word d) (sub : CubeSub d e) :
    target.carrier.restrict (evaluate target point word) sub =
      evaluate target (target.carrier.restrict point sub) (restrictWord word sub) := by
  induction word with
  | nil => rfl
  | cons letter tail after =>
    rw [restrictWord_cons]
    exact ((target.action.natural (evaluate target point tail, letter.val) sub).trans
      (congrArg (fun value => target.action.apply (value, (representable 1).restrict letter.val sub)) after)).trans
      (evaluate_push target (target.carrier.restrict point sub) (restrictWord tail sub)
        ((representable 1).restrict letter.val sub)).symm

variable (assigned : Map seed target.carrier)

/-- The prescribed seed map extends to a strict arrow by evaluating the word. -/
def extend : Arrow (free seed) target where
  value := {
    apply point := evaluate target (assigned.apply point.1) point.2
    natural point sub := (evaluate_restrict target (assigned.apply point.1) point.2 sub).trans
      (congrArg (fun value => evaluate target value (restrictWord point.2 sub)) (assigned.natural point.1 sub)) }
  preserves point clock := evaluate_push target (assigned.apply point.1) point.2 clock

theorem extend_unit : (unit seed).thenMap (extend seed target assigned).value = assigned :=
  Map.equal_of_apply_eq fun _ => rfl

theorem extend_unique (arrow : Arrow (free seed) target)
    (agrees : (unit seed).thenMap arrow.value = assigned) : arrow = extend seed target assigned := by
  apply Arrow.ext
  apply Map.equal_of_apply_eq
  rintro d ⟨start, word⟩
  induction word with
  | nil => exact congrArg (fun map => map.apply start) agrees
  | cons letter tail before =>
    have named : (free seed).action.apply ((start, tail), letter.val) = (start, letter :: tail) :=
      Prod.ext rfl (push_interior tail letter.property)
    exact (congrArg arrow.value.apply named).symm.trans
      ((arrow.preserves (start, tail) letter.val).trans (congrArg target.action.apply (Prod.ext before rfl)))

/-- Uniqueness and existence hold for every raw algebra and every actual seed map. -/
theorem free_universal : ∃ arrow : Arrow (free seed) target,
    (unit seed).thenMap arrow.value = assigned ∧
      ∀ other : Arrow (free seed) target, (unit seed).thenMap other.value = assigned → other = arrow :=
  ⟨extend seed target assigned, extend_unit seed target assigned, extend_unique seed target assigned⟩

end Evaluation

section OverIndex

/-- Raw vertical loop algebras keep an actual fixed result index. -/
structure Over (algebra : Algebra.{v}) (base : Presheaf.{w}) where
  projection : Map algebra.carrier base
  stays : ∀ {d : Nat} (point : algebra.carrier.At d) (clock : Clock d),
    projection.apply (algebra.action.apply (point, clock)) = projection.apply point

variable {base : Presheaf.{w}} (index : Map seed base)

def freeOver : Over (free seed) base :=
  ⟨(root seed).thenMap index, fun _ _ => rfl⟩

variable {target : Algebra.{v}} (targetOver : Over target base)

private theorem evaluate_over {d : Nat} (point : target.carrier.At d) (word : Word d) :
    targetOver.projection.apply (evaluate target point word) = targetOver.projection.apply point := by
  induction word with
  | nil => rfl
  | cons letter tail before => exact (targetOver.stays (evaluate target point tail) letter.val).trans before

theorem extend_over (assigned : Map seed target.carrier) (agrees : assigned.thenMap targetOver.projection = index) :
    (extend seed target assigned).value.thenMap targetOver.projection = (freeOver seed index).projection :=
  Map.equal_of_apply_eq fun point => (evaluate_over targetOver (assigned.apply point.1) point.2).trans
    (congrArg (fun map => map.apply point.1) agrees)

/-- A seed map over the fixed index has a unique strict vertical extension. -/
theorem freeOver_universal (assigned : Map seed target.carrier) (agrees : assigned.thenMap targetOver.projection = index) :
    ∃ arrow : Arrow (free seed) target,
      arrow.value.thenMap targetOver.projection = (freeOver seed index).projection ∧
      (unit seed).thenMap arrow.value = assigned ∧
        ∀ other : Arrow (free seed) target, (unit seed).thenMap other.value = assigned → other = arrow :=
  ⟨extend seed target assigned, extend_over seed index targetOver assigned agrees, extend_unit seed target assigned,
    extend_unique seed target assigned⟩

end OverIndex

end
end NatCubical.Glue.Sections.SignatureNativeFreeRecursiveLoops
