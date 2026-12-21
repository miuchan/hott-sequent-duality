import CubicalSignatureAlgebraMapCubes

namespace NatCubical.Glue.Sections.SignatureNativeUniverseMappingKan

open BoundSides (CubeSub)
open SignatureNativeAlgebraMaps (UniverseField)
open SignatureAlgebraMapCubes (At maps)

universe u

noncomputable section

variable {source target : UniverseField.{u}} {change : Map source.base target.base}

local notation "S" => source.family.family.total
local notation "T" => target.family.family.total

/-- The unique map from the actual map presheaf to the terminal context. -/
def toTerminal (change : Map source.base target.base) : Map (maps change) Russell.terminalContext :=
  ⟨fun _ => (), fun _ _ => rfl⟩

abbrev MapBox (change : Map source.base target.base) (d : Nat) :=
  Box (toTerminal change) d

private def read {d e : Nat} (cube : At change d) (probe : CubeSub d e) (argument : (S).At e) : (T).At e :=
  cube.value.apply (argument, Quot.mk _ probe)

private theorem read_natural {d e f : Nat} (cube : At change d)
    (probe : CubeSub d e) (argument : (S).At e) (next : CubeSub e f) :
    (T).restrict (read cube probe argument) next = read cube (probe.thenDo next) ((S).restrict argument next) :=
  cube.value.natural (argument, Quot.mk _ probe) next

private abbrev evaluate {d : Nat} (cube : At change d) (argument : (S).At d) : (T).At d :=
  read cube CubeSub.identity argument

private theorem evaluate_restrict {d e : Nat} (cube : At change d) (argument : (S).At d) (sub : CubeSub d e) :
    (T).restrict (evaluate cube argument) sub =
      evaluate (SignatureAlgebraMapCubes.restrict cube sub) ((S).restrict argument sub) :=
  (read_natural cube CubeSub.identity argument sub).trans
    (congrArg (fun probe => read cube probe ((S).restrict argument sub))
      ((cube_left_identity sub).trans (cube_right_identity sub).symm))

private def liftedArgument {d e : Nat} (argument : (S).At d) (sub : CubeSub d e) :=
  (S).restrict argument (sub.thenDo CubeSub.weaken)

private theorem argument_natural {d e f : Nat} (argument : (S).At d) (sub : CubeSub d e) (next : CubeSub e f) :
    (S).restrict (liftedArgument argument sub) next.lift = liftedArgument argument (sub.thenDo next) := by
  unfold liftedArgument
  rw [(S).compose, cube_compose sub CubeSub.weaken next.lift, weaken_lift, ← cube_compose sub next CubeSub.weaken]

private theorem argument_end {d e : Nat} (argument : (S).At d) (sub : CubeSub d e) (side : Bool) :
    (S).restrict (liftedArgument argument sub) (CubeSub.close side) = (S).restrict argument sub := by
  unfold liftedArgument
  rw [(S).compose, cube_compose sub CubeSub.weaken (CubeSub.close side), weaken_close, cube_right_identity]

private theorem argument_pull {d e f : Nat} (argument : (S).At d) (sub : CubeSub d e) (next : CubeSub e f) :
    liftedArgument ((S).restrict argument sub) next = liftedArgument argument (sub.thenDo next) :=
  ((S).compose argument sub _).trans (congrArg ((S).restrict argument) (cube_compose sub next CubeSub.weaken).symm)

/-- Evaluate all given walls with the very same source argument, weakened
in the new filling direction. -/
private def evaluatedWall {d : Nat} (box : MapBox change d) (argument : (S).At d) : Wall T box.extent where
  value sub active := evaluate (box.side.value sub active) (liftedArgument argument sub)
  natural sub next active after := by
    refine (evaluate_restrict _ _ next.lift).trans ?_
    rw [argument_natural argument sub next]
    exact congrArg (fun cube => evaluate cube (liftedArgument argument (sub.thenDo next)))
      (box.side.natural sub next active after)
  congruent same active after := by
    have arg := (S).congruent argument (same.after CubeSub.weaken)
    exact (congrArg (fun name => evaluate (box.side.value _ active) name) arg).trans
      (congrArg (fun cube => evaluate cube _) (box.side.congruent same active after))

private theorem evaluatedWall_endpoint {d e : Nat} (box : MapBox change d) (argument : (S).At d)
    (sub : CubeSub d e) (active : box.extent.holds sub) (side : Bool) :
    (T).restrict ((evaluatedWall box argument).value sub active) (CubeSub.close side) =
      evaluate ((box.side.endpoint side).value sub active) ((S).restrict argument sub) :=
  (evaluate_restrict _ _ _).trans
    (congrArg (evaluate ((box.side.endpoint side).value sub active)) (argument_end argument sub side))

private abbrev argumentBase : Map S target.base :=
  source.over.thenMap change

/-- A native box in the target fibre, obtained from a whole map box
at one actual source cube. The argument is held fixed in the new direction. -/
def evaluateBox {d : Nat} (box : MapBox change d) (argument : (S).At d) : Box target.over d where
  parameter := target.base.restrict ((argumentBase (change := change)).apply argument) CubeSub.weaken
  extent := box.extent
  cap := evaluate box.cap argument
  side := evaluatedWall box argument
  capAt := (box.cap.over _).trans (restrict_weaken_close _ _ false).symm
  sideAt sub active := by
    refine ((box.side.value sub active).over _).trans ?_
    refine ((argumentBase (change := change)).natural argument _).symm.trans ?_
    rw [target.base.compose, weaken_lift]
  lower sub active := (evaluatedWall_endpoint box argument sub active false).trans
    ((congrArg (fun cube => evaluate cube ((S).restrict argument sub)) (box.lower sub active)).trans
      (evaluate_restrict box.cap argument sub).symm)

theorem evaluateBox_upper {d : Nat} (box : MapBox change d) (argument : (S).At d) :
    (evaluateBox box argument).upper = change.apply (source.over.apply argument) :=
  restrict_weaken_close _ _ true

theorem evaluateBox_pull {d e : Nat} (box : MapBox change d) (argument : (S).At d) (sub : CubeSub d e) :
    (evaluateBox box argument).pull sub = evaluateBox (box.pull sub) ((S).restrict argument sub) := by
  apply Box.ext_components
  · change target.base.restrict (target.base.restrict ((argumentBase (change := change)).apply argument) CubeSub.weaken)
      sub.lift = target.base.restrict ((argumentBase (change := change)).apply ((S).restrict argument sub)) CubeSub.weaken
    rw [← (argumentBase (change := change)).natural, target.base.compose, target.base.compose, weaken_lift]
  · rfl
  · exact evaluate_restrict box.cap argument sub
  · intro f next active after
    exact congrArg (evaluate (box.side.value (sub.thenDo next) active)) (argument_pull argument sub next).symm

section Composition

variable {d : Nat} (box : MapBox change d) (allowed : Cofibrations.original.allows box.extent)

private def pointwise {e : Nat} (probe : CubeSub d e) (argument : (S).At e) : (T).At e :=
  target.family.kan.compose (evaluateBox (box.pull probe) argument) (Cofibrations.original.pull allowed probe)

private theorem pointwise_congruent {e : Nat} {first next : CubeSub d e} (same : CubeEquivalent first next)
    (argument : (S).At e) :
    pointwise box allowed first argument = pointwise box allowed next argument :=
  target.family.kan.compose_equal (congrArg (fun pulled => evaluateBox pulled argument) (box.pull_congruent same)) _ _

private theorem pointwise_over {e : Nat} (probe : CubeSub d e) (argument : (S).At e) :
    target.over.apply (pointwise box allowed probe argument) = (argumentBase (change := change)).apply argument :=
  (target.family.kan.atUpper (evaluateBox (box.pull probe) argument) _).trans (evaluateBox_upper _ _)

private theorem pointwise_restrict {e f : Nat} (probe : CubeSub d e) (argument : (S).At e) (next : CubeSub e f) :
    (T).restrict (pointwise box allowed probe argument) next =
      pointwise box allowed (probe.thenDo next) ((S).restrict argument next) :=
  (target.family.kan.natural (evaluateBox (box.pull probe) argument) _ next).trans (target.family.kan.compose_equal
    ((evaluateBox_pull (box.pull probe) argument next).trans
      (congrArg (fun pulled => evaluateBox pulled ((S).restrict argument next)) (box.pull_compose probe next))) _ _)

private theorem pointwise_pull {e f : Nat} (probe : CubeSub d e) (next : CubeSub e f) (argument : (S).At f) :
    pointwise (box.pull probe) (Cofibrations.original.pull allowed probe) next argument =
      pointwise box allowed (probe.thenDo next) argument :=
  target.family.kan.compose_equal
    (congrArg (fun pulled => evaluateBox pulled argument) (box.pull_compose probe next)) _ _

private theorem pointwise_onWall {e : Nat} (probe : CubeSub d e) (active : box.extent.holds probe) (argument : (S).At e) :
    pointwise box allowed probe argument = evaluate ((box.side.endpoint true).value probe active) argument := by
  have exposed : (box.pull probe).extent.holds CubeSub.identity := by
    change box.extent.holds (probe.thenDo CubeSub.identity)
    rw [cube_right_identity]
    exact active
  refine (target.family.kan.full (evaluateBox (box.pull probe) argument) _ exposed).trans ?_
  refine (evaluatedWall_endpoint (box.pull probe) argument CubeSub.identity exposed true).trans ?_
  have names : ((box.pull probe).side.endpoint true).value CubeSub.identity exposed =
      (box.side.endpoint true).value probe active :=
    congrArg (fun value => SignatureAlgebraMapCubes.restrict value (CubeSub.close true))
      (box.side.value_congr (cube_right_identity probe) exposed active)
  exact (congrArg (fun cube => evaluate cube ((S).restrict argument CubeSub.identity)) names).trans
    (congrArg (evaluate ((box.side.endpoint true).value probe active)) ((S).identity argument))

/-- The chosen lift evaluates the target's open box at every generalized
argument and every whole exterior cube name. -/
def composeMaps : At change d where
  value := {
    apply point := Quot.lift (fun probe => pointwise box allowed probe point.1)
      (fun _ _ same => pointwise_congruent box allowed same point.1) point.2
    natural point next := by
      rcases point with ⟨argument, probe⟩
      induction probe using Quot.ind with
      | mk probe => exact pointwise_restrict box allowed probe argument next }
  over point := by
    rcases point with ⟨argument, probe⟩
    induction probe using Quot.ind with
    | mk probe => exact pointwise_over box allowed probe argument

theorem composeMaps_apply {e : Nat} (probe : CubeSub d e) (argument : (S).At e) :
    (composeMaps box allowed).value.apply (argument, Quot.mk _ probe) =
      target.family.kan.compose (evaluateBox (box.pull probe) argument) (Cofibrations.original.pull allowed probe) :=
  rfl

/-- At an active exterior probe, the chosen composite reads the exact upper wall. -/
theorem composeMaps_onWall {e : Nat} (probe : CubeSub d e) (active : box.extent.holds probe) (argument : (S).At e) :
    (composeMaps box allowed).value.apply (argument, Quot.mk _ probe) =
      ((box.side.endpoint true).value probe active).value.apply (argument, genericCube e) :=
  pointwise_onWall box allowed probe active argument

theorem composeMaps_natural {e : Nat} (probe : CubeSub d e) :
    SignatureAlgebraMapCubes.restrict (composeMaps box allowed) probe =
      composeMaps (box.pull probe) (Cofibrations.original.pull allowed probe) := by
  apply FamilyMap.equal_of_value_eq
  intro rank point
  rcases point with ⟨argument, next⟩
  induction next using Quot.ind with
  | mk next => exact (pointwise_pull box allowed probe next argument).symm

theorem composeMaps_full (active : box.extent.holds CubeSub.identity) :
    composeMaps box allowed = (box.side.endpoint true).value CubeSub.identity active := by
  apply FamilyMap.equal_of_value_eq
  intro rank point
  rcases point with ⟨argument, probe⟩
  induction probe using Quot.ind with
  | mk probe =>
    have restricted := box.extent.stable active probe
    have visible : box.extent.holds probe := (cube_left_identity probe) ▸ restricted
    have side := (box.side.endpoint true).natural CubeSub.identity probe active restricted
    have selected := side.trans (congrArg (fun cube => SignatureAlgebraMapCubes.restrict cube (CubeSub.close true))
      (box.side.value_congr (cube_left_identity probe) restricted visible))
    refine (pointwise_onWall box allowed probe visible argument).trans ?_
    refine (congrArg (fun cube => evaluate cube argument) selected.symm).trans ?_
    exact congrArg (fun named => read ((box.side.endpoint true).value CubeSub.identity active) named argument)
      (cube_right_identity probe)

end Composition

/-- Whole universe-map cubes over a fixed base substitution are a chosen
Kan cubical presheaf. Only the target's decoded-family Kan structure is used. -/
def kan (change : Map source.base target.base) : Kan Cofibrations.original (toTerminal change) where
  compose := composeMaps
  atUpper _ _ := rfl
  natural box allowed sub := composeMaps_natural box allowed sub
  full := composeMaps_full

end
end NatCubical.Glue.Sections.SignatureNativeUniverseMappingKan
