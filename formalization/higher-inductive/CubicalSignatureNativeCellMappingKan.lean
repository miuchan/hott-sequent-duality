import CubicalSignatureNativePointedChoiceFilling
import CubicalSignatureBrownMappingPathFibration

namespace NatCubical.Glue.Sections.SignatureNativeCellMappingKan

open BoundSides (CubeSub)
open SignatureNativePointedChoiceFilling (Cube maps restrict postcompose choiceProjection)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPathFibration
  (pullbackKan relativeEnds relativeEndsMap relativeEndsKan)

universe u

variable {S U V : Presheaf.{u}} (f : Map U V)

abbrev MappingBox (S : Presheaf.{u}) (d : Nat) := Box (postcompose S f) d

private def read {T : Presheaf.{u}} {d e : Nat} (cube : Cube S T d) (probe : CubeSub d e) (argument : S.At e) : T.At e :=
  cube.apply (argument, Quot.mk _ probe)

private abbrev evaluate {T : Presheaf.{u}} {d : Nat} (cube : Cube S T d) (argument : S.At d) : T.At d :=
  read cube CubeSub.identity argument

private theorem evaluate_restrict {T : Presheaf.{u}} {d e : Nat} (cube : Cube S T d) (argument : S.At d) (sub : CubeSub d e) :
    T.restrict (evaluate cube argument) sub = evaluate (restrict cube sub) (S.restrict argument sub) :=
  (cube.natural (argument, genericCube d) sub).trans
    (congrArg (fun name => read cube name (S.restrict argument sub))
      ((cube_left_identity sub).trans (cube_right_identity sub).symm))

private abbrev liftArgument {d e : Nat} (argument : S.At d) (sub : CubeSub d e) :=
  S.restrict argument (sub.thenDo CubeSub.weaken)

private theorem liftArgument_natural {d e g : Nat} (argument : S.At d) (sub : CubeSub d e) (next : CubeSub e g) :
    S.restrict (liftArgument argument sub) next.lift = liftArgument argument (sub.thenDo next) := by
  unfold liftArgument
  rw [S.compose, cube_compose sub CubeSub.weaken next.lift, weaken_lift, ← cube_compose sub next CubeSub.weaken]

private theorem liftArgument_end {d e : Nat} (argument : S.At d) (sub : CubeSub d e) (side : Bool) :
    S.restrict (liftArgument argument sub) (CubeSub.close side) = S.restrict argument sub := by
  unfold liftArgument
  rw [S.compose, cube_compose sub CubeSub.weaken (CubeSub.close side), weaken_close, cube_right_identity]

private theorem liftArgument_pull {d e g : Nat} (argument : S.At d) (sub : CubeSub d e) (next : CubeSub e g) :
    liftArgument (S.restrict argument sub) next = liftArgument argument (sub.thenDo next) :=
  (S.compose argument sub _).trans (congrArg (S.restrict argument) (cube_compose sub next CubeSub.weaken).symm)

private def evaluateWall {d : Nat} (box : MappingBox f S d) (argument : S.At d) : Wall U box.extent where
  value sub active := evaluate (box.side.value sub active) (liftArgument argument sub)
  natural sub next active after :=
    (evaluate_restrict (box.side.value sub active) (liftArgument argument sub) next.lift).trans
      ((congrArg (evaluate (restrict (box.side.value sub active) next.lift)) (liftArgument_natural argument sub next)).trans
        (congrArg (fun cube => evaluate cube (liftArgument argument (sub.thenDo next))) (box.side.natural sub next active after)))
  congruent same active after :=
    (congrArg (evaluate (box.side.value _ active)) (S.congruent argument (same.after CubeSub.weaken))).trans
      (congrArg (fun cube => evaluate cube _) (box.side.congruent same active after))

private theorem evaluateWall_end {d e : Nat} (box : MappingBox f S d) (argument : S.At d) (sub : CubeSub d e)
    (active : box.extent.holds sub) (side : Bool) :
    U.restrict ((evaluateWall f box argument).value sub active) (CubeSub.close side) =
      evaluate ((box.side.endpoint side).value sub active) (S.restrict argument sub) :=
  (evaluate_restrict _ _ _).trans
    (congrArg (evaluate ((box.side.endpoint side).value sub active)) (liftArgument_end argument sub side))

/-- Evaluate the box with the source argument fixed in the filling direction.
    The complete base line is read from the supplied moving parameter. -/
def evaluateBox {d : Nat} (box : MappingBox f S d) (argument : S.At d) : Box f d where
  parameter := evaluate box.parameter (S.restrict argument CubeSub.weaken)
  extent := box.extent
  cap := evaluate box.cap argument
  side := evaluateWall f box argument
  capAt := (congrArg (fun cube => evaluate cube argument) box.capAt).trans
    (((evaluate_restrict box.parameter (S.restrict argument CubeSub.weaken) (CubeSub.close false)).trans
      (congrArg (evaluate (restrict box.parameter (CubeSub.close false))) (restrict_weaken_close S argument false))).symm)
  sideAt sub active := (congrArg (fun cube => evaluate cube (liftArgument argument sub)) (box.sideAt sub active)).trans
    (((evaluate_restrict box.parameter (S.restrict argument CubeSub.weaken) sub.lift).trans
      (congrArg (evaluate (restrict box.parameter sub.lift))
        ((S.compose argument CubeSub.weaken sub.lift).trans (congrArg (S.restrict argument) (weaken_lift sub))))).symm)
  lower sub active := (evaluateWall_end f box argument sub active false).trans
    ((congrArg (fun cube => evaluate cube (S.restrict argument sub)) (box.lower sub active)).trans
      (evaluate_restrict box.cap argument sub).symm)

theorem evaluateBox_upper {d : Nat} (box : MappingBox f S d) (argument : S.At d) :
    (evaluateBox f box argument).upper = evaluate box.upper argument :=
  (evaluate_restrict box.parameter (S.restrict argument CubeSub.weaken) (CubeSub.close true)).trans
    (congrArg (evaluate box.upper) (restrict_weaken_close S argument true))

theorem evaluateBox_pull {d e : Nat} (box : MappingBox f S d) (argument : S.At d) (sub : CubeSub d e) :
    (evaluateBox f box argument).pull sub = evaluateBox f (box.pull sub) (S.restrict argument sub) := by
  apply Box.ext_components
  · exact (evaluate_restrict box.parameter (S.restrict argument CubeSub.weaken) sub.lift).trans
      (congrArg (evaluate (restrict box.parameter sub.lift)) (restrict_weaken_lift S argument sub))
  · rfl
  · exact evaluate_restrict box.cap argument sub
  · intro g next before after
    exact congrArg (evaluate (box.side.value (sub.thenDo next) before)) (liftArgument_pull argument sub next).symm

section Compose

variable (chosen : Kan Cofibrations.original f) {d : Nat}
  (box : MappingBox f S d) (allowed : Cofibrations.original.allows box.extent)

private def pointwise {e : Nat} (probe : CubeSub d e) (argument : S.At e) : U.At e :=
  chosen.compose (evaluateBox f (box.pull probe) argument) (Cofibrations.original.pull allowed probe)

private theorem pointwise_congruent {e : Nat} {first next : CubeSub d e} (same : CubeEquivalent first next)
    (argument : S.At e) : pointwise f chosen box allowed first argument = pointwise f chosen box allowed next argument :=
  chosen.compose_equal (congrArg (fun pulled => evaluateBox f pulled argument) (box.pull_congruent same)) _ _

private theorem pointwise_over {e : Nat} (probe : CubeSub d e) (argument : S.At e) :
    f.apply (pointwise f chosen box allowed probe argument) = read box.upper probe argument :=
  (chosen.atUpper (evaluateBox f (box.pull probe) argument) _).trans
    ((evaluateBox_upper f (box.pull probe) argument).trans
      ((congrArg (fun cube => evaluate cube argument) (Box.end_restrict box.parameter probe true).symm).trans
        (congrArg (fun name => read box.upper name argument) (cube_right_identity probe))))

private theorem pointwise_restrict {e g : Nat} (probe : CubeSub d e) (argument : S.At e) (next : CubeSub e g) :
    U.restrict (pointwise f chosen box allowed probe argument) next =
      pointwise f chosen box allowed (probe.thenDo next) (S.restrict argument next) :=
  (chosen.natural (evaluateBox f (box.pull probe) argument) _ next).trans
    (chosen.compose_equal ((evaluateBox_pull f (box.pull probe) argument next).trans
      (congrArg (fun pulled => evaluateBox f pulled (S.restrict argument next)) (box.pull_compose probe next))) _ _)

private theorem pointwise_pull {e g : Nat} (probe : CubeSub d e) (next : CubeSub e g) (argument : S.At g) :
    pointwise f chosen (box.pull probe) (Cofibrations.original.pull allowed probe) next argument =
      pointwise f chosen box allowed (probe.thenDo next) argument :=
  chosen.compose_equal (congrArg (fun pulled => evaluateBox f pulled argument) (box.pull_compose probe next)) _ _

private theorem pointwise_wall {e : Nat} (probe : CubeSub d e) (active : box.extent.holds probe) (argument : S.At e) :
    pointwise f chosen box allowed probe argument = evaluate ((box.side.endpoint true).value probe active) argument := by
  have exposed : (box.pull probe).extent.holds CubeSub.identity := by
    change box.extent.holds (probe.thenDo CubeSub.identity)
    rwa [cube_right_identity]
  have side : ((box.pull probe).side.endpoint true).value CubeSub.identity exposed =
      (box.side.endpoint true).value probe active :=
    congrArg (fun cube => restrict cube (CubeSub.close true)) (box.side.value_congr (cube_right_identity probe) exposed active)
  exact (chosen.full (evaluateBox f (box.pull probe) argument) _ exposed).trans
    ((evaluateWall_end f (box.pull probe) argument CubeSub.identity exposed true).trans
      ((congrArg (fun cube => evaluate cube (S.restrict argument CubeSub.identity)) side).trans
        (congrArg (evaluate ((box.side.endpoint true).value probe active)) (S.identity argument))))

/-- The chosen relative composite evaluates the open box at every pair of
    a generalized source argument and an exterior cube name. -/
def composeMaps : Cube S U d where
  apply point := Quot.lift (fun name => pointwise f chosen box allowed name point.1)
    (fun _ _ same => pointwise_congruent f chosen box allowed same point.1) point.2
  natural point sub := by
    rcases point with ⟨argument, name⟩
    induction name using Quot.ind with
    | mk probe => exact pointwise_restrict f chosen box allowed probe argument sub

theorem composeMaps_apply {e : Nat} (probe : CubeSub d e) (argument : S.At e) :
    (composeMaps f chosen box allowed).apply (argument, Quot.mk _ probe) =
      chosen.compose (evaluateBox f (box.pull probe) argument) (Cofibrations.original.pull allowed probe) :=
  rfl

theorem composeMaps_over : (composeMaps f chosen box allowed).thenMap f = box.upper := by
  apply Map.equal_of_apply_eq
  rintro e ⟨argument, name⟩
  induction name using Quot.ind with
  | mk probe => exact pointwise_over f chosen box allowed probe argument

theorem composeMaps_natural {e : Nat} (probe : CubeSub d e) :
    restrict (composeMaps f chosen box allowed) probe =
      composeMaps f chosen (box.pull probe) (Cofibrations.original.pull allowed probe) := by
  apply Map.equal_of_apply_eq
  rintro g ⟨argument, name⟩
  induction name using Quot.ind with
  | mk next => exact (pointwise_pull f chosen box allowed probe next argument).symm

theorem composeMaps_full (active : box.extent.holds CubeSub.identity) :
    composeMaps f chosen box allowed = (box.side.endpoint true).value CubeSub.identity active := by
  apply Map.equal_of_apply_eq
  rintro e ⟨argument, name⟩
  induction name using Quot.ind with
  | mk probe =>
    have restricted := box.extent.stable active probe
    have visible : box.extent.holds probe := (cube_left_identity probe) ▸ restricted
    have side := ((box.side.endpoint true).natural CubeSub.identity probe active restricted).trans
      (congrArg (fun cube => restrict cube (CubeSub.close true))
        (box.side.value_congr (cube_left_identity probe) restricted visible))
    exact (pointwise_wall f chosen box allowed probe visible argument).trans
      ((congrArg (fun cube => evaluate cube argument) side.symm).trans
        (congrArg (fun named => read ((box.side.endpoint true).value CubeSub.identity active) named argument)
          (cube_right_identity probe)))

end Compose

/-- Postcomposition by a map with chosen Kan operations has uniform
    relative Kan operations on the full raw mapping presheaves. -/
def postcomposeKan (S : Presheaf.{u}) (f : Map U V) (chosen : Kan Cofibrations.original f) :
    Kan Cofibrations.original (postcompose S f) where
  compose := composeMaps f chosen
  atUpper := composeMaps_over f chosen
  natural box allowed sub := composeMaps_natural f chosen box allowed sub
  full := composeMaps_full f chosen

/-- Lifts over an actual varying result map form the literal pullback
    of the mapping fibration and inherit its chosen Kan operations. -/
def choiceProjectionKan (S : Presheaf.{u}) (f : Map U V) {E : Presheaf.{u}}
    (condition : Map E (maps S V)) (chosen : Kan Cofibrations.original f) :
    Kan Cofibrations.original (choiceProjection S f condition) :=
  pullbackKan (postcompose S f) condition (postcomposeKan S f chosen)

def relativeEndsPostcomposeKan (S : Presheaf.{u}) (f : Map U V) (chosen : Kan Cofibrations.original f) :
    Kan Cofibrations.original (postcompose S (relativeEndsMap f)) :=
  postcomposeKan S (relativeEndsMap f) (relativeEndsKan f chosen)

def relativeEndsChoiceKan (S : Presheaf.{u}) (f : Map U V) {E : Presheaf.{u}}
    (condition : Map E (maps S (relativeEnds f))) (chosen : Kan Cofibrations.original f) :
    Kan Cofibrations.original (choiceProjection S (relativeEndsMap f) condition) :=
  choiceProjectionKan S (relativeEndsMap f) condition (relativeEndsKan f chosen)

end NatCubical.Glue.Sections.SignatureNativeCellMappingKan
