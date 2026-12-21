import CubicalSignatureNativeUniformNameMotion
import CubicalFreeCircleInterpretation
import CubicalSignatureNativeRelativeKanSmallness
import CubicalSignatureNativePrefixRelativeMapSpaces

namespace NatCubical.Glue.Sections.SignatureNativeUniformNameMonic

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeUniformNameMotion (LiftsUniform)
open SignatureNativeRelativeKanSmallness (Small Presentation)
open SignatureNativePrefixRelativeMapSpaces (Product fst snd)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open FreeCircleInterpretation (terminal forget)

universe u

noncomputable section

private abbrev Probe (n d : Nat) := (representable d).At n

private def pre {n d e : Nat} (sub : CubeSub d e) (probe : Probe n e) : Probe n d :=
  Quot.lift (fun q => Quot.mk _ (sub.thenDo q)) (fun _ _ equal => Quot.sound (equal.before sub)) probe

private def observe (n : Nat) (value : Type (u+1)) : Context.{u} where
  At d := Probe n d → value
  restrict term sub probe := term (pre sub probe)
  identity term := by
    funext probe
    induction probe using Quot.ind with
    | mk q => exact congrArg (fun sub => term (Quot.mk _ sub)) (cube_left_identity q)
  compose term first next := by
    funext probe
    induction probe using Quot.ind with
    | mk q => exact congrArg (fun sub => term (Quot.mk _ sub)) (cube_compose first next q).symm
  congruent term first next same := by
    funext probe
    induction probe using Quot.ind with
    | mk q => exact congrArg term (Quot.sound (same.after q))

private theorem evalGeneric {n d : Nat} {value : Type (u+1)} (f : (observe n value).At d) (sub : CubeSub d n) :
    ((observe n value).restrict f sub) (genericCube n) = f (Quot.mk _ sub) :=
  congrArg (fun q => f (Quot.mk _ q)) (cube_right_identity sub)

private def fill {n d : Nat} {value : Type (u+1)} (default : value) {face : Extent d}
    (wall : Partial (observe n value) face) : (observe n value).At d :=
  fun probe => Quot.lift (fun q => by
    classical
    exact if active : face.holds q then (wall.value q active) (genericCube n) else default)
    (fun first next same => by
      classical
      by_cases active : face.holds first
      · have along := (face.congruent same).mp active
        rw [dite_eq_left active, dite_eq_left along]
        exact congrFun (wall.congruent same active along) (genericCube n)
      · have away : ¬ face.holds next := fun there => active ((face.congruent same).mpr there)
        rw [dite_eq_right active, dite_eq_right away]) probe

private theorem fill_on {n d e : Nat} {value : Type (u+1)} (default : value) {face : Extent d}
    (wall : Partial (observe n value) face) (sub : CubeSub d e) (active : face.holds sub) :
    (observe n value).restrict (fill default wall) sub = wall.value sub active := by
  funext probe
  induction probe using Quot.ind with
  | mk q =>
    classical
    have along : face.holds (sub.thenDo q) := face.stable active q
    change (if visible : face.holds (sub.thenDo q) then wall.value (sub.thenDo q) visible (genericCube n)
      else default) = _
    rw [dite_eq_left along]
    exact (congrFun (wall.natural sub q active along) (genericCube n)).symm.trans (evalGeneric _ q)

private def uniform (n : Nat) {value : Type (u+1)} (default : value) :
    UniformFillers (over := forget.{u+1,u+1} (observe n value)) Cofibrations.original where
  lifts _ _ _ boundary _ := ⟨fill default boundary, Subsingleton.elim _ _, fill_on default boundary⟩
  natural _ _ boundary _ sub _ := by
    funext probe
    induction probe using Quot.ind with
    | mk q => rfl

private def label {S : Context.{u}} {V : Type (u+1)} (n : Nat) (f : S.At n → V) : Map S (observe n V) where
  apply point probe := Quot.lift (fun q => f (S.restrict point q))
    (fun _ _ same => congrArg f (S.congruent point same)) probe
  natural point sub := by
    funext probe
    induction probe using Quot.ind with
    | mk q => exact congrArg f (S.compose point sub q).symm

/-- Uniform lifting of a whole name implies injectivity in every cube
    degree. Cofree observations of a single degree separate its cubes. -/
theorem injective {S A : Context.{u}} {name : Map S A} (lifting : LiftsUniform name) (n : Nat) :
    Function.Injective (@name.apply n) := by
  classical
  intro x y agrees
  by_cases eq : x = y
  · exact eq
  · exfalso
    have distinct := eq
    let chosen := label n (fun z : S.At n => (ULift.up (if z = x then true else false) : ULift.{u+1} Bool))
    let request := forget.{u+1,u+1} A
    obtain ⟨extended, reads, _⟩ := lifting (forget.{u+1,u+1} (observe n (ULift.{u+1} Bool))) (uniform n (ULift.up false)) chosen request
      (Map.equal_of_apply_eq fun _ => Subsingleton.elim _ _)
    have same := (congrArg (fun map => map.apply x (genericCube n)) reads).symm.trans
      ((congrArg (fun p => extended.apply p (genericCube n)) agrees).trans
        (congrArg (fun map => map.apply y (genericCube n)) reads))
    apply (by decide : true ≠ false)
    have result := congrArg ULift.down same
    change (if S.restrict x CubeSub.identity = x then true else false) =
      (if S.restrict y CubeSub.identity = x then true else false) at result
    rw [S.identity, S.identity, ite_eq_left rfl, ite_eq_right (Ne.symm distinct)] at result
    exact result

/-- A marked factor with a global section already preserving the
    exposed name cannot add uniform lifting to that name. -/
theorem split_name_lifts {S A B : Context.{u}} {name : Map S A} {lifted : Map S B}
    (forward : Map A B) (backward : Map B A)
    (split : forward.thenMap backward = Map.identityMap A)
    (agrees : name.thenMap forward = lifted) (lifting : LiftsUniform lifted) : LiftsUniform name := by
  intro E D over uniform start request fits
  have retracted : lifted.thenMap backward = name :=
    (congrArg (fun map => map.thenMap backward) agrees).symm.trans (congrArg name.thenMap split)
  have exactRequest : start.thenMap over = lifted.thenMap (backward.thenMap request) :=
    fits.trans (congrArg (fun map => map.thenMap request) retracted.symm)
  obtain ⟨picked, named, goal⟩ := lifting over uniform start (backward.thenMap request) exactRequest
  exact ⟨forward.thenMap picked, (congrArg (fun map => map.thenMap picked) agrees).trans named,
    (congrArg forward.thenMap goal).trans (congrArg (fun map => map.thenMap request) split)⟩

section Resolve

variable {S A : Context.{u}} (small : Small.{u} S)

private abbrev names (n : Nat) : Presentation.{u,u+1} (S.At n) := Classical.choice (small n)
private abbrev code (n : Nat) := ULift.{u+1} (Option (names small n).names)
private abbrev chart (n : Nat) := observe n (code small n)

private def tags : Context.{u} where
  At d := ∀ n, (chart small n).At d
  restrict value sub n := (chart small n).restrict (value n) sub
  identity value := funext fun n => (chart small n).identity (value n)
  compose value first next := funext fun n => (chart small n).compose (value n) first next
  congruent value _ _ same := funext fun n => (chart small n).congruent (value n) same

private def tag : Map S (tags small) where
  apply value n := (label n (fun x => ULift.up (some ((names small n).name x)))).apply value
  natural value sub := funext fun n =>
    (label n (fun x => ULift.up (some ((names small n).name x)))).natural value sub

private theorem tags_small : Small.{u} (tags small) := fun d => by
  refine ⟨⟨∀ n, Probe n d → Option (names small n).names, ?_, ?_⟩⟩
  · exact fun name n probe => ULift.up (name n probe)
  · intro value
    exact ⟨fun n probe => (value n probe).down, rfl⟩

/-- A uniformly marked extension admits a degreewise injective lift of
    the whole name, retaining its literal original value. -/
abbrev extension := Product A (tags small)

abbrev projection : Map (extension (A := A) small) A := fst A (tags small)

def lifted (name : Map S A) : Map S (extension (A := A) small) where
  apply p := (name.apply p, (tag small).apply p)
  natural p sub := Prod.ext (name.natural p sub) ((tag small).natural p sub)

theorem projection_reads (name : Map S A) : (lifted small name).thenMap (projection small) = name := rfl

theorem lift_injective (name : Map S A) (n : Nat) : Function.Injective (@(lifted small name).apply n) := by
  intro p q same
  have almost := congrArg (fun x => ((x.2 n) (genericCube n)).down) same
  change some ((names small n).name (S.restrict p CubeSub.identity)) =
    some ((names small n).name (S.restrict q CubeSub.identity)) at almost
  have labelled := congrArg (names small n).read (Option.some.inj almost)
  exact (S.identity p).symm.trans (((names small n).reads_name _).symm.trans
    (labelled.trans (((names small n).reads_name _).trans (S.identity q))))

theorem extension_small (smallA : Small.{u} A) : Small.{u} (extension (A := A) small) :=
  fun d => (smallA d).product (tags_small small d)

private def observedWall {d : Nat} {face : Extent d} (wall : Partial (extension (A := A) small) face)
    (n : Nat) : Partial (chart small n) face where
  value sub active := (wall.value sub active).2 n
  natural sub next before after := congrArg (fun point => point.2 n) (wall.natural sub next before after)
  congruent same before after := congrArg (fun point => point.2 n) (wall.congruent same before after)

def projection_uniform : UniformFillers (over := projection (A := A) small) Cofibrations.original where
  lifts _ _ target wall boundary :=
    ⟨(target, fun n => fill (ULift.up none) (observedWall small wall n)), rfl,
      fun sub active => Prod.ext (boundary sub active).symm
        (funext fun n => fill_on (ULift.up none) (observedWall small wall n) sub active)⟩
  natural _ _ _ _ sub _ := by
    refine Prod.ext rfl (funext fun n => ?_)
    funext probe
    induction probe using Quot.ind with
    | mk q => rfl

variable {Q : Context.{u}} {over : Map A Q}

abbrev graphProjection := (projection (A := A) small).thenMap over

def graphKan (kan : Kan Cofibrations.original over) : Kan Cofibrations.original (graphProjection small (over := over)) :=
  DependentSum.composedKan kan (projection_uniform (A := A) small).kan

theorem first_preserves (kan : Kan Cofibrations.original over) :
    (DependentSum.projectsFirst over (projection (A := A) small)).Preserves (graphKan small kan) kan :=
  DependentSum.projectsFirst_preserves kan (projection_uniform (A := A) small).kan

end Resolve

end
end NatCubical.Glue.Sections.SignatureNativeUniformNameMonic
