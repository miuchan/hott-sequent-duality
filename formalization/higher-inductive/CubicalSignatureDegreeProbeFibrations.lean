import CubicalSignatureAdaptiveCoverLifting
import CubicalPresheafFilling
import CubicalSignatureIdentityCompiler

namespace NatCubical.Glue.Sections.SignatureDegreeProbeFibrations

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u

noncomputable section

abbrev Probe (d rank : Nat) := (representable d).At rank

private def generic (rank : Nat) : Probe rank rank := Quot.mk _ CubeSub.identity

private def pre {d e : Nat} (sub : CubeSub d e) (probe : Probe e rank) : Probe d rank :=
  Quot.lift (fun next => Quot.mk _ (sub.thenDo next))
    (fun _ _ equal => Quot.sound (equal.before sub)) probe

variable (A : Context.{u}) (rank : Nat)

/-- Over every base cube keep a Boolean function of all substitutions
    from the tested degree into that cube. -/
def labels : Context.{u} where
  At d := A.At d × (Probe d rank → Bool)
  restrict value sub := (A.restrict value.1 sub, fun probe => value.2 (pre sub probe))
  identity value := Prod.ext (A.identity value.1) (by
    funext probe
    induction probe using Quot.ind with
    | mk chosen => rfl)
  compose value one next := Prod.ext (A.compose value.1 one next) (by
    funext probe
    induction probe using Quot.ind with
    | mk chosen =>
      change value.2 (Quot.mk _ (one.thenDo (next.thenDo chosen))) =
        value.2 (Quot.mk _ ((one.thenDo next).thenDo chosen))
      rw [cube_compose])
  congruent := fun {_ _} value {_ _} same => Prod.ext (A.congruent value.1 same) (by
    funext probe
    induction probe using Quot.ind with
    | mk chosen => exact congrArg value.2 (Quot.sound (same.after chosen)))

def projection : Map (labels A rank) A := ⟨Prod.fst, fun _ _ => rfl⟩

private def read {d : Nat} (value : (labels A rank).At d) (probe : Probe d rank) := value.2 probe

private theorem read_generic {d : Nat} (value : (labels A rank).At d) (sub : CubeSub d rank) :
    read A rank ((labels A rank).restrict value sub) (generic rank) = read A rank value (Quot.mk _ sub) := by
  change value.2 (Quot.mk _ (sub.thenDo CubeSub.identity)) = value.2 (Quot.mk _ sub)
  rw [cube_right_identity]

private def fillLabels {d : Nat} (box : Box (projection A rank) d) : Probe d rank → Bool :=
  fun probe => Quot.lift
    (fun sub => by
      classical
      exact if active : box.extent.holds sub then read A rank ((box.side.endpoint true).value sub active) (generic rank)
        else false)
    (fun first next equal => by
      classical
      by_cases active : box.extent.holds first
      · have later := (box.extent.congruent equal).mp active
        rw [dite_eq_left active, dite_eq_left later]
        exact congrArg (fun v => read A rank v (generic rank)) ((box.side.endpoint true).congruent equal active later)
      · have later : ¬ box.extent.holds next := fun shown => active ((box.extent.congruent equal).mpr shown)
        rw [dite_eq_right active, dite_eq_right later]) probe

private theorem fill_first {d : Nat} (box : Box (projection A rank) d) (active : box.extent.holds CubeSub.identity) :
    ((box.side.endpoint true).value CubeSub.identity active).1 = box.upper := by
  have before := congrArg (fun point => A.restrict point (CubeSub.close true)) (box.sideAt CubeSub.identity active)
  exact before.trans ((Box.end_restrict box.parameter CubeSub.identity true).symm.trans (A.identity box.upper))

private theorem fill_full {d : Nat} (box : Box (projection A rank) d) (active : box.extent.holds CubeSub.identity) :
    fillLabels A rank box = ((box.side.endpoint true).value CubeSub.identity active).2 := by
  funext probe
  induction probe using Quot.ind with
  | mk sub =>
    classical
    have visible : box.extent.holds sub := (cube_left_identity sub) ▸ (box.extent.stable active sub)
    change (if shown : box.extent.holds sub then read A rank ((box.side.endpoint true).value sub shown) (generic rank)
      else false) = _
    rw [dite_eq_left visible]
    have natural := (box.side.endpoint true).natural CubeSub.identity sub active (box.extent.stable active sub)
    exact (congrArg (fun term => read A rank term (generic rank)) natural).symm.trans (read_generic A rank _ sub)

/-- These tests have chosen uniform relative composition. Read a Boolean
    from the wall where the tested substitution sees it and use false elsewhere. -/
def kan : Kan Cofibrations.original (projection A rank) where
  compose box _ := (box.upper, fillLabels A rank box)
  atUpper _ _ := rfl
  natural box _ sub := Prod.ext (Box.end_restrict box.parameter sub true) (by
    funext probe
    induction probe using Quot.ind with
    | mk chosen => rfl)
  full box _ active := Prod.ext (fill_first A rank box active).symm (fill_full A rank box active)

def smallDisplay : Displayed.{u+1,u} A where
  fibre {d} _ := ULift.{u} (Probe d rank → Bool)
  restrict value sub := ⟨fun probe => value.down (pre sub probe)⟩
  identity value := heq_of_eq (ULift.ext (by
    funext probe
    induction probe using Quot.ind with
    | mk selected => rfl))
  compose value one next := heq_of_eq (ULift.ext (by
    funext probe
    induction probe using Quot.ind with
    | mk chosen =>
      change value.down (Quot.mk _ (one.thenDo (next.thenDo chosen))) =
        value.down (Quot.mk _ ((one.thenDo next).thenDo chosen))
      rw [cube_compose]))
  congruent {_ _ _} value {_ _} same := heq_of_eq (ULift.ext (by
    funext probe
    induction probe using Quot.ind with
    | mk chosen => exact congrArg value.down (Quot.sound (same.after chosen))))

/-- The probes are genuine small displays in the original universe. -/
def displayIso : Iso (smallDisplay A rank).total (labels A rank) where
  forward := ⟨fun point => (point.1, point.2.down), fun _ _ => rfl⟩
  backward := ⟨fun point => ⟨point.1, ⟨point.2⟩⟩, fun _ _ => rfl⟩
  backward_forward := fun ⟨_, ⟨_⟩⟩ => rfl
  forward_backward := fun ⟨_, _⟩ => rfl

def smallKan : Fibrant.{u+1,u} A :=
  ⟨smallDisplay A rank, (displayIso A rank).readKan _ (kan A rank)⟩

section Evaluate

variable {X : Context.{u}} (over : Map X A)

abbrev OverMap := {move : Map X (labels A rank) // move.thenMap (projection A rank) = over}

/-- A map over the base records exactly an arbitrary degree-rank
    Boolean function. The full map is its restriction along probes. -/
def name (label : X.At rank → Bool) : OverMap A rank over :=
  ⟨{
    apply point := (over.apply point, fun probe => Quot.lift (fun sub => label (X.restrict point sub))
      (fun _ _ same => congrArg label (X.congruent point same)) probe)
    natural point sub := Prod.ext (over.natural point sub) (by
      funext probe
      induction probe using Quot.ind with
      | mk selected => exact congrArg label (X.compose point sub selected).symm)
  }, rfl⟩

def observe (move : OverMap A rank over) : X.At rank → Bool :=
  fun point => read A rank (move.val.apply point) (generic rank)

theorem observe_name (label : X.At rank → Bool) :
    observe A rank over (name A rank over label) = label := by
  funext point
  exact congrArg label (X.identity point)

theorem name_observe (move : OverMap A rank over) :
    name A rank over (observe A rank over move) = move := by
  apply Subtype.ext
  apply Map.equal_of_apply_eq
  intro d point
  apply Prod.ext
  · exact (congrArg (fun map => map.apply point) move.property).symm
  · funext probe
    induction probe using Quot.ind with
    | mk sub =>
      exact (congrArg (fun term => read A rank term (generic rank)) (move.val.natural point sub)).symm.trans
        (read_generic A rank _ sub)

end Evaluate

variable {A} {X Y : Context.{u}} {first : Map X A} {next : Map Y A}
  (unit : Map X Y) (over : unit.thenMap next = first)

def precompose (rank : Nat) (move : OverMap A rank next) : OverMap A rank first :=
  ⟨unit.thenMap move.val, (congrArg unit.thenMap move.property).trans over⟩

structure Bijective {S : Type u} {T : Type u} (f : S → T) : Prop where
  injective : ∀ {first next}, f first = f next → first = next
  surjective : ∀ value, ∃ point, f point = value

private theorem rank_bijective (degree : Nat)
    (test : Bijective (precompose unit over degree)) :
    Bijective (fun point : X.At degree => unit.apply point) := by
  classical
  constructor
  · intro one two same
    let label := fun point : X.At degree => decide (point = one)
    obtain ⟨extension, found⟩ := test.2 (name A degree first label)
    have agrees := (congrArg (observe A degree first) found).trans (observe_name A degree first label)
    have values : label one = label two :=
      (congrFun agrees one).symm.trans ((congrArg (observe A degree next extension) same).trans (congrFun agrees two))
    have atOne : label one = true := decide_eq_true rfl
    have atTwo : label two = true := values.symm.trans atOne
    exact (of_decide_eq_true atTwo).symm
  · intro value
    apply Classical.byContradiction
    intro no
    let delta := fun point : Y.At degree => decide (point = value)
    let zero := fun _ : Y.At degree => false
    have preEqual : ∀ point : X.At degree, delta (unit.apply point) = zero (unit.apply point) :=
      fun point => decide_eq_false fun same => no ⟨point, same⟩
    have namesEqual : precompose unit over degree (name A degree next delta) =
        precompose unit over degree (name A degree next zero) := by
      rw [← name_observe A degree first (precompose unit over degree (name A degree next delta)),
        ← name_observe A degree first (precompose unit over degree (name A degree next zero))]
      apply congrArg (name A degree first)
      funext point
      exact (congrFun (observe_name A degree next delta) (unit.apply point)).trans
        ((preEqual point).trans (congrFun (observe_name A degree next zero) (unit.apply point)).symm)
    have absurd := congrFun ((observe_name A degree next delta).symm.trans
      ((congrArg (observe A degree next) (test.1 namesEqual)).trans (observe_name A degree next zero))) value
    exact Bool.noConfusion ((show delta value = true from decide_eq_true rfl).symm.trans absurd)

variable (tests : ∀ rank : Nat, Bijective (precompose unit over rank))

/-- A map inducing a bijection into every relative Boolean probe
    fibration is an isomorphism of the actual underlying presheaves. -/
def iso : Iso X Y where
  forward := unit
  backward := ⟨fun {d} point => Classical.choose ((rank_bijective unit over d (tests d)).2 point), by
    intro d e point sub
    apply (rank_bijective unit over e (tests e)).1
    exact (((unit.natural _ sub).symm).trans
      (congrArg (fun value => Y.restrict value sub) (Classical.choose_spec ((rank_bijective unit over d (tests d)).2 point)))).trans
        (Classical.choose_spec ((rank_bijective unit over e (tests e)).2 (Y.restrict point sub))).symm⟩
  backward_forward {d} point :=
    (rank_bijective unit over d (tests d)).1
      (Classical.choose_spec ((rank_bijective unit over d (tests d)).2 (unit.apply point)))
  forward_backward {d} point := Classical.choose_spec ((rank_bijective unit over d (tests d)).2 point)

/-- Any strict fibrant reflection with ordinary maps would have to
    preserve the raw object itself. Only the probe fibrations are used. -/
def reflectedKan (targetKan : Kan Cofibrations.original next) : Kan Cofibrations.original first := by
  let read := iso unit over tests
  have connects : read.over first = next := by
    apply Map.equal_of_apply_eq
    intro d point
    exact (congrArg (fun name => name.apply (read.backward.apply point)) over).symm.trans
      (congrArg next.apply (read.forward_backward point))
  exact read.readKan first (connects.symm ▸ targetKan)

end
end NatCubical.Glue.Sections.SignatureDegreeProbeFibrations
