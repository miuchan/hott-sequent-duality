import CubicalSignatureNativeLocalSystemKan
import CubicalSignatureNativeSetTransportProfiles
import CubicalVertexLabelKernel

namespace NatCubical.Glue.Sections.SignatureNativeLocalSystemMonodromy

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Arrow Model)
open SignatureNativeVerticalEndpointRigidity (VerticalEndpointsEqual)
open SignatureNativeLocalSystemKan (LowerBijections)
open SignatureNativeSetTransportProfiles (discrete)
open VertexLabelKernel (Vertex pre pre_congruent evaluate_subst)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels

universe u

noncomputable section

private def zero (d : Nat) : Vertex d := fun _ => false

private theorem pre_comp {d e k : Nat} (first : CubeSub d e) (next : CubeSub e k) (point : Vertex k) :
    pre (first.thenDo next) point = pre first (pre next point) :=
  funext fun name => evaluate_subst (first name) next point

private theorem cancel_middle (a b c : Bool) :
    Bool.xor (Bool.xor a c) (Bool.xor b c) = Bool.xor a b := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem act_comp (a b c : Bool) :
    Bool.xor (Bool.xor a b) (Bool.xor c b) = Bool.xor a c := cancel_middle a c b

private abbrev Based (d : Nat) := { label : Vertex d → Bool // label (zero d) = false }

private def shift {d e : Nat} (label : Based d) (sub : CubeSub d e) : Based e :=
  ⟨fun point => Bool.xor (label.val (pre sub point)) (label.val (pre sub (zero e))), by
    change Bool.xor (label.val (pre sub (zero e))) (label.val (pre sub (zero e))) = false
    cases label.val (pre sub (zero e)) <;> rfl⟩

/-- A normalized vertex labelling describes pairwise differences of
Boolean labels. It has one vertex and a loop with nonzero difference. -/
def base : Context.{u} where
  At d := ULift.{u+1} (Based d)
  restrict label sub := ⟨shift label.down sub⟩
  identity label := congrArg ULift.up (Subtype.ext (funext fun point => by
    change Bool.xor (label.down.val point) (label.down.val (zero _)) = label.down.val point
    rw [label.down.property]
    cases label.down.val point <;> rfl))
  compose label first next := congrArg ULift.up (Subtype.ext (funext fun point => by
    change Bool.xor (Bool.xor (label.down.val (pre first (pre next point))) (label.down.val (pre first (zero _))))
        (Bool.xor (label.down.val (pre first (pre next (zero _)))) (label.down.val (pre first (zero _)))) =
      Bool.xor (label.down.val (pre (first.thenDo next) point)) (label.down.val (pre (first.thenDo next) (zero _)))
    rw [pre_comp, pre_comp, cancel_middle]))
  congruent {_ e} label {first next} same := congrArg ULift.up (Subtype.ext (funext fun point => by
    change Bool.xor (label.down.val (pre first point)) (label.down.val (pre first (zero e))) =
      Bool.xor (label.down.val (pre next point)) (label.down.val (pre next (zero e)))
    rw [pre_congruent same point, pre_congruent same (zero e)]))

/-- The native double cover moves a label by the difference from
the previous distinguished vertex to the new one. -/
def display : Displayed.{u+1,u} base.{u} where
  fibre _ := ULift.{u} Bool
  restrict {_ e label} value sub := ⟨Bool.xor value.down (label.down.val (pre sub (zero e)))⟩
  identity {d label} value := heq_of_eq (congrArg ULift.up (by
    change Bool.xor value.down (label.down.val (zero d)) = value.down
    rw [label.down.property]
    cases value.down <;> rfl))
  compose {_ e k label} value first next := heq_of_eq (congrArg ULift.up (by
    change Bool.xor (Bool.xor value.down (label.down.val (pre first (zero e))))
        (Bool.xor (label.down.val (pre first (pre next (zero k)))) (label.down.val (pre first (zero e)))) =
      Bool.xor value.down (label.down.val (pre (first.thenDo next) (zero k)))
    rw [pre_comp, act_comp]))
  congruent {_ e label} value {first next} same := heq_of_eq (congrArg ULift.up (by
    change Bool.xor value.down (label.down.val (pre first (zero e))) =
      Bool.xor value.down (label.down.val (pre next (zero e)))
    rw [pre_congruent same (zero e)]))

private theorem xor_twice (value flag : Bool) : Bool.xor (Bool.xor value flag) flag = value := by
  cases value <;> cases flag <;> rfl

/-- Every displayed restriction is an actual bijection. -/
theorem restriction_bijections {d e : Nat} (label : base.{u}.At d) (sub : CubeSub d e) :
    Function.Injective (fun v : display.fibre label => display.restrict v sub) ∧
      Function.Surjective (fun v : display.fibre label => display.restrict v sub) := by
  let flag := label.down.val (pre sub (zero e))
  constructor
  · intro p q same
    apply congrArg ULift.up
    exact (xor_twice p.down flag).symm.trans
      ((congrArg (fun value => Bool.xor value.down flag) same).trans (xor_twice q.down flag))
  · intro p
    exact ⟨⟨Bool.xor p.down flag⟩, congrArg ULift.up (xor_twice p.down flag)⟩

def cover : Model (base.{u}) :=
  SignatureNativeLocalSystemKan.fibrant display (fun label => restriction_bijections label (CubeSub.close false))

theorem rigid : VerticalEndpointsEqual (cover.{u}).family.projection :=
  SignatureNativeLocalSystemKan.rigid display (fun label => restriction_bijections label (CubeSub.close false))

def loop : base.{u}.At 1 := ⟨⟨fun v => v 0, rfl⟩⟩

def liftedLoop : (cover.{u}).family.total.At 1 := ⟨loop, ⟨false⟩⟩

theorem base_has_single_vertex (x y : base.{u}.At 0) : x = y := by
  apply congrArg ULift.up
  apply Subtype.ext
  funext v
  have same : v = zero 0 := funext fun i => Fin.elim0 i
  rw [same, x.down.property, y.down.property]

/-- The actual loop lift exchanges the two labels. This is a
nontrivial monodromy at a single base vertex. -/
theorem lift_endpoints_differ :
    (cover.{u}).family.total.restrict liftedLoop (CubeSub.close false) ≠
      (cover.{u}).family.total.restrict liftedLoop (CubeSub.close true) := by
  intro equal
  have flags := congrArg (fun p : (cover.{u}).family.total.At 0 => p.2.down) equal
  change false = true at flags
  exact Bool.noConfusion flags

/-- This double cover admits no strict embedding over its base into
any literal constant-set display. Thus the rigid family is outside
the previous constant-in-arity set class even up to isomorphism. -/
theorem noConstantChart (D : Type u) :
    ¬ ∃ f : Arrow (cover.{u}) (discrete base D), Function.Injective (@f.value.apply 0) := by
  rintro ⟨f, injective⟩
  let fam := (cover.{u}).family.total
  let lo := fam.restrict liftedLoop (CubeSub.close false)
  let hi := fam.restrict liftedLoop (CubeSub.close true)
  have label (side : Bool) :
      (f.value.apply (fam.restrict liftedLoop (CubeSub.close side))).2 = (f.value.apply liftedLoop).2 :=
    (congrArg (fun p : (discrete base D).family.total.At 0 => p.2)
      (f.value.natural liftedLoop (CubeSub.close side))).symm
  exact lift_endpoints_differ (injective (Sigma.ext
    (base_has_single_vertex (f.value.apply lo).1 (f.value.apply hi).1)
    (heq_of_eq ((label false).trans (label true).symm))))

end
end NatCubical.Glue.Sections.SignatureNativeLocalSystemMonodromy
