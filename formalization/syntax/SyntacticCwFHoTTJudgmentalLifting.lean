import SyntacticCwFHoTTJudgmentalPullbacks
import SyntacticCwFHoTTTelescopeInduction

namespace SyntacticCwF.HoTTComprehension.Judgmental

open HoTTJudgments (HasTerm TermEquality TypeEquality)

variable {X Y Z W : TelescopeContext}

def LeftLifts (i : Arrow X Y) (p : Arrow Z W) : Prop :=
  ∀ (upper : Arrow X Z) (lower : Arrow Y W), comp i lower = comp upper p →
    ∃ diagonal : Arrow Y Z, comp i diagonal = upper ∧ comp diagonal p = lower

namespace LeftLifts

theorem identity (i : Arrow X Y) : LeftLifts i (classOf (HoTTComprehension.identity W)) := by
  intro upper lower square
  exact ⟨lower, square.trans (category.then_id upper), category.then_id lower⟩

theorem compose {i : Arrow X Y} {A B C : TelescopeContext} {f : Arrow A B} {g : Arrow B C}
    (liftFirst : LeftLifts i f) (liftNext : LeftLifts i g) : LeftLifts i (comp f g) := by
  intro upper lower square
  obtain ⟨middle, readsUpper, readsLower⟩ := liftNext (comp upper f) lower
    (square.trans (category.assoc upper f g).symm)
  obtain ⟨diagonal, top, bottom⟩ := liftFirst upper middle readsUpper
  exact ⟨diagonal, top, (category.assoc diagonal f g).symm.trans ((congrArg (fun map => comp map g) bottom).trans readsLower)⟩

end LeftLifts

def ExtendsMembers (i : Hom X Y) : Prop :=
  ∀ (A : TypeAt Y) (a : TermAt (pullType A i)),
    ∃ value : TermAt A, TermEquality X.written (pullTerm i value).val a.val (pullType A i).val

def LiftsDisplays (i : Arrow X Y) : Prop :=
  ∀ {W : TelescopeContext} (R : TypeAt W), LeftLifts i (classOf (project R))

private theorem displayLiftRepresentatives {i : Hom X Y} (extending : ExtendsMembers i)
    (R : TypeAt W) (upper : Hom X (extend R)) (lower : Hom Y W)
    (square : CoordinatesEqual (thenDo i lower) (thenDo upper (project R))) :
    ∃ diagonal : Hom Y (extend R), CoordinatesEqual (thenDo i diagonal) upper ∧
      thenDo diagonal (project R) = lower := by
  let C := pullType R lower
  let upperValue := member R upper
  have compare := square.typeEquality R
  have substituted := congrArg Subtype.val (pullType_comp R lower i)
  have methodAt : HasTerm X.written upperValue.val (pullType C i).val :=
    substituted.symm ▸ upperValue.property.convert compare.symm
  let method : TermAt (pullType C i) := ⟨upperValue.val, methodAt⟩
  obtain ⟨value, computes⟩ := extending C method
  let diagonal := pair R lower value
  let back := thenDo i diagonal
  have previous : thenDo back (project R) = thenDo i lower := contexts.assoc _ _ _
  have last : TermEquality X.written (member R back).val (member R upper).val (pullType C i).val := computes
  have typeRead := (pullType_comp R lower i).trans (congrArg (pullType R) previous.symm)
  have lastAt : TermEquality X.written (member R back).val (member R upper).val (pullType R (thenDo back (project R))).val :=
    Eq.mp (congrArg (fun A : TypeAt X => TermEquality X.written (member R back).val (member R upper).val A.val) typeRead) last
  exact ⟨diagonal, CoordinatesEqual.extension_ext R (previous.symm ▸ square) lastAt, rfl⟩

theorem liftsDisplays_of_extends {i : Hom X Y} (extending : ExtendsMembers i) : LiftsDisplays (classOf i) := by
  intro W R upper lower square
  revert square
  refine Quotient.inductionOn₂ upper lower fun u l same => ?_
  have read : CoordinatesEqual (thenDo i l) (thenDo u (project R)) := class_eq_iff.mp same
  obtain ⟨diagonal, top, bottom⟩ := displayLiftRepresentatives extending R u l read
  exact ⟨classOf diagonal, class_eq_iff.mpr top, congrArg classOf bottom⟩

theorem extends_of_liftsDisplays {i : Hom X Y} (lifting : LiftsDisplays (classOf i)) : ExtendsMembers i := by
  intro A a
  let upper := pair A i a
  have square : comp (classOf i) (classOf (identity Y)) = comp (classOf upper) (classOf (project A)) :=
    congrArg classOf ((contexts.then_id i).trans (pair_project A i a).symm)
  obtain ⟨result, top, bottom⟩ := lifting A (classOf upper) (classOf (identity Y)) square
  let diagonal := representative result
  have baseRead : CoordinatesEqual (thenDo diagonal (project A)) (identity Y) := by
    apply class_eq_iff.mp
    change comp (classOf (representative result)) (classOf (project A)) = classOf (identity Y)
    rw [classOf_representative]
    exact bottom
  let valueAtIdentity : TermAt (pullType A (identity Y)) :=
    ⟨(member A diagonal).val, (member A diagonal).property.convert (baseRead.typeEquality A)⟩
  let value : TermAt A := ⟨valueAtIdentity.val, congrArg Subtype.val (pullType_identity A) ▸ valueAtIdentity.property⟩
  let normalized := pair A (identity Y) valueAtIdentity
  have normalizedRead : CoordinatesEqual diagonal normalized := by
    have compare := baseRead.pair (a := member A diagonal) (b := valueAtIdentity) (.refl (member A diagonal).property)
    rw [member_pair] at compare
    exact compare
  have squareRead : CoordinatesEqual (thenDo i diagonal) upper := by
    apply class_eq_iff.mp
    change comp (classOf i) (classOf (representative result)) = classOf upper
    rw [classOf_representative]
    exact top
  have computes := ((normalizedRead.pull i).symm.trans squareRead).member_congr A
  have lower : thenDo (thenDo i normalized) (project A) = i :=
    (contexts.assoc _ _ _).trans ((congrArg (thenDo i) (pair_project A (identity Y) valueAtIdentity)).trans (contexts.then_id i))
  have reads := congrArg (fun family : TypeAt X => TermEquality X.written (pullTerm i value).val a.val family.val)
    (congrArg (pullType A) lower)
  exact ⟨value, Eq.mp reads computes⟩

/-- A contextual path eliminator lifts in every quotient square against
    a dependent projection. The given square can commute by conversion. -/
theorem reflexivity_liftsDisplay {P : ContextPath contexts X} (elimination : PathElimination P)
    (R : TypeAt W) : LeftLifts (classOf P.refl) (classOf (project R)) :=
  liftsDisplays_of_extends (fun A a => ⟨elimination.fill A a, elimination.computes A a⟩) R

/-- The same left lifting property holds against every finite telescope of
    dependent projections on the judgmental quotient. -/
theorem reflexivity_liftsTelescope {P : ContextPath contexts X} (elimination : PathElimination P) :
    ∀ {E : TelescopeContext} (tower : Telescope comprehension W E), LeftLifts (classOf P.refl) (classOf tower.projection)
  | _, .empty => LeftLifts.identity _
  | _, .snoc prior A => (reflexivity_liftsDisplay elimination A).compose (reflexivity_liftsTelescope elimination prior)

theorem telescopeReflexivity_lifts {B E : TelescopeContext} (source : Telescope comprehension B X)
    (target : Telescope comprehension W E) :
    LeftLifts (classOf (telescopeInduction B source).path.refl) (classOf target.projection) :=
  reflexivity_liftsTelescope (telescopeInduction B source).eliminate target

end SyntacticCwF.HoTTComprehension.Judgmental
