import CubicalSignatureNativeGuardedCellFilling

namespace NatCubical.Glue.Sections.SignatureNativePrescribedResolutionFibres

open BoundSides (CubeSub)
open SignatureNativeGuardedCellFilling (faceContext inclusion partialAt partialAt_over)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)

universe u

noncomputable section

variable {A B : Presheaf.{u}} (over : Map A B) (face : CofibrantParameterFace Cofibrations.original B)
  (prescribed : Map (faceContext face) A)

/-- Impose the given section at every probe where the original guard holds.
The entire cubical member is retained. -/
def Respects {d : Nat} (member : A.At d) : Prop :=
  ∀ {e} (probe : CubeSub d e) (visible : face.Holds (over.apply (A.restrict member probe))),
    A.restrict member probe = prescribed.apply ⟨over.apply (A.restrict member probe), visible⟩

def respectingFace : Face A where
  holds := Respects over face prescribed
  stable {d e point} checked sub := by
    intro r probe visible
    have same := A.compose point sub probe
    have alsoVisible : face.Holds (over.apply (A.restrict point (sub.thenDo probe))) :=
      (congrArg (fun value => face.Holds (over.apply value)) same) ▸ visible
    exact same.trans ((checked _ alsoVisible).trans (congrArg prescribed.apply (Subtype.ext (congrArg over.apply same.symm))))

abbrev Total := (respectingFace over face prescribed).context

def forget : Map (Total over face prescribed) A := ⟨Subtype.val, fun _ _ => rfl⟩

abbrev projection := (forget over face prescribed).thenMap over

theorem reads {d : Nat} (point : (Total over face prescribed).At d)
    (visible : face.Holds ((projection over face prescribed).apply point)) :
    point.val = prescribed.apply ⟨(projection over face prescribed).apply point, visible⟩ := by
  have same := A.identity point.val
  change face.Holds (over.apply point.val) at visible
  have alsoVisible : face.Holds (over.apply (A.restrict point.val CubeSub.identity)) :=
    (congrArg (fun value => face.Holds (over.apply value)) same).symm ▸ visible
  exact same.symm.trans ((point.property _ alsoVisible).trans (congrArg prescribed.apply (Subtype.ext (congrArg over.apply same))))

variable (splits : prescribed.thenMap over = inclusion face)

include splits in
theorem prescribed_respects {d : Nat} (point : (faceContext face).At d) :
    Respects over face prescribed (prescribed.apply point) := by
  intro e probe visible
  have chosen := prescribed.natural point probe
  have base := congrArg (fun map : Map (faceContext face) B => map.apply ((faceContext face).restrict point probe)) splits
  exact chosen.trans (congrArg prescribed.apply (Subtype.ext (base.symm.trans (congrArg over.apply chosen.symm))))

def pin : Map (faceContext face) (Total over face prescribed) where
  apply point := ⟨prescribed.apply point, prescribed_respects over face prescribed splits point⟩
  natural point sub := Subtype.ext (prescribed.natural point sub)

theorem pin_over : (pin over face prescribed splits).thenMap (projection over face prescribed) = inclusion face := splits

section Lift

variable {d : Nat} {wall : Extent d} (allowed : Cofibrations.original.allows wall) (base : B.At d)
  (outside : Partial (Total over face prescribed) wall)
  (fit : CubeLifting.OnCube (projection over face prescribed) base outside)

private def originalWall : Partial A wall where
  value probe active := (outside.value probe active).val
  natural probe sub active after := congrArg Subtype.val (outside.natural probe sub active after)
  congruent same active after := congrArg Subtype.val (outside.congruent same active after)

include fit in
private theorem shared {e : Nat} (probe : CubeSub d e) (onGuard : (face.extent base).holds probe)
    (onWall : wall.holds probe) :
    (partialAt face prescribed base).value probe onGuard = (originalWall over face prescribed outside).value probe onWall := by
  have index := fit probe onWall
  let point := outside.value probe onWall
  have visible : face.Holds ((projection over face prescribed).apply point) :=
    index.symm ▸ (face.restriction_holds base probe).mpr onGuard
  exact (congrArg prescribed.apply (Subtype.ext index.symm)).trans (reads over face prescribed point visible).symm

private local instance {k l : Nat} (extent : Extent k) (probe : CubeSub k l) : Decidable (extent.holds probe) :=
  Classical.propDecidable _

private def patched : Partial A ((face.extent base).union wall) :=
  (partialAt face prescribed base).union (originalWall over face prescribed outside) (shared over face prescribed base outside fit)

include splits in
private theorem patched_over : CubeLifting.OnCube over base (patched over face prescribed base outside fit) := by
  intro e probe active
  rcases active with inside | onWall
  · exact (congrArg over.apply (Partial.union_left _ _ (shared over face prescribed base outside fit) probe inside)).trans
      (partialAt_over face prescribed (Map.identityMap B) splits base probe inside)
  · exact (congrArg over.apply (Partial.union_right _ _ (shared over face prescribed base outside fit) probe onWall)).trans (fit probe onWall)

variable (uniform : UniformFillers (over := over) Cofibrations.original)

private def lifted := uniform.lifts ((face.extent base).union wall)
  (Cofibrations.original.union (face.allows base) allowed) base (patched over face prescribed base outside fit)
  (patched_over over face prescribed splits base outside fit)

private theorem lifted_agrees {e : Nat} (probe : CubeSub d e) (onGuard : (face.extent base).holds probe) :
    A.restrict (lifted over face prescribed splits allowed base outside fit uniform).value probe =
      (partialAt face prescribed base).value probe onGuard :=
  ((lifted over face prescribed splits allowed base outside fit uniform).agrees probe (.inl onGuard)).trans
    (Partial.union_left _ _ (shared over face prescribed base outside fit) probe onGuard)

private theorem lifted_respects : Respects over face prescribed (lifted over face prescribed splits allowed base outside fit uniform).value := by
  intro e probe active
  let outcome := lifted over face prescribed splits allowed base outside fit uniform
  have baseAt : over.apply (A.restrict outcome.value probe) = B.restrict base probe :=
    (over.natural outcome.value probe).symm.trans (congrArg (fun value => B.restrict value probe) outcome.over)
  have onGuard := (face.restriction_holds base probe).mp (baseAt ▸ active)
  exact (lifted_agrees over face prescribed splits allowed base outside fit uniform probe onGuard).trans
    (congrArg prescribed.apply (Subtype.ext baseAt.symm))

private def fill : CubeLifting.Fill (projection over face prescribed) base outside where
  value := ⟨(lifted over face prescribed splits allowed base outside fit uniform).value,
    lifted_respects over face prescribed splits allowed base outside fit uniform⟩
  over := (lifted over face prescribed splits allowed base outside fit uniform).over
  agrees probe active := Subtype.ext (((lifted over face prescribed splits allowed base outside fit uniform).agrees
    probe (.inr active)).trans (Partial.union_right _ _ (shared over face prescribed base outside fit) probe active))

private theorem lift_congr {goal : B.At d} {left right : Extent d} {one : Partial A left} {two : Partial A right}
    (extents : left = right) (walls : HEq one two) (firstAllowed : Cofibrations.original.allows left)
    (nextAllowed : Cofibrations.original.allows right) (firstOver : CubeLifting.OnCube over goal one)
    (nextOver : CubeLifting.OnCube over goal two) :
    (uniform.lifts left firstAllowed goal one firstOver).value = (uniform.lifts right nextAllowed goal two nextOver).value := by
  cases extents
  cases walls
  rfl

private theorem patch_extent {e : Nat} (change : CubeSub d e) :
    (((face.extent base).union wall).pull change) =
      (face.extent (B.restrict base change)).union (wall.pull change) := by
  apply Extent.ext_holds
  intro r probe
  change (face.extent base).holds (change.thenDo probe) ∨ wall.holds (change.thenDo probe) ↔
    (face.extent (B.restrict base change)).holds probe ∨ wall.holds (change.thenDo probe)
  exact or_congr (Iff.of_eq (congrArg (fun extent => extent.holds probe) (face.pull base change))) Iff.rfl

private theorem patch_pull {e : Nat} (change : CubeSub d e)
    (after : CubeLifting.OnCube (projection over face prescribed) (B.restrict base change) (outside.pull change)) :
    HEq ((patched over face prescribed base outside fit).pull change)
      (patched over face prescribed (B.restrict base change) (outside.pull change) after) := by
  apply Partial.values_heq (patch_extent face base change)
  intro r probe before next
  let atBase := B.restrict base change
  by_cases guard : (face.extent base).holds (change.thenDo probe)
  · have guardAfter := (Iff.of_eq (congrArg (fun extent => extent.holds probe) (face.pull base change))).mp guard
    exact (Partial.union_left _ _ (shared over face prescribed base outside fit) _ guard).trans
      ((congrArg prescribed.apply (Subtype.ext (B.compose base change probe).symm)).trans
        (Partial.union_left _ _ (shared over face prescribed atBase (outside.pull change) after) _ guardAfter).symm)
  · have visible := before.resolve_left guard
    exact (Partial.union_right _ _ (shared over face prescribed base outside fit) _ visible).trans
      (Partial.union_right _ _ (shared over face prescribed atBase (outside.pull change) after) _ visible).symm

private theorem filled_natural {e : Nat} (change : CubeSub d e)
    (after : CubeLifting.OnCube (projection over face prescribed) (B.restrict base change) (outside.pull change)) :
    (Total over face prescribed).restrict (fill over face prescribed splits allowed base outside fit uniform).value change =
      (fill over face prescribed splits (Cofibrations.original.pull allowed change) (B.restrict base change)
        (outside.pull change) after uniform).value := by
  apply Subtype.ext
  let unionAllowed := Cofibrations.original.union (face.allows base) allowed
  let old : CubeLifting.OnCube over base (patched over face prescribed base outside fit) :=
    patched_over over face prescribed splits base outside fit
  let moved : CubeLifting.OnCube over (B.restrict base change) ((patched over face prescribed base outside fit).pull change) :=
    fun probe active => (old (change.thenDo probe) active).trans (B.compose base change probe).symm
  have chart := patch_pull over face prescribed base outside fit change after
  exact (uniform.natural unionAllowed base _ old change moved).trans
    (lift_congr over uniform (patch_extent face base change) chart (Cofibrations.original.pull unionAllowed change)
      (Cofibrations.original.union (face.allows (B.restrict base change)) (Cofibrations.original.pull allowed change))
      moved (patched_over over face prescribed splits (B.restrict base change) (outside.pull change) after))

end Lift

/-- Prescribing the original guard leaves the projection uniformly liftable.
A lift uses the union of the incoming walls and the guarded section. -/
def uniform (chosen : UniformFillers (over := over) Cofibrations.original) :
    UniformFillers (over := projection over face prescribed) Cofibrations.original where
  lifts _ allowed base outside fit := fill over face prescribed splits allowed base outside fit chosen
  natural allowed base outside fit change after :=
    filled_natural over face prescribed splits allowed base outside fit chosen change after

end
end NatCubical.Glue.Sections.SignatureNativePrescribedResolutionFibres
