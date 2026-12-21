import CubicalSignatureNativeArityMotionTables
import CubicalSignatureBrownDenominatorComparison

namespace NatCubical.Glue.Sections.SignatureNativePrefixTableUniformity

open BoundSides (CubeSub)
open DependentProduct (Section evaluate evaluate_eq evaluate_natural)
open SignatureNativeArityMotionTables (Tables mapTables mapTables_evaluate)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)

universe u

noncomputable section

private theorem equalSub {d e : Nat} {first next : CubeSub d e} (same : first = next) : CubeEquivalent first next :=
  fun axis val => congrArg (fun (sub : CubeSub d e) => (sub axis).erase.eval val) same

private theorem sameFill {A D : Presheaf.{u}} {move : Map A D} {cof : Cofibrations}
    (chosen : UniformFillers (over := move) cof) {d : Nat} {first next : D.At d}
    {face other : Extent d} {a : Partial A face} {b : Partial A other}
    (same : first = next) (extent : face = other) (walls : HEq a b) (left : cof.allows face) (right : cof.allows other)
    (oldFits : CubeLifting.OnCube move first a) (newFits : CubeLifting.OnCube move next b) :
    (chosen.lifts face left first a oldFits).value = (chosen.lifts other right next b newFits).value := by
  cases same
  cases extent
  cases walls
  rfl

variable {K Q A D : Presheaf.{u}} (q : Map Q K) {a : Map A Q} {b : Map D Q}
  (move : Map A D) (over : move.thenMap b = a)

private abbrev tableMap := mapTables q move over

section Slot

variable {d : Nat} {face : Extent d} (target : (Tables q b).At d) (wall : Partial (Tables q a) face)
  (fits : CubeLifting.OnCube (tableMap q move over) target wall)

include fits in
private theorem slotOnWall {e f : Nat} (sub : CubeSub d e) (slot : Q.At e)
    (named : q.apply slot = K.restrict target.1 sub) (next : CubeSub e f) (active : (face.pull sub).holds next) :
    q.apply (Q.restrict slot next) = (wall.value (sub.thenDo next) active).1 :=
  (q.natural slot next).symm.trans ((congrArg (fun value => K.restrict value next) named).trans
    ((K.compose target.1 sub next).trans (congrArg Sigma.fst (fits (sub.thenDo next) active)).symm))

/-- Evaluate the old partial table on the restricted original slot in
    every incoming probe of the actual pulled extent. -/
private def slotWall {e : Nat} (sub : CubeSub d e) (slot : Q.At e) (named : q.apply slot = K.restrict target.1 sub) :
    Partial A (face.pull sub) where
  value next active := evaluate (wall.value (sub.thenDo next) active) (Q.restrict slot next)
    (slotOnWall q move over target wall fits sub slot named next active)
  natural next future before after := by
    let reached := wall.value (sub.thenDo next) before
    let here := Q.restrict slot next
    have atHere := slotOnWall q move over target wall fits sub slot named next before
    have atLater := (q.natural here future).symm.trans (congrArg (fun value => K.restrict value future) atHere)
    have shape := (wall.natural (sub.thenDo next) future before (face.stable before future)).trans
      (wall.congruent (equalSub (cube_compose sub next future)) (face.stable before future) after)
    exact (evaluate_natural reached here atHere future atLater).trans
      (evaluate_eq shape (Q.compose slot next future) atLater
        (slotOnWall q move over target wall fits sub slot named (next.thenDo future) after))
  congruent same before after :=
    evaluate_eq (wall.congruent (same.before sub) before after) (Q.congruent slot same) _ _

private theorem evaluated_restrict {e : Nat} (sub : CubeSub d e) (slot : Q.At e)
    (named : q.apply slot = K.restrict target.1 sub) :
    evaluate ((Tables q b).restrict target sub) slot named = target.2.apply sub slot named :=
  target.2.congruent (equalSub (cube_right_identity sub)) slot _ _

private theorem slotFits {e : Nat} (sub : CubeSub d e) (slot : Q.At e)
    (named : q.apply slot = K.restrict target.1 sub) :
    CubeLifting.OnCube move (target.2.apply sub slot named) (slotWall q move over target wall fits sub slot named) := by
  intro f later active
  let prior := wall.value (sub.thenDo later) active
  let reaches := Q.restrict slot later
  let same := slotOnWall q move over target wall fits sub slot named later active
  have after : q.apply reaches = K.restrict target.1 (sub.thenDo later) :=
    same.trans (congrArg Sigma.fst (fits (sub.thenDo later) active))
  exact (mapTables_evaluate q move over prior reaches same).symm.trans
    ((evaluate_eq (fits (sub.thenDo later) active) rfl _ after).trans
      ((evaluated_restrict q target (sub.thenDo later) reaches after).trans
        (target.2.natural sub slot named later after).symm))

variable {cof : Cofibrations} (chosen : UniformFillers (over := move) cof) (allowed : cof.allows face)

private abbrev liftAt {e : Nat} (sub : CubeSub d e) (slot : Q.At e) (named : q.apply slot = K.restrict target.1 sub) :=
  chosen.lifts (face.pull sub) (cof.pull allowed sub) (target.2.apply sub slot named)
    (slotWall q move over target wall fits sub slot named) (slotFits q move over target wall fits sub slot named)

private theorem lift_natural {e f : Nat} (sub : CubeSub d e) (slot : Q.At e)
    (named : q.apply slot = K.restrict target.1 sub) (next : CubeSub e f)
    (after : q.apply (Q.restrict slot next) = K.restrict target.1 (sub.thenDo next)) :
    A.restrict (liftAt q move over target wall fits chosen allowed sub slot named).value next =
      (liftAt q move over target wall fits chosen allowed (sub.thenDo next) (Q.restrict slot next) after).value := by
  let first := slotWall q move over target wall fits sub slot named
  let later := slotWall q move over target wall fits (sub.thenDo next) (Q.restrict slot next) after
  have extents : (face.pull sub).pull next = face.pull (sub.thenDo next) := by
    apply Extent.ext_holds
    intro g probe
    change face.holds (sub.thenDo (next.thenDo probe)) ↔ face.holds ((sub.thenDo next).thenDo probe)
    rw [cube_compose]
  have walls : HEq (first.pull next) later := by
    apply Partial.values_heq extents
    intro g probe early late
    exact evaluate_eq (wall.congruent (equalSub (cube_compose sub next probe).symm) early late)
      (Q.compose slot next probe).symm
      (slotOnWall q move over target wall fits sub slot named (next.thenDo probe) early)
      (slotOnWall q move over target wall fits (sub.thenDo next) (Q.restrict slot next) after probe late)
  have pulled : CubeLifting.OnCube move (D.restrict (target.2.apply sub slot named) next) (first.pull next) :=
    fun probe active => ((slotFits q move over target wall fits sub slot named) (next.thenDo probe) active).trans
      (D.compose (target.2.apply sub slot named) next probe).symm
  exact (chosen.natural (cof.pull allowed sub) (target.2.apply sub slot named) first
    (slotFits q move over target wall fits sub slot named) next pulled).trans
    (sameFill chosen (target.2.natural sub slot named next after) extents walls _ _ pulled
      (slotFits q move over target wall fits (sub.thenDo next) (Q.restrict slot next) after))

private theorem lift_congruent {e : Nat} {sub next : CubeSub d e} (same : CubeEquivalent sub next) (slot : Q.At e)
    (named : q.apply slot = K.restrict target.1 sub) (after : q.apply slot = K.restrict target.1 next) :
    (liftAt q move over target wall fits chosen allowed sub slot named).value =
      (liftAt q move over target wall fits chosen allowed next slot after).value := by
  have extents : face.pull sub = face.pull next := Extent.ext_holds fun probe => face.congruent (same.after probe)
  have walls : HEq (slotWall q move over target wall fits sub slot named)
      (slotWall q move over target wall fits next slot after) := by
    apply Partial.values_heq extents
    intro f probe early late
    exact evaluate_eq (wall.congruent (same.after probe) early late) rfl
      (slotOnWall q move over target wall fits sub slot named probe early)
      (slotOnWall q move over target wall fits next slot after probe late)
  exact sameFill chosen (target.2.congruent same slot named after) extents walls _ _
    (slotFits q move over target wall fits sub slot named) (slotFits q move over target wall fits next slot after)

private def fillSection : Section q a target.1 where
  apply sub slot named := (liftAt q move over target wall fits chosen allowed sub slot named).value
  atArgument sub slot named :=
    (congrArg (fun map => map.apply (liftAt q move over target wall fits chosen allowed sub slot named).value) over).symm.trans
      ((congrArg b.apply (liftAt q move over target wall fits chosen allowed sub slot named).over).trans
        (target.2.atArgument sub slot named))
  natural := lift_natural q move over target wall fits chosen allowed
  congruent := lift_congruent q move over target wall fits chosen allowed

private theorem section_agrees {e : Nat} (sub : CubeSub d e) (active : face.holds sub) :
    (Tables q a).restrict ⟨target.1, fillSection q move over target wall fits chosen allowed⟩ sub = wall.value sub active := by
  have bases := (congrArg Sigma.fst (fits sub active)).symm
  refine Sigma.ext bases (Section.dependent_ext bases ?_)
  intro f probe slot before after
  let s := sub.thenDo probe
  have atS : q.apply slot = K.restrict target.1 s := before.trans (K.compose target.1 sub probe)
  let lifted := liftAt q move over target wall fits chosen allowed s slot atS
  have shown : (face.pull s).holds CubeSub.identity :=
    (congrArg face.holds (cube_right_identity s)).symm ▸ face.stable active probe
  have reads := ((A.identity lifted.value).symm.trans (lifted.agrees CubeSub.identity shown))
  have walk := (wall.congruent (equalSub (cube_right_identity s)) shown (face.stable active probe)).trans
    (wall.natural sub probe active (face.stable active probe)).symm
  exact reads.trans ((evaluate_eq walk (Q.identity slot)
      (slotOnWall q move over target wall fits s slot atS CubeSub.identity shown) after).trans
    ((wall.value sub active).2.congruent (equalSub (cube_right_identity probe)) slot _ after))

end Slot

/-- Dependent external tabulation preserves chosen uniform lifts along its
    actual map. Each generalized slot is filled on the pulled original face,
    retaining the same prescribed external coordinate in every degree. -/
def tableUniform {cof : Cofibrations} (chosen : UniformFillers (over := move) cof) :
    UniformFillers (over := tableMap q move over) cof where
  lifts _ allowed target wall fits :=
    ⟨⟨target.1, fillSection q move over target wall fits chosen allowed⟩,
      Sigma.ext rfl (heq_of_eq (Section.ext fun sub slot named =>
        (liftAt q move over target wall fits chosen allowed sub slot named).over)),
      section_agrees q move over target wall fits chosen allowed⟩
  natural {d e face} allowed target wall fits sub nextFits := by
    refine Sigma.ext rfl (heq_of_eq (Section.ext ?_))
    intro f probe slot named
    let start := sub.thenDo probe
    let oldNamed : q.apply slot = K.restrict target.1 start := named.trans (K.compose target.1 sub probe)
    have extents : face.pull start = (face.pull sub).pull probe := by
      apply Extent.ext_holds
      intro g last
      change face.holds (start.thenDo last) ↔ face.holds (sub.thenDo (probe.thenDo last))
      rw [cube_compose]
    have walls : HEq (slotWall q move over target wall fits start slot oldNamed)
        (slotWall q move over ((Tables q b).restrict target sub) (wall.pull sub) nextFits probe slot named) := by
      apply Partial.values_heq extents
      intro g last earlier later
      exact evaluate_eq (wall.congruent (equalSub (cube_compose sub probe last)) earlier later) rfl
        (slotOnWall q move over target wall fits start slot oldNamed last earlier)
        (slotOnWall q move over ((Tables q b).restrict target sub) (wall.pull sub) nextFits probe slot named last later)
    exact sameFill chosen rfl extents walls _ _ (slotFits q move over target wall fits start slot oldNamed)
      (slotFits q move over ((Tables q b).restrict target sub) (wall.pull sub) nextFits probe slot named)

end
end NatCubical.Glue.Sections.SignatureNativePrefixTableUniformity
