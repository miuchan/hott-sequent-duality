import CubicalRussellLines
import CubicalRussellGlue
import CubicalPresheafLineEquivalence

namespace NatCubical.Glue.Sections

open BoundSides (CubeSub Dimension)

namespace Extent

variable (extent : Extent d)

def includeFace : Map extent.asFace.context (representable d) :=
  ⟨Subtype.val, fun _ _ => rfl⟩

def faceTest (truth : ∀ {e} (sub : CubeSub d e), Decidable (extent.holds sub)) : extent.asFace.Test where
  exposed := Quot.lift (fun sub => @decide _ (truth sub))
    (fun first next same => by
      let before := truth first
      let after := truth next
      by_cases old : extent.holds first
      · exact (@decide_eq_true _ before old).trans (@decide_eq_true _ after ((extent.congruent same).mp old)).symm
      · have notNext : ¬ extent.holds next := fun active => old ((extent.congruent same).mpr active)
        exact (@decide_eq_false _ before old).trans (@decide_eq_false _ after notNext).symm)
  exposed_iff parameter := by
    induction parameter using Quot.ind with
    | mk sub => exact iff_of_eq (@decide_eq_true_eq _ (truth sub))

theorem original_presentation (allowed : Cofibrations.original.allows extent) {e : Nat}
    (parameter : (representable d).At e) :
    ∃ guard : Dimension e, Extent.atParameter extent.asFace parameter = Extent.formula guard := by
  induction parameter using Quot.ind with
  | mk sub =>
    obtain ⟨guard, equal⟩ := allowed
    refine ⟨guard.subst sub, ?_⟩
    apply Extent.ext_holds
    intro f next
    change extent.holds (sub.thenDo next) ↔ (Extent.formula (guard.subst sub)).holds next
    rw [← equal, ← Extent.formula_pull]

end Extent

namespace Russell

/-- Actual input of universe composition, retaining the whole side
    code line and its equality to the restricted cap at zero. -/
structure CompositionInput (d : Nat) where
  cap : RussellCode.{u} d
  extent : Extent d
  allowed : Cofibrations.original.allows extent
  test : ∀ {e} (sub : CubeSub d e), Decidable (extent.holds sub)
  side : Wall russellUniverse.{u} extent
  lower : ∀ {e} (sub : CubeSub d e) (active : extent.holds sub),
    (side.endpoint false).value sub active = russellUniverse.restrict cap sub

namespace CompositionInput

variable (input : CompositionInput.{u} d)

abbrev exterior := input.extent.asFace.context
abbrev cylinder := input.extent.cylinder.asFace.context
abbrev lineType : Fibrant.{0,u} input.cylinder := lineOfWall input.side input.test
abbrev upperType : Fibrant.{0,u} input.exterior := input.lineType.reindex (input.extent.endMap true)
abbrev lowerType : Fibrant.{0,u} input.exterior := input.lineType.reindex (input.extent.endMap false)

theorem lowerCodeMap :
    (input.extent.endMap false).thenMap (input.side.lineMap input.test) =
      input.extent.includeFace.thenMap input.cap.classify := by
  apply Map.equal_of_apply_eq
  intro e parameter
  rcases parameter with ⟨parameter, active⟩
  induction parameter using Quot.ind with
  | mk sub =>
    exact (input.side.lineMap_end input.test sub active false).trans (input.lower sub active)

theorem lowerType_eq :
    input.lowerType = input.cap.reindex input.extent.includeFace := by
  let decodedFamily : Fibrant.{u+1,u} russellUniverse.{u} := ⟨decoded, decodedKan⟩
  change (decodedFamily.reindex (input.side.lineMap input.test)).reindex (input.extent.endMap false) = _
  rw [decodedFamily.reindex_compose, input.lowerCodeMap, ← decodedFamily.reindex_compose]
  exact congrArg (·.reindex input.extent.includeFace) (decodeFibrant_classify input.cap)

abbrev fromUpper := input.lineType.family.reindexFamilyMap (input.extent.endMap true)
abbrev fromLower := input.lineType.family.reindexFamilyMap (input.extent.endMap false)
abbrev lowerLift := input.lineType.family.reindexLift (input.extent.endMap false)

theorem upperMember_at {e : Nat} (value : input.upperType.family.total.At e) :
    input.lineType.family.projection.apply (input.fromUpper.value.apply value) =
      input.cylinder.restrict (input.extent.lineAt value.1) (CubeSub.close true) :=
  (input.fromUpper.over value).trans (input.extent.lineAt_end value.1 true).symm

def transported {e : Nat} (value : input.upperType.family.total.At e) : input.lineType.family.total.At e :=
  input.lineType.kan.lineBackward (input.extent.lineAt value.1) (input.fromUpper.value.apply value)
    (input.upperMember_at value)

theorem transported_at {e : Nat} (value : input.upperType.family.total.At e) :
    input.lineType.family.projection.apply (input.transported value) =
      (input.extent.endMap false).apply value.1 :=
  (input.lineType.kan.lineBackward_at _ _ _).trans (input.extent.lineAt_end value.1 false)

private theorem backward_equal {e : Nat}
    {first next : input.cylinder.At (e+1)} {before after : input.lineType.family.total.At e}
    (lines : first = next) (points : before = after)
    (beforeAt : input.lineType.family.projection.apply before = input.cylinder.restrict first (CubeSub.close true))
    (afterAt : input.lineType.family.projection.apply after = input.cylinder.restrict next (CubeSub.close true)) :
    input.lineType.kan.lineBackward first before beforeAt = input.lineType.kan.lineBackward next after afterAt := by
  subst next after
  rfl

theorem transported_natural {e f : Nat} (value : input.upperType.family.total.At e) (sub : CubeSub e f) :
    input.lineType.family.total.restrict (input.transported value) sub =
      input.transported (input.upperType.family.total.restrict value sub) := by
  let line := input.extent.lineAt value.1
  let member := input.fromUpper.value.apply value
  have boxAt := Box.end_restrict line sub true
  have atMoved : input.lineType.family.projection.apply (input.lineType.family.total.restrict member sub) =
      input.cylinder.restrict (input.cylinder.restrict line sub.lift) (CubeSub.close true) :=
    (input.lineType.family.projection.natural member sub).symm.trans
      ((congrArg (fun parameter => input.cylinder.restrict parameter sub) (input.upperMember_at value)).trans boxAt)
  exact (input.lineType.kan.lineBackward_natural line member (input.upperMember_at value) sub atMoved).trans
    (input.backward_equal (input.extent.lineAt_restrict value.1 sub) (input.fromUpper.value.natural value sub)
      atMoved (input.upperMember_at (input.upperType.family.total.restrict value sub)))

/-- Actual backwards transport in the decoded open line, from its upper
    endpoint to the original lower endpoint over the exterior face. -/
def backwardMap : Map input.upperType.family.total input.lowerType.family.total where
  apply value := input.lowerLift.lift value.1 (input.transported value) (input.transported_at value)
  natural value sub := by
    let previous := input.lowerLift.lift value.1 (input.transported value) (input.transported_at value)
    let after := input.upperType.family.total.restrict value sub
    apply input.lowerLift.ext
    · exact (input.lowerType.family.projection.natural previous sub).symm.trans
        ((congrArg (fun parameter => input.exterior.restrict parameter sub)
          (input.lowerLift.lift_parameter value.1 (input.transported value) (input.transported_at value))).trans
          (input.lowerLift.lift_parameter after.1 (input.transported after) (input.transported_at after)).symm)
    · exact (input.fromLower.value.natural previous sub).symm.trans
        ((congrArg (fun member => input.lineType.family.total.restrict member sub)
          (input.lowerLift.lift_value value.1 (input.transported value) (input.transported_at value))).trans
          ((input.transported_natural value sub).trans
            (input.lowerLift.lift_value after.1 (input.transported after) (input.transported_at after)).symm))

theorem backwardMap_parameter {e : Nat} (value : input.upperType.family.total.At e) :
    (input.backwardMap.apply value).1 = value.1 :=
  input.lowerLift.lift_parameter value.1 (input.transported value) (input.transported_at value)

def lowerToCap : FamilyMap input.lowerType.family.projection input.cap.family.projection input.extent.includeFace :=
  input.cap.family.realizedMap input.extent.includeFace (congrArg Fibrant.family input.lowerType_eq.symm)

/-- The actual data required by the CCHM formula for universe
    composition. The forward field of this Glue runs backwards along
    the original side line. -/
def glueData : Data.{0,u} (representable d) input.extent.asFace where
  Base := input.cap.family.total
  Part := input.upperType.family.total
  baseOver := input.cap.family.projection
  partOver := input.upperType.family.projection.thenMap input.extent.includeFace
  supported value := value.1.property
  forward := input.backwardMap.thenMap input.lowerToCap.value
  over value := (input.lowerToCap.over (input.backwardMap.apply value)).trans
    (congrArg (input.extent.includeFace.apply) (input.backwardMap_parameter value))

def glueCode (extension : Data.FibreExtension (data := input.glueData) (cof := Cofibrations.original)) :
    RussellCode.{u} d :=
  input.glueData.fibrantGlue (input.extent.faceTest input.test)
    input.cap.kan input.upperType.kan (input.extent.original_presentation input.allowed) extension

end CompositionInput
end Russell

end NatCubical.Glue.Sections
