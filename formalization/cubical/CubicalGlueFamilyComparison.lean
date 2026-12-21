import CubicalLiftedBoxes

namespace NatCubical.Glue.Sections

open BoundSides (CubeSub)

namespace Data

structure GlueComparison {source : Presheaf.{w}} {target : Presheaf.{z}}
    {sourceFace : Face source} {targetFace : Face target}
    (first : Data.{w,u} source sourceFace) (next : Data.{z,v} target targetFace)
    (change : Map source target) where
  face : ∀ {d} (parameter : source.At d), sourceFace.holds parameter ↔ targetFace.holds (change.apply parameter)
  base : FamilyMap first.baseOver next.baseOver change
  part : FamilyMap first.partOver next.partOver change
  forward : ∀ {d} (value : first.Part.At d),
    base.value.apply (first.forward.apply value) = next.forward.apply (part.value.apply value)

namespace GlueComparison

variable {source : Presheaf.{w}} {target : Presheaf.{z}} {sourceFace : Face source} {targetFace : Face target}
variable {first : Data.{w,u} source sourceFace} {next : Data.{z,v} target targetFace} {change : Map source target}
variable (map : GlueComparison first next change)

include map in
theorem sideActive {parameter : source.At d} (sub : CubeSub d e) :
    sourceFace.holds (source.restrict parameter sub) ↔ targetFace.holds (target.restrict (change.apply parameter) sub) :=
  (map.face (source.restrict parameter sub)).trans (by rw [change.natural])

def value {parameter : source.At d} (element : first.Value parameter) : next.Value (change.apply parameter) where
  base := map.base.value.apply element.base
  base_at := (map.base.over element.base).trans (congrArg change.apply element.base_at)
  pieces sub visible := map.part.value.apply (element.pieces sub ((map.sideActive sub).mpr visible))
  natural sub next _active _after :=
    (map.part.value.natural _ next).trans (congrArg map.part.value.apply (element.natural sub next _ _))
  congruent same _active _after := congrArg map.part.value.apply (element.congruent same _ _)
  agrees sub _active :=
    (map.forward _).symm.trans ((congrArg map.base.value.apply (element.agrees sub _)).trans
      (map.base.value.natural element.base sub).symm)

theorem value_restrict {parameter : source.At d} (element : first.Value parameter) (sub : CubeSub d e) :
    HEq ((map.value element).restrict sub) (map.value (element.restrict sub)) :=
  Value.heq_components (change.natural parameter sub) (map.base.value.natural element.base sub) (fun _ _ _ => rfl)

def familyMap : FamilyMap first.contextMap next.contextMap change where
  value :=
    { apply := fun element => ⟨change.apply element.1, map.value element.2⟩
      natural := fun element sub => Sigma.ext (change.natural element.1 sub) (map.value_restrict element.2 sub) }
  over _ := rfl

variable (baseLift : map.base.Lift) (partLift : map.part.Lift)
variable {parameter : source.At d} (element : next.Value (change.apply parameter))

private theorem piece_name (sub : CubeSub d e) (visible : sourceFace.holds (source.restrict parameter sub)) :
    next.partOver.apply (element.pieces sub ((map.sideActive sub).mp visible)) =
      change.apply (source.restrict parameter sub) :=
  (element.piece_at sub _).trans (change.natural parameter sub)

def liftPiece (sub : CubeSub d e) (visible : sourceFace.holds (source.restrict parameter sub)) : first.Part.At e :=
  partLift.lift (source.restrict parameter sub) (element.pieces sub ((map.sideActive sub).mp visible))
    (map.piece_name element sub visible)

theorem liftPiece_at (sub : CubeSub d e) (visible : sourceFace.holds (source.restrict parameter sub)) :
    first.partOver.apply (map.liftPiece partLift element sub visible) = source.restrict parameter sub :=
  partLift.lift_parameter _ _ _

theorem liftPiece_value (sub : CubeSub d e) (visible : sourceFace.holds (source.restrict parameter sub)) :
    map.part.value.apply (map.liftPiece partLift element sub visible) =
      element.pieces sub ((map.sideActive sub).mp visible) :=
  partLift.lift_value _ _ _

def liftBase : first.Base.At d := baseLift.lift parameter element.base element.base_at

theorem liftBase_at : first.baseOver.apply (map.liftBase baseLift element) = parameter :=
  baseLift.lift_parameter _ _ _

theorem liftBase_value : map.base.value.apply (map.liftBase baseLift element) = element.base :=
  baseLift.lift_value _ _ _

def liftValue : first.Value parameter where
  base := map.liftBase baseLift element
  base_at := map.liftBase_at baseLift element
  pieces := map.liftPiece partLift element
  natural sub further before after := by
    apply partLift.ext
    · exact (first.partOver.natural (map.liftPiece partLift element sub before) further).symm.trans
        ((congrArg (fun value => source.restrict value further) (map.liftPiece_at partLift element sub before)).trans
          ((source.compose parameter sub further).trans (map.liftPiece_at partLift element (sub.thenDo further) after).symm))
    · exact (map.part.value.natural (map.liftPiece partLift element sub before) further).symm.trans
        ((congrArg (fun value => next.Part.restrict value further) (map.liftPiece_value partLift element sub before)).trans
          ((element.natural sub further _ _).trans (map.liftPiece_value partLift element (sub.thenDo further) after).symm))
  congruent same before after := by
    rename_i e original reindexed
    apply partLift.ext
    · exact (map.liftPiece_at partLift element original before).trans
        ((source.congruent parameter same).trans (map.liftPiece_at partLift element reindexed after).symm)
    · exact (map.liftPiece_value partLift element original before).trans
        ((element.congruent same _ _).trans (map.liftPiece_value partLift element reindexed after).symm)
  agrees sub active := by
    apply baseLift.ext
    · exact (first.over _).trans ((map.liftPiece_at partLift element sub active).trans
        ((congrArg (fun value => source.restrict value sub) (map.liftBase_at baseLift element)).symm.trans
          (first.baseOver.natural (map.liftBase baseLift element) sub)))
    · exact (map.forward _).trans ((congrArg next.forward.apply (map.liftPiece_value partLift element sub active)).trans
        ((element.agrees sub _).trans
          ((congrArg (fun value => next.Base.restrict value sub) (map.liftBase_value baseLift element)).symm.trans
            (map.base.value.natural (map.liftBase baseLift element) sub))))

theorem value_liftValue : map.value (map.liftValue baseLift partLift element) = element := by
  apply Value.ext_components (map.liftBase_value baseLift element)
  intro e sub active
  exact map.liftPiece_value partLift element sub ((map.sideActive sub).mpr active)

theorem liftValue_value (value : first.Value parameter) :
    map.liftValue baseLift partLift (map.value value) = value := by
  apply Value.ext_components
  · exact baseLift.ext ((map.liftBase_at baseLift (map.value value)).trans value.base_at.symm)
      (map.liftBase_value baseLift (map.value value))
  · intro e sub active
    exact partLift.ext ((map.liftPiece_at partLift (map.value value) sub active).trans (value.piece_at sub active).symm)
      (map.liftPiece_value partLift (map.value value) sub active)

def familyLift : map.familyMap.Lift where
  lift parameter value equal := ⟨parameter, map.liftValue baseLift partLift (equal ▸ value.2)⟩
  lift_parameter _ _ _ := rfl
  lift_value := by
    intro d parameter value equal
    rcases value with ⟨old, oldElement⟩
    change old = change.apply parameter at equal
    subst old
    exact Sigma.ext rfl (heq_of_eq (map.value_liftValue baseLift partLift oldElement))
  ext := by
    intro d left right nameEqual valueEqual
    rcases left with ⟨leftName, leftValue⟩
    rcases right with ⟨rightName, rightValue⟩
    change leftName = rightName at nameEqual
    subst rightName
    have result : HEq (map.value leftValue) (map.value rightValue) := by
      have extract {α : Type z} {family : α → Type v} {first next : Sigma family} (same : first = next) :
          HEq first.2 next.2 := by
        cases same
        rfl
      exact extract valueEqual
    exact Sigma.ext rfl (heq_of_eq (((map.liftValue_value baseLift partLift leftValue).symm.trans
      (congrArg (map.liftValue baseLift partLift) (eq_of_heq result))).trans
      (map.liftValue_value baseLift partLift rightValue)))

end GlueComparison

namespace GlueComparison

variable {A : Presheaf.{x}} {B : Presheaf.{y}} {C : Presheaf.{z}}
variable {a : Face A} {b : Face B} {c : Face C}
variable {X : Data.{x,u} A a} {Y : Data.{y,v} B b} {Z : Data.{z,w} C c}
variable {f : Map A B} {g : Map B C}

def thenGlue (first : GlueComparison X Y f) (next : GlueComparison Y Z g) : GlueComparison X Z (f.thenMap g) where
  face parameter := (first.face parameter).trans (next.face (f.apply parameter))
  base := first.base.thenFamily next.base
  part := first.part.thenFamily next.part
  forward value := (congrArg next.base.value.apply (first.forward value)).trans (next.forward _)

theorem value_then (first : GlueComparison X Y f) (next : GlueComparison Y Z g) (value : X.glued.At d) :
    (first.thenGlue next).familyMap.value.apply value = next.familyMap.value.apply (first.familyMap.value.apply value) := by
  refine Sigma.ext rfl (heq_of_eq (Value.ext_components rfl ?_))
  intro e sub active
  rfl

section Agreement

variable {source : Presheaf.{x}} {target : Presheaf.{z}}
variable {leftFace rightFace : Face source} {targetFace : Face target}
variable {left : Data.{x,u} source leftFace} {right : Data.{x,u} source rightFace}
variable {targetData : Data.{z,w} target targetFace}
variable {firstName nextName : Map source target}
variable (first : GlueComparison left targetData firstName) (next : GlueComparison right targetData nextName)

theorem projected_eq (faces : leftFace = rightFace) (sources : HEq left right) (names : firstName = nextName)
    (bases : ∀ {d} (leftValue : left.Base.At d) (rightValue : right.Base.At d), HEq leftValue rightValue →
      first.base.value.apply leftValue = next.base.value.apply rightValue)
    (parts : ∀ {d} (leftValue : left.Part.At d) (rightValue : right.Part.At d), HEq leftValue rightValue →
      first.part.value.apply leftValue = next.part.value.apply rightValue)
    {firstValue : left.glued.At d} {nextValue : right.glued.At d} (values : HEq firstValue nextValue) :
    first.familyMap.value.apply firstValue = next.familyMap.value.apply nextValue := by
  subst rightFace
  cases sources
  subst nextName
  cases values
  refine Sigma.ext rfl (heq_of_eq (Value.ext_components (bases _ _ HEq.rfl) ?_))
  intro e sub active
  exact parts _ _ HEq.rfl

theorem map_heq (faces : leftFace = rightFace) (sources : HEq left right) (names : firstName = nextName)
    (bases : ∀ {d} (leftValue : left.Base.At d) (rightValue : right.Base.At d), HEq leftValue rightValue →
      first.base.value.apply leftValue = next.base.value.apply rightValue)
    (parts : ∀ {d} (leftValue : left.Part.At d) (rightValue : right.Part.At d), HEq leftValue rightValue →
      first.part.value.apply leftValue = next.part.value.apply rightValue) :
    HEq first.familyMap next.familyMap := by
  subst rightFace
  cases sources
  subst nextName
  exact heq_of_eq (FamilyMap.equal_of_value_eq (fun value => projected_eq first next rfl HEq.rfl rfl
    bases parts (firstValue := value) (nextValue := value) HEq.rfl))

end Agreement
end GlueComparison
end Data

end NatCubical.Glue.Sections
