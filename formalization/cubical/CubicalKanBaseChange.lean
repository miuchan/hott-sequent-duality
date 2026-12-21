import CubicalCCHMGlue

namespace NatCubical.Glue.Sections

open BoundSides (CubeSub)

structure FamilyMap {source : Presheaf.{u}} {target : Presheaf.{v}}
    {new : Presheaf.{w}} {old : Presheaf.{z}}
    (sourceOver : Map source new) (targetOver : Map target old) (change : Map new old) where
  value : Map source target
  over : ∀ {d} (x : source.At d), targetOver.apply (value.apply x) = change.apply (sourceOver.apply x)

namespace FamilyMap

variable {source : Presheaf.{u}} {target : Presheaf.{v}} {new : Presheaf.{w}} {old : Presheaf.{z}}
variable {sourceOver : Map source new} {targetOver : Map target old} {change : Map new old}
variable (map : FamilyMap sourceOver targetOver change)

def mapBox (box : Box sourceOver d) : Box targetOver d where
  parameter := change.apply box.parameter
  extent := box.extent
  cap := map.value.apply box.cap
  side := box.side.map map.value
  capAt := (map.over box.cap).trans ((congrArg change.apply box.capAt).trans (change.natural _ _).symm)
  sideAt sub active :=
    (map.over _).trans ((congrArg change.apply (box.sideAt sub active)).trans (change.natural _ _).symm)
  lower sub active := by
    change target.restrict (map.value.apply (box.side.value sub active)) (CubeSub.close false) = _
    rw [map.value.natural]
    exact (congrArg map.value.apply (box.lower sub active)).trans (map.value.natural _ _).symm

theorem mapBox_upper (box : Box sourceOver d) :
    change.apply box.upper = (map.mapBox box).upper :=
  (change.natural box.parameter (CubeSub.close true)).symm

theorem mapBox_pull (box : Box sourceOver d) (sub : CubeSub d e) :
    (map.mapBox box).pull sub = map.mapBox (box.pull sub) := by
  apply Box.ext_components (left := (map.mapBox box).pull sub) (right := map.mapBox (box.pull sub))
    (change.natural box.parameter sub.lift) rfl (map.value.natural box.cap sub)
  intros
  rfl

theorem mapBox_filling (box : Box sourceOver d) :
    map.mapBox box.fillingBox = (map.mapBox box).fillingBox := by
  apply Box.ext_components
  · exact (change.natural box.parameter (Connection.diagonal d)).symm
  · rfl
  · exact (map.value.natural box.cap CubeSub.weaken).symm
  · intro e sub before after
    change map.value.apply (box.fillingWall.value sub before) = (map.mapBox box).fillingWall.value sub after
    rcases before with zero | outer
    · rw [box.fillingWall_on_cap sub zero, (map.mapBox box).fillingWall_on_cap sub zero]
      change map.value.apply (source.restrict (source.restrict box.cap (exteriorMap sub)) CubeSub.weaken) =
        target.restrict (target.restrict (map.value.apply box.cap) (exteriorMap sub)) CubeSub.weaken
      rw [← map.value.natural, ← map.value.natural]
    · rw [box.fillingWall_on_exterior sub outer, (map.mapBox box).fillingWall_on_exterior sub outer]
      exact (map.value.natural (box.side.value (exteriorMap sub) outer) (Connection.meetAt (sub 0))).symm

def mapImage {box : Box sourceOver d} (image : FillingImage box) : FillingImage (map.mapBox box) where
  value := map.value.apply image.value
  atParameter := (map.over image.value).trans (congrArg change.apply image.atParameter)
  lower :=
    (map.value.natural image.value (CubeSub.close false)).trans (congrArg map.value.apply image.lower)
  onSide sub active :=
    (map.value.natural image.value sub.lift).trans (congrArg map.value.apply (image.onSide sub active))

theorem mapImage_enlarged {box : Box sourceOver d} (image : FillingImage box) :
    map.mapBox image.enlarged = (map.mapImage image).enlarged := by
  apply Box.ext_components
  · exact (change.natural box.parameter CubeSub.weaken.lift).symm
  · rfl
  · exact (map.value.natural box.cap CubeSub.weaken).symm
  · intro e sub before after
    change map.value.apply (image.enlargedSide.value sub before) = (map.mapImage image).enlargedSide.value sub after
    rcases before with one | outer
    · rw [image.enlarged_on_newest sub one, (map.mapImage image).enlarged_on_newest sub one]
      exact (map.value.natural image.value (exteriorMap sub).lift).symm
    · rw [image.enlarged_on_exterior sub outer, (map.mapImage image).enlarged_on_exterior sub outer]
      rfl

/-- The maps used below lift an old value at the specified new parameter
    uniquely. This is the concrete pullback universal property in each cube. -/
structure Lift where
  lift : ∀ {d} (parameter : new.At d) (value : target.At d), targetOver.apply value = change.apply parameter → source.At d
  lift_parameter : ∀ {d} (parameter : new.At d) (value : target.At d) (over), sourceOver.apply (lift parameter value over) = parameter
  lift_value : ∀ {d} (parameter : new.At d) (value : target.At d) (over), map.value.apply (lift parameter value over) = value
  ext : ∀ {d} {left right : source.At d}, sourceOver.apply left = sourceOver.apply right →
    map.value.apply left = map.value.apply right → left = right

def Preserves {cof : Cofibrations} (lifted : Kan cof sourceOver) (original : Kan cof targetOver) : Prop :=
  ∀ {d} (box : Box sourceOver d) (allowed : cof.allows box.extent),
    map.value.apply (lifted.compose box allowed) = original.compose (map.mapBox box) allowed

theorem Preserves.filling {cof : Cofibrations} {lifted : Kan cof sourceOver} {original : Kan cof targetOver}
    (preserves : map.Preserves lifted original) (allowZero : ∀ d, cof.allows (Extent.newest d false))
    (box : Box sourceOver d) (allowed : cof.allows box.extent) :
    map.value.apply ((lifted.deriveFilling allowZero).fill box allowed) =
      (original.deriveFilling allowZero).fill (map.mapBox box) allowed :=
  (preserves box.fillingBox _).trans (original.compose_equal (map.mapBox_filling box) _ _)

theorem Preserves.preservation {cof : Cofibrations} {lifted : Kan cof sourceOver} {original : Kan cof targetOver}
    (preserves : map.Preserves lifted original) (allowOne : ∀ d, cof.allows (Extent.newest d true))
    (box : Box sourceOver d) (allowed : cof.allows box.extent) (image : FillingImage box) :
    map.value.apply (image.preservation lifted allowOne allowed) =
      (map.mapImage image).preservation original allowOne allowed :=
  (preserves image.enlarged _).trans (original.compose_equal (map.mapImage_enlarged image) _ _)

variable {map} (lifter : map.Lift)

def Lift.liftKan {cof : Cofibrations} (original : Kan cof targetOver) : Kan cof sourceOver where
  compose box allowed := lifter.lift box.upper (original.compose (map.mapBox box) allowed)
    ((original.atUpper (map.mapBox box) allowed).trans (map.mapBox_upper box).symm)
  atUpper box allowed := lifter.lift_parameter box.upper (original.compose (map.mapBox box) allowed) _
  natural box allowed sub := by
    apply lifter.ext
    · rw [← sourceOver.natural, lifter.lift_parameter, lifter.lift_parameter]
      exact Box.end_restrict box.parameter sub true
    · rw [← map.value.natural, lifter.lift_value, lifter.lift_value]
      exact (original.natural (map.mapBox box) allowed sub).trans
        (original.compose_equal (map.mapBox_pull box sub) _ (cof.pull allowed sub))
  full box allowed active := by
    apply lifter.ext
    · rw [lifter.lift_parameter]
      change box.upper = sourceOver.apply (source.restrict (box.side.value CubeSub.identity active) (CubeSub.close true))
      rw [← sourceOver.natural, box.sideAt, cube_lift_identity, new.identity]
      rfl
    · rw [lifter.lift_value]
      exact (original.full (map.mapBox box) allowed active).trans
        (map.value.natural (box.side.value CubeSub.identity active) (CubeSub.close true))

theorem Lift.liftKan_preserves {cof : Cofibrations} (original : Kan cof targetOver) :
    map.Preserves (lifter.liftKan original) original := by
  intro d box allowed
  exact lifter.lift_value box.upper (original.compose (map.mapBox box) allowed) _

theorem Lift.liftKan_unique {cof : Cofibrations} (original : Kan cof targetOver) (candidate : Kan cof sourceOver)
    (preserves : map.Preserves candidate original) :
    candidate = lifter.liftKan original := by
  have equal : @Kan.compose _ _ cof sourceOver candidate =
      @Kan.compose _ _ cof sourceOver (lifter.liftKan original) := by
    funext d box allowed
    apply lifter.ext
    · exact (candidate.atUpper box allowed).trans ((lifter.liftKan original).atUpper box allowed).symm
    · exact (preserves box allowed).trans (lifter.liftKan_preserves original box allowed).symm
  cases candidate
  generalize lifter.liftKan original = lifted at *
  cases lifted
  rw [Kan.mk.injEq]
  exact equal

end FamilyMap

namespace Map

variable {total : Presheaf.{u}} {old : Presheaf.{v}} {new : Presheaf.{w}}
variable (over : Map total old) (change : Map new old)

def pullbackForget : Map (over.pullback change) total :=
  ⟨fun value => value.val.2, fun _ _ => rfl⟩

def pullbackFamilyMap : FamilyMap (over.pullbackProjection change) over change :=
  ⟨over.pullbackForget change, fun value => value.property⟩

def pullbackLift : (over.pullbackFamilyMap change).Lift where
  lift parameter value over := ⟨(parameter, value), over⟩
  lift_parameter _ _ _ := rfl
  lift_value _ _ _ := rfl
  ext sameParameter sameValue := Subtype.ext (Prod.ext sameParameter sameValue)

end Map

namespace Kan

def baseChange {total : Presheaf.{u}} {old : Presheaf.{v}} {new : Presheaf.{w}}
    {over : Map total old} {cof : Cofibrations} (original : Kan cof over) (change : Map new old) :
    Kan cof (over.pullbackProjection change) :=
  (over.pullbackLift change).liftKan original

end Kan

namespace Face

variable {old : Presheaf.{u}} {new : Presheaf.{w}} (face : Face old) (change : Map new old)

def contextMap : Map (face.pull change).context face.context where
  apply value := ⟨change.apply value.val, value.property⟩
  natural value sub := Subtype.ext (change.natural value.val sub)

def Test.baseChange (test : face.Test) : (face.pull change).Test where
  exposed parameter := test.exposed (change.apply parameter)
  exposed_iff parameter := test.exposed_iff (change.apply parameter)

end Face

namespace Data

variable {old : Presheaf.{u}} {new : Presheaf.{w}} {face : Face old}
variable (data : Data.{u,v} old face) (change : Map new old)

def baseFamilyMap : FamilyMap (data.pull change).baseOver data.baseOver change :=
  data.baseOver.pullbackFamilyMap change

def partFamilyMap : FamilyMap (data.pull change).partFaceOver data.partFaceOver (face.contextMap change) where
  value := data.partOver.pullbackForget change
  over value := Subtype.ext value.property

def partLift : (data.partFamilyMap change).Lift where
  lift parameter piece same := ⟨(parameter.val, piece), congrArg Subtype.val same⟩
  lift_parameter _ _ _ := rfl
  lift_value _ _ _ := rfl
  ext sameParameter sameValue := Subtype.ext (Prod.ext (congrArg Subtype.val sameParameter) sameValue)

def glueFamilyMap : FamilyMap (data.pull change).contextMap data.contextMap change where
  value :=
    ⟨fun value => ((data.pullComparison change).apply value).val.2,
      fun value sub => congrArg (fun item => item.val.2) ((data.pullComparison change).natural value sub)⟩
  over _ := rfl

def glueFamilyLift : (data.glueFamilyMap change).Lift where
  lift parameter value compatible := data.liftComparison change ⟨(parameter, value), compatible⟩
  lift_parameter _ _ _ := rfl
  lift_value parameter value compatible :=
    congrArg (fun item => item.val.2) (data.compare_lift change ⟨(parameter, value), compatible⟩)
  ext := by
    intro d left right parameters values
    have equal : (data.pullComparison change).apply left = (data.pullComparison change).apply right :=
      Subtype.ext (Prod.ext parameters values)
    exact (data.lift_compare change left).symm.trans
      ((congrArg (data.liftComparison change) equal).trans (data.lift_compare change right))

end Data

end NatCubical.Glue.Sections
