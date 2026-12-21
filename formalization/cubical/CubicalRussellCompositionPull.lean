import CubicalRussellFibreBoundary
import CubicalGlueFamilyComparison

namespace NatCubical.Glue.Sections

open BoundSides (CubeSub)

namespace Extent

variable (extent : Extent d)

/-- Restriction of an original face along an actual map of representables. -/
def restrictMap (sub : CubeSub d e) : Map (extent.pull sub).asFace.context extent.asFace.context where
  apply value := ⟨(cubeMap sub).apply value.val, by
    rcases value with ⟨name, active⟩
    induction name using Quot.ind with
    | mk last => exact active⟩
  natural value next := Subtype.ext ((cubeMap sub).natural value.val next)

theorem include_restrictMap (sub : CubeSub d e) :
    (extent.restrictMap sub).thenMap extent.includeFace =
      (extent.pull sub).includeFace.thenMap (cubeMap sub) :=
  Map.equal_of_apply_eq (fun _ => rfl)

theorem asFace_pull_iff (sub : CubeSub d e) (parameter : (representable e).At f) :
    (extent.pull sub).asFace.holds parameter ↔ extent.asFace.holds ((cubeMap sub).apply parameter) := by
  induction parameter using Quot.ind with
  | mk name => rfl

def cylinderMap (sub : CubeSub d e) :
    Map (extent.pull sub).cylinder.asFace.context extent.cylinder.asFace.context where
  apply value := ⟨(cubeMap sub.lift).apply value.val, by
    rcases value with ⟨name, active⟩
    induction name using Quot.ind with
    | mk last =>
      change extent.holds (exteriorMap (sub.lift.thenDo last))
      rw [exteriorMap_lift]
      exact active⟩
  natural value next := Subtype.ext ((cubeMap sub.lift).natural value.val next)

theorem cylinder_end (sub : CubeSub d e) (upper : Bool) :
    ((extent.pull sub).endMap upper).thenMap (extent.cylinderMap sub) =
      (extent.restrictMap sub).thenMap (extent.endMap upper) := by
  apply Map.equal_of_apply_eq
  intro f parameter
  rcases parameter with ⟨name, holds⟩
  induction name using Quot.ind with
  | mk next =>
    apply Subtype.ext
    exact congrArg (Quot.mk _) ((cube_compose sub.lift (CubeSub.close upper) next).symm.trans
      ((congrArg (fun prior => prior.thenDo next) (CubeSub.lift_close sub upper)).trans
        (cube_compose (CubeSub.close upper) sub next)))

theorem cylinder_line (sub : CubeSub d e) {f : Nat} (parameter : (extent.pull sub).asFace.context.At f) :
    (extent.cylinderMap sub).apply ((extent.pull sub).lineAt parameter) =
      extent.lineAt ((extent.restrictMap sub).apply parameter) := by
  rcases parameter with ⟨name, active⟩
  induction name using Quot.ind with
  | mk next =>
    exact Subtype.ext (congrArg (Quot.mk _) (CubeSub.lift_compose sub next))

end Extent

namespace Wall

variable {family : Presheaf.{u}} {extent : Extent d} (wall : Wall family extent)
variable (truth : ∀ {e} (sub : CubeSub d e), Decidable (extent.holds sub))

theorem lineMap_pull (sub : CubeSub d e) :
    (wall.pull sub).lineMap (fun next => truth (sub.thenDo next)) =
      (extent.cylinderMap sub).thenMap (wall.lineMap truth) := by
  apply Map.equal_of_apply_eq
  intro f parameter
  rcases parameter with ⟨name, active⟩
  induction name using Quot.ind with
  | mk next =>
    have oldActive : extent.cylinder.holds (sub.lift.thenDo next) := by
      change extent.holds (exteriorMap (sub.lift.thenDo next))
      rw [exteriorMap_lift]
      exact active
    change ((wall.pull sub).lineMap (fun last => truth (sub.thenDo last))).apply ⟨Quot.mk _ next, active⟩ =
      (wall.lineMap truth).apply ⟨Quot.mk _ (sub.lift.thenDo next), oldActive⟩
    refine ((wall.pull sub).lineMap_mk (fun last => truth (sub.thenDo last)) next active).trans ?_
    refine _root_.Eq.trans ?_ (wall.lineMap_mk truth (sub.lift.thenDo next) oldActive).symm
    exact congrArg (fun value => family.restrict value (substituteNewest (next 0)))
      (wall.value_congr (exteriorMap_lift sub next).symm active oldActive)

end Wall

namespace Fibrant

theorem realized_preserves {old : Presheaf.{w}} {new : Presheaf.{z}} (type : Fibrant.{w,u} old)
    (change : Map new old) {actual : Fibrant.{z,u} new} (same : actual = type.reindex change) :
    (type.family.realizedMap change (congrArg Fibrant.family same.symm)).Preserves actual.kan type.kan := by
  subst actual
  exact type.reindex_preserves change

end Fibrant

namespace FamilyMap

variable {source : Presheaf.{u}} {target : Presheaf.{v}} {new : Presheaf.{w}} {old : Presheaf.{z}}
variable {sourceOver : Map source new} {targetOver : Map target old} {change : Map new old}
variable (map : FamilyMap sourceOver targetOver change)

theorem mapBox_empty (line : new.At (d+1)) (cap : source.At d)
    (named : sourceOver.apply cap = new.restrict line (CubeSub.close false)) :
    map.mapBox (Box.emptyLine line cap named) =
      Box.emptyLine (change.apply line) (map.value.apply cap)
        ((map.over cap).trans ((congrArg change.apply named).trans (change.natural line _).symm)) := by
  apply Box.ext_components
  · rfl
  · rfl
  · rfl
  · intro e sub active _
    exact (Extent.empty_elim active).elim

theorem Preserves.lineForward {lifted : Kan Cofibrations.original sourceOver}
    {original : Kan Cofibrations.original targetOver} (preserves : map.Preserves lifted original)
    (line : new.At (d+1)) (cap : source.At d)
    (named : sourceOver.apply cap = new.restrict line (CubeSub.close false))
    (over : targetOver.apply (map.value.apply cap) = old.restrict (change.apply line) (CubeSub.close false)) :
    map.value.apply (lifted.lineForward line cap named) =
      original.lineForward (change.apply line) (map.value.apply cap) over :=
  (preserves (Box.emptyLine line cap named) _).trans (original.compose_equal (map.mapBox_empty line cap named) _ _)

theorem Preserves.lineBackward {lifted : Kan Cofibrations.original sourceOver}
    {original : Kan Cofibrations.original targetOver} (preserves : map.Preserves lifted original)
    (line : new.At (d+1)) (cap : source.At d)
    (upper : sourceOver.apply cap = new.restrict line (CubeSub.close true))
    (over : targetOver.apply (map.value.apply cap) = old.restrict (change.apply line) (CubeSub.close true)) :
    map.value.apply (lifted.lineBackward line cap upper) =
      original.lineBackward (change.apply line) (map.value.apply cap) over := by
  let reversed := new.restrict line (reverseLineSub d)
  have oldAt : targetOver.apply (map.value.apply cap) = old.restrict (change.apply reversed) (CubeSub.close false) :=
    over.trans ((restrict_reverseLine_close old (change.apply line) false).symm.trans
      (congrArg (fun i => old.restrict i (CubeSub.close false)) (change.natural line (reverseLineSub d))))
  exact (Preserves.lineForward map preserves reversed cap
      (upper.trans (restrict_reverseLine_close new line false).symm) oldAt).trans
    (original.lineForward_congr (change.natural line (reverseLineSub d)).symm _ _ _)

end FamilyMap

namespace Russell

theorem decodeFibrant_reindex {old : Presheaf.{u}} {new : Presheaf.{v}}
    (codes : Map old russellUniverse.{w}) (sub : Map new old) :
    (decodeFibrant codes).reindex sub = decodeFibrant (sub.thenMap codes) :=
  (⟨decoded, decodedKan⟩ : Fibrant.{w+1,w} russellUniverse.{w}).reindex_compose codes sub

namespace CompositionInput

theorem equal_components {first next : CompositionInput.{u} d} (caps : first.cap = next.cap)
    (extents : first.extent = next.extent)
    (sides : ∀ {e} (sub : CubeSub d e) (left : first.extent.holds sub) (right : next.extent.holds sub),
      first.side.value sub left = next.side.value sub right) : first = next := by
  have equalSide := Wall.values_eq extents sides
  cases first with
  | mk firstCap firstExtent firstAllowed firstTest firstSide firstLower =>
    cases next with
    | mk nextCap nextExtent nextAllowed nextTest nextSide nextLower =>
      cases caps
      cases extents
      cases equalSide
      have tests : @firstTest = @nextTest := funext fun _ => funext fun _ => Subsingleton.elim _ _
      cases tests
      rfl

variable (input : CompositionInput.{u} d) (sub : CubeSub d e)

theorem pull_identity : input.pull CubeSub.identity = input := by
  apply equal_components (first := input.pull CubeSub.identity) (next := input)
    (russellUniverse.identity input.cap) (Extent.ext_holds fun _ => Iff.rfl)
  intros
  rfl

theorem pull_compose (next : CubeSub e f) :
    (input.pull sub).pull next = input.pull (sub.thenDo next) := by
  apply equal_components (first := (input.pull sub).pull next) (next := input.pull (sub.thenDo next))
    (russellUniverse.compose input.cap sub next)
  · apply Extent.ext_holds
    intro g last
    change input.extent.holds (sub.thenDo (next.thenDo last)) ↔ input.extent.holds ((sub.thenDo next).thenDo last)
    rw [cube_compose]
  · intro g last first second
    exact input.side.value_congr (cube_compose sub next last).symm first second

theorem pull_congruent {first next : CubeSub d e} (same : CubeEquivalent first next) :
    input.pull first = input.pull next := by
  apply equal_components (first := input.pull first) (next := input.pull next)
    (russellUniverse.congruent input.cap same)
  · exact Extent.ext_holds fun sub => input.extent.congruent (same.after sub)
  · intro f sub left right
    exact input.side.congruent (same.after sub) left right

theorem lineType_pull : (input.pull sub).lineType = input.lineType.reindex (input.extent.cylinderMap sub) := by
  exact (congrArg decodeFibrant (input.side.lineMap_pull input.test sub)).trans
    (decodeFibrant_reindex (input.side.lineMap input.test) (input.extent.cylinderMap sub)).symm

theorem endpointType_pull (upper : Bool) :
    (input.pull sub).lineType.reindex ((input.extent.pull sub).endMap upper) =
      (input.lineType.reindex (input.extent.endMap upper)).reindex (input.extent.restrictMap sub) := by
  exact (congrArg (fun (line : Fibrant.{0,u} (input.extent.pull sub).cylinder.asFace.context) =>
      line.reindex ((input.extent.pull sub).endMap upper)) (input.lineType_pull sub)).trans
    ((input.lineType.reindex_compose (input.extent.cylinderMap sub) ((input.extent.pull sub).endMap upper)).trans
      ((congrArg input.lineType.reindex (input.extent.cylinder_end sub upper)).trans
        (input.lineType.reindex_compose (input.extent.endMap upper) (input.extent.restrictMap sub)).symm))

theorem upperType_pull : (input.pull sub).upperType = input.upperType.reindex (input.extent.restrictMap sub) :=
  input.endpointType_pull sub true

theorem lowerType_pull : (input.pull sub).lowerType = input.lowerType.reindex (input.extent.restrictMap sub) :=
  input.endpointType_pull sub false

def lineRestriction : FamilyMap (input.pull sub).lineType.family.projection input.lineType.family.projection
    (input.extent.cylinderMap sub) :=
  input.lineType.family.realizedMap (input.extent.cylinderMap sub) (congrArg Fibrant.family (input.lineType_pull sub).symm)

def upperRestriction : FamilyMap (input.pull sub).upperType.family.projection input.upperType.family.projection
    (input.extent.restrictMap sub) :=
  input.upperType.family.realizedMap (input.extent.restrictMap sub) (congrArg Fibrant.family (input.upperType_pull sub).symm)

def lowerRestriction : FamilyMap (input.pull sub).lowerType.family.projection input.lowerType.family.projection
    (input.extent.restrictMap sub) :=
  input.lowerType.family.realizedMap (input.extent.restrictMap sub) (congrArg Fibrant.family (input.lowerType_pull sub).symm)

theorem lineRestriction_preserves :
    (input.lineRestriction sub).Preserves (input.pull sub).lineType.kan input.lineType.kan :=
  input.lineType.realized_preserves _ (input.lineType_pull sub)

theorem upperRestriction_preserves :
    (input.upperRestriction sub).Preserves (input.pull sub).upperType.kan input.upperType.kan :=
  input.upperType.realized_preserves _ (input.upperType_pull sub)

theorem lowerRestriction_preserves :
    (input.lowerRestriction sub).Preserves (input.pull sub).lowerType.kan input.lowerType.kan :=
  input.lowerType.realized_preserves _ (input.lowerType_pull sub)

abbrev capRestriction := input.cap.family.reindexFamilyMap (cubeMap sub)

theorem lineRestriction_member {f : Nat} (value : (input.pull sub).lineType.family.total.At f) :
    HEq ((input.lineRestriction sub).value.apply value).2 value.2 :=
  input.lineType.family.realizedMap_value _ _ value

theorem upperRestriction_member {f : Nat} (value : (input.pull sub).upperType.family.total.At f) :
    HEq ((input.upperRestriction sub).value.apply value).2 value.2 :=
  input.upperType.family.realizedMap_value _ _ value

theorem lowerRestriction_member {f : Nat} (value : (input.pull sub).lowerType.family.total.At f) :
    HEq ((input.lowerRestriction sub).value.apply value).2 value.2 :=
  input.lowerType.family.realizedMap_value _ _ value

private theorem through_endpoint {f : Nat} (upper : Bool)
    (value : ((input.pull sub).lineType.reindex ((input.extent.pull sub).endMap upper)).family.total.At f) :
    let first := (input.pull sub).lineType.family.reindexFamilyMap ((input.extent.pull sub).endMap upper)
    let next := input.lineType.family.reindexFamilyMap (input.extent.endMap upper)
    let endpoint := (input.lineType.reindex (input.extent.endMap upper)).family.realizedMap
      (input.extent.restrictMap sub) (congrArg Fibrant.family (input.endpointType_pull sub upper).symm)
    (input.lineRestriction sub).value.apply (first.value.apply value) = next.value.apply (endpoint.value.apply value) := by
  let first := (input.pull sub).lineType.family.reindexFamilyMap ((input.extent.pull sub).endMap upper)
  let next := input.lineType.family.reindexFamilyMap (input.extent.endMap upper)
  let endpoint := (input.lineType.reindex (input.extent.endMap upper)).family.realizedMap
    (input.extent.restrictMap sub) (congrArg Fibrant.family (input.endpointType_pull sub upper).symm)
  apply Sigma.ext
  · exact ((input.lineRestriction sub).over (first.value.apply value)).trans
      ((congrArg (input.extent.cylinderMap sub).apply (first.over value)).trans
        ((congrArg (fun map => map.apply value.1) (input.extent.cylinder_end sub upper)).trans
          (((congrArg (input.extent.endMap upper).apply (endpoint.over value)).symm).trans
            (next.over (endpoint.value.apply value)).symm)))
  · exact (input.lineRestriction_member sub (first.value.apply value)).trans
      (((input.lineType.reindex (input.extent.endMap upper)).family.realizedMap_value
        (input.extent.restrictMap sub) _ value).symm)

theorem lineRestriction_upper {f : Nat} (value : (input.pull sub).upperType.family.total.At f) :
    (input.lineRestriction sub).value.apply ((input.pull sub).fromUpper.value.apply value) =
      input.fromUpper.value.apply ((input.upperRestriction sub).value.apply value) :=
  input.through_endpoint sub true value

theorem lineRestriction_lower {f : Nat} (value : (input.pull sub).lowerType.family.total.At f) :
    (input.lineRestriction sub).value.apply ((input.pull sub).fromLower.value.apply value) =
      input.fromLower.value.apply ((input.lowerRestriction sub).value.apply value) :=
  input.through_endpoint sub false value

theorem transported_pull {f : Nat} (value : (input.pull sub).upperType.family.total.At f) :
    (input.lineRestriction sub).value.apply ((input.pull sub).transported value) =
      input.transported ((input.upperRestriction sub).value.apply value) := by
  let previous := (input.pull sub).extent.lineAt value.1
  let cap := (input.pull sub).fromUpper.value.apply value
  let moved := (input.lineRestriction sub).value.apply cap
  let next := (input.upperRestriction sub).value.apply value
  have atUpper : input.lineType.family.projection.apply moved =
      input.cylinder.restrict ((input.extent.cylinderMap sub).apply previous) (CubeSub.close true) :=
    ((input.lineRestriction sub).over cap).trans
      ((congrArg (input.extent.cylinderMap sub).apply ((input.pull sub).upperMember_at value)).trans
        ((input.extent.cylinderMap sub).natural previous _).symm)
  refine (FamilyMap.Preserves.lineBackward (input.lineRestriction sub) (input.lineRestriction_preserves sub)
    previous cap ((input.pull sub).upperMember_at value) atUpper).trans ?_
  have lineEq : (input.extent.cylinderMap sub).apply previous = input.extent.lineAt next.1 :=
    (input.extent.cylinder_line sub value.1).trans
      (congrArg input.extent.lineAt ((input.upperRestriction sub).over value).symm)
  have capEq : moved = input.fromUpper.value.apply next := input.lineRestriction_upper sub value
  have transport_eq {first second : input.cylinder.At (f+1)} {a b : input.lineType.family.total.At f}
      (sameLine : first = second) (sameCap : a = b)
      (atFirst : a.1 = input.cylinder.restrict first (CubeSub.close true))
      (atSecond : b.1 = input.cylinder.restrict second (CubeSub.close true)) :
      input.lineType.kan.lineBackward first a atFirst = input.lineType.kan.lineBackward second b atSecond := by
    subst second b
    rfl
  exact transport_eq lineEq capEq atUpper (input.upperMember_at next)

theorem backwardMap_pull {f : Nat} (value : (input.pull sub).upperType.family.total.At f) :
    (input.lowerRestriction sub).value.apply ((input.pull sub).backwardMap.apply value) =
      input.backwardMap.apply ((input.upperRestriction sub).value.apply value) := by
  let first := (input.pull sub).backwardMap.apply value
  let next := (input.upperRestriction sub).value.apply value
  apply input.lowerLift.ext
  · exact ((input.lowerRestriction sub).over first).trans
      ((congrArg (input.extent.restrictMap sub).apply ((input.pull sub).backwardMap_parameter value)).trans
        (((input.upperRestriction sub).over value).symm.trans (input.backwardMap_parameter next).symm))
  · exact (input.lineRestriction_lower sub first).symm.trans
      ((congrArg (input.lineRestriction sub).value.apply
          ((input.pull sub).lowerLift.lift_value value.1 ((input.pull sub).transported value) ((input.pull sub).transported_at value))).trans
        ((input.transported_pull sub value).trans
          (input.lowerLift.lift_value next.1 (input.transported next) (input.transported_at next)).symm))

theorem lowerToCap_pull {f : Nat} (value : (input.pull sub).lowerType.family.total.At f) :
    (input.capRestriction sub).value.apply ((input.pull sub).lowerToCap.value.apply value) =
      input.lowerToCap.value.apply ((input.lowerRestriction sub).value.apply value) := by
  let first := (input.pull sub).lowerToCap
  let next := input.lowerRestriction sub
  apply Sigma.ext
  · exact ((input.capRestriction sub).over (first.value.apply value)).trans
      ((congrArg (cubeMap sub).apply (first.over value)).trans
        ((congrArg (fun map => map.apply value.1) (input.extent.include_restrictMap sub)).symm.trans
          ((congrArg input.extent.includeFace.apply (next.over value).symm).trans
            (input.lowerToCap.over (next.value.apply value)).symm)))
  · exact (((input.pull sub).cap.family.realizedMap_value (input.pull sub).extent.includeFace _ value)).trans
      ((input.lowerRestriction_member sub value).symm.trans
        (input.cap.family.realizedMap_value input.extent.includeFace _ (next.value.apply value)).symm)

theorem glueForward_pull {f : Nat} (value : (input.pull sub).glueData.Part.At f) :
    (input.capRestriction sub).value.apply ((input.pull sub).glueData.forward.apply value) =
      input.glueData.forward.apply ((input.upperRestriction sub).value.apply value) :=
  (input.lowerToCap_pull sub ((input.pull sub).backwardMap.apply value)).trans
    (congrArg input.lowerToCap.value.apply (input.backwardMap_pull sub value))

def partRestriction : FamilyMap (input.pull sub).glueData.partOver input.glueData.partOver (cubeMap sub) where
  value := (input.upperRestriction sub).value
  over member := congrArg Subtype.val ((input.upperRestriction sub).over member)

def upperRestrictionLift : (input.upperRestriction sub).Lift :=
  input.upperType.family.realizedLift (input.extent.restrictMap sub) (congrArg Fibrant.family (input.upperType_pull sub).symm)

private theorem moved_to_face {f : Nat} (parameter : (representable e).At f)
    (value : input.glueData.Part.At f) (same : value.1.val = (cubeMap sub).apply parameter) :
    (input.extent.pull sub).asFace.holds parameter :=
  (input.extent.asFace_pull_iff sub parameter).mpr (same ▸ value.1.property)

def partRestrictionLift : (input.partRestriction sub).Lift where
  lift parameter value over :=
    (input.upperRestrictionLift sub).lift ⟨parameter, input.moved_to_face sub parameter value over⟩ value (Subtype.ext over)
  lift_parameter parameter value over :=
    congrArg Subtype.val ((input.upperRestrictionLift sub).lift_parameter
      ⟨parameter, input.moved_to_face sub parameter value over⟩ value (Subtype.ext over))
  lift_value parameter value over :=
    (input.upperRestrictionLift sub).lift_value
      ⟨parameter, input.moved_to_face sub parameter value over⟩ value (Subtype.ext over)
  ext sites values := (input.upperRestrictionLift sub).ext (Subtype.ext sites) values

def rawDataComparison : Data.GlueComparison (input.pull sub).glueData input.glueData (cubeMap sub) where
  face parameter := input.extent.asFace_pull_iff sub parameter
  base := input.capRestriction sub
  part := input.partRestriction sub
  forward value := input.glueForward_pull sub value

def rawComparison : FamilyMap (input.pull sub).glueData.contextMap input.glueData.contextMap (cubeMap sub) :=
  (input.rawDataComparison sub).familyMap

def rawLift : (input.rawComparison sub).Lift :=
  (input.rawDataComparison sub).familyLift (input.cap.family.reindexLift (cubeMap sub)) (input.partRestrictionLift sub)

private theorem cap_coordinates {first next : CompositionInput.{u} e} (same : first = next)
    {left : first.glueData.Base.At f} {right : next.glueData.Base.At f} (values : HEq left right) :
    left.1 = right.1 ∧ HEq left.2 right.2 := by
  subst next
  cases values
  exact ⟨rfl, HEq.rfl⟩

private theorem part_coordinates {first next : CompositionInput.{u} e} (same : first = next)
    {left : first.glueData.Part.At f} {right : next.glueData.Part.At f} (values : HEq left right) :
    left.1.val = right.1.val ∧ HEq left.2 right.2 := by
  subst next
  cases values
  exact ⟨rfl, HEq.rfl⟩

private theorem glueData_heq {first next : CompositionInput.{u} e} (same : first = next) :
    HEq first.glueData next.glueData := by
  subst next
  rfl

theorem rawComparison_congruent {first next : CubeSub d e} (same : CubeEquivalent first next) :
    HEq (input.rawComparison first) (input.rawComparison next) := by
  let firstMap := input.rawDataComparison first
  let nextMap := input.rawDataComparison next
  have inputs := input.pull_congruent same
  have names := cubeMap_congruent same
  apply Data.GlueComparison.map_heq firstMap nextMap
    (congrArg (fun box => box.extent.asFace) inputs) (glueData_heq inputs) names
  · intro f left right values
    obtain ⟨sites, members⟩ := cap_coordinates inputs values
    apply Sigma.ext
    · exact (firstMap.base.over left).trans
        ((congrArg (fun map => map.apply left.1) names).trans
          ((congrArg (cubeMap next).apply sites).trans (nextMap.base.over right).symm))
    · exact members
  · intro f left right values
    obtain ⟨sites, members⟩ := part_coordinates inputs values
    apply Sigma.ext
    · exact Subtype.ext ((firstMap.part.over left).trans
        ((congrArg (fun map => map.apply left.1.val) names).trans
          ((congrArg (cubeMap next).apply sites).trans (nextMap.part.over right).symm)))
    · exact (input.upperRestriction_member first left).trans (members.trans (input.upperRestriction_member next right).symm)

theorem rawComparison_apply_compose (next : CubeSub e f)
    {left : (input.pull (sub.thenDo next)).glueData.glued.At g}
    {right : ((input.pull sub).pull next).glueData.glued.At g}
    (values : HEq left right) :
    (input.rawComparison (sub.thenDo next)).value.apply left =
      (input.rawComparison sub).value.apply (((input.pull sub).rawComparison next).value.apply right) := by
  let first := input.rawDataComparison (sub.thenDo next)
  let outer := input.rawDataComparison sub
  let inner := (input.pull sub).rawDataComparison next
  let combined := inner.thenGlue outer
  have inputs := (input.pull_compose sub next).symm
  have names := cubeMap_compose sub next
  refine (Data.GlueComparison.projected_eq first combined
    (congrArg (fun box => box.extent.asFace) inputs) (glueData_heq inputs) names ?_ ?_
    (firstValue := left) (nextValue := right) values).trans
    (Data.GlueComparison.value_then inner outer right)
  · intro k atom other same
    obtain ⟨sites, members⟩ := cap_coordinates inputs same
    apply Sigma.ext
    · exact (first.base.over atom).trans
        ((congrArg (fun map => map.apply atom.1) names).trans
          ((congrArg ((cubeMap next).thenMap (cubeMap sub)).apply sites).trans (combined.base.over other).symm))
    · exact members
  · intro k atom other same
    obtain ⟨sites, members⟩ := part_coordinates inputs same
    apply Sigma.ext
    · exact Subtype.ext ((first.part.over atom).trans
        ((congrArg (fun map => map.apply atom.1.val) names).trans
          ((congrArg ((cubeMap next).thenMap (cubeMap sub)).apply sites).trans (combined.part.over other).symm)))
    · exact (input.upperRestriction_member (sub.thenDo next) atom).trans (members.trans
        (((input.pull sub).upperRestriction_member next other).symm.trans
          (input.upperRestriction_member sub (((input.pull sub).partRestriction next).value.apply other)).symm))

end CompositionInput
end Russell

end NatCubical.Glue.Sections
