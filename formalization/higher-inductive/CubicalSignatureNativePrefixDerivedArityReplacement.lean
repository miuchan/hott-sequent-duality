import CubicalSignatureNativePrefixDerivedPathArity

namespace NatCubical.Glue.Sections.SignatureNativePrefixDerivedArityReplacement

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower (Object Move)
open SignatureNativePrefixTestArities (Tests)
open SignatureNativePrefixSliceTestHomotopies (Laws)
open SignatureNativePrefixCompatibleTestArity (RightProper)
open SignatureNativePrefixTestEndpointCorner (TestLifting)
open SignatureNativePrefixLoopPairLifting (Mono)
open SignatureNativePrefixDerivedPathArity (withPathObject path_weak)

universe u

noncomputable section

structure Cospan (A : Context.{u}) where
  left : Object A
  right : Object A
  common : Object A
  toLeft : Move left common
  toRight : Move right common

variable {A : Context.{u}}

structure Arrow (before after : Cospan A) where
  left : Move before.left after.left
  right : Move before.right after.right
  common : Move before.common after.common
  left_square : before.toLeft.thenDo common = left.thenDo after.toLeft
  right_square : before.toRight.thenDo common = right.thenDo after.toRight

def arity (diagram : Cospan A) : Object A := withPathObject diagram.toLeft diagram.toRight

def Arrow.arity {before after : Cospan A} (move : Arrow before after) :
    Move (arity before) (arity after) :=
  SignatureNativePrefixDerivedPathArity.map before.toLeft before.toRight after.toLeft after.toRight
    move.left move.right move.common move.left_square move.right_square

section Model

variable {test : Tests.{u}}

structure Factor {S T : Context.{u}} (test : Tests.{u}) (map : Map S T) where
  middle : Context.{u}
  unit : Map S middle
  project : Map middle T
  reads : unit.thenMap project = map
  mono : Mono unit
  weak : test.weak unit
  fibrant : test.relative project

/-- The independent ordinary test model properties used to select
    actual replacements and compare them under their raw sources. -/
structure Model (test : Tests.{u}) where
  factor : ∀ {S T : Context.{u}} (map : Map S T), Nonempty (Factor test map)
  relative_comp : ∀ {S T U : Context.{u}} (first : Map S T) (next : Map T U),
    test.relative first → test.relative next → test.relative (first.thenMap next)
  cancelLeft : ∀ {S T U : Context.{u}} (first : Map S T) (next : Map T U),
    test.weak first → test.weak (first.thenMap next) → test.weak next

/-- A replacement retains the actual raw cospan and its three trivial
    inclusions. In the replacement both endpoint displays really are
    fibrations over its common object. -/
structure Replacement (test : Tests.{u}) (source : Cospan A) where
  chosen : Cospan A
  unit : Arrow source chosen
  leftMono : Mono unit.left.val
  rightMono : Mono unit.right.val
  commonMono : Mono unit.common.val
  leftWeak : test.weak unit.left.val
  rightWeak : test.weak unit.right.val
  commonWeak : test.weak unit.common.val
  leftFib : test.relative chosen.toLeft.val
  rightFib : test.relative chosen.toRight.val
  commonFib : test.relative chosen.common.project

variable (model : Model test) (source : Cospan A)

/-- Factor the actual common-object projection first. Factor the two
    ensuing actual endpoint maps over that chosen common replacement. -/
def replace : Replacement test source := by
  let common := Classical.choice (model.factor source.common.project)
  let left := Classical.choice (model.factor (source.toLeft.val.thenMap common.unit))
  let right := Classical.choice (model.factor (source.toRight.val.thenMap common.unit))
  let chosen : Cospan A :=
    { common := ⟨common.middle, common.project⟩
      left := ⟨left.middle, left.project.thenMap common.project⟩
      right := ⟨right.middle, right.project.thenMap common.project⟩
      toLeft := ⟨left.project, rfl⟩
      toRight := ⟨right.project, rfl⟩ }
  let unit : Arrow source chosen :=
    { common := ⟨common.unit, common.reads⟩
      left := ⟨left.unit, (congrArg (fun map => map.thenMap common.project) left.reads).trans
        ((congrArg source.toLeft.val.thenMap common.reads).trans source.toLeft.property)⟩
      right := ⟨right.unit, (congrArg (fun map => map.thenMap common.project) right.reads).trans
        ((congrArg source.toRight.val.thenMap common.reads).trans source.toRight.property)⟩
      left_square := Subtype.ext left.reads.symm
      right_square := Subtype.ext right.reads.symm }
  exact ⟨chosen, unit, left.mono, right.mono, common.mono, left.weak, right.weak, common.weak,
    left.fibrant, right.fibrant, common.fibrant⟩

variable {source} {target : Cospan A} (original : Arrow source target)
  (first : Replacement test source) (next : Replacement test target)

structure Comparison where
  actual : Arrow first.chosen next.chosen
  left_read : first.unit.left.thenDo actual.left = original.left.thenDo next.unit.left
  right_read : first.unit.right.thenDo actual.right = original.right.thenDo next.unit.right
  common_read : first.unit.common.thenDo actual.common = original.common.thenDo next.unit.common

section Compare

variable (lifting : TestLifting test)

include lifting in
/-- Compare two independently chosen actual replacements. First lift the
    common projection; the two endpoint lifts then use that very same
    common comparison. No functorial filler choice is required. -/
theorem compare_replacements : Nonempty (Comparison original first next) := by
  have commonFits : (original.common.val.thenMap next.unit.common.val).thenMap next.chosen.common.project =
      first.unit.common.val.thenMap first.chosen.common.project :=
    (congrArg original.common.val.thenMap next.unit.common.property).trans
      (original.common.property.trans first.unit.common.property.symm)
  obtain ⟨common, commonRead, commonBase⟩ :=
    (lifting.relative_iff _).mp next.commonFib first.unit.common.val first.commonMono first.commonWeak
      (original.common.val.thenMap next.unit.common.val) first.chosen.common.project commonFits
  have leftFits : (original.left.val.thenMap next.unit.left.val).thenMap next.chosen.toLeft.val =
      first.unit.left.val.thenMap (first.chosen.toLeft.val.thenMap common) :=
    (congrArg original.left.val.thenMap (congrArg Subtype.val next.unit.left_square).symm).trans
      ((congrArg (fun map => map.thenMap next.unit.common.val) (congrArg Subtype.val original.left_square).symm).trans
        ((congrArg source.toLeft.val.thenMap commonRead.symm).trans
          (congrArg (fun map => map.thenMap common) (congrArg Subtype.val first.unit.left_square))))
  have rightFits : (original.right.val.thenMap next.unit.right.val).thenMap next.chosen.toRight.val =
      first.unit.right.val.thenMap (first.chosen.toRight.val.thenMap common) :=
    (congrArg original.right.val.thenMap (congrArg Subtype.val next.unit.right_square).symm).trans
      ((congrArg (fun map => map.thenMap next.unit.common.val) (congrArg Subtype.val original.right_square).symm).trans
        ((congrArg source.toRight.val.thenMap commonRead.symm).trans
          (congrArg (fun map => map.thenMap common) (congrArg Subtype.val first.unit.right_square))))
  obtain ⟨left, leftRead, leftBase⟩ :=
    (lifting.relative_iff _).mp next.leftFib first.unit.left.val first.leftMono first.leftWeak
      (original.left.val.thenMap next.unit.left.val) (first.chosen.toLeft.val.thenMap common) leftFits
  obtain ⟨right, rightRead, rightBase⟩ :=
    (lifting.relative_iff _).mp next.rightFib first.unit.right.val first.rightMono first.rightWeak
      (original.right.val.thenMap next.unit.right.val) (first.chosen.toRight.val.thenMap common) rightFits
  let checked : Arrow first.chosen next.chosen :=
    { common := ⟨common, commonBase⟩
      left := ⟨left, (congrArg left.thenMap next.chosen.toLeft.property.symm).trans
        ((congrArg (fun map => map.thenMap next.chosen.common.project) leftBase).trans
          ((congrArg first.chosen.toLeft.val.thenMap commonBase).trans first.chosen.toLeft.property))⟩
      right := ⟨right, (congrArg right.thenMap next.chosen.toRight.property.symm).trans
        ((congrArg (fun map => map.thenMap next.chosen.common.project) rightBase).trans
          ((congrArg first.chosen.toRight.val.thenMap commonBase).trans first.chosen.toRight.property))⟩
      left_square := Subtype.ext leftBase.symm
      right_square := Subtype.ext rightBase.symm }
  exact ⟨⟨checked, Subtype.ext leftRead, Subtype.ext rightRead, Subtype.ext commonRead⟩⟩

end Compare

section Weak

variable (homotopy : Laws test) (proper : RightProper test) (lifting : TestLifting test)
  (compared : Comparison original first next)

include model homotopy proper lifting in
/-- Any actual comparison under the raw weak diagram gives the same
    test weak type of whole derived arities. This applies to the lifts
    produced by compare_replacements, including for the identity raw diagram. -/
theorem comparison_arity_weak (left : test.weak original.left.val)
    (right : test.weak original.right.val) (common : test.weak original.common.val) :
    test.weak compared.actual.arity.val := by
  have leftEq : first.unit.left.val.thenMap compared.actual.left.val =
      original.left.val.thenMap next.unit.left.val :=
    congrArg Subtype.val compared.left_read
  have leftWeak : test.weak compared.actual.left.val := model.cancelLeft _ _ first.leftWeak
    (leftEq.symm ▸ proper.compose _ _ left next.leftWeak)
  have rightEq : first.unit.right.val.thenMap compared.actual.right.val =
      original.right.val.thenMap next.unit.right.val :=
    congrArg Subtype.val compared.right_read
  have rightWeak : test.weak compared.actual.right.val := model.cancelLeft _ _ first.rightWeak
    (rightEq.symm ▸ proper.compose _ _ right next.rightWeak)
  have commonEq : first.unit.common.val.thenMap compared.actual.common.val =
      original.common.val.thenMap next.unit.common.val :=
    congrArg Subtype.val compared.common_read
  have commonWeak : test.weak compared.actual.common.val := model.cancelLeft _ _ first.commonWeak
    (commonEq.symm ▸ proper.compose _ _ common next.commonWeak)
  exact path_weak first.chosen.toLeft first.chosen.toRight next.chosen.toLeft next.chosen.toRight
    compared.actual.left compared.actual.right compared.actual.common compared.actual.left_square compared.actual.right_square
    homotopy proper lifting
    (first.chosen.toRight.property ▸ model.relative_comp _ _ first.rightFib first.commonFib)
    (next.chosen.toRight.property ▸ model.relative_comp _ _ next.rightFib next.commonFib)
    first.commonFib next.commonFib leftWeak rightWeak commonWeak

end Weak
end Model
end
end NatCubical.Glue.Sections.SignatureNativePrefixDerivedArityReplacement
