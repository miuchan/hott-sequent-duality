import CubicalSignatureNativeCompiledPairedVerticalTower

namespace NatCubical.Glue.Sections.SignatureNativeCompiledPairedVerticalMaps

open SignatureIdentityCompiler (Context)
open SignatureNativeDependentSorts (Model)
open SignatureNativeCompiledPairedVerticalTower (index row rawInput rawGuard rawParameter rawFirstGuard rawBoundary
  rawBoundary_natural generated theory firstChart completion)
open SignatureNativePrefixRecursiveCellTower (Object Move Algebra)
open SignatureNativeGuardRelativeAlgebraMaps (GuardedAction pathInputGuardedAction)
open SignatureNativeRecursiveAlgebraMapSpaces (StrictMaps ArityAction pathInputAction)
open SignatureNativePrefixRelativeMapSpaces (Space)
open PrincipalMatching (OrdinalShape)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u

noncomputable section

variable {A : Context.{u}} {T U : Object A}

private abbrev child {d : Nat} (cube : (Space T.project U.project).At d) :=
  pathInputAction.apply.apply cube

private def pairedCube {d : Nat} (cube : (Space T.project U.project).At d) :
    (Space ((rawInput A).obj T).project ((rawInput A).obj U).project).At d where
  val := {
    apply point :=
      let left := (child cube).val.apply (point.1.val.1, point.2)
      let right := (child cube).val.apply (point.1.val.2, point.2)
      let receives := (child cube).property
      ⟨(left, right), (congrArg (fun map => map.apply (point.1.val.2, point.2)) receives).trans
        (point.1.property.trans (congrArg (fun map => map.apply (point.1.val.1, point.2)) receives).symm)⟩
    natural point sub := Subtype.ext (Prod.ext ((child cube).val.natural (point.1.val.1, point.2) sub)
      ((child cube).val.natural (point.1.val.2, point.2) sub)) }
  property := Map.equal_of_apply_eq fun point =>
    congrArg (fun map => map.apply (point.1.val.1, point.2)) (child cube).property

/-- The same exterior map is evaluated on each full vertical path.
    It leaves the common declared result and both clocks exact. -/
def inputAction : ArityAction (rawInput A) where
  apply := ⟨pairedCube, fun cube sub => by
    apply Subtype.ext
    apply Map.equal_of_apply_eq
    intro e point
    apply Subtype.ext
    have natural := pathInputAction.apply.natural cube sub
    exact Prod.ext (congrArg (fun move => move.val.apply (point.1.val.1, point.2)) natural)
      (congrArg (fun move => move.val.apply (point.1.val.2, point.2)) natural)⟩
  constant d move := by
    apply Subtype.ext
    apply Map.equal_of_apply_eq
    intro e point
    apply Subtype.ext
    have constant := pathInputAction.constant d move
    exact Prod.ext (congrArg (fun move => move.val.apply (point.1.val.1, point.2)) constant)
      (congrArg (fun move => move.val.apply (point.1.val.2, point.2)) constant)
  compose first next := by
    apply Subtype.ext
    apply Map.equal_of_apply_eq
    intro e point
    apply Subtype.ext
    have composed := pathInputAction.compose first next
    exact Prod.ext (congrArg (fun move => move.val.apply (point.1.val.1, point.2)) composed)
      (congrArg (fun move => move.val.apply (point.1.val.2, point.2)) composed)

private def guardedCube {d : Nat} (cube : (Space T.project U.project).At d) :
    (Space ((rawGuard A).obj T).project ((rawGuard A).obj U).project).At d where
  val := ⟨fun point => ⟨(pairedCube cube).val.apply (point.1.val, point.2), point.1.property⟩,
    fun point sub => Subtype.ext ((pairedCube cube).val.natural (point.1.val, point.2) sub)⟩
  property := Map.equal_of_apply_eq fun point => congrArg (fun map => map.apply (point.1.val, point.2)) (pairedCube cube).property

private def guardAction : ArityAction (rawGuard A) where
  apply := ⟨guardedCube, fun cube sub => by
    apply Subtype.ext
    apply Map.equal_of_apply_eq
    intro e point
    exact Subtype.ext (congrArg (fun move => move.val.apply (point.1.val, point.2)) (inputAction.apply.natural cube sub))⟩
  constant d move := by
    apply Subtype.ext
    apply Map.equal_of_apply_eq
    intro e point
    exact Subtype.ext (congrArg (fun move => move.val.apply (point.1.val, point.2)) (inputAction.constant d move))
  compose first next := by
    apply Subtype.ext
    apply Map.equal_of_apply_eq
    intro e point
    exact Subtype.ext (congrArg (fun move => move.val.apply (point.1.val, point.2)) (inputAction.compose first next))

abbrev rawTheory (A : Context.{u}) :=
  SignatureNativePrefixRecursiveFixedGuards.signature (rawInput A) (rawParameter A)
    SignatureNativePathInputRule.clockGuard (rawBoundary A) (rawBoundary_natural A) (generated A).mono

/-- The action on the paired guard retains its actual right operand
    and satisfies the boundary equation by the first original path. -/
def guardedAction (A : Context.{u}) : GuardedAction (rawTheory A) where
  input := inputAction
  guard := guardAction
  include_natural _ := rfl
  boundary_natural {T U d} cube := by
    apply Subtype.ext
    apply Map.equal_of_apply_eq
    intro e point
    exact congrArg (fun move => move.val.apply ((rawFirstGuard A T).val.apply point.1, point.2))
      ((pathInputGuardedAction A).boundary_natural cube)

variable {B : Context.{u}} (model : Model B) {O : OrdinalShape.{u}} {start : O.Index}
  (noLast : ∀ i, ∃ j, O.before i j) (least : ∀ i, O.atOrBefore start i)

/-- The completed paired tower has the actual compiled seed and cell
    comparison for strict maps in every exterior cubical rank. -/
def mappingIso (target : Algebra (theory model)) :
    Iso (StrictMaps (guardedAction (index model)).input (completion model start noLast).algebra target)
      ((firstChart model).AttachmentCubes (guardedAction (index model)) target) :=
  (firstChart model).completionIso (guardedAction (index model)) target least (completion model start noLast)

end
end NatCubical.Glue.Sections.SignatureNativeCompiledPairedVerticalMaps
