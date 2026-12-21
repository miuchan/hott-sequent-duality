import CubicalSignatureNativeCompiledProfileTables

namespace NatCubical.Glue.Sections.SignatureNativeCompiledProfileTableMaps

open SignatureIdentityCompiler (Context)
open SignatureNativeDependentSorts (Model)
open SignatureNativeCompiledProfileTables
  (Profiles Slots q Coordinates GuardCoordinates theory arityIso guardIso arityIso_change guardIso_change
    guard_inclusion selectedIndex boundary_reads firstChart completion FiniteProfiles)
open SignatureNativeCompiledTableTower (Index)
open SignatureNativeGuardedCellFilling (faceContext inclusion)
open SignatureAlgebraMapCubes (Parameters)
open SignatureNativeGuardRelativeAlgebraMaps (GuardedAction)
open SignatureNativeRecursiveAlgebraMapSpaces (ArityAction StrictMaps)
open SignatureNativePrefixRecursiveCellTower (Object Move Algebra)
open SignatureNativePrefixRelativeMapSpaces (Space parameterInclusion)
open PrincipalMatching (OrdinalShape)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u

noncomputable section

variable {P : Type u} (J : P → Type u) {C : Context.{u}} {X Y : Object Index.{u}}

private def slotwise {d : Nat} (cube : (Space X.project Y.project).At d) :
    Map (Parameters (Coordinates J C X.total) d) (Coordinates J C Y.total) where
  apply point := ⟨point.1.1, fun slot => cube.val.apply (point.1.2 slot, point.2)⟩
  natural point sub := Sigma.ext rfl (heq_of_eq (funext fun slot => cube.val.natural (point.1.2 slot, point.2) sub))

variable (face : CofibrantParameterFace Cofibrations.original (Profiles P C))
  (select : Map (faceContext face) (Slots J C)) (selects : select.thenMap (q J) = inclusion face)

private def onGuard {d : Nat} (cube : (Space X.project Y.project).At d) :
    Map (Parameters (GuardCoordinates J face X) d) (GuardCoordinates J face Y) where
  apply point := ⟨(slotwise J cube).apply (point.1.val, point.2), point.1.property⟩
  natural point sub := Subtype.ext ((slotwise J cube).natural (point.1.val, point.2) sub)

private abbrev arity (X : Object Index.{u}) := (theory J face select selects).input.obj X
private abbrev guard (X : Object Index.{u}) := (theory J face select selects).guard.obj X

private theorem sameIndex {d : Nat} (first next : Index.{u}.At d) : first = next := by
  cases first
  cases next
  rfl

private def arityCube {d : Nat} (cube : (Space X.project Y.project).At d) :
    (Space (arity J face select selects X).project (arity J face select selects Y).project).At d where
  val := ((parameterInclusion (arityIso J face select selects X).forward d).thenMap (slotwise J cube)).thenMap
    (arityIso J face select selects Y).backward
  property := Map.equal_of_apply_eq fun _ => sameIndex _ _

private def guardCube {d : Nat} (cube : (Space X.project Y.project).At d) :
    (Space (guard J face select selects X).project (guard J face select selects Y).project).At d where
  val := ((parameterInclusion (guardIso J face select selects X).forward d).thenMap (onGuard J face cube)).thenMap
    (guardIso J face select selects Y).backward
  property := Map.equal_of_apply_eq fun _ => sameIndex _ _

private theorem arity_coordinates {d e : Nat} (cube : (Space X.project Y.project).At d)
    (point : (Parameters (arity J face select selects X).total d).At e) :
    (arityIso J face select selects Y).forward.apply ((arityCube J face select selects cube).val.apply point) =
      (slotwise J cube).apply ((arityIso J face select selects X).forward.apply point.1, point.2) :=
  (arityIso J face select selects Y).forward_backward _

private theorem guard_coordinates {d e : Nat} (cube : (Space X.project Y.project).At d)
    (point : (Parameters (guard J face select selects X).total d).At e) :
    (guardIso J face select selects Y).forward.apply ((guardCube J face select selects cube).val.apply point) =
      (onGuard J face cube).apply ((guardIso J face select selects X).forward.apply point.1, point.2) :=
  (guardIso J face select selects Y).forward_backward _

private def arityAction : ArityAction (theory J face select selects).input where
  apply := ⟨arityCube J face select selects, fun _ _ => Subtype.ext rfl⟩
  constant _ move := by
    apply Subtype.ext
    apply Map.equal_of_apply_eq
    intro e point
    have along := congrArg (fun map => map.apply point.1) (arityIso_change J face select selects move)
    exact (congrArg (arityIso J face select selects _).backward.apply along.symm).trans
      ((arityIso J face select selects _).backward_forward _)
  compose first next := by
    apply Subtype.ext
    apply Map.equal_of_apply_eq
    intro e point
    exact congrArg (fun checked => (arityIso J face select selects _).backward.apply
      ((slotwise J next).apply (checked, point.2))) (arity_coordinates J face select selects first point).symm

private def guardAction : ArityAction (theory J face select selects).guard where
  apply := ⟨guardCube J face select selects, fun _ _ => Subtype.ext rfl⟩
  constant _ move := by
    apply Subtype.ext
    apply Map.equal_of_apply_eq
    intro e point
    exact (congrArg (guardIso J face select selects _).backward.apply
      (Subtype.ext (guardIso_change J face select selects move point.1).symm)).trans
      ((guardIso J face select selects _).backward_forward _)
  compose first next := by
    apply Subtype.ext
    apply Map.equal_of_apply_eq
    intro e point
    exact congrArg (fun checked => (guardIso J face select selects _).backward.apply
      ((onGuard J face next).apply (checked, point.2))) (guard_coordinates J face select selects first point).symm

/-- Each exterior map acts only on the values at the selected profile.
    The full clock and profile, the guard, and its chosen slot persist. -/
def guardedAction : GuardedAction (theory J face select selects) where
  input := arityAction J face select selects
  guard := guardAction J face select selects
  include_natural {X Y d} cube := by
    apply Subtype.ext
    apply Map.equal_of_apply_eq
    intro e point
    let oldInclude := (theory J face select selects).includeGuard X
    let newInclude := (theory J face select selects).includeGuard Y
    let input := arityCube J face select selects cube
    let guarded := guardCube J face select selects cube
    have same : (arityIso J face select selects Y).forward.apply (input.val.apply (oldInclude.val.apply point.1, point.2)) =
        (arityIso J face select selects Y).forward.apply (newInclude.val.apply (guarded.val.apply point)) :=
      (arity_coordinates J face select selects cube (oldInclude.val.apply point.1, point.2)).trans
        ((congrArg Subtype.val (guard_coordinates J face select selects cube point)).symm.trans
          (guard_inclusion J face select selects Y (guarded.val.apply point)).symm)
    exact ((arityIso J face select selects Y).backward_forward _).symm.trans
      ((congrArg (arityIso J face select selects Y).backward.apply same).trans
        ((arityIso J face select selects Y).backward_forward _))
  boundary_natural {X Y d} cube := by
    apply Subtype.ext
    apply Map.equal_of_apply_eq
    intro e point
    have moved := congrArg
      (fun named : (GuardCoordinates J face Y).At e => named.val.2 (selectedIndex J face select selects Y named))
      (guard_coordinates J face select selects cube point)
    exact (boundary_reads J face select selects Y _).trans
      (moved.trans (congrArg (fun value => cube.val.apply (value, point.2))
        (boundary_reads J face select selects X point.1).symm))

variable (model : Model Index.{u}) {O : OrdinalShape.{u}} {start : O.Index}
  (noLast : ∀ stage, ∃ later, O.before stage later)
  (least : ∀ stage, O.atOrBefore start stage) (finite : FiniteProfiles J)

/-- Strict maps from the completed compiled profiled table preserve the
    original seed and cell in every exterior cubical rank. -/
def mappingIso (target : Algebra (theory J face select selects)) :
    Iso (StrictMaps (guardedAction J face select selects).input
      (completion J face select selects model start noLast finite).algebra target)
      ((firstChart J face select selects model).AttachmentCubes (guardedAction J face select selects) target) :=
  (firstChart J face select selects model).completionIso (guardedAction J face select selects) target least
    (completion J face select selects model start noLast finite)

end
end NatCubical.Glue.Sections.SignatureNativeCompiledProfileTableMaps
