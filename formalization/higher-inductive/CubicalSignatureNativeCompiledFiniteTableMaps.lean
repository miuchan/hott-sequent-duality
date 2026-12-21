import CubicalSignatureNativeCompiledFiniteTableTower

namespace NatCubical.Glue.Sections.SignatureNativeCompiledFiniteTableMaps

open SignatureIdentityCompiler (Context)
open SignatureNativeDependentSorts (Model)
open SignatureNativeCompiledFiniteTableTower
  (Discrete Values mapValues theory arityIso guardIso arityIso_change guardIso_change boundary_reads firstChart completion)
open SignatureNativeCompiledTableTower (Index)
open SignatureNativeGuardedCellFilling (faceContext)
open SignatureAlgebraMapCubes (Parameters)
open SignatureNativeGuardRelativeAlgebraMaps (GuardedAction)
open SignatureNativeRecursiveAlgebraMapSpaces (ArityAction StrictMaps)
open SignatureNativePrefixRecursiveCellTower (Object Move Endofunctor Algebra)
open SignatureNativePrefixRelativeMapSpaces (Product Space parameterInclusion tensor)
open PrincipalMatching (OrdinalShape)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u

noncomputable section

variable {J : Type u} {P : Context.{u}} {X Y : Object Index.{u}}

private abbrev Coordinates (J : Type u) (P : Context.{u}) (X : Object Index.{u}) :=
  Product (Values J X.total) P

private def slotwise {d : Nat} (cube : (Space X.project Y.project).At d) :
    Map (Parameters (Coordinates J P X) d) (Coordinates J P Y) where
  apply point := (fun slot => cube.val.apply (point.1.1 slot, point.2), point.1.2)
  natural point sub := Prod.ext (funext fun slot => cube.val.natural (point.1.1 slot, point.2) sub) rfl

private def readCube (F : Endofunctor Index.{u})
    (chart : ∀ X, Iso (F.obj X).total (Coordinates J P X)) {d : Nat} (cube : (Space X.project Y.project).At d) :
    (Space (F.obj X).project (F.obj Y).project).At d where
  val := ((parameterInclusion (chart X).forward d).thenMap (slotwise cube)).thenMap (chart Y).backward
  property := Map.equal_of_apply_eq fun point => by
    cases (F.obj X).project.apply point.1
    cases (F.obj Y).project.apply
      ((chart Y).backward.apply ((slotwise cube).apply ((chart X).forward.apply point.1, point.2)))
    rfl

private theorem readCube_coordinates (F : Endofunctor Index.{u})
    (chart : ∀ X, Iso (F.obj X).total (Coordinates J P X)) {d e : Nat} (cube : (Space X.project Y.project).At d)
    (point : (Parameters (F.obj X).total d).At e) :
    (chart Y).forward.apply ((readCube F chart cube).val.apply point) =
      (slotwise cube).apply ((chart X).forward.apply point.1, point.2) :=
  (chart Y).forward_backward _

private def chartAction (F : Endofunctor Index.{u})
    (chart : ∀ X, Iso (F.obj X).total (Coordinates J P X))
    (natural : ∀ {X Y} (move : Move X Y), (F.map move).val.thenMap (chart Y).forward =
      (chart X).forward.thenMap (tensor (mapValues move.val) (Map.identityMap P))) : ArityAction F where
  apply := ⟨readCube F chart, fun _ _ => Subtype.ext rfl⟩
  constant _ move := by
    apply Subtype.ext
    apply Map.equal_of_apply_eq
    intro e point
    have along := congrArg (fun map => map.apply point.1) (natural move)
    exact (congrArg (chart _).backward.apply along.symm).trans ((chart _).backward_forward _)
  compose first next := by
    apply Subtype.ext
    apply Map.equal_of_apply_eq
    intro e point
    exact congrArg (fun checked => (chart _).backward.apply
      ((slotwise next).apply (checked, point.2))) (readCube_coordinates F chart first point).symm

variable {K : Context.{u}} (face : CofibrantParameterFace Cofibrations.original K)
  (pick : Map (faceContext face) (Discrete J))

private abbrev inputAction :=
  chartAction (theory face pick).input (arityIso face pick) (arityIso_change face pick)

private abbrev guardAction :=
  chartAction (theory face pick).guard (guardIso face pick) (guardIso_change face pick)

private theorem include_coordinates (X : Object Index.{u}) {d : Nat}
    (point : ((theory face pick).guard.obj X).total.At d) :
    (arityIso face pick X).forward.apply (((theory face pick).includeGuard X).val.apply point) =
      (((guardIso face pick X).forward.apply point).1, ((guardIso face pick X).forward.apply point).2.val) :=
  rfl

/-- A whole exterior map acts at each named external slot. It preserves
    the original clock and its guard, including the slot selected by
    the checked boundary. Finiteness is needed only for continuity. -/
def guardedAction : GuardedAction (theory face pick) where
  input := inputAction face pick
  guard := guardAction face pick
  include_natural {X Y d} cube := by
    apply Subtype.ext
    apply Map.equal_of_apply_eq
    intro e point
    let oldInclude := (theory face pick).includeGuard X
    let newInclude := (theory face pick).includeGuard Y
    let input := readCube (theory face pick).input (arityIso face pick) cube
    let guard := readCube (theory face pick).guard (guardIso face pick) cube
    have same : (arityIso face pick Y).forward.apply (input.val.apply (oldInclude.val.apply point.1, point.2)) =
        (arityIso face pick Y).forward.apply (newInclude.val.apply (guard.val.apply point)) :=
      (readCube_coordinates (theory face pick).input (arityIso face pick) cube (oldInclude.val.apply point.1, point.2)).trans
        ((congrArg (fun named : (Coordinates J (faceContext face) Y).At e => (named.1, named.2.val))
          (readCube_coordinates (theory face pick).guard (guardIso face pick) cube point)).symm.trans
            (include_coordinates face pick Y (guard.val.apply point)).symm)
    exact ((arityIso face pick Y).backward_forward _).symm.trans
      ((congrArg (arityIso face pick Y).backward.apply same).trans ((arityIso face pick Y).backward_forward _))
  boundary_natural {X Y d} cube := by
    apply Subtype.ext
    apply Map.equal_of_apply_eq
    intro e point
    have same := congrArg
      (fun named : (Coordinates J (faceContext face) Y).At e => named.1 (pick.apply named.2).down)
      (readCube_coordinates (theory face pick).guard (guardIso face pick) cube point)
    exact (boundary_reads face pick Y _).trans
      (same.trans (congrArg (fun value => cube.val.apply (value, point.2)) (boundary_reads face pick X point.1).symm))

variable (model : Model Index.{u}) {O : OrdinalShape.{u}} {start : O.Index}
  (noLast : ∀ stage, ∃ later, O.before stage later)
  (least : ∀ stage, O.atOrBefore start stage)
  {n : Nat} (enumerate : Fin n → J) (covers : ∀ slot, ∃ i, enumerate i = slot)

/-- The strictly completed finite table uses the original compiled
    attachment and its slotwise action at every exterior rank. -/
def mappingIso (target : Algebra (theory face pick)) :
    Iso (StrictMaps (guardedAction face pick).input
      (completion face pick model start noLast enumerate covers).algebra target)
      ((firstChart face pick model).AttachmentCubes (guardedAction face pick) target) :=
  (firstChart face pick model).completionIso (guardedAction face pick) target least
    (completion face pick model start noLast enumerate covers)

end
end NatCubical.Glue.Sections.SignatureNativeCompiledFiniteTableMaps
