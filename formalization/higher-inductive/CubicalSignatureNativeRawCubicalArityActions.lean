import CubicalSignatureNativeRawCubicalBoundaryActions
import CubicalSignatureNativeWrittenBinderCharts

namespace NatCubical.Glue.Sections.SignatureNativeRawCubicalArityActions

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower (Object Move Endofunctor)
open SignatureNativePrefixRawArityMonos (Comparison variableArity constantArity compatible compose parameterArity parameter vertical)
open SignatureNativePrefixRecursiveFixedGuards (Parameter guard)
open SignatureNativePrefixRelativeMapSpaces (Space)
open SignatureNativeRecursiveAlgebraMapSpaces (ArityAction constantCube composeCube variableAction verticalAction parameterAction)
open SignatureNativeRawBoundaryExpressions (compatibleLeft compatibleRight withoutParameter fromGuard endpoint)
open SignatureNativeRawCubicalBoundaryActions (Respects Stable guardAction)
open SignatureNativePrefixResolutionDescent (Guard)
open SignatureNativeWrittenBinderCharts (readProfile fixedDomain fixedOver resultComparison externalArity externalParameter)

universe u

noncomputable section

variable {A : Context.{u}} {F G H : Endofunctor A} {X Y : Object A}

def fixedAction (fixed : Object A) : ArityAction (constantArity fixed) where
  apply := ⟨fun {d} _ => constantCube d (Move.id fixed), fun _ _ => rfl⟩
  constant _ _ := rfl
  compose _ _ := rfl

def composeAction (inside : ArityAction F) (outside : ArityAction G) : ArityAction (compose F G) where
  apply := inside.apply.thenMap outside.apply
  constant d move := (congrArg outside.apply.apply (inside.constant d move)).trans (outside.constant d (F.map move))
  compose first next := (congrArg outside.apply.apply (inside.compose first next)).trans (outside.compose _ _)

section Compatibility

variable (left : Comparison F H) (right : Comparison G H)
  (first : ArityAction F) (next : ArityAction G) {common : ArityAction H}
  (leftNatural : Respects left first common) (rightNatural : Respects right next common)

private def compatibleCube {d : Nat} (cube : (Space X.project Y.project).At d) :
    (Space ((compatible left right).obj X).project ((compatible left right).obj Y).project).At d where
  val := {
    apply point := ⟨((first.apply.apply cube).val.apply (point.1.val.1, point.2),
      (next.apply.apply cube).val.apply (point.1.val.2, point.2)),
      (rightNatural cube point.1.val.2 point.2).trans
        ((congrArg (fun value => (common.apply.apply cube).val.apply (value, point.2)) point.1.property).trans
          (leftNatural cube point.1.val.1 point.2).symm)⟩
    natural point sub := Subtype.ext (Prod.ext ((first.apply.apply cube).val.natural (point.1.val.1, point.2) sub)
      ((next.apply.apply cube).val.natural (point.1.val.2, point.2) sub)) }
  property := Map.equal_of_apply_eq fun point =>
    congrArg (fun map => map.apply (point.1.val.1, point.2)) (first.apply.apply cube).property

/-- A compatible pair has the whole cubical action of its two original
    operands when the comparisons to the common arity respect that action. -/
def compatibleAction : ArityAction (compatible left right) where
  apply := ⟨compatibleCube left right first next leftNatural rightNatural,
    fun cube sub => Subtype.ext (Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext
      (congrArg (fun map => map.val.apply (point.1.val.1, point.2)) (first.apply.natural cube sub))
      (congrArg (fun map => map.val.apply (point.1.val.2, point.2)) (next.apply.natural cube sub))))⟩
  constant d move := Subtype.ext (Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext
    (congrArg (fun map => map.val.apply (point.1.val.1, point.2)) (first.constant d move))
    (congrArg (fun map => map.val.apply (point.1.val.2, point.2)) (next.constant d move))))
  compose before after := Subtype.ext (Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext
    (congrArg (fun map => map.val.apply (point.1.val.1, point.2)) (first.compose before after))
    (congrArg (fun map => map.val.apply (point.1.val.2, point.2)) (next.compose before after))))

theorem compatibleLeft_respects :
    Respects (compatibleLeft left right) (compatibleAction left right first next leftNatural rightNatural) first := by
  intro X Y d cube e point clock
  rfl

theorem compatibleRight_respects :
    Respects (compatibleRight left right) (compatibleAction left right first next leftNatural rightNatural) next := by
  intro X Y d cube e point clock
  rfl

end Compatibility

section Primitives

variable (action : ArityAction F) {K Q : Context.{u}}

theorem withoutParameter_respects : Respects (withoutParameter F K) (parameterAction action K) action := by
  intro X Y d cube e point clock
  rfl

theorem parameter_stable : Stable (parameter F K) (parameterAction action K) := by
  intro X Y d cube e point clock
  rfl

theorem fromGuard_respects (profile : Parameter F K) (face : Guard K) (stable : Stable profile action) :
    Respects (fromGuard profile face) (guardAction action profile stable face) action := by
  intro X Y d cube e point clock
  rfl

theorem fixed_respects {left right : Object A} (map : Move left right) :
    Respects ({ value _ := map, natural _ := rfl } : Comparison (constantArity left) (constantArity right))
      (fixedAction left) (fixedAction right) := by
  intro X Y d cube e point clock
  rfl

theorem endpoint_respects (side : Bool) : Respects (endpoint (A := A) side) verticalAction variableAction := by
  intro X Y d cube e point clock
  exact (cube.val.natural (point.val.2, (representable d).restrict clock CubeSub.weaken) (CubeSub.close side)).trans
    (congrArg cube.val.apply (Prod.ext rfl (restrict_weaken_close (representable d) clock side)))

theorem result_respects : Respects (resultComparison F) action (fixedAction ⟨A, Map.identityMap A⟩) := by
  intro X Y d cube e point clock
  exact congrArg (fun map => map.apply (point, clock)) (action.apply.apply cube).property

variable (profile : Parameter F K) (stable : Stable profile action) (q : Map Q K)

include stable in
theorem readProfile_respects : Respects (readProfile profile) action (fixedAction (fixedOver A K)) := by
  intro X Y d cube e point clock
  exact Prod.ext (congrArg (fun map => map.apply (point, clock)) (action.apply.apply cube).property)
    (stable cube point clock)

/-- The written external binder retains the actual external slot and
    inherits its cubical action from the existing body chart. -/
def externalAction : ArityAction (externalArity profile q) :=
  compatibleAction (readProfile profile) (fixedDomain q) action (fixedAction (fixedOver A Q))
    (readProfile_respects action profile stable) (fixed_respects _)

theorem external_stable : Stable (externalParameter profile q) (externalAction action profile stable q) := by
  intro X Y d cube e point clock
  rfl

end Primitives

end
end NatCubical.Glue.Sections.SignatureNativeRawCubicalArityActions
