import CubicalSignatureNativeRawArityDirectedContinuity
import CubicalSignatureNativeRawTableDirectedContinuity

namespace NatCubical.Glue.Sections.SignatureNativeGeneratedRawArities

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower (Object Move Endofunctor Signature)
open SignatureNativePrefixRecursiveFixedGuards (PreservesMonos Parameter guard)
open SignatureNativePrefixRawArityMonos (variableArity constantArity vertical compose parameterArity productArity compatible Comparison table)
open SignatureNativeRawArityDirectedContinuity (Preserves)
open SignatureNativePrefixTableContinuity (FibreBounds)
open PrincipalMatching (DirectedStages)

universe u

noncomputable section

variable {A : Context.{u}}

/-- A construction of the actual raw arity over its original result
    slice. Compatibility arrows and the parameter of each fixed guard
    belong to the corresponding written construction. -/
inductive Generated : Endofunctor A → Type (u + 2) where
  | carrier : Generated (variableArity A)
  | fixed (value : Object A) : Generated (constantArity value)
  | path : Generated vertical
  | substitute {before after : Endofunctor A} (inside : Generated before) (outside : Generated after) :
    Generated (compose before after)
  | parameter {F : Endofunctor A} (body : Generated F) (profile : Context.{u}) : Generated (parameterArity F profile)
  | product {J : Type u} (part : J → Endofunctor A) (children : ∀ j, Generated (part j)) : Generated (productArity part)
  | compare {F G H : Endofunctor A} (left : Comparison F H) (right : Comparison G H)
      (leftArity : Generated F) (rightArity : Generated G) (common : Generated H) : Generated (compatible left right)
  | tabulate {F : Endofunctor A} {Q K : Context.{u}} (q : Map Q K) (slots : Parameter F Q)
      (body : Generated F) : Generated (table q F slots)
  | restrict {F : Endofunctor A} {K : Context.{u}} (body : Generated F) (parameter : Parameter F K)
      (face : CofibrantParameterFace Cofibrations.original K) : Generated (guard F parameter face)

namespace Generated

variable {F : Endofunctor A}

def Bounds (I : DirectedStages.{u}) : {F : Endofunctor A} → Generated F → Prop
  | _, .carrier | _, .fixed _ | _, .path => True
  | _, .substitute inside outside => Bounds I inside ∧ Bounds I outside
  | _, .parameter body _ => Bounds I body
  | _, .product (J := J) _ children => I.HasCommonBound J ∧ ∀ j, Bounds I (children j)
  | _, .compare _ _ left right common => Bounds I left ∧ Bounds I right ∧ Bounds I common
  | _, .tabulate q _ body => FibreBounds q I ∧ Bounds I body
  | _, .restrict body _ _ => Bounds I body

theorem mono (arity : Generated F) : PreservesMonos F := by
  induction arity with
  | carrier => exact SignatureNativePrefixRawArityMonos.variable_mono
  | fixed value => exact SignatureNativePrefixRawArityMonos.constant_mono value
  | path => exact SignatureNativePrefixRawArityMonos.vertical_preserves
  | substitute _ _ inside outside => exact SignatureNativePrefixRawArityMonos.compose_mono inside outside
  | parameter _ profile body => exact SignatureNativePrefixRawArityMonos.parameter_mono _ profile body
  | product parts _ children => exact SignatureNativePrefixRawArityMonos.product_mono parts children
  | compare left right _ _ _ first next _ => exact SignatureNativePrefixRawArityMonos.compatible_mono left right first next
  | tabulate q slots _ body => exact SignatureNativePrefixRawArityMonos.table_mono q _ slots body
  | restrict _ _ _ body =>
    intro X Y arrow monic d first next same
    exact Subtype.ext (body arrow monic d (congrArg Subtype.val same))

/-- The single generated derivation supplies the actual two pointwise
    colimit tests for the chosen directed order. In a compatibility
    node, the common comparison type supplies the eventual equality. -/
theorem preserves {I : DirectedStages.{u}} (arity : Generated F) (bounded : arity.Bounds I) : Preserves I F := by
  open SignatureNativeRawArityDirectedContinuity in
  induction arity with
  | carrier => exact variable_preserves
  | fixed value => exact constant_preserves value
  | path => exact vertical_preserves
  | substitute _ _ inside outside => exact compose_preserves (inside bounded.1) (outside bounded.2)
  | parameter _ profile body => exact parameter_preserves profile (body bounded)
  | product parts _ children => exact product_preserves parts bounded.1 (fun i => children i (bounded.2 i))
  | compare left right _ _ _ first next common =>
    exact compatible_preserves left right (first bounded.1) (next bounded.2.1) (common bounded.2.2)
  | tabulate q slots _ body => exact SignatureNativeRawTableDirectedContinuity.table_preserves q _ slots bounded.1 (body bounded.2)
  | restrict _ parameter face body => exact guard_preserves parameter face (body bounded)

end Generated

end
end NatCubical.Glue.Sections.SignatureNativeGeneratedRawArities
