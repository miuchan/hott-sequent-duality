import CubicalSignatureNativeRawBoundaryDescent

namespace NatCubical.Glue.Sections.SignatureNativeRawSubstitutionExpressions

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower (Object Move Endofunctor)
open SignatureNativePrefixRecursiveFixedGuards (Parameter guard includeGuard)
open SignatureNativePrefixRawArityMonos (Comparison compatible)
open SignatureNativeRawBoundaryExpressions (thenMap compatibleLeft compatibleRight)
open SignatureNativePrefixResolutionDescent (Guard)

universe u

noncomputable section

variable {A : Context.{u}} {F G L R D : Endofunctor A}

theorem comparison_ext {first next : Comparison F G} (values : ∀ X, first.value X = next.value X) : first = next := by
  cases first
  cases next
  cases funext values
  rfl

/-- Build the actual raw dependent input from its two written operands.
    Their compatibility is checked on the common result/profile chart. -/
def pair (left : Comparison L D) (right : Comparison R D) (prior : Comparison F L) (operand : Comparison F R)
    (agrees : thenMap prior left = thenMap operand right) : Comparison F (compatible left right) where
  value X := ⟨{
    apply point := ⟨((prior.value X).val.apply point, (operand.value X).val.apply point),
      congrArg (fun comparison => (comparison.value X).val.apply point) agrees.symm⟩
    natural point sub := Subtype.ext (Prod.ext ((prior.value X).val.natural point sub)
      ((operand.value X).val.natural point sub)) }, (prior.value X).property⟩
  natural move := Subtype.ext (Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext
    (congrArg (fun arrow => arrow.val.apply point) (prior.natural move))
    (congrArg (fun arrow => arrow.val.apply point) (operand.natural move))))

theorem pair_left (left : Comparison L D) (right : Comparison R D) (prior : Comparison F L) (operand : Comparison F R)
    (agrees : thenMap prior left = thenMap operand right) :
    thenMap (pair left right prior operand agrees) (compatibleLeft left right) = prior := by
  cases prior
  rfl

theorem pair_right (left : Comparison L D) (right : Comparison R D) (prior : Comparison F L) (operand : Comparison F R)
    (agrees : thenMap prior left = thenMap operand right) :
    thenMap (pair left right prior operand agrees) (compatibleRight left right) = operand := by
  cases operand
  rfl

/-- A raw cut transports its entire evaluated input, and membership in a
    guarded domain is checked at the actual substituted external argument. -/
def restrict {K Q : Context.{u}} (cut : Comparison F G) (before : Parameter F K) (after : Parameter G Q)
    (source : Guard K) (target : Guard Q)
    (preserve : ∀ X {d} (point : (F.obj X).total.At d), source.Holds ((before.map X).apply point) →
      target.Holds ((after.map X).apply ((cut.value X).val.apply point))) :
    Comparison (guard F before source) (guard G after target) where
  value X := ⟨⟨fun point => ⟨(cut.value X).val.apply point.val, preserve X point.val point.property⟩,
    fun point sub => Subtype.ext ((cut.value X).val.natural point.val sub)⟩, (congrArg
      (fun map => (includeGuard F before source X).val.thenMap map)
      (cut.value X).property)⟩
  natural move := Subtype.ext (Map.equal_of_apply_eq fun point => Subtype.ext
    (congrArg (fun arrow => arrow.val.apply point.val) (cut.natural move)))

end
end NatCubical.Glue.Sections.SignatureNativeRawSubstitutionExpressions
