import CubicalSignatureNativePrefixPiEndpoints

namespace NatCubical.Glue.Sections.SignatureNativePrefixCartesianPullbacks

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativeGuardedCellModelsPullbacks (TotalPullback)
open SignatureNativePrefixPiEndpoints (Cartesian)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)

universe u

noncomputable section

variable {B : Context.{u}} (old : Prefix B) {S : Shape old.paths} (E : Endpoint S)
  (cartesian : Cartesian E) (arity : old.Supported S)
  {X Y Z : old.models.Obj} (a : old.models.Hom X Z) (b : old.models.Hom Y Z) (fib : old.Fibration b)

private abbrev cone := (old.pullback a b fib).1.cone
private abbrev pair := (E.change b).value.pullback (E.change a).value
private abbrev fromLeft := (E.change b).value.pullbackProjection (E.change a).value
private abbrev fromRight := (E.change b).value.pullbackForget (E.change a).value

private theorem base_square :
    ((fromLeft old E a b).thenMap (E.family X).family.projection).thenMap (S.change a) =
    ((fromRight old E a b).thenMap (E.family Y).family.projection).thenMap (S.change b) :=
  Map.equal_of_apply_eq fun point => (((E.change a).over point.val.1).symm.trans
    (congrArg Sigma.fst point.property.symm)).trans ((E.change b).over point.val.2)

private abbrev base := (arity a b fib).lift ((fromLeft old E a b).thenMap (E.family X).family.projection)
  ((fromRight old E a b).thenMap (E.family Y).family.projection) (base_square old E a b)

private theorem base_left {d : Nat} (point : (pair old E a b).At d) :
    (S.change (cone old a b fib).left).apply ((base old E arity a b fib).apply point) = point.val.1.1 :=
  congrArg (fun map => map.apply point) ((arity a b fib).lift_left _ _ (base_square old E a b))

private theorem base_right {d : Nat} (point : (pair old E a b).At d) :
    (S.change (cone old a b fib).right).apply ((base old E arity a b fib).apply point) = point.val.2.1 :=
  congrArg (fun map => map.apply point) ((arity a b fib).lift_right _ _ (base_square old E a b))

private def lifting : Map (pair old E a b) (E.family (cone old a b fib).apex).family.total :=
  liftMap (cartesian (cone old a b fib).left) (base old E arity a b fib) (fromLeft old E a b)
    (fun point => (base_left old E arity a b fib point).symm)

private theorem lifting_left {d : Nat} (point : (pair old E a b).At d) :
    (E.change (cone old a b fib).left).value.apply ((lifting old E cartesian arity a b fib).apply point) = point.val.1 :=
  (cartesian (cone old a b fib).left).lift_value _ _ _

private theorem lifting_base {d : Nat} (point : (pair old E a b).At d) :
    ((lifting old E cartesian arity a b fib).apply point).1 = (base old E arity a b fib).apply point :=
  (cartesian (cone old a b fib).left).lift_parameter _ _ _

private theorem square :
    (E.change (cone old a b fib).left).value.thenMap (E.change a).value =
      (E.change (cone old a b fib).right).value.thenMap (E.change b).value :=
  (E.map_comp _ _).symm.trans
    ((congrArg (fun move => (E.change move).value) (cone old a b fib).square).trans (E.map_comp _ _))

private theorem lifting_right {d : Nat} (point : (pair old E a b).At d) :
    (E.change (cone old a b fib).right).value.apply ((lifting old E cartesian arity a b fib).apply point) = point.val.2 := by
  let selected := (lifting old E cartesian arity a b fib).apply point
  apply (cartesian b).ext
  · exact ((E.change (cone old a b fib).right).over selected).trans
      ((congrArg (S.change (cone old a b fib).right).apply (lifting_base old E cartesian arity a b fib point)).trans
        (base_right old E arity a b fib point))
  · exact (congrArg (fun map => map.apply selected) (square old E a b fib)).symm.trans
      ((congrArg (E.change a).value.apply (lifting_left old E cartesian arity a b fib point)).trans point.property.symm)

/-- Cartesian changes of the displayed family preserve the prior matching
    pullbacks whenever their arity does. Both original legs are retained. -/
def support : EndpointSupport old E := fun a b fib => by
  refine ⟨square old E a b fib, lifting old E cartesian arity a b fib,
    Map.equal_of_apply_eq (lifting_left old E cartesian arity a b fib),
    Map.equal_of_apply_eq (lifting_right old E cartesian arity a b fib), ?_⟩
  intro d point
  let pairValue : (pair old E a b).At d := ⟨((E.change (cone old a b fib).left).value.apply point,
    (E.change (cone old a b fib).right).value.apply point), (congrArg (fun map => map.apply point) (square old E a b fib)).symm⟩
  apply (cartesian (cone old a b fib).left).ext
  · refine (lifting_base old E cartesian arity a b fib pairValue).trans ?_
    apply (arity a b fib).ext_at
    · exact (base_left old E arity a b fib pairValue).trans ((E.change _).over point)
    · exact (base_right old E arity a b fib pairValue).trans ((E.change _).over point)
  · exact lifting_left old E cartesian arity a b fib pairValue

end
end NatCubical.Glue.Sections.SignatureNativePrefixCartesianPullbacks
