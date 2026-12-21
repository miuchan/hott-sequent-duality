import CubicalSignatureNativePrefixCodeLineMatchingGlue
import CubicalSignatureNativePrefixCodeLineEndpointSubstitution

namespace NatCubical.Glue.Sections.SignatureNativePrefixCodeLineEndpointReindex

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativeGuardedCellModelsPullbacks (TotalPullback)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)

universe u

noncomputable section

variable {B : Context.{u}} {old : Prefix B} {A D : Shape old.paths}
  (site : Morphism A D) (entry : Endpoint D)

/-- The same strict endpoint diagram used for whole-path substitution. -/
abbrev reindex := SignatureNativePrefixCodeLineEndpointSubstitution.reindex entry site

/-- A computed endpoint is the actual displayed pullback along the
    evaluated arity substitution, with the original reindexed Kan. -/
abbrev family (X : old.models.Obj) := (reindex site entry).family X

abbrev read (X : old.models.Obj) := SignatureNativePrefixCodeLineEndpointSubstitution.includeFamily entry site X

private abbrev universal (X : old.models.Obj) := (entry.family X).family.reindexLift (site.map X)

variable {X Y : old.models.Obj} (f : old.models.Hom X Y)

abbrev change := SignatureNativePrefixCodeLineEndpointSubstitution.change entry site f

theorem change_reads : (change site entry f).value.thenMap (read site entry Y).value =
    (read site entry X).value.thenMap (entry.change f).value :=
  SignatureNativePrefixCodeLineEndpointSubstitution.change_reads entry site f

section Matching

variable {Z : old.models.Obj} (a : old.models.Hom X Z) (b : old.models.Hom Y Z)
  (fib : old.Fibration b) (arity : old.Supported A) (targetArity : old.Supported D)
  (support : EndpointSupport old entry)

private abbrev prior := (old.pullback a b fib).1.cone

private abbrev matching := (change site entry b).value.pullback (change site entry a).value

private abbrev left := (change site entry b).value.pullbackProjection (change site entry a).value

private abbrev right := (change site entry b).value.pullbackForget (change site entry a).value

private theorem baseSquare :
    ((left site entry a b).thenMap (family site entry X).family.projection).thenMap (A.change a) =
      ((right site entry a b).thenMap (family site entry Y).family.projection).thenMap (A.change b) :=
  Map.equal_of_apply_eq fun point =>
    (((change site entry a).over point.val.1).symm.trans (congrArg Sigma.fst point.property.symm)).trans
      ((change site entry b).over point.val.2)

private theorem totalSquare :
    ((left site entry a b).thenMap (read site entry X).value).thenMap (entry.change a).value =
      ((right site entry a b).thenMap (read site entry Y).value).thenMap (entry.change b).value :=
  Map.equal_of_apply_eq fun point =>
    ((congrArg (fun map => map.apply point.val.1) (change_reads site entry a)).symm.trans
      (congrArg (read site entry Z).value.apply point.property.symm)).trans
      (congrArg (fun map => map.apply point.val.2) (change_reads site entry b))

private def joinedBase : Map (matching site entry a b) (A.space (prior a b fib).apex) :=
  (arity a b fib).lift ((left site entry a b).thenMap (family site entry X).family.projection)
    ((right site entry a b).thenMap (family site entry Y).family.projection) (baseSquare site entry a b)

private def joinedTotal : Map (matching site entry a b) (entry.family (prior a b fib).apex).family.total :=
  (support a b fib).lift ((left site entry a b).thenMap (read site entry X).value)
    ((right site entry a b).thenMap (read site entry Y).value) (totalSquare site entry a b)

private theorem joinedBase_left :
    (joinedBase site entry a b fib arity).thenMap (A.change (prior a b fib).left) =
      (left site entry a b).thenMap (family site entry X).family.projection :=
  (arity a b fib).lift_left _ _ _

private theorem joinedBase_right :
    (joinedBase site entry a b fib arity).thenMap (A.change (prior a b fib).right) =
      (right site entry a b).thenMap (family site entry Y).family.projection :=
  (arity a b fib).lift_right _ _ _

private theorem joinedTotal_left :
    (joinedTotal site entry a b fib support).thenMap (entry.change (prior a b fib).left).value =
      (left site entry a b).thenMap (read site entry X).value :=
  (support a b fib).lift_left _ _ _

private theorem joinedTotal_right :
    (joinedTotal site entry a b fib support).thenMap (entry.change (prior a b fib).right).value =
      (right site entry a b).thenMap (read site entry Y).value :=
  (support a b fib).lift_right _ _ _

include targetArity in
private theorem joinedFits {d : Nat} (point : (matching site entry a b).At d) :
    (entry.family (prior a b fib).apex).family.projection.apply ((joinedTotal site entry a b fib support).apply point) =
      (site.map (prior a b fib).apex).apply ((joinedBase site entry a b fib arity).apply point) := by
  let base := (joinedBase site entry a b fib arity).apply point
  let total := (joinedTotal site entry a b fib support).apply point
  apply (targetArity a b fib).ext_at
  · exact ((((entry.change (prior a b fib).left).over total).symm.trans
      (congrArg (entry.family X).family.projection.apply
        (congrArg (fun map => map.apply point) (joinedTotal_left site entry a b fib support)))).trans
      ((read site entry X).over point.val.1)).trans
      ((congrArg (site.map X).apply
        (congrArg (fun map => map.apply point) (joinedBase_left site entry a b fib arity))).symm.trans
        (congrArg (fun map => map.apply base) (site.natural (prior a b fib).left)).symm)
  · exact ((((entry.change (prior a b fib).right).over total).symm.trans
      (congrArg (entry.family Y).family.projection.apply
        (congrArg (fun map => map.apply point) (joinedTotal_right site entry a b fib support)))).trans
      ((read site entry Y).over point.val.2)).trans
      ((congrArg (site.map Y).apply
        (congrArg (fun map => map.apply point) (joinedBase_right site entry a b fib arity))).symm.trans
        (congrArg (fun map => map.apply base) (site.natural (prior a b fib).right)).symm)

private def unpack : Map (matching site entry a b) (family site entry (prior a b fib).apex).family.total :=
  liftMap (universal site entry (prior a b fib).apex) (joinedBase site entry a b fib arity)
    (joinedTotal site entry a b fib support) (joinedFits site entry a b fib arity targetArity support)

private theorem unpack_base {d : Nat} (point : (matching site entry a b).At d) :
    ((unpack site entry a b fib arity targetArity support).apply point).1 =
      (joinedBase site entry a b fib arity).apply point :=
  (universal site entry (prior a b fib).apex).lift_parameter _ _
    (joinedFits site entry a b fib arity targetArity support point)

private theorem unpack_total {d : Nat} (point : (matching site entry a b).At d) :
    (read site entry (prior a b fib).apex).value.apply ((unpack site entry a b fib arity targetArity support).apply point) =
      (joinedTotal site entry a b fib support).apply point :=
  (universal site entry (prior a b fib).apex).lift_value _ _
    (joinedFits site entry a b fib arity targetArity support point)

private theorem unpack_left :
    (unpack site entry a b fib arity targetArity support).thenMap (change site entry (prior a b fib).left).value =
      left site entry a b := by
  apply Map.equal_of_apply_eq
  intro d point
  let joined := (unpack site entry a b fib arity targetArity support).apply point
  apply (universal site entry X).ext
  · exact ((change site entry (prior a b fib).left).over joined).trans
      ((congrArg (A.change (prior a b fib).left).apply (unpack_base site entry a b fib arity targetArity support point)).trans
        (congrArg (fun map => map.apply point) (joinedBase_left site entry a b fib arity)))
  · exact (congrArg (fun map => map.apply joined) (change_reads site entry (prior a b fib).left)).trans
      ((congrArg (entry.change (prior a b fib).left).value.apply
        (unpack_total site entry a b fib arity targetArity support point)).trans
        (congrArg (fun map => map.apply point) (joinedTotal_left site entry a b fib support)))

private theorem unpack_right :
    (unpack site entry a b fib arity targetArity support).thenMap (change site entry (prior a b fib).right).value =
      right site entry a b := by
  apply Map.equal_of_apply_eq
  intro d point
  let joined := (unpack site entry a b fib arity targetArity support).apply point
  apply (universal site entry Y).ext
  · exact ((change site entry (prior a b fib).right).over joined).trans
      ((congrArg (A.change (prior a b fib).right).apply (unpack_base site entry a b fib arity targetArity support point)).trans
        (congrArg (fun map => map.apply point) (joinedBase_right site entry a b fib arity)))
  · exact (congrArg (fun map => map.apply joined) (change_reads site entry (prior a b fib).right)).trans
      ((congrArg (entry.change (prior a b fib).right).value.apply
        (unpack_total site entry a b fib arity targetArity support point)).trans
        (congrArg (fun map => map.apply point) (joinedTotal_right site entry a b fib support)))

/-- An evaluated arity substitution preserves exact endpoint matching:
    lift the substituted parameters and original endpoint values separately,
    then identify their common parameter using the old arity pullback. -/
def reindexSupport : EndpointSupport old (reindex site entry) := fun {_ _ _} a b fib => by
  let lo := (prior a b fib).left
  let hi := (prior a b fib).right
  have square : (change site entry lo).value.thenMap (change site entry a).value =
      (change site entry hi).value.thenMap (change site entry b).value :=
    ((reindex site entry).map_comp lo a).symm.trans
      ((congrArg (fun move => (change site entry move).value) (prior a b fib).square).trans
        ((reindex site entry).map_comp hi b))
  refine ⟨square, unpack site entry a b fib arity targetArity support,
    unpack_left site entry a b fib arity targetArity support,
    unpack_right site entry a b fib arity targetArity support, ?_⟩
  intro d point
  let pair : (matching site entry a b).At d := ⟨((change site entry lo).value.apply point,
    (change site entry hi).value.apply point), (congrArg (fun map => map.apply point) square).symm⟩
  let joined := (unpack site entry a b fib arity targetArity support).apply pair
  have left := congrArg (fun map => map.apply pair) (unpack_left site entry a b fib arity targetArity support)
  have right := congrArg (fun map => map.apply pair) (unpack_right site entry a b fib arity targetArity support)
  apply (universal site entry (prior a b fib).apex).ext
  · apply (arity a b fib).ext_at
    · exact (((change site entry lo).over joined).symm.trans (congrArg Sigma.fst left)).trans
        ((change site entry lo).over point)
    · exact (((change site entry hi).over joined).symm.trans (congrArg Sigma.fst right)).trans
        ((change site entry hi).over point)
  · apply (support a b fib).ext_at
    · exact ((congrArg (fun map => map.apply joined) (change_reads site entry lo)).symm.trans
        (congrArg (read site entry _).value.apply left)).trans
        (congrArg (fun map => map.apply point) (change_reads site entry lo))
    · exact ((congrArg (fun map => map.apply joined) (change_reads site entry hi)).symm.trans
        (congrArg (read site entry _).value.apply right)).trans
        (congrArg (fun map => map.apply point) (change_reads site entry hi))

end Matching

end
end NatCubical.Glue.Sections.SignatureNativePrefixCodeLineEndpointReindex
