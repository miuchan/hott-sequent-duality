import CubicalSignatureNativeMarkedSpanReindexing
import CubicalSignatureNativePrefixCodeLineMatchingGlue

namespace NatCubical.Glue.Sections.SignatureNativeEndpointPairPullbacks

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixShapePullbacks (AtPullback)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativeGuardedCellModelsPullbacks (TotalPullback)
open SignatureNativeMarkedSpanReindexing (endpointPairArrow endpointPairArrow_coordinate endpointPairChart)
open SignatureNativeEndpointSpanReedyReplacement (endpointPair endpointProjection endpointPair_ext)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Pullback)

universe u
noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} (ends : Bool → Endpoint S)
  {X Y Z : P.models.Obj} {a : P.models.Hom X Z} {b : P.models.Hom Y Z}
  (cone : Pullback a b)

private abbrev pair (X : P.models.Obj) := endpointPair (fun side => (ends side).family X)
private abbrev part {X : P.models.Obj} (side : Bool) :=
  (endpointProjection (ends := fun i => (ends i).family X) side).value
private abbrev map {X Y : P.models.Obj} (f : P.models.Hom X Y) := (endpointPairArrow ends f).value.value

private abbrev Literal := (map ends b).pullback (map ends a)

private def coordinate (side : Bool) {d : Nat} (point : (Literal (a := a) (b := b) ends).At d) :
    (((ends side).change b).value.pullback ((ends side).change a).value).At d :=
  ⟨((part ends side).apply point.val.1, (part ends side).apply point.val.2),
    (endpointPairArrow_coordinate ends b side point.val.2).symm.trans
      ((congrArg (part ends side).apply point.property).trans (endpointPairArrow_coordinate ends a side point.val.1))⟩

variable (arity : AtPullback S cone)
  (support : ∀ side, TotalPullback ((ends side).change a).value ((ends side).change b).value
    ((ends side).change cone.left).value ((ends side).change cone.right).value)

private def supplied (side : Bool) : Map (Literal (a := a) (b := b) ends) ((ends side).family cone.apex).family.total :=
  ⟨fun point => (support side).unpack.apply (coordinate ends side point),
    fun point sub => ((support side).unpack.natural (coordinate ends side point) sub).trans
      (congrArg (support side).unpack.apply (Subtype.ext (Prod.ext
        ((part ends side).natural point.val.1 sub) ((part ends side).natural point.val.2 sub))))⟩

private theorem supplied_left (side : Bool) {d : Nat} (point : (Literal (a := a) (b := b) ends).At d) :
    ((ends side).change cone.left).value.apply ((supplied ends cone support side).apply point) =
      (part ends side).apply point.val.1 :=
  congrArg (fun m => m.apply (coordinate ends side point)) (support side).unpack_left

private theorem supplied_right (side : Bool) {d : Nat} (point : (Literal (a := a) (b := b) ends).At d) :
    ((ends side).change cone.right).value.apply ((supplied ends cone support side).apply point) =
      (part ends side).apply point.val.2 :=
  congrArg (fun m => m.apply (coordinate ends side point)) (support side).unpack_right

include arity in
private theorem sameArity {d : Nat} (point : (Literal (a := a) (b := b) ends).At d) :
    ((supplied ends cone support true).apply point).1 = ((supplied ends cone support false).apply point).1 := by
  apply TotalPullback.ext_at arity
  · exact (((ends true).change cone.left).over _).symm.trans
      ((congrArg Sigma.fst (supplied_left ends cone support true point)).trans
        (((endpointProjection true).over point.val.1).trans
          (((endpointProjection false).over point.val.1).symm.trans
            ((congrArg Sigma.fst (supplied_left ends cone support false point)).symm.trans
              (((ends false).change cone.left).over _)))))
  · exact (((ends true).change cone.right).over _).symm.trans
      ((congrArg Sigma.fst (supplied_right ends cone support true point)).trans
        (((endpointProjection true).over point.val.2).trans
          (((endpointProjection false).over point.val.2).symm.trans
            ((congrArg Sigma.fst (supplied_right ends cone support false point)).symm.trans
              (((ends false).change cone.right).over _)))))

private def pairedRequest : Map (Literal (a := a) (b := b) ends)
    (((ends true).family cone.apex).family.projection.pullback ((ends false).family cone.apex).family.projection) where
  apply point := ⟨((supplied ends cone support false).apply point, (supplied ends cone support true).apply point),
    sameArity ends cone arity support point⟩
  natural point sub := Subtype.ext (Prod.ext ((supplied ends cone support false).natural point sub)
    ((supplied ends cone support true).natural point sub))

private abbrev readChart := endpointPairChart (fun i => (ends i).family cone.apex)
private abbrev unpack := (pairedRequest ends cone arity support).thenMap (readChart ends cone).backward

private theorem unpack_coord (side : Bool) {d : Nat} (point : (Literal (a := a) (b := b) ends).At d) :
    (part ends side).apply ((unpack ends cone arity support).apply point) =
      (supplied ends cone support side).apply point := by
  cases side
  · exact congrArg (fun v => v.val.1) ((readChart ends cone).forward_backward ((pairedRequest ends cone arity support).apply point))
  · exact congrArg (fun v => v.val.2) ((readChart ends cone).forward_backward ((pairedRequest ends cone arity support).apply point))

include support in
private theorem square :
    (map ends cone.left).thenMap (map ends a) = (map ends cone.right).thenMap (map ends b) := by
  apply Map.equal_of_apply_eq
  intro d point
  have compares (side : Bool) :
      (part ends side).apply ((map ends a).apply ((map ends cone.left).apply point)) =
        (part ends side).apply ((map ends b).apply ((map ends cone.right).apply point)) :=
    (endpointPairArrow_coordinate ends a side ((map ends cone.left).apply point)).trans
      ((congrArg ((ends side).change a).value.apply (endpointPairArrow_coordinate ends cone.left side point)).trans
        ((congrArg (fun m => m.apply ((part ends side).apply point)) (support side).square).trans
          (((endpointPairArrow_coordinate ends b side ((map ends cone.right).apply point)).trans
            (congrArg ((ends side).change b).value.apply (endpointPairArrow_coordinate ends cone.right side point))).symm)))
  exact endpointPair_ext (compares false) (compares true)

/-- The original endpoint-pair diagram preserves the specified
    earlier pullback when the arity and both individual endpoints
    do. All reads are of the actual chosen endpoint maps. -/
def totalPullback : TotalPullback (map ends a) (map ends b) (map ends cone.left) (map ends cone.right) where
  square := square ends cone support
  unpack := unpack ends cone arity support
  unpack_left := Map.equal_of_apply_eq fun x => endpointPair_ext
    ((endpointPairArrow_coordinate ends cone.left false _).trans
      ((congrArg ((ends false).change cone.left).value.apply (unpack_coord ends cone arity support false x)).trans
        (supplied_left ends cone support false x)))
    ((endpointPairArrow_coordinate ends cone.left true _).trans
      ((congrArg ((ends true).change cone.left).value.apply (unpack_coord ends cone arity support true x)).trans
        (supplied_left ends cone support true x)))
  unpack_right := Map.equal_of_apply_eq fun x => endpointPair_ext
    ((endpointPairArrow_coordinate ends cone.right false _).trans
      ((congrArg ((ends false).change cone.right).value.apply (unpack_coord ends cone arity support false x)).trans
        (supplied_right ends cone support false x)))
    ((endpointPairArrow_coordinate ends cone.right true _).trans
      ((congrArg ((ends true).change cone.right).value.apply (unpack_coord ends cone arity support true x)).trans
        (supplied_right ends cone support true x)))
  unpack_pair x := by
    apply endpointPair_ext
    · exact (unpack_coord ends cone arity support false _).trans
        ((congrArg (support false).unpack.apply (Subtype.ext (Prod.ext
          (endpointPairArrow_coordinate ends cone.left false x) (endpointPairArrow_coordinate ends cone.right false x)))).trans
          ((support false).unpack_pair ((part ends false).apply x)))
    · exact (unpack_coord ends cone arity support true _).trans
        ((congrArg (support true).unpack.apply (Subtype.ext (Prod.ext
          (endpointPairArrow_coordinate ends cone.left true x) (endpointPairArrow_coordinate ends cone.right true x)))).trans
          ((support true).unpack_pair ((part ends true).apply x)))

end
end NatCubical.Glue.Sections.SignatureNativeEndpointPairPullbacks
