import CubicalSignatureNativeSignedTableUniformity
import CubicalSignatureNativePrefixCodeLineSignedTables
import CubicalSignatureNativeCodeLineGeometry

namespace NatCubical.Glue.Sections.SignatureNativeCodeLineTableMatching

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open DependentProduct (Section productMap productLift)
open SmallDisplayedProducts (encodeMap decodeMap encodeMap_decodeMap decodeMap_encodeMap)
open SignatureNativeArityMotionTables (mapTables)
open SignatureNativePrefixTableUniformity (tableUniform)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open CubicalMaps (Iso)
open BrownDenominators (UniformFillers)

universe u

noncomputable section

section Matching

variable {A B U V : Context.{u}} {p : Map U A} {q : Map V B} {base : Map A B}
  (move : FamilyMap p q base)

/-- The actual relative matching map keeps the whole target value and
    the prescribed input parameter, in that order. -/
def matching : Map U (base.pullback q) where
  apply point := ⟨(move.value.apply point, p.apply point), (move.over point).symm⟩
  natural point sub := Subtype.ext (Prod.ext (move.value.natural point sub) (p.natural point sub))

def matchingIso (lift : move.Lift) : Iso U (base.pullback q) where
  forward := matching move
  backward := liftMap lift (base.pullbackForget q) (base.pullbackProjection q) (fun point => point.property.symm)
  backward_forward point := lift.ext (lift.lift_parameter _ _ (move.over point))
    (lift.lift_value _ _ (move.over point))
  forward_backward point := Subtype.ext (Prod.ext (lift.lift_value _ _ point.property.symm)
    (lift.lift_parameter _ _ point.property.symm))

end Matching

section Tables

variable {A B : Context.{u}} {D : Displayed.{u+1,0} A} {E : Displayed.{u+1,0} B}
  {F : Displayed.{u+1,u} D.total} {G : Displayed.{u+1,u} E.total} {base : Map A B}
  (slots : FamilyMap D.projection E.projection base) (slotLift : slots.Lift)
  (move : FamilyMap F.projection G.projection slots.value)

private abbrev Pull := G.reindex slots.value
private abbrev chart := G.reindexFamilyMap slots.value
private abbrev chartLift := G.reindexLift slots.value

private def pointwise : Map F.total (Pull (G := G) slots).total :=
  liftMap (chartLift (G := G) slots) F.projection move.value move.over

private theorem pointwise_over : (pointwise slots move).thenMap (Pull (G := G) slots).projection = F.projection :=
  Map.equal_of_apply_eq fun point => (chartLift (G := G) slots).lift_parameter _ _ (move.over point)

private theorem pointwise_reads (point : F.total.At d) :
    (chart (G := G) slots).value.apply ((pointwise slots move).apply point) = move.value.apply point :=
  (chartLift (G := G) slots).lift_value _ _ (move.over point)

private def pointwiseUniform (fill : UniformFillers (over := matching move) Cofibrations.original) :
    UniformFillers (over := pointwise slots move) Cofibrations.original := by
  let comparison := matchingIso (chart (G := G) slots) (chartLift (G := G) slots)
  have reads {d : Nat} (point : F.total.At d) :
      comparison.forward.apply ((pointwise slots move).apply point) = (matching move).apply point :=
    Subtype.ext (Prod.ext (pointwise_reads slots move point)
      (congrArg (fun arrow => arrow.apply point) (pointwise_over slots move)))
  exact UniformFillers.retract (larger := matching move) {
    intoDomain := Map.identityMap F.total
    backDomain := Map.identityMap F.total
    intoBase := comparison.forward
    backBase := comparison.backward
    intoSquare point := (reads point).symm
    backSquare point := (comparison.backward_forward ((pointwise slots move).apply point)).symm.trans
      (congrArg comparison.backward.apply (reads point))
    domainCancel _ := rfl
    baseCancel := comparison.backward_forward } fill

private abbrev fixedTables := mapTables D.projection (pointwise slots move) (pointwise_over slots move)

private abbrev largeArrow := productMap slots move slotLift
private abbrev tableChart := productMap slots (chart (G := G) slots) slotLift
private abbrev tableChartLift := productLift slots (chart (G := G) slots) slotLift (chartLift (G := G) slots)
private abbrev tableIso := matchingIso (tableChart (G := G) slots slotLift) (tableChartLift (G := G) slots slotLift)

private theorem factor_at {d : Nat} (source : (DependentProduct.displayed D.projection F.projection).total.At d) :
    (tableChart (G := G) slots slotLift).value.apply ((fixedTables slots move).apply source) = (largeArrow slots slotLift move).value.apply source := by
  refine Sigma.ext rfl (heq_of_eq (Section.ext ?_))
  intro e sub slot named
  exact pointwise_reads slots move _

private theorem relative_at {d : Nat} (source : (DependentProduct.displayed D.projection F.projection).total.At d) :
    (tableIso (G := G) slots slotLift).forward.apply ((fixedTables slots move).apply source) =
      (matching (largeArrow slots slotLift move)).apply source :=
  Subtype.ext (Prod.ext (factor_at slots slotLift move source) rfl)

private def largeUniform (fill : UniformFillers (over := matching move) Cofibrations.original) :
    UniformFillers (over := matching (largeArrow slots slotLift move)) Cofibrations.original :=
  let compare := tableIso (G := G) slots slotLift
  UniformFillers.retract (larger := fixedTables slots move) {
    intoDomain := Map.identityMap _
    backDomain := Map.identityMap _
    intoBase := compare.backward
    backBase := compare.forward
    intoSquare point := (compare.backward_forward ((fixedTables slots move).apply point)).symm.trans
      (congrArg compare.backward.apply (relative_at slots slotLift move point))
    backSquare point := (relative_at slots slotLift move point).symm
    domainCancel _ := rfl
    baseCancel := compare.forward_backward }
    (tableUniform D.projection (pointwise slots move) (pointwise_over slots move) (pointwiseUniform slots move fill))

/-- The actual map of small tables reads the original codomain move at
    every Cartesian slot of the target parameter. -/
def tableArrow : FamilyMap (SmallDisplayedProducts.displayed D F).projection
    (SmallDisplayedProducts.displayed E G).projection base where
  value := (encodeMap D F).thenMap ((largeArrow slots slotLift move).value.thenMap (decodeMap E G))
  over _ := rfl

private theorem coordinate_equal {d e : Nat}
    {one next : (DependentProduct.displayed E.projection G.projection).total.At d} (same : one = next)
    (sub : CubeSub d e) (slot : E.total.At e)
    (first : slot.1 = B.restrict one.1 sub) (last : slot.1 = B.restrict next.1 sub) :
    one.2.apply sub slot first = next.2.apply sub slot last := by
  subst next
  rfl

/-- The compact map agrees with the original slot map on every probe. -/
theorem table_coordinate {d e : Nat} (source : (SmallDisplayedProducts.displayed D F).total.At d)
    (sub : CubeSub d e) (slot : D.total.At e) (named : slot.1 = A.restrict source.1 sub)
    (after : (slots.value.apply slot).1 = B.restrict (base.apply source.1) sub) :
    ((encodeMap E G).apply ((tableArrow slots slotLift move).value.apply source)).2.apply sub
      (slots.value.apply slot) after =
    move.value.apply (((encodeMap D F).apply source).2.apply sub slot named) := by
  change ((encodeMap E G).apply ((decodeMap E G).apply ((largeArrow slots slotLift move).value.apply
    ((encodeMap D F).apply source)))).2.apply sub (slots.value.apply slot) after = _
  let mapped := (largeArrow slots slotLift move).value.apply ((encodeMap D F).apply source)
  exact (coordinate_equal (encodeMap_decodeMap E G mapped) sub (slots.value.apply slot) after after).trans
    (DependentProduct.mappedSection_apply slots move slotLift ((encodeMap D F).apply source).2 sub slot named after)

private def compactMatchingIso : Iso (base.pullback (SmallDisplayedProducts.displayed E G).projection)
    (base.pullback (DependentProduct.displayed E.projection G.projection).projection) where
  forward := ⟨fun point => ⟨((encodeMap E G).apply point.val.1, point.val.2), point.property⟩,
    fun point sub => Subtype.ext (Prod.ext ((encodeMap E G).natural point.val.1 sub) rfl)⟩
  backward := ⟨fun point => ⟨((decodeMap E G).apply point.val.1, point.val.2), point.property⟩,
    fun point sub => Subtype.ext (Prod.ext ((decodeMap E G).natural point.val.1 sub) rfl)⟩
  backward_forward point := Subtype.ext (Prod.ext (decodeMap_encodeMap E G point.val.1) rfl)
  forward_backward point := Subtype.ext (Prod.ext (encodeMap_decodeMap E G point.val.1) rfl)

/-- Dependent small tables preserve relative uniform fills when the
    actual slot comparison is Cartesian. The parameter can vary. -/
def tableUniformMatching (fill : UniformFillers (over := matching move) Cofibrations.original) :
    UniformFillers (over := matching (tableArrow slots slotLift move)) Cofibrations.original :=
  let comparison := compactMatchingIso (E := E) (G := G) (base := base)
  UniformFillers.retract (larger := matching (largeArrow slots slotLift move)) {
    intoDomain := encodeMap D F
    backDomain := decodeMap D F
    intoBase := comparison.forward
    backBase := comparison.backward
    intoSquare point := Subtype.ext (Prod.ext
      (encodeMap_decodeMap E G ((largeArrow slots slotLift move).value.apply ((encodeMap D F).apply point))).symm rfl)
    backSquare point := Subtype.ext (Prod.ext
      (congrArg (fun source => (decodeMap E G).apply ((largeArrow slots slotLift move).value.apply source))
        (encodeMap_decodeMap D F point)) rfl)
    domainCancel := decodeMap_encodeMap D F
    baseCancel := comparison.backward_forward } (largeUniform slots slotLift move fill)

end Tables

end
end NatCubical.Glue.Sections.SignatureNativeCodeLineTableMatching
