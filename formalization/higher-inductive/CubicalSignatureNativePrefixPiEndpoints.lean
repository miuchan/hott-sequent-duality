import CubicalSignatureNativePrefixSigmaEndpoints
import CubicalPresheafPiBaseChangeCoherence
import CubicalPresheafPathBaseChangeCoherence
import CubicalStrictSmallProductKan

namespace NatCubical.Glue.Sections.SignatureNativePrefixPiEndpoints

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixSigmaEndpoints (Over)
open SmallDisplayedProducts (fibrant presentation encodeMap decodeMap encodeMap_decodeMap decodeMap_encodeMap)
open DependentProduct (productMap productMap_identity productMap_then productMap_preserves mappedSection_apply productLift)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)
open BoundSides (CubeSub)

universe u x y

noncomputable section

section Maps

variable {A D : Context.{u}} {first : Fibrant.{u+1,u} A} {next : Fibrant.{u+1,u} D}
  {body : Fibrant.{u+1,u} first.family.total} {later : Fibrant.{u+1,u} next.family.total}
  {base : Map A D}

/-- Product comparison uses the Cartesian lift of a requested target
    argument in each generalized fibre. The upper map then sends its value. -/
def compactMap
    (domain : FamilyMap first.family.projection next.family.projection base)
    (codomain : FamilyMap body.family.projection later.family.projection domain.value)
    (pull : domain.Lift) :
    FamilyMap (fibrant first body).family.projection (fibrant next later).family.projection base :=
  (((presentation first.family body.family).encode).thenFamily
      (productMap domain codomain pull)).thenFamily (presentation next.family later.family).decode

variable (domain : FamilyMap first.family.projection next.family.projection base)
  (codomain : FamilyMap body.family.projection later.family.projection domain.value)
  (pull : domain.Lift)

theorem compact_reads :
    (compactMap domain codomain pull).value.thenMap (encodeMap next.family later.family) =
      (encodeMap first.family body.family).thenMap (productMap domain codomain pull).value :=
  Map.equal_of_apply_eq fun _ => encodeMap_decodeMap _ _ _

/-- Pull a demanded argument back at the exact cube substitution where
    the product is being evaluated. -/
def argument {d e : Nat} (parameter : A.At d) (sub : CubeSub d e) (value : next.family.total.At e)
    (atValue : next.family.projection.apply value = D.restrict (base.apply parameter) sub) :
    first.family.total.At e :=
  pull.lift (A.restrict parameter sub) value (atValue.trans (base.natural parameter sub))

theorem argument_at {d e : Nat} (parameter : A.At d) (sub : CubeSub d e) (value : next.family.total.At e)
    (atValue : next.family.projection.apply value = D.restrict (base.apply parameter) sub) :
    first.family.projection.apply (argument domain pull parameter sub value atValue) = A.restrict parameter sub :=
  pull.lift_parameter _ _ _

theorem argument_reads {d e : Nat} (parameter : A.At d) (sub : CubeSub d e) (value : next.family.total.At e)
    (atValue : next.family.projection.apply value = D.restrict (base.apply parameter) sub) :
    domain.value.apply (argument domain pull parameter sub value atValue) = value :=
  pull.lift_value _ _ _

theorem argument_unique {d e : Nat} (parameter : A.At d) (sub : CubeSub d e) (value : next.family.total.At e)
    (atValue : next.family.projection.apply value = D.restrict (base.apply parameter) sub)
    (other : first.family.total.At e) (over : first.family.projection.apply other = A.restrict parameter sub)
    (reads : domain.value.apply other = value) :
    argument domain pull parameter sub value atValue = other :=
  pull.ext ((argument_at domain pull parameter sub value atValue).trans over.symm)
    ((argument_reads domain pull parameter sub value atValue).trans reads.symm)

/-- At every probe, the exact whole output is the upper map applied to
    the actual source section evaluated on the uniquely lifted argument. -/
theorem compact_probe {d e : Nat} (sectionValue : (fibrant first body).family.total.At d) (sub : CubeSub d e)
    (value : next.family.total.At e)
    (atValue : next.family.projection.apply value = D.restrict (base.apply sectionValue.1) sub) :
    let lifted := argument domain pull sectionValue.1 sub value atValue
    ((encodeMap next.family later.family).apply ((compactMap domain codomain pull).value.apply sectionValue)).2.apply
      sub value atValue =
    codomain.value.apply
      (((encodeMap first.family body.family).apply sectionValue).2.apply sub lifted (argument_at domain pull _ _ _ atValue)) := by
  let source := (encodeMap first.family body.family).apply sectionValue
  let product := productMap domain codomain pull
  let target := product.value.apply source
  let lifted := argument domain pull sectionValue.1 sub value atValue
  have valueRead := argument_reads domain pull sectionValue.1 sub value atValue
  have argumentAt := (congrArg next.family.projection.apply valueRead).trans atValue
  have compare := mappedSection_apply domain codomain pull source.2 sub lifted
    (argument_at domain pull _ _ _ atValue) argumentAt
  change (SmallDisplayedProducts.Member.encode (SmallDisplayedProducts.Member.decode target.2)).apply sub value atValue = _
  have reads := congrArg (fun sec : DependentProduct.Section next.family.projection later.family.projection
    (base.apply sectionValue.1) => sec.apply sub value atValue) (SmallDisplayedProducts.Member.encode_decode target.2)
  exact reads.trans ((target.2.apply_arg_eq sub valueRead.symm atValue argumentAt).trans compare)

theorem compact_preserves
    (under : domain.Preserves first.kan next.kan) (over : codomain.Preserves body.kan later.kan) :
    (compactMap domain codomain pull).Preserves (fibrant first body).kan (fibrant next later).kan :=
  FamilyMap.Preserves.thenFamily
    (FamilyMap.Preserves.thenFamily ((presentation first.family body.family).encode_preserves _)
      (productMap_preserves domain codomain pull under over))
    ((presentation next.family later.family).decode_preserves _)

private def encodeLift :
    ((presentation first.family body.family).encode).Lift where
  lift _ value _ := (decodeMap first.family body.family).apply value
  lift_parameter _ _ same := same
  lift_value _ _ _ := encodeMap_decodeMap _ _ _
  ext _ equal := ((decodeMap_encodeMap first.family body.family _).symm.trans
    ((congrArg (decodeMap first.family body.family).apply equal).trans (decodeMap_encodeMap _ _ _)))

private def decodeLift :
    ((presentation next.family later.family).decode).Lift where
  lift _ value _ := (encodeMap next.family later.family).apply value
  lift_parameter _ _ same := same
  lift_value _ _ _ := decodeMap_encodeMap _ _ _
  ext _ equal := ((encodeMap_decodeMap next.family later.family _).symm.trans
    ((congrArg (encodeMap next.family later.family).apply equal).trans (encodeMap_decodeMap _ _ _)))

/-- If the upper square also has Cartesian lifts, the product square has
    the actual pointwise lift of the full compact function. -/
def compactLift (liftValue : codomain.Lift) : (compactMap domain codomain pull).Lift :=
  ((encodeLift (first := first) (body := body)).thenLift (productLift domain codomain pull liftValue)).thenLift
    (decodeLift (next := next) (later := later))

private theorem productMap_congr {anotherBase : Map A D} (sameBase : base = anotherBase)
    (anotherDomain : FamilyMap first.family.projection next.family.projection anotherBase)
    (anotherCodomain : FamilyMap body.family.projection later.family.projection anotherDomain.value)
    (anotherPull : anotherDomain.Lift)
    (sameDomain : domain.value = anotherDomain.value) (sameCodomain : codomain.value = anotherCodomain.value) :
    (productMap domain codomain pull).value = (productMap anotherDomain anotherCodomain anotherPull).value := by
  cases sameBase
  have domainEq : domain = anotherDomain :=
    FamilyMap.equal_of_value_eq fun point => congrArg (fun map => map.apply point) sameDomain
  cases domainEq
  have codomainEq : codomain = anotherCodomain :=
    FamilyMap.equal_of_value_eq fun point => congrArg (fun map => map.apply point) sameCodomain
  cases codomainEq
  exact congrArg (fun choice => (productMap domain codomain choice).value) (pull.proofs_unique anotherPull)

end Maps

section Diagram

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {paths : Paths carrier}
  {S : Shape paths} (first : Endpoint S) (second : Over first)

/-- Every strict old arrow is required to have an actual Cartesian lower
    argument square. No equality between different chosen lifts is supplied. -/
abbrev Cartesian := ∀ {X Y : C.Obj} (f : C.Hom X Y), (first.change f).Lift

variable (pull : Cartesian first)

private theorem change_id (X : C.Obj) :
    (compactMap (first.change (C.id X)) (second.change (C.id X)) (pull (C.id X))).value =
      Map.identityMap (fibrant (first.family X) (second.family X)).family.total := by
  let domain := FamilyMap.identityFamily (first.family X).family.projection
  let body := FamilyMap.identityFamily (second.family X).family.projection
  let lift := FamilyMap.identityLift (first.family X).family.projection
  have agrees := (productMap_congr (first.change (C.id X)) (second.change (C.id X)) (pull (C.id X))
    (S.change_id X) domain body lift (first.map_id X) (second.map_id X)).trans
    (congrArg FamilyMap.value (productMap_identity lift))
  apply Map.equal_of_apply_eq
  intro d value
  let encode := encodeMap (first.family X).family (second.family X).family
  let decode := decodeMap (first.family X).family (second.family X).family
  exact (congrArg (fun map => decode.apply (map.apply (encode.apply value))) agrees).trans
    (decodeMap_encodeMap _ _ value)

private theorem change_comp {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z) :
    (compactMap (first.change (C.thenDo f g)) (second.change (C.thenDo f g)) (pull (C.thenDo f g))).value =
      (compactMap (first.change f) (second.change f) (pull f)).value.thenMap
        (compactMap (first.change g) (second.change g) (pull g)).value := by
  let domain := (first.change f).thenFamily (first.change g)
  let body := (second.change f).thenFamily (second.change g)
  let ordered := (pull f).thenLift (pull g)
  let before := productMap (first.change f) (second.change f) (pull f)
  let after := productMap (first.change g) (second.change g) (pull g)
  have agrees := (productMap_congr (first.change (C.thenDo f g)) (second.change (C.thenDo f g)) (pull (C.thenDo f g))
    (S.change_comp f g) domain body ordered (first.map_comp f g) (second.map_comp f g)).trans
    (congrArg FamilyMap.value (productMap_then (first.change f) (second.change f) (first.change g) (second.change g)
      (pull f) (pull g) ordered))
  apply Map.equal_of_apply_eq
  intro d value
  let encoded := (encodeMap (first.family X).family (second.family X).family).apply value
  let decode := decodeMap (first.family Z).family (second.family Z).family
  exact (congrArg (fun map => decode.apply (map.apply encoded)) agrees).trans
    (congrArg (fun middle => decode.apply (after.value.apply middle))
      (encodeMap_decodeMap _ _ (before.value.apply encoded)).symm)

/-- A strict endpoint diagram of small dependent products over the actual
    old-model arity. Arrows use Cartesian restriction of demanded arguments. -/
def pi : Endpoint S where
  family X := fibrant (first.family X) (second.family X)
  change f := compactMap (first.change f) (second.change f) (pull f)
  map_id := change_id first second pull
  map_comp := change_comp first second pull

theorem family_reindex {A : Shape paths} (along : Morphism A S) (X : C.Obj) :
    ((pi first second pull).family X).reindex (along.map X) =
      fibrant ((first.family X).reindex (along.map X))
        ((second.family X).reindex ((first.family X).family.reindexFamilyMap (along.map X)).value) :=
  StrictSmallProductKan.reindex_fibrant (along.map X) (first.family X) (second.family X)

/-- Cartesian upper and lower comparisons yield Cartesian Π arrows. -/
def piCartesian (upper : ∀ {X Y : C.Obj} (f : C.Hom X Y), (second.change f).Lift) :
    Cartesian (pi first second pull) :=
  fun f => compactLift (first.change f) (second.change f) (pull f) (upper f)

end Diagram
end
end NatCubical.Glue.Sections.SignatureNativePrefixPiEndpoints
