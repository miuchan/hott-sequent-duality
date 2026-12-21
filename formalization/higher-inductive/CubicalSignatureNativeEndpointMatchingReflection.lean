import CubicalSignatureNativePrefixCodeLineEndpointMatching
import CubicalSignatureNativeGuardedCellModelsPullbacks

namespace NatCubical.Glue.Sections.SignatureNativeEndpointMatchingReflection

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex includeFamily change_reads)
open SignatureNativePrefixCodeLineEndpointPaths (interpretedArrow)
open SignatureNativePrefixUniverseModels (matchingMap)
open SignatureNativeGuardedCellModelsPullbacks (TotalPullback)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open BrownDenominators (ContractedFibres)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}} {carrier : Functor C (SignatureNativeDependentSorts.category B)}
  {P : Paths carrier} {A D : Shape P} (display : Endpoint D) (site : Morphism A D)
  (retain : Morphism D A) (section_eq : retain.thenMap site = Morphism.id D)
  {X Y : C.Obj} (f : C.Hom X Y)

private abbrev atModel := reindex display site
private abbrev oldProjection (Z : C.Obj) := (display.family Z).family.projection
private abbrev newProjection (Z : C.Obj) := ((atModel display site).family Z).family.projection
private abbrev lift := (display.family X).family.reindexLift (site.map X)

include section_eq in
private theorem retained {d : Nat} (name : (D.space X).At d) :
    (site.map X).apply ((retain.map X).apply name) = name :=
  congrArg (fun map => (map.map X).apply name) section_eq

private abbrev original := interpretedArrow display f

include section_eq in
private theorem reflectsAt
    (cart : TotalPullback (A.change f) (newProjection display site Y) (newProjection display site X)
      ((atModel display site).change f).value) {d : Nat} {first next : (display.family X).family.total.At d}
    (same : (matchingMap (original display f)).apply first = (matchingMap (original display f)).apply next) :
    first = next := by
  have baseSame : (oldProjection display X).apply first = (oldProjection display X).apply next :=
    congrArg (fun name => name.val.2) same
  have valueSame : (display.change f).value.apply first = (display.change f).value.apply next :=
    congrArg (fun name => name.val.1) same
  let base := (retain.map X).apply ((oldProjection display X).apply first)
  let before := retained site retain section_eq ((oldProjection display X).apply first)
  let after := baseSame.symm.trans before.symm
  let one := (lift display site (X := X)).lift base first before.symm
  let two := (lift display site (X := X)).lift base next after
  have readOne := (lift display site (X := X)).lift_value base first before.symm
  have readTwo := (lift display site (X := X)).lift_value base next after
  have named : (newProjection display site X).apply one = (newProjection display site X).apply two :=
    ((lift display site (X := X)).lift_parameter base first before.symm).trans
      ((lift display site (X := X)).lift_parameter base next after).symm
  have mapped : ((atModel display site).change f).value.apply one = ((atModel display site).change f).value.apply two := by
    apply (display.family Y).family.reindexLift (site.map Y) |>.ext
    · exact (((atModel display site).change f).over one).trans
        ((congrArg (A.change f).apply named).trans (((atModel display site).change f).over two).symm)
    · exact (congrArg (fun map => map.apply one) (change_reads display site f)).trans
        ((congrArg (display.change f).value.apply readOne).trans (valueSame.trans
          ((congrArg (display.change f).value.apply readTwo).symm.trans
            (congrArg (fun map => map.apply two) (change_reads display site f)).symm)))
  exact readOne.symm.trans ((congrArg (includeFamily display site X).value.apply (cart.ext_at named mapped)).trans readTwo)

/-- A selected section of the site map reflects Cartesian matching.
    Only existence of a contraction of the earlier matching map is
    needed to supply the underlying choice of lift. -/
def reflect
    (cart : TotalPullback (A.change f) (newProjection display site Y) (newProjection display site X)
      ((atModel display site).change f).value)
    (earlier : ContractedFibres (matchingMap (original display f))) :
    TotalPullback (D.change f) (oldProjection display Y) (oldProjection display X) (display.change f).value where
  square := Map.equal_of_apply_eq fun point => ((display.change f).over point).symm
  unpack := ⟨fun point => earlier.centre.apply ⟨(point.val.2, point.val.1), point.property.symm⟩,
    fun point sub => earlier.centre.natural ⟨(point.val.2, point.val.1), point.property.symm⟩ sub⟩
  unpack_left := Map.equal_of_apply_eq fun point =>
    congrArg (fun fitted => fitted.val.2) (earlier.sectionAt ⟨(point.val.2, point.val.1), point.property.symm⟩)
  unpack_right := Map.equal_of_apply_eq fun point =>
    congrArg (fun fitted => fitted.val.1) (earlier.sectionAt ⟨(point.val.2, point.val.1), point.property.symm⟩)
  unpack_pair point := reflectsAt display site retain section_eq f cart (earlier.sectionAt ((matchingMap (original display f)).apply point))

end
end NatCubical.Glue.Sections.SignatureNativeEndpointMatchingReflection
