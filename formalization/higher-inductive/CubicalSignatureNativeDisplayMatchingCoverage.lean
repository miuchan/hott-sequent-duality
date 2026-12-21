import CubicalSignatureNativePrefixDisplayPresentation
import CubicalSignatureNativeCheckedOpeningUniformity
import CubicalSignatureNativeJointPathRefinementMarking

namespace NatCubical.Glue.Sections.SignatureNativeDisplayMatchingCoverage

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism projection)
open SignatureNativePrefixDisplayPresentation (Presentation)
open SignatureNativePrefixEndpointTotals (total)
open SignatureNativeCheckedOpeningCartesian (Cartesian ofArityLift)
open SignatureNativeCheckedOpeningUniformity (Uniform)
open SignatureNativeJointPathRefinementMarking (matchingUniformOfCharts)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)

universe u x y

noncomputable section

section Geometry

variable {B : Context.{u}} {C : SortCategory.{x,y}} {carrier : Functor C (SignatureNativeDependentSorts.category B)}
  {P : Paths carrier} {E D : Shape P} {over : Morphism E D}
  (display : Presentation over) {X Y : C.Obj} (f : C.Hom X Y)

private abbrev packed := SignatureNativePrefixEndpointTotals.projection display.endpoint display.motions

private def native : FamilyMap (over.map X) (over.map Y) (D.change f) :=
  ⟨E.change f, fun point => (congrArg (fun map => map.apply point) (over.natural f)).symm⟩

private theorem moves :
    (display.endpoint.change f).value.thenMap (display.read Y).forward = (display.read X).forward.thenMap (E.change f) :=
  display.unpack.natural f |>.symm

/-- Existing displayed coordinates preserve the actual relative
    matching mark of a represented native family. -/
def uniform (lift : Uniform f over) :
    Uniform f (packed display) :=
  matchingUniformOfCharts (display.endpoint.change f) (native f)
    (display.read X) (display.read Y) (display.over X) (display.over Y) (moves display f) lift

section Reflection

variable (cart : Cartesian f (packed display))

private def request {d : Nat} (index : (D.space X).At d) (value : (E.space Y).At d)
    (fits : (over.map Y).apply value = (D.change f).apply index) :
    (((packed display).map Y).pullback (D.change f)).At d :=
  ⟨(index, (display.read Y).backward.apply value),
    (congrArg (fun map => map.apply value) (display.backward_over Y)).trans fits⟩

private abbrev restored {d : Nat} (index : (D.space X).At d) (value : (E.space Y).At d)
    (fits : (over.map Y).apply value = (D.change f).apply index) :=
  cart.unpack.apply (request display f index value fits)

private theorem packed_moves :
    (display.read X).backward.thenMap (display.endpoint.change f).value =
      (E.change f).thenMap (display.read Y).backward :=
  display.pack.natural f

/-- Isomorphic display names cannot turn a non-Cartesian original
    carrier comparison into a Cartesian one. -/
def reflectCartesian : Cartesian f over :=
  ofArityLift f over {
    lift index value fits := (display.read X).forward.apply (restored display f cart index value fits)
    lift_parameter index value fits :=
      (congrArg (fun map => map.apply (restored display f cart index value fits)) (display.over X)).trans
        (congrArg (fun map => map.apply (request display f index value fits)) cart.unpack_left)
    lift_value index value fits :=
      (congrArg (fun map => map.apply (restored display f cart index value fits)) (moves display f)).symm.trans
        ((congrArg (display.read Y).forward.apply
          (congrArg (fun map => map.apply (request display f index value fits)) cart.unpack_right)).trans
            ((display.read Y).forward_backward value))
    ext := by
      intro d first next index same
      have packedPoint : (display.read X).backward.apply first = (display.read X).backward.apply next := by
        apply cart.ext_at
        · exact (congrArg (fun map => map.apply first) (display.backward_over X)).trans
            (index.trans (congrArg (fun map => map.apply next) (display.backward_over X)).symm)
        · exact (congrArg (fun map => map.apply first) (packed_moves display f)).trans
            ((congrArg (display.read Y).backward.apply same).trans
              (congrArg (fun map => map.apply next) (packed_moves display f)).symm)
      exact ((display.read X).forward_backward first).symm.trans
        ((congrArg (display.read X).forward.apply packedPoint).trans ((display.read X).forward_backward next)) }

end Reflection
end Geometry

variable {B : Context.{u}} {P : Prefix B} {X Y : P.models.Obj} (f : P.models.Hom X Y)

abbrev nativeDisplay := SignatureNativePrefixDisplayPresentation.native P.paths

/-- The inherited native mark supplies the seed matching test for the
    actual represented current carrier, even when the carrier collapses. -/
def nativeUniform (marked : P.Marked f) : Uniform f (packed (nativeDisplay (P := P))) :=
  uniform (nativeDisplay (P := P)) f (Classical.choice (P.coreMarked marked).2)

end
end NatCubical.Glue.Sections.SignatureNativeDisplayMatchingCoverage
