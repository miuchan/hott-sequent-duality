import CubicalSignatureNativeReedySpanMarkedFactor
import CubicalSignatureNativeDependentSortDisplays

namespace NatCubical.Glue.Sections.SignatureNativeFixedSpanRelativeEquivalence

open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Model Arrow Marked)
open SignatureNativeEndpointSpanReedyFunctor (ReedySpan category joint_commutes)
open SignatureNativeEndpointSpanReedyReplacement (endpointPair joint)
open SignatureNativeDependentSortDisplays (fibrant pack unpack pack_unpack unpack_pack)
open SignatureNativeRelativeMappingPathContraction (QuasiInverse)
open SignatureNativeReedySpanMarkedFactor (markedFactor ambientLastUniform)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)

universe u
noncomputable section

variable {A : Context.{u}} {ends : Bool → Model A}

abbrev profile (ends : Bool → Model A) := (endpointPair ends).family.total

/-- The native display over the actual pair of endpoint values, using
    the original joint Kan operation. -/
def relativeModel (X : ReedySpan ends) : SignatureNativeDependentSorts.Model A :=
  ⟨endpointPair ends, X.span.apex, joint X.span, X.kan⟩

abbrev family (X : ReedySpan ends) : Fibrant.{u+1,u} (profile ends) := fibrant (relativeModel X)

variable {X Y Z : ReedySpan ends} (f : (category ends).Hom X Y)

/-- Read the original span map strictly over the common joint profile. -/
def read : Arrow (family X) (family Y) where
  value := (unpack (relativeModel X)).thenMap (f.value.value.thenMap (pack (relativeModel Y)))
  over point :=
    (congrArg (fun map => map.value.apply ((unpack (relativeModel X)).apply point)) (joint_commutes f)).trans point.2.property

theorem read_id (X : ReedySpan ends) :
    read ((category ends).id X) = FamilyMap.identityFamily (family X).family.projection :=
  FamilyMap.equal_of_value_eq (pack_unpack (relativeModel X))

theorem read_comp (g : (category ends).Hom Y Z) :
    read ((category ends).thenDo f g) = (read f).thenFamily (read g) :=
  FamilyMap.equal_of_value_eq fun point =>
    congrArg (fun cube => (pack (relativeModel Z)).apply (g.value.value.apply cube))
      (unpack_pack (relativeModel Y) (f.value.value.apply ((unpack (relativeModel X)).apply point))).symm

theorem read_unpacked :
    (read f).value.thenMap (unpack (relativeModel Y)) = (unpack (relativeModel X)).thenMap f.value.value :=
  Map.equal_of_apply_eq fun point => unpack_pack (relativeModel Y) (f.value.value.apply ((unpack (relativeModel X)).apply point))

/-- Original uniform lifts act on the same total cubes after naming
    both endpoints, with no additional compatibility condition. -/
def readUniform (uniform : UniformFillers (over := f.value.value) Cofibrations.original) :
    UniformFillers (over := (read f).value) Cofibrations.original :=
  UniformFillers.retract {
    intoDomain := unpack (relativeModel X)
    backDomain := pack (relativeModel X)
    intoBase := unpack (relativeModel Y)
    backBase := pack (relativeModel Y)
    intoSquare point := (congrArg (fun map => map.apply point) (read_unpacked f)).symm
    backSquare point := congrArg (fun cube => (pack (relativeModel Y)).apply (f.value.value.apply cube))
      (unpack_pack (relativeModel X) point)
    domainCancel := pack_unpack (relativeModel X)
    baseCancel := pack_unpack (relativeModel Y) } uniform

/-- Every strict map of jointly fibrant spans over fixed endpoint
    families has an inverse up to natural cubical paths over their
    entire pair of values. The synchronized original factor supplies
    both endpoint-preserving comparison paths. -/
def relativeInverse : QuasiInverse (read f) := by
  let chosen := markedFactor f (ambientLastUniform f)
  let graph := read chosen.graph
  let back := read chosen.left
  let advance := read chosen.right
  have retracts : graph.thenFamily back = FamilyMap.identityFamily (family X).family.projection :=
    (read_comp chosen.graph chosen.left).symm.trans
      ((congrArg read chosen.graph_left).trans (read_id X))
  have factors : graph.thenFamily advance = read f :=
    (read_comp chosen.graph chosen.right).symm.trans (congrArg read chosen.graph_right)
  let total : UniformFillers (over := (graph.thenFamily back).value) Cofibrations.original :=
    (congrArg FamilyMap.value retracts).symm ▸ UniformFillers.identity (family X).family.total Cofibrations.original
  let first := QuasiInverse.ofUniformTriangle (f := graph) (g := back) total
    (readUniform chosen.left (Classical.choice chosen.left_marked))
  let second := QuasiInverse.ofUniform (f := advance)
    (readUniform chosen.right (Classical.choice chosen.right_marked))
  exact factors ▸ first.thenMap second

/-- The upper projection of the native relative mapping path has
    uniform lifts with both original endpoint values fixed. -/
def relativeLastUniform :
    UniformFillers (over := (SignatureNativeUniverseMappingPaths.last (read f)).value) Cofibrations.original :=
  (relativeInverse f).lastUniform

end
end NatCubical.Glue.Sections.SignatureNativeFixedSpanRelativeEquivalence
