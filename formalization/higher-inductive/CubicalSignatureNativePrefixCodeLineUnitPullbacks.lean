import CubicalSignatureNativePrefixCodeLinePairPullback
import CubicalSignatureNativePointedRoofs

namespace NatCubical.Glue.Sections.SignatureNativePrefixCodeLineUnitPullbacks

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow)
open SignatureNativePrefixShapePullbacks (AtPullback)
open SignatureNativePrefixCodeLinePullbacks (EndpointCone)
open SignatureNativePrefixUniverseModels (matchingMap)
open SignatureNativePointedRoofs (unitFamily)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open OperationalHypercovers (Pullback)
open CubicalMaps (Iso)
open BrownDenominators (UniformFillers)

universe u x y

noncomputable section

theorem unit_ext {A : Context.{u}} {d : Nat} {first next : (unitFamily A).family.total.At d}
    (same : first.1 = next.1) : first = next :=
  Sigma.ext same (heq_of_eq (Subsingleton.elim (α := PUnit.{u+1}) _ _))

theorem isomorphic_to_unit_thin {A : Context.{u}} {family : Displayed.{u+1,u} A}
    (iso : Iso family.total (unitFamily A).family.total)
    (over : iso.forward.thenMap (unitFamily A).family.projection = family.projection)
    {d : Nat} {first next : family.total.At d} (same : first.1 = next.1) : first = next := by
  have reads : iso.forward.apply first = iso.forward.apply next := unit_ext
    ((congrArg (fun map => map.apply first) over).trans (same.trans (congrArg (fun map => map.apply next) over).symm))
  exact (iso.backward_forward first).symm.trans ((congrArg iso.backward.apply reads).trans (iso.backward_forward next))

/-- Every map into a display with unique values over each parameter preserves the
    chosen composition, since the two upper values have the same parameter. -/
theorem preserves_thin {A D : Context.{u}} {source : Fibrant.{u+1,u} A} {target : Fibrant.{u+1,u} D}
    {base : Map A D} (map : FamilyMap source.family.projection target.family.projection base)
    (thin : ∀ {d : Nat} {first next : target.family.total.At d}, first.1 = next.1 → first = next) :
    map.Preserves source.kan target.kan := by
  intro d box allowed
  apply thin
  exact (map.over (source.kan.compose box allowed)).trans
    ((congrArg base.apply (source.kan.atUpper box allowed)).trans
      ((map.mapBox_upper box).trans (target.kan.atUpper (map.mapBox box) allowed).symm))

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  (S : Shape P)

/-- A fixed unit endpoint varies along the native arity maps, over any evaluated arity. -/
def unitEndpoint : Endpoint S where
  family X := unitFamily (S.space X)
  change f := ⟨⟨fun name => ⟨(S.change f).apply name.1, PUnit.unit⟩,
    fun name sub => Sigma.ext ((S.change f).natural name.1 sub) HEq.rfl⟩, fun _ => rfl⟩
  map_id X := Map.equal_of_apply_eq fun point => unit_ext (congrArg (fun map => map.apply point.1) (S.change_id X))
  map_comp f g := Map.equal_of_apply_eq fun point => unit_ext (congrArg (fun map => map.apply point.1) (S.change_comp f g))

def unitEnds : Bool → Endpoint S := fun _ => unitEndpoint S

variable {X Y Z : Model (unitEnds S)} (a : Arrow X Z) (b : Arrow Y Z)
  (cone : Pullback a.native.old b.native.old) (arityCone : AtPullback S cone)

private abbrev sourceIndex := (S.change b.native.old).pullback (S.change a.native.old)

private abbrev sourceEnds (side : Bool) := ((unitEnds S side).change b.native.old).value.pullback
  ((unitEnds S side).change a.native.old).value

private def indexOf (side : Bool) {d : Nat} (request : (sourceEnds S a b side).At d) : (sourceIndex S a b).At d :=
  ⟨(request.val.1.1, request.val.2.1), congrArg Sigma.fst request.property⟩

/-- The unit endpoint cone is the given arity pullback with its unique unit payloads. -/
def endpointCone (side : Bool) : EndpointCone a b cone side where
  square := Map.equal_of_apply_eq fun point => unit_ext (congrArg (fun map => map.apply point.1) arityCone.square)
  unpack := ⟨fun request => ⟨arityCone.unpack.apply (indexOf S a b side request), PUnit.unit⟩,
    fun request sub => Sigma.ext (arityCone.unpack.natural (indexOf S a b side request) sub) HEq.rfl⟩
  unpack_left := Map.equal_of_apply_eq fun request => unit_ext
    (congrArg (fun map => map.apply (indexOf S a b side request)) arityCone.unpack_left)
  unpack_right := Map.equal_of_apply_eq fun request => unit_ext
    (congrArg (fun map => map.apply (indexOf S a b side request)) arityCone.unpack_right)
  unpack_pair point := unit_ext (arityCone.unpack_pair point.1)

variable (chosen : Kan Cofibrations.original (matchingMap b.native))

/-- The strict endpoint realignment of the canonical matching pullback needs no
    further choices of composition when both endpoints are units. -/
def operations : SignatureNativePrefixCodeLinePairPullback.Operations a b cone chosen arityCone (endpointCone S a b cone arityCone) :=
  SignatureNativePrefixCodeLinePairPullback.Operations.ofPreserves a b cone chosen arityCone (endpointCone S a b cone arityCone) fun side => by
    let signed := SignatureNativePrefixCodeLinePairPullback.comparison a b cone chosen arityCone (endpointCone S a b cone arityCone) side
    let source := SignatureNativePrefixCodeLinePairPullback.prescribed a b cone side
    let target := (SignatureNativePrefixCodeLinePairPullback.whole a b cone chosen).family.reindex
      ((SignatureNativePrefixCylinders.signed S side).map cone.apex)
    intro d box allowed
    exact @preserves_thin _ _ source target _ signed.backwardFamily
      (fun {_ _ _} same => isomorphic_to_unit_thin signed.iso signed.over same) d box allowed

/-- Fixed unit endpoints admit the realigned strict matching pullback over the chosen arity cone. -/
def pullback : Pullback (D := SignatureNativePrefixCodeLineModels.category (unitEnds S)) a b :=
  SignatureNativePrefixCodeLinePairPullback.pullback a b cone chosen arityCone (endpointCone S a b cone arityCone)
    (operations S a b cone arityCone chosen)

def leftKan : Kan Cofibrations.original (matchingMap (pullback S a b cone arityCone chosen).left.native) :=
  SignatureNativePrefixCodeLinePairPullback.leftKan a b cone chosen arityCone (endpointCone S a b cone arityCone)
    (operations S a b cone arityCone chosen)

def leftUniform (marked : UniformFillers (over := matchingMap b.native) Cofibrations.original) :
    UniformFillers (over := matchingMap (pullback S a b cone arityCone chosen).left.native) Cofibrations.original :=
  SignatureNativePrefixCodeLinePairPullback.leftUniform a b cone chosen arityCone (endpointCone S a b cone arityCone)
    (operations S a b cone arityCone chosen) marked

end
end NatCubical.Glue.Sections.SignatureNativePrefixCodeLineUnitPullbacks
