import CubicalSignatureNativePrefixRelativeIdentityRequests
import CubicalSignatureNativePointedEndpointFilling

namespace NatCubical.Glue.Sections.SignatureNativePrefixRelativeInputUniformity

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixIdentityInputs (Input identityArity parameter read write write_read)
open SignatureNativePointedEndpointFilling (relativeEndsUniform)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open BrownDenominators (UniformFillers)
open BrownMappingPathFibration (relativeEnds relativeEndsMap RelativeEnds)
open BrownMappingPaths (paths)
open CubicalMaps (Iso)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {S E I : Shape P} (over : Morphism E I) {X Y : C.Obj} (f : C.Hom X Y)

abbrev matchingTarget := (I.change f).pullback (over.map Y)

/-- Simultaneous preservation of the total name and its source index. -/
def matchingMap : Map (E.space X) (matchingTarget over f) where
  apply value := ⟨((E.change f).apply value, (over.map X).apply value),
    congrArg (fun map => map.apply value) (over.natural f)⟩
  natural value sub := Subtype.ext (Prod.ext ((E.change f).natural value sub) ((over.map X).natural value sub))

variable (index : Morphism S I) (ends : Bool → Morphism S E)
  (typed : ∀ side, (ends side).thenMap over = index)

private abbrev Arity := identityArity over index ends

/-- Retain the original source parameter and the entire target identity input. -/
abbrev Pair := (S.change f).pullback ((parameter over index ends).map Y)

private theorem requested_index {d : Nat} (point : (Pair over f index ends).At d) :
    (I.change f).apply ((I.space X).restrict ((index.map X).apply point.val.2) CubeSub.weaken) =
      (over.map Y).apply point.val.1.val.2 :=
  ((I.change f).natural ((index.map X).apply point.val.2) CubeSub.weaken).symm.trans
    ((congrArg (fun value => (I.space Y).restrict value CubeSub.weaken)
      ((congrArg (fun map => map.apply point.val.2) (index.natural f)).trans
        (congrArg (index.map Y).apply point.property))).trans
      (read over index ends point.val.1).projects.symm)

include typed in
private theorem requested_end {d : Nat} (point : (Pair over f index ends).At d) (side : Bool) :
    (matchingMap over f).apply (((ends side).map X).apply point.val.2) =
      (matchingTarget over f).restrict
        ⟨(point.val.1.val.2, (I.space X).restrict ((index.map X).apply point.val.2) CubeSub.weaken),
          requested_index over f index ends point⟩ (CubeSub.close side) :=
  Subtype.ext (Prod.ext
    (((congrArg (fun map => map.apply point.val.2) ((ends side).natural f)).trans
      (congrArg ((ends side).map Y).apply point.property)).trans
      ((read over index ends point.val.1).endpoint side).symm)
    ((congrArg (fun move : Morphism S I => (move.map X).apply point.val.2) (typed side)).trans
      (restrict_weaken_close (I.space X) ((index.map X).apply point.val.2) side).symm))

/-- The prescribed source endpoints and original full target cube give
    one actual request to the two-ended lifting map. -/
def request : Map (Pair over f index ends) (relativeEnds (matchingMap over f)) where
  apply point := ⟨⟨(point.val.1.val.2, (I.space X).restrict ((index.map X).apply point.val.2) CubeSub.weaken),
    requested_index over f index ends point⟩, fun side => ((ends side).map X).apply point.val.2,
      requested_end over f index ends typed point⟩
  natural point sub := RelativeEnds.ext _ (Subtype.ext (Prod.ext rfl
    ((restrict_weaken_lift (I.space X) ((index.map X).apply point.val.2) sub).trans
      (congrArg (fun value => (I.space X).restrict value CubeSub.weaken) ((index.map X).natural point.val.2 sub)))))
    (funext fun side => ((ends side).map X).natural point.val.2 sub)

private abbrev joint := relativeEndsMap (matchingMap over f)

abbrev Lifted := (joint over f).pullback (request over f index ends typed)

private def pairOf : Map ((Arity over index ends).space X) (Pair over f index ends) where
  apply point := ⟨(((Arity over index ends).change f).apply point, point.val.1), rfl⟩
  natural point sub := Subtype.ext (Prod.ext (((Arity over index ends).change f).natural point sub) rfl)

private def toLifted : Map ((Arity over index ends).space X) (Lifted over f index ends typed) where
  apply point := ⟨((pairOf over f index ends).apply point, point.val.2), RelativeEnds.ext _
    (Subtype.ext (Prod.ext rfl (read over index ends point).projects))
    (funext (read over index ends point).endpoint)⟩
  natural point sub := Subtype.ext (Prod.ext ((pairOf over f index ends).natural point sub) rfl)

private def fromLifted : Map (Lifted over f index ends typed) ((Arity over index ends).space X) where
  apply point := write over index ends
    ⟨point.val.1.val.2, point.val.2, fun side => congrArg (fun ends => ends.point side) point.property,
      congrArg (fun ends => ends.named.val.2) point.property⟩
  natural _ _ := Subtype.ext rfl

/-- The lifting request retains the actual parameter, actual whole path
    and both signs. The original arity is exactly this pullback. -/
def relativeIso : Iso ((Arity over index ends).space X) (Lifted over f index ends typed) where
  forward := toLifted over f index ends typed
  backward := fromLifted over f index ends typed
  backward_forward _ := Subtype.ext rfl
  forward_backward point := Subtype.ext (Prod.ext (Subtype.ext (Prod.ext
    (Subtype.ext (Prod.ext point.val.1.property
      (congrArg (fun ends => ends.named.val.1) point.property))) rfl)) rfl)

/-- Chosen uniform lifts are inherited by the actual relative identity arity
    from the matching map and the original parameter map. -/
def identityUniform (arguments : UniformFillers (over := S.change f) Cofibrations.original)
    (matching : UniformFillers (over := matchingMap over f) Cofibrations.original) :
    UniformFillers (over := (Arity over index ends).change f) Cofibrations.original := by
  let iso := relativeIso over f index ends typed
  let first := (joint over f).pullbackProjection (request over f index ends typed)
  let last := (S.change f).pullbackProjection ((parameter over index ends).map Y)
  exact UniformFillers.retract (larger := first.thenMap last) {
    intoDomain := iso.forward
    backDomain := iso.backward
    intoBase := Map.identityMap _
    backBase := Map.identityMap _
    intoSquare _ := rfl
    backSquare point := congrArg (fun value => value.val.1.val.1) (iso.forward_backward point)
    domainCancel := iso.backward_forward
    baseCancel _ := rfl }
    ((relativeEndsUniform (matchingMap over f) matching).pullback (request over f index ends typed) |>.compose
      (arguments.pullback ((parameter over index ends).map Y)))

end
end NatCubical.Glue.Sections.SignatureNativePrefixRelativeInputUniformity
