import CubicalSignatureNativePrefixPairedCodeLineCollapse
import CubicalSignatureNativePrefixCodeLinePullbacks
import CubicalSignatureBrownMappingPathFibration

namespace NatCubical.Glue.Sections.SignatureNativePrefixPairedCodeLineMarks

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCylinders (cylinder signed)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow pairEndpoints)
open SignatureNativePrefixCodeLinePullbacks (endArrow pairPrefix)
open SignatureNativePrefixUniverseModels (matchingMap matchingTarget)
open SignatureNativePrefixPairedCodeLineCollapse (collapseArrow)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open CubicalMaps (Iso)
open BrownDenominators (UniformFillers)
open BrownMappingPathFibration (pullbackKan)

universe u x y

noncomputable section

section Restriction

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {S : Shape P} {ends : Bool → Endpoint S} {X Y : Model ends}
  (f : Arrow X Y) (side : Bool)

/-- The signed matching request includes its given target member
    and the original source index at the signed clock. -/
def request : Map (matchingTarget (endArrow side f)) (matchingTarget f.native) where
  apply point := ⟨((Y.includeEnd side).value.apply point.val.1, ((signed S side).map X.old).apply point.val.2),
    (congrArg (fun move => move.apply point.val.2) ((signed S side).natural f.native.old)).trans
      ((congrArg ((signed S side).map Y.old).apply point.property).trans
        ((Y.includeEnd side).over point.val.1).symm)⟩
  natural point sub := Subtype.ext (Prod.ext ((Y.includeEnd side).value.natural point.val.1 sub)
    (((signed S side).map X.old).natural point.val.2 sub))

abbrev Literal := (matchingMap f.native).pullback (request f side)

private def pack : Map ((ends side).family X.old).family.total (Literal f side) where
  apply point := ⟨((matchingMap (endArrow side f)).apply point, (X.includeEnd side).value.apply point),
    Subtype.ext (Prod.ext (congrArg (fun move => move.apply point) (f.atEnd side)) ((X.includeEnd side).over point))⟩
  natural point sub := Subtype.ext (Prod.ext ((matchingMap (endArrow side f)).natural point sub)
    ((X.includeEnd side).value.natural point sub))

private def requestedIndex : Map (Literal f side) (S.space X.old) :=
  ⟨fun point => point.val.1.val.2, fun _ _ => rfl⟩

private abbrev requestedMember := (matchingMap f.native).pullbackForget (request f side)

private theorem fit {d : Nat} (point : (Literal f side).At d) :
    X.native.projection.apply ((requestedMember f side).apply point) =
      ((signed S side).map X.old).apply ((requestedIndex f side).apply point) :=
  congrArg (fun input => input.val.2) point.property

private def unpack : Map (Literal f side) ((ends side).family X.old).family.total :=
  liftMap (X.includeEnd_lift side) (requestedIndex f side) (requestedMember f side) (fit f side)

private theorem unpack_index {d : Nat} (point : (Literal f side).At d) :
    ((unpack f side).apply point).1 = point.val.1.val.2 :=
  (X.includeEnd_lift side).lift_parameter _ _ (fit f side point)

private theorem unpack_whole {d : Nat} (point : (Literal f side).At d) :
    (X.includeEnd side).value.apply ((unpack f side).apply point) = point.val.2 :=
  (X.includeEnd_lift side).lift_value _ _ (fit f side point)

private theorem unpack_matching {d : Nat} (point : (Literal f side).At d) :
    (matchingMap (endArrow side f)).apply ((unpack f side).apply point) = point.val.1 := by
  refine Subtype.ext (Prod.ext ?_ (unpack_index f side point))
  apply (Y.includeEnd_lift side).ext
  · exact (((ends side).change f.native.old).over ((unpack f side).apply point)).trans
      ((congrArg (S.change f.native.old).apply (unpack_index f side point)).trans point.val.1.property)
  · exact (congrArg (fun move => move.apply ((unpack f side).apply point)) (f.atEnd side)).symm.trans
      ((congrArg f.native.value.value.apply (unpack_whole f side point)).trans
        (congrArg (fun requestPoint => requestPoint.val.1) point.property))

/-- The endpoint source is the actual pullback of the whole left matching
    map over the signed matching request, including all generalized probes. -/
def actualIso : Iso ((ends side).family X.old).family.total (Literal f side) where
  forward := pack f side
  backward := unpack f side
  backward_forward point := (X.includeEnd_lift side).ext (unpack_index f side ((pack f side).apply point))
    (unpack_whole f side ((pack f side).apply point))
  forward_backward point := Subtype.ext (Prod.ext (unpack_matching f side point) (unpack_whole f side point))

theorem actualIso_matches :
    (actualIso f side).forward.thenMap ((matchingMap f.native).pullbackProjection (request f side)) =
      matchingMap (endArrow side f) := rfl

/-- The original chosen uniform lifts descend to both exact signed tests. -/
def signedUniform (whole : UniformFillers (over := matchingMap f.native) Cofibrations.original) :
    UniformFillers (over := matchingMap (endArrow side f)) Cofibrations.original :=
  UniformFillers.retract (larger := (matchingMap f.native).pullbackProjection (request f side)) {
    intoDomain := (actualIso f side).forward
    backDomain := (actualIso f side).backward
    intoBase := Map.identityMap _
    backBase := Map.identityMap _
    intoSquare _ := rfl
    backSquare := unpack_matching f side
    domainCancel := (actualIso f side).backward_forward
    baseCancel _ := rfl }
    (whole.pullback (request f side))

def signedKan (whole : Kan Cofibrations.original (matchingMap f.native)) :
    Kan Cofibrations.original (matchingMap (endArrow side f)) := by
  have reads : (actualIso f side).over (matchingMap (endArrow side f)) =
      (matchingMap f.native).pullbackProjection (request f side) :=
    Map.equal_of_apply_eq (unpack_matching f side)
  exact (actualIso f side).readKan (matchingMap (endArrow side f))
    (reads.symm ▸ pullbackKan (matchingMap f.native) (request f side) whole)

end Restriction

section TwoUniverses

variable {B : Context.{u}} (prior : Prefix B) (S : Shape prior.paths)
  {X Y : Model (pairEndpoints S)} (f : Arrow X Y)

/-- Collapsing the two free endpoints keeps and reflects the actual original-face
    mark, before any TEST-model localization. -/
theorem pairMarked_iff :
    ((pairPrefix prior S).Marked f.native.old ∧
      Nonempty (UniformFillers (over := matchingMap f.native) Cofibrations.original)) ↔
    (prior.adjoinUniverse (cylinder S)).Marked (collapseArrow S f) := by
  constructor
  · intro mark
    exact ⟨mark.1.1.1, mark.2⟩
  · rintro ⟨previous, ⟨whole⟩⟩
    exact ⟨⟨⟨previous, ⟨signedUniform f false whole⟩⟩, ⟨signedUniform f true whole⟩⟩, ⟨whole⟩⟩

/-- An ordinary chosen fibration of the paired block retains its whole
    matching operation when the signed tests are forgotten. -/
def collapseFibration (chosen : (pairPrefix prior S).Fibration f.native.old ×
    Kan Cofibrations.original (matchingMap f.native)) :
    (prior.adjoinUniverse (cylinder S)).Fibration (collapseArrow S f) :=
  ⟨chosen.1.1.1, chosen.2⟩

/-- The signed pullbacks supply matching operations at both earlier
    universe declarations from the actual whole matching operation. -/
def expandFibration (chosen : (prior.adjoinUniverse (cylinder S)).Fibration (collapseArrow S f)) :
    (pairPrefix prior S).Fibration f.native.old × Kan Cofibrations.original (matchingMap f.native) :=
  ⟨⟨⟨chosen.1, signedKan f false chosen.2⟩, signedKan f true chosen.2⟩, chosen.2⟩

theorem collapse_expandFibration (chosen : (prior.adjoinUniverse (cylinder S)).Fibration (collapseArrow S f)) :
    collapseFibration prior S f (expandFibration prior S f chosen) = chosen :=
  rfl

end TwoUniverses

end
end NatCubical.Glue.Sections.SignatureNativePrefixPairedCodeLineMarks
