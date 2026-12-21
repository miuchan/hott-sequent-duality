import CubicalSignatureNativePrefixCodeLinePullbacks
import CubicalSignatureNativeSignedDisplayRealignment
import CubicalSignatureNativePrefixCodeLineLimits

namespace NatCubical.Glue.Sections.SignatureNativePrefixCodeLinePairPullback

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCylinders (cylinder signed cylinder_pullback)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow category)
open SignatureNativePrefixShapePullbacks (AtPullback)
open SignatureNativePrefixCodeLinePullbacks (EndpointCone endpointIso endpointIso_index)
open SignatureNativeGuardedCellModelsPullbacks (TotalPullback)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Pullback)
open RoofLocalization (Functor)
open CubicalMaps (Iso)
open BrownDenominators (UniformFillers)

universe u x y

noncomputable section

local notation "UniverseModel" => SignatureNativePrefixUniverseModels.Model
local notation "UniverseArrow" => SignatureNativePrefixUniverseModels.Arrow
local notation "EndpointIso" => SignatureNativeSignedDisplayRealignment.EndpointIso

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {S : Shape P} {ends : Bool → Endpoint S} {X Y Z : Model ends}
  (a : Arrow X Z) (b : Arrow Y Z) (cone : Pullback (D := C) a.native.old b.native.old)
  (chosen : Kan Cofibrations.original (SignatureNativePrefixUniverseModels.matchingMap b.native))

abbrev whole := SignatureNativePrefixUniversePullbacks.model a.native b.native cone chosen

variable (arityCone : AtPullback S cone) (earlier : ∀ side, EndpointCone a b cone side)

abbrev prescribed (side : Bool) := (ends side).family cone.apex

/-- Use the actual old endpoint cone, keeping its original projections and base. -/
def comparison (side : Bool) :
    EndpointIso (whole a b cone chosen).family.family (fun tag => (prescribed a b cone tag).family) side :=
  ⟨endpointIso a b cone chosen side arityCone (earlier side),
    endpointIso_index a b cone chosen side arityCone (earlier side)⟩

abbrev realigned :=
  SignatureNativeSignedDisplayRealignment.fibrant (whole a b cone chosen).family
    (fun side => (prescribed a b cone side).family) (comparison a b cone chosen arityCone earlier)

abbrev displayIso :=
  SignatureNativeSignedDisplayRealignment.wholeIso (whole a b cone chosen).family.family
    (fun side => (prescribed a b cone side).family) (comparison a b cone chosen arityCone earlier)

/-- Choose operations on the actual realigned display with exactly the
    old endpoint operations. This also permits a direct relative extension of Kan. -/
structure Operations where
  kan : Kan Cofibrations.original (realigned a b cone chosen arityCone earlier).family.projection
  ends_exact : ∀ side,
    (Fibrant.mk (realigned a b cone chosen arityCone earlier).family kan).reindex ((signed S side).map cone.apex) =
      prescribed a b cone side

/-- Transporting the original choice is enough when the original endpoint
    comparison already preserves the selected endpoint operations. -/
def Operations.ofPreserves
    (preserves : ∀ side, ((comparison a b cone chosen arityCone earlier side).backwardFamily).Preserves
      (prescribed a b cone side).kan ((whole a b cone chosen).family.reindex ((signed S side).map cone.apex)).kan) :
    Operations a b cone chosen arityCone earlier where
  kan := (realigned a b cone chosen arityCone earlier).kan
  ends_exact side := SignatureNativeSignedDisplayRealignment.fibrant_atEnd (whole a b cone chosen).family
    (prescribed a b cone) (comparison a b cone chosen arityCone earlier) side (preserves side)

variable (ops : Operations a b cone chosen arityCone earlier)

/-- The realigned whole family with the prescribed old signed data. -/
def apex : Model ends :=
  ⟨⟨cone.apex, ⟨(realigned a b cone chosen arityCone earlier).family, ops.kan⟩⟩, ops.ends_exact⟩

private theorem original_include_reads {side : Bool} (model : Model ends) {d : Nat}
    (point : ((ends side).family model.old).family.total.At d) :
    ((model.includeEnd side).value.apply point).1 = ((signed S side).map model.old).apply point.1 ∧
    HEq ((model.includeEnd side).value.apply point).2 point.2 := by
  have read {K D : Context.{u}} (f : Fibrant.{u+1,u} D) (endType : Fibrant.{u+1,u} K)
      (here : Map K D) (equal : f.reindex here = endType)
      (point : endType.family.total.At d) :
      let named := cast (congrArg (fun e : Fibrant.{u+1,u} K =>
        FamilyMap e.family.projection f.family.projection here) equal) (f.family.reindexFamilyMap here)
      (named.value.apply point).1 = here.apply point.1 ∧ HEq (named.value.apply point).2 point.2 := by
    cases equal
    exact ⟨rfl, HEq.rfl⟩
  exact read model.family _ _ (model.atEnd side) point

private abbrev includeViaIso (side : Bool) :=
  SignatureNativeSignedDisplayRealignment.prescribedInclude (whole a b cone chosen).family.family
    (fun tag => (prescribed a b cone tag).family) (comparison a b cone chosen arityCone earlier) side

theorem include_apex (side : Bool) :
    ((apex a b cone chosen arityCone earlier ops).includeEnd side).value =
      (includeViaIso a b cone chosen arityCone earlier side).value := by
  apply Map.equal_of_apply_eq
  intro d point
  have actual := original_include_reads (side := side) (apex a b cone chosen arityCone earlier ops) point
  have normal := SignatureNativeSignedDisplayRealignment.prescribedInclude_reads
    (whole a b cone chosen).family.family (fun tag => (prescribed a b cone tag).family)
    (comparison a b cone chosen arityCone earlier) side point
  exact Sigma.ext (actual.1.trans normal.1.symm) (actual.2.trans normal.2.symm)

private def transportLeg {T : Model ends} (f : UniverseArrow (whole a b cone chosen) T.native) :
    UniverseArrow (apex a b cone chosen arityCone earlier ops).native T.native where
  old := f.old
  value := ⟨(displayIso a b cone chosen arityCone earlier).backward.thenMap f.value.value,
    fun point => f.value.over ((displayIso a b cone chosen arityCone earlier).backward.apply point)⟩

private theorem transportLeg_signed {T : Model ends}
    (f : UniverseArrow (whole a b cone chosen) T.native)
    (side : Bool)
    (leg : Map (SignatureNativePrefixCodeLinePullbacks.restricted a b cone chosen side).total
      ((ends side).family T.old).family.total)
    (endpointLeg : (comparison a b cone chosen arityCone earlier side).iso.forward.thenMap
      ((ends side).change f.old).value = leg)
    (reads : leg.thenMap (T.includeEnd side).value =
      ((whole a b cone chosen).family.family.reindexFamilyMap ((signed S side).map cone.apex)).value.thenMap f.value.value) :
    ((apex a b cone chosen arityCone earlier ops).includeEnd side).value.thenMap
      (transportLeg a b cone chosen arityCone earlier ops f).value.value =
      ((ends side).change f.old).value.thenMap (T.includeEnd side).value := by
  rw [include_apex a b cone chosen arityCone earlier ops side]
  apply Map.equal_of_apply_eq
  intro d point
  let compared := (comparison a b cone chosen arityCone earlier side).iso
  let original := ((whole a b cone chosen).family.family.reindexFamilyMap ((signed S side).map cone.apex)).value
  let wholeIso := displayIso a b cone chosen arityCone earlier
  change f.value.value.apply (wholeIso.backward.apply (wholeIso.forward.apply
    (original.apply (compared.backward.apply point)))) =
    (T.includeEnd side).value.apply (((ends side).change f.old).value.apply point)
  have read := congrArg (fun move => move.apply (compared.backward.apply point)) reads
  have legAt := congrArg (fun move => move.apply (compared.backward.apply point)) endpointLeg
  exact (congrArg f.value.value.apply (wholeIso.backward_forward _)).trans
    (read.symm.trans (congrArg (T.includeEnd side).value.apply (legAt.symm.trans
      (congrArg ((ends side).change f.old).value.apply (compared.forward_backward point)))))

/-- The original left projection, transported along the whole isomorphism,
    commutes strictly with both original signed inclusions. -/
def left : Arrow (apex a b cone chosen arityCone earlier ops) X where
  native := transportLeg a b cone chosen arityCone earlier ops
    (SignatureNativePrefixUniversePullbacks.left a.native b.native cone chosen)
  atEnd side := transportLeg_signed a b cone chosen arityCone earlier ops _ side
    (SignatureNativePrefixCodeLinePullbacks.left a b cone chosen side).value.value
    (SignatureNativePrefixCodeLinePullbacks.endpointIso_left a b cone chosen side arityCone (earlier side))
    (SignatureNativePrefixCodeLinePullbacks.left_reads a b cone chosen side)

def right : Arrow (apex a b cone chosen arityCone earlier ops) Y where
  native := transportLeg a b cone chosen arityCone earlier ops
    (SignatureNativePrefixUniversePullbacks.right a.native b.native cone chosen)
  atEnd side := transportLeg_signed a b cone chosen arityCone earlier ops _ side
    (SignatureNativePrefixCodeLinePullbacks.right a b cone chosen side).value.value
    (SignatureNativePrefixCodeLinePullbacks.endpointIso_right a b cone chosen side arityCone (earlier side))
    (SignatureNativePrefixCodeLinePullbacks.right_reads a b cone chosen side)

private abbrev rawTotalCone :=
  SignatureNativePrefixUniversePullbacks.presheafTotal a.native b.native cone chosen (cylinder_pullback S cone arityCone)

/-- The constrained apex has the same actual pullback square of total presheaves. -/
def totalCone : TotalPullback a.native.value.value b.native.value.value
    (left a b cone chosen arityCone earlier ops).native.value.value
    (right a b cone chosen arityCone earlier ops).native.value.value where
  square := Map.equal_of_apply_eq fun point => congrArg
    (fun move => move.apply ((displayIso a b cone chosen arityCone earlier).backward.apply point))
      (rawTotalCone a b cone chosen arityCone).square
  unpack := (rawTotalCone a b cone chosen arityCone).unpack.thenMap (displayIso a b cone chosen arityCone earlier).forward
  unpack_left := Map.equal_of_apply_eq fun point =>
    (congrArg (SignatureNativePrefixUniversePullbacks.left a.native b.native cone chosen).value.value.apply
      ((displayIso a b cone chosen arityCone earlier).backward_forward
        ((rawTotalCone a b cone chosen arityCone).unpack.apply point))).trans
      (congrArg (fun move => move.apply point) (rawTotalCone a b cone chosen arityCone).unpack_left)
  unpack_right := Map.equal_of_apply_eq fun point =>
    (congrArg (SignatureNativePrefixUniversePullbacks.right a.native b.native cone chosen).value.value.apply
      ((displayIso a b cone chosen arityCone earlier).backward_forward
        ((rawTotalCone a b cone chosen arityCone).unpack.apply point))).trans
      (congrArg (fun move => move.apply point) (rawTotalCone a b cone chosen arityCone).unpack_right)
  unpack_pair point :=
    (congrArg (displayIso a b cone chosen arityCone earlier).forward.apply
      ((rawTotalCone a b cone chosen arityCone).unpack_pair ((displayIso a b cone chosen arityCone earlier).backward.apply point))).trans
      ((displayIso a b cone chosen arityCone earlier).forward_backward point)

private abbrev rawCone := SignatureNativePrefixUniversePullbacks.chosenPullback a.native b.native cone chosen

section Universal

variable {T : Model ends} (p : Arrow T X) (q : Arrow T Y) (agrees : p.thenMap a = q.thenMap b)

include agrees in
private theorem native_agrees : p.native.thenMap a.native = q.native.thenMap b.native :=
  congrArg Arrow.native agrees

private def moveLift (move : UniverseArrow T.native (whole a b cone chosen)) :
    UniverseArrow T.native (apex a b cone chosen arityCone earlier ops).native where
  old := move.old
  value := ⟨move.value.value.thenMap (displayIso a b cone chosen arityCone earlier).forward, move.value.over⟩

private def unmoveLift (move : UniverseArrow T.native (apex a b cone chosen arityCone earlier ops).native) :
    UniverseArrow T.native (whole a b cone chosen) where
  old := move.old
  value := ⟨move.value.value.thenMap (displayIso a b cone chosen arityCone earlier).backward, move.value.over⟩

private abbrev rawLift :=
  (rawCone a b cone chosen).lift p.native q.native (native_agrees a b p q agrees)

private abbrev nativeLift :=
  moveLift a b cone chosen arityCone earlier ops (rawLift a b cone chosen p q agrees)

private theorem native_left :
    (nativeLift a b cone chosen arityCone earlier ops p q agrees).thenMap
      (left a b cone chosen arityCone earlier ops).native = p.native := by
  let e := (rawCone a b cone chosen).lift_left p.native q.native (native_agrees a b p q agrees)
  have original := congrArg (fun (move : UniverseArrow T.native X.native) => move.old) e
  apply SignatureNativePrefixUniverseModels.Arrow.ext
    (first := (nativeLift a b cone chosen arityCone earlier ops p q agrees).thenMap (left a b cone chosen arityCone earlier ops).native)
    (next := p.native) original
  exact Map.equal_of_apply_eq fun point =>
    (congrArg (rawCone a b cone chosen).left.value.value.apply
      ((displayIso a b cone chosen arityCone earlier).backward_forward
        ((rawLift a b cone chosen p q agrees).value.value.apply point))).trans
      (congrArg (fun move : UniverseArrow T.native X.native => move.value.value.apply point) e)

private theorem native_right :
    (nativeLift a b cone chosen arityCone earlier ops p q agrees).thenMap
      (right a b cone chosen arityCone earlier ops).native = q.native := by
  let e := (rawCone a b cone chosen).lift_right p.native q.native (native_agrees a b p q agrees)
  have original := congrArg (fun (move : UniverseArrow T.native Y.native) => move.old) e
  apply SignatureNativePrefixUniverseModels.Arrow.ext
    (first := (nativeLift a b cone chosen arityCone earlier ops p q agrees).thenMap (right a b cone chosen arityCone earlier ops).native)
    (next := q.native) original
  exact Map.equal_of_apply_eq fun point =>
    (congrArg (rawCone a b cone chosen).right.value.value.apply
      ((displayIso a b cone chosen arityCone earlier).backward_forward
        ((rawLift a b cone chosen p q agrees).value.value.apply point))).trans
      (congrArg (fun move : UniverseArrow T.native Y.native => move.value.value.apply point) e)

private theorem signed_after_leg {V : Model ends}
    (raised : UniverseArrow T.native (apex a b cone chosen arityCone earlier ops).native)
    (projection : Arrow (apex a b cone chosen arityCone earlier ops) V)
    (value : Arrow T V) (over : raised.thenMap projection.native = value.native) (side : Bool) :
    ((T.includeEnd side).value.thenMap raised.value.value).thenMap projection.native.value.value =
      (((ends side).change raised.old).value.thenMap
        ((apex a b cone chosen arityCone earlier ops).includeEnd side).value).thenMap projection.native.value.value := by
  have prior : C.thenDo raised.old projection.native.old = value.native.old :=
    congrArg SignatureNativePrefixUniverseModels.Arrow.old over
  calc
    _ = (T.includeEnd side).value.thenMap value.native.value.value :=
      congrArg (fun move : UniverseArrow T.native V.native => (T.includeEnd side).value.thenMap move.value.value) over
    _ = ((ends side).change value.native.old).value.thenMap (V.includeEnd side).value :=
      value.atEnd side
    _ = (((ends side).change raised.old).value.thenMap ((ends side).change projection.native.old).value).thenMap
      (V.includeEnd side).value :=
      congrArg (fun move => move.thenMap (V.includeEnd side).value)
        ((congrArg (fun move => ((ends side).change move).value) prior.symm).trans
          ((ends side).map_comp raised.old projection.native.old))
    _ = _ := (congrArg ((ends side).change raised.old).value.thenMap (projection.atEnd side)).symm

private def lift : Arrow T (apex a b cone chosen arityCone earlier ops) where
  native := nativeLift a b cone chosen arityCone earlier ops p q agrees
  atEnd side := (totalCone a b cone chosen arityCone earlier ops).hom_ext
    (signed_after_leg a b cone chosen arityCone earlier ops _
      (left a b cone chosen arityCone earlier ops) p (native_left a b cone chosen arityCone earlier ops p q agrees) side)
    (signed_after_leg a b cone chosen arityCone earlier ops _
      (right a b cone chosen arityCone earlier ops) q (native_right a b cone chosen arityCone earlier ops p q agrees) side)

private theorem lift_unique (candidate : Arrow T (apex a b cone chosen arityCone earlier ops))
    (first : candidate.thenMap (left a b cone chosen arityCone earlier ops) = p)
    (next : candidate.thenMap (right a b cone chosen arityCone earlier ops) = q) :
    candidate = lift a b cone chosen arityCone earlier ops p q agrees := by
  apply Arrow.ext
  have raw := (rawCone a b cone chosen).unique p.native q.native (native_agrees a b p q agrees)
    (unmoveLift a b cone chosen arityCone earlier ops candidate.native) (congrArg Arrow.native first) (congrArg Arrow.native next)
  have reads : candidate.native = moveLift a b cone chosen arityCone earlier ops
      (unmoveLift a b cone chosen arityCone earlier ops candidate.native) :=
    SignatureNativePrefixUniverseModels.Arrow.ext rfl (Map.equal_of_apply_eq fun point =>
      ((displayIso a b cone chosen arityCone earlier).forward_backward (candidate.native.value.value.apply point)).symm)
  exact reads.trans (congrArg (moveLift a b cone chosen arityCone earlier ops) raw)

end Universal

/-- The repaired constrained model is an actual chosen categorical pullback,
    with the same old cone and the original whole-family projections. -/
def pullback : Pullback (D := category ends) a b where
  apex := apex a b cone chosen arityCone earlier ops
  left := left a b cone chosen arityCone earlier ops
  right := right a b cone chosen arityCone earlier ops
  square := Arrow.ext (SignatureNativePrefixUniverseModels.Arrow.ext cone.square
    (totalCone a b cone chosen arityCone earlier ops).square)
  lift p q same := lift a b cone chosen arityCone earlier ops p q same
  lift_left p q same := Arrow.ext (native_left a b cone chosen arityCone earlier ops p q same)
  lift_right p q same := Arrow.ext (native_right a b cone chosen arityCone earlier ops p q same)
  unique p q same candidate first next :=
    lift_unique a b cone chosen arityCone earlier ops p q same candidate first next

section Matching

open SignatureNativePrefixUniverseModels (matchingMap)

private abbrev rawLeft := SignatureNativePrefixUniversePullbacks.left a.native b.native cone chosen

/-- The actual new matching map is the old matching map read through
    the whole relabelling, over exactly the same matching request. -/
theorem left_matching :
    (displayIso a b cone chosen arityCone earlier).backward.thenMap (matchingMap (rawLeft a b cone chosen)) =
      matchingMap (left a b cone chosen arityCone earlier ops).native :=
  rfl

/-- No Kan equality on the whole total space is required to transfer the
    relative matching operation along the strict relabelling isomorphism. -/
def leftKan : Kan Cofibrations.original (matchingMap (left a b cone chosen arityCone earlier ops).native) := by
  let change := displayIso a b cone chosen arityCone earlier
  let corrected := matchingMap (left a b cone chosen arityCone earlier ops).native
  have reads : change.symm.over corrected = matchingMap (rawLeft a b cone chosen) :=
    Map.equal_of_apply_eq fun point => congrArg (matchingMap (rawLeft a b cone chosen)).apply (change.backward_forward point)
  exact change.symm.readKan corrected
    (reads.symm ▸ SignatureNativePrefixUniversePullbacks.leftKan a.native b.native cone chosen)

def leftUniform (marked : UniformFillers (over := matchingMap b.native) Cofibrations.original) :
    UniformFillers (over := matchingMap (left a b cone chosen arityCone earlier ops).native) Cofibrations.original :=
  let change := displayIso a b cone chosen arityCone earlier
  UniformFillers.retract (larger := matchingMap (rawLeft a b cone chosen)) {
    intoDomain := change.backward
    backDomain := change.forward
    intoBase := Map.identityMap _
    backBase := Map.identityMap _
    intoSquare _ := rfl
    backSquare point := congrArg (matchingMap (rawLeft a b cone chosen)).apply (change.backward_forward point)
    domainCancel := change.forward_backward
    baseCancel _ := rfl }
    (SignatureNativePrefixUniversePullbacks.leftUniform a.native b.native cone chosen marked)

end Matching

section TwoUniverses

open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixCodeLineModels (pairArity pairEndpoints)
open SignatureNativePrefixCodeLinePullbacks (pairPrefix pairCone pairEndpointCone)

variable (prior : Prefix B) (A : Shape prior.paths)
  {V W D : Model (pairEndpoints A)} (first : Arrow V D) (next : Arrow W D)
  (fib : (pairPrefix prior A).Fibration next.native.old)
  (supported : prior.Supported A)
  (lineKan : Kan Cofibrations.original (SignatureNativePrefixUniverseModels.matchingMap next.native))

abbrev pairArityCone : AtPullback (pairArity A) (pairCone prior A first next fib) :=
  supported first.native.old.old.old next.native.old.old.old fib.1.1

abbrev pairOperations :=
  Operations first next (pairCone prior A first next fib) lineKan
    (pairArityCone prior A first next fib supported) (pairEndpointCone prior A first next fib supported)

/-- The actual matching cone for two earlier universe declarations,
    with strict signed choices over their selected mixed pullbacks. -/
def pairPullback (operations : pairOperations prior A first next fib supported lineKan) :
    Pullback (D := category (pairEndpoints A)) first next :=
  pullback first next (pairCone prior A first next fib) lineKan
    (pairArityCone prior A first next fib supported) (pairEndpointCone prior A first next fib supported) operations

end TwoUniverses

end
end NatCubical.Glue.Sections.SignatureNativePrefixCodeLinePairPullback
