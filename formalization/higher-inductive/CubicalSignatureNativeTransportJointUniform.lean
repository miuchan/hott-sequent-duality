import CubicalSignatureNativeJointSpanMatching
import CubicalSignatureNativeVaryingMarkedLineSpans
import CubicalSignatureNativePointedEndpointFilling

namespace NatCubical.Glue.Sections.SignatureNativeTransportJointUniform

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow)
open SignatureNativePrefixUniverseModels (matchingMap matchingTarget)
open SignatureNativeVaryingReedySpans (transport)
open SignatureNativeVaryingCodeLineSpans (totalMap totalObject endpointArrow endpointArrow_trajectory)
open SignatureNativeVaryingMarkedLineSpans (matchingChart matchingChart_request matchingChart_trajectory)
open SignatureNativeMarkedSpanReindexing (endpointPairArrow_coordinate)
open SignatureNativeEndpointSpanReedyReplacement (endpointProjection endpointPair_ext joint_coordinate)
open SignatureNativeVaryingSpanFixedComparison (readSpan)
open SignatureNativeCodeLineTransportSpans (clock clock_endpoint)
open SignatureNativeLinePathSpans (trajectory)
open SignatureNativePrefixCylinders (signed)
open SignatureNativeJointSpanMatching (project change Target)
open SignatureNativePointedEndpointFilling (relativeEndsUniform)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths endpoint applyPaths)
open BrownMappingPathFibration (relativeEnds relativeEndsMap RelativeEnds)
open BrownDenominators (UniformFillers)
open CubicalMaps (Iso)

universe u
noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} {ends : Bool → Endpoint S}
  {X Y : Model ends} (f : Arrow X Y)

private abbrev move := (transport ends).map f
private abbrev TX := (transport ends).obj X
private abbrev TY := (transport ends).obj Y
private abbrev ArityTarget := matchingTarget (totalMap f)
private abbrev n := SignatureNativeJointSpanMatching.matching (move f)
private abbrev orig := matchingMap f.native
private abbrev path (V : Model ends) := trajectory (clock (S.space V.old)) V.native.family

/-- Forget the endpoint values while retaining the original arity
    coordinate of the source lift. -/
def forgetProfile : Map (Target (move f)) (ArityTarget f) where
  apply x := ⟨(x.val.1, x.val.2.1),
    ((change (move f)).over x.val.2).symm.trans
      ((congrArg Sigma.fst x.property).trans ((project (TY (Y := Y))).over x.val.1))⟩
  natural _ _ := Subtype.ext rfl

private theorem forget_match :
    (n f).thenMap (forgetProfile f) = matchingMap (totalMap f) :=
  Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext rfl ((project (TX (X := X))).over point))

private abbrev requestedPath :=
  (forgetProfile f).thenMap (SignatureNativeVaryingMarkedLineSpans.request f)

private abbrev sourceEnd (side : Bool) :=
  (endpointProjection (ends := fun i => (ends i).family X.old) side).value

private abbrev targetEnd (side : Bool) :=
  (endpointProjection (ends := fun i => (ends i).family Y.old) side).value

private theorem joint_coord (Z : Model ends) (side : Bool) :
    (project ((transport ends).obj Z)).value.thenMap
      (endpointProjection (ends := fun i => (ends i).family Z.old) side).value =
      (endpointArrow Z side).value.value :=
  congrArg FamilyMap.value (joint_coordinate (readSpan ends ((transport ends).obj Z).span) side)

private abbrev prescribed (side : Bool) := (sourceEnd (ends := ends) (X := X) side).thenMap (X.includeEnd side).value

private theorem target_face (side : Bool) {d : Nat} (x : (Target (move f)).At d) :
    f.native.value.value.apply ((prescribed (X := X) side).apply x.val.2) =
      (endpoint Y.native.total side).apply ((path Y).apply x.val.1) := by
  let endX := (sourceEnd (ends := ends) (X := X) side).apply x.val.2
  let changed := ((ends side).change f.native.old).value
  have target : changed.apply endX = (endpointArrow Y side).value.value.apply x.val.1 :=
    (endpointPairArrow_coordinate ends f.native.old side x.val.2).symm.trans
      ((congrArg (targetEnd (ends := ends) (Y := Y) side).apply x.property).trans
        (congrArg (fun m => m.apply x.val.1) (joint_coord Y side)))
  exact (congrArg (fun m => m.apply endX) (f.atEnd side)).trans
    ((congrArg (Y.includeEnd side).value.apply target).trans (endpointArrow_trajectory Y side x.val.1))

private theorem source_face (side : Bool) {d : Nat} (x : (Target (move f)).At d) :
    ((prescribed (X := X) side).apply x.val.2).1 =
      (((SignatureNativePrefixCylinders.cylinder S).space X.old).restrict ((clock (S.space X.old)).line x.val.2.1) (CubeSub.close side)) := by
  let q := (sourceEnd (ends := ends) (X := X) side).apply x.val.2
  exact ((X.includeEnd side).over q).trans
    ((congrArg ((signed S side).map X.old).apply
      ((endpointProjection (ends := fun i => (ends i).family X.old) side).over x.val.2)).trans
        (congrArg (fun m => m.apply x.val.2.1) (clock_endpoint (S.space X.old) side)).symm)

/-- The original full target clock and both prescribed source signed
    values form one genuine original-face relative-ends request. -/
def request : Map (Target (move f)) (relativeEnds (orig f)) where
  apply x := ⟨(requestedPath f).apply x, fun i => (prescribed (X := X) i).apply x.val.2,
    fun side => Subtype.ext (Prod.ext (target_face f side x) (source_face f side x))⟩
  natural x sub := RelativeEnds.ext (orig f) ((requestedPath f).natural x sub)
    (funext fun side => (prescribed (X := X) side).natural x.val.2 sub)

private abbrev Both := relativeEndsMap (orig f)
private abbrev Lifted := (Both f).pullback (request f)
private abbrev oldChart := matchingChart f

private theorem lift_request {d : Nat} (x : (totalObject X).total.At d) :
    (Both f).apply ((path X).apply x) = (request f).apply ((n f).apply x) := by
  apply RelativeEnds.ext
  · exact ((oldChart f).forward.apply x).property.trans
      ((congrArg (SignatureNativeVaryingMarkedLineSpans.request f).apply
        (congrArg (fun m => m.apply x) (forget_match f))) |>.symm)
  · funext side
    exact (endpointArrow_trajectory X side x).symm.trans
      (congrArg (X.includeEnd side).value.apply
        (congrArg (fun m => m.apply x) (joint_coord X side)).symm)

private def pack : Map (totalObject X).total (Lifted f) where
  apply x := ⟨((n f).apply x, (path X).apply x), lift_request f x⟩
  natural x sub := Subtype.ext (Prod.ext ((n f).natural x sub) ((path X).natural x sub))

private def forgetSigns : Map (Lifted f)
    ((applyPaths (orig f)).pullback (SignatureNativeVaryingMarkedLineSpans.request f)) where
  apply x := ⟨((forgetProfile f).apply x.val.1, x.val.2), congrArg RelativeEnds.named x.property⟩
  natural x sub := Subtype.ext (Prod.ext ((forgetProfile f).natural x.val.1 sub) rfl)

private abbrev unpack := (forgetSigns f).thenMap (oldChart f).backward

private theorem read_matching {d : Nat} (x : (Lifted f).At d) :
    (matchingMap (totalMap f)).apply ((unpack f).apply x) = (forgetProfile f).apply x.val.1 :=
  (congrArg (fun m => m.apply ((unpack f).apply x)) (matchingChart_request f)).symm.trans
    (congrArg (fun m => m.val.1) ((oldChart f).forward_backward ((forgetSigns f).apply x)))

private theorem read_trajectory {d : Nat} (x : (Lifted f).At d) :
    (path X).apply ((unpack f).apply x) = x.val.2 :=
  (congrArg (fun m => m.apply ((unpack f).apply x)) (matchingChart_trajectory f)).symm.trans
    (congrArg (fun m => m.val.2) ((oldChart f).forward_backward ((forgetSigns f).apply x)))

private theorem read_pair {d : Nat} (x : (Lifted f).At d) :
    (project (TX (X := X))).value.apply ((unpack f).apply x) = x.val.1.val.2 := by
  have reads (side : Bool) :
      (sourceEnd (ends := ends) (X := X) side).apply ((project (TX (X := X))).value.apply ((unpack f).apply x)) =
        (sourceEnd (ends := ends) (X := X) side).apply x.val.1.val.2 := by
    apply (X.includeEnd_lift side).ext
    · let pr := endpointProjection (ends := fun i => (ends i).family X.old) side
      exact (pr.over ((project (TX (X := X))).value.apply ((unpack f).apply x))).trans
        (((project (TX (X := X))).over ((unpack f).apply x)).trans
          ((congrArg (fun v => v.val.2) (read_matching f x)).trans (pr.over x.val.1.val.2).symm))
    · exact (congrArg (X.includeEnd side).value.apply (congrArg (fun m => m.apply ((unpack f).apply x))
        (joint_coord X side))).trans
        ((endpointArrow_trajectory X side ((unpack f).apply x)).trans
          ((congrArg (endpoint X.native.total side).apply (read_trajectory f x)).trans
            (congrArg (fun values => values.point side) x.property)))
  exact endpointPair_ext (reads false) (reads true)

private theorem read_joint {d : Nat} (x : (Lifted f).At d) : (n f).apply ((unpack f).apply x) = x.val.1 :=
  Subtype.ext (Prod.ext (congrArg (fun v => v.val.1) (read_matching f x)) (read_pair f x))

/-- The full transport matching map with prescribed signed endpoints
    is the actual pullback of the two-ended lifting map, retaining the
    earlier parameter and both names in every degree. -/
def chart : Iso (totalObject X).total (Lifted f) where
  forward := pack f
  backward := unpack f
  backward_forward x := by
    have reads : (forgetSigns f).apply ((pack f).apply x) = (oldChart f).forward.apply x :=
      Subtype.ext (Prod.ext ((congrArg (fun m => m.apply x) (forget_match f)).trans
        (congrArg (fun m => m.apply x) (matchingChart_request f)).symm)
        (congrArg (fun m => m.apply x) (matchingChart_trajectory f)).symm)
    exact (congrArg (oldChart f).backward.apply reads).trans ((oldChart f).backward_forward x)
  forward_backward x := Subtype.ext (Prod.ext (read_joint f x) (read_trajectory f x))

/-- An original marked line arrow lifts each full transported clock
    with its two source endpoint values prescribed. -/
def jointUniform (fills : UniformFillers (over := orig f) Cofibrations.original) :
    UniformFillers (over := n f) Cofibrations.original :=
  UniformFillers.retract (larger := (Both f).pullbackProjection (request f)) {
    intoDomain := (chart f).forward
    backDomain := (chart f).backward
    intoBase := Map.identityMap _
    backBase := Map.identityMap _
    intoSquare _ := rfl
    backSquare := read_joint f
    domainCancel := (chart f).backward_forward
    baseCancel _ := rfl } ((relativeEndsUniform (orig f) fills).pullback (request f))

theorem marked (mark : SignatureNativeMixedCodeLineExtension.Marked P ends f) :
    SignatureNativeJointSpanMatching.JointMarked (move f) :=
  ⟨SignatureNativeVaryingSignedSpanCategory.transport_marked ends f mark,
    ⟨jointUniform f (Classical.choice mark.2)⟩⟩

end
end NatCubical.Glue.Sections.SignatureNativeTransportJointUniform
