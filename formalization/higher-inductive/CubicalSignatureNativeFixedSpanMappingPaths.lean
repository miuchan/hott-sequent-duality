import CubicalSignatureNativeFixedSpanRelativeEquivalence
import SyntacticCwFHammockReversalData

namespace NatCubical.Glue.Sections.SignatureNativeFixedSpanMappingPaths

open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Model Arrow Marked)
open SignatureNativeEndpointSpanReedyFunctor (ReedySpan category joint_commutes)
open SignatureNativeEndpointSpanReedyReplacement (endpointPair endpointProjection joint joint_coordinate)
open SignatureNativeFixedCodeLineTransport (EndpointSpan SpanMove)
open SignatureNativeDependentSortDisplays (ofDisplay sigmaIso unpack pack unpack_projection pack_unpack unpack_pack)
open SignatureNativeFixedSpanRelativeEquivalence (relativeModel family read relativeLastUniform)
open SignatureNativeUniverseMappingPaths (triples first last graph graph_first graph_last firstUniform)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open GuardedCarrierReflection.Localization (MarkedFactor)
open CubicalMaps (Iso)
open SyntacticCwF.Hammock
open SignatureKaposiKovacsDisplayedExternal (liftMap)

universe u

noncomputable section

variable {A : Context.{u}} {ends : Bool → Model A} {X Y : ReedySpan ends} (f : (category ends).Hom X Y)

abbrev relative := triples (read f)
abbrev decoded := ofDisplay (endpointPair ends) (relative f)
abbrev chart := sigmaIso (endpointPair ends) (relative f)

private def originalLeg (W : ReedySpan ends)
    (leg : Arrow (relative f) (family W)) : Arrow (decoded f).total W.span.apex :=
  ⟨(chart f).backward.thenMap (leg.value.thenMap (unpack (relativeModel W))),
    fun point => congrArg Sigma.fst (leg.over ((chart f).backward.apply point))⟩

private theorem originalLeg_signed (W : ReedySpan ends) (leg : Arrow (relative f) (family W)) :
    (originalLeg f W leg).thenFamily (joint W.span) = (decoded f).projection :=
  FamilyMap.equal_of_value_eq fun point =>
    (congrArg (fun map => map.apply (leg.value.apply ((chart f).backward.apply point)))
      (unpack_projection (relativeModel W))).trans (leg.over ((chart f).backward.apply point))

private def originalLegUniform (W : ReedySpan ends) (leg : Arrow (relative f) (family W))
    (fills : UniformFillers (over := leg.value) Cofibrations.original) :
    UniformFillers (over := (originalLeg f W leg).value) Cofibrations.original :=
  UniformFillers.retract {
    intoDomain := (chart f).backward
    backDomain := (chart f).forward
    intoBase := pack (relativeModel W)
    backBase := unpack (relativeModel W)
    intoSquare point := (pack_unpack (relativeModel W) (leg.value.apply ((chart f).backward.apply point))).symm
    backSquare point := congrArg (fun value => (unpack (relativeModel W)).apply (leg.value.apply value))
      ((chart f).backward_forward point)
    domainCancel := (chart f).forward_backward
    baseCancel := unpack_pack (relativeModel W) } fills

private abbrev lowerMap := originalLeg f X (first (read f))
private abbrev upperMap := originalLeg f Y (last (read f))

def pathSpan : EndpointSpan ends where
  apex := (decoded f).total
  leg side := (lowerMap f).thenFamily (X.span.leg side)
  cover side := Marked.thenMap ⟨originalLegUniform f X (first (read f)) (firstUniform (read f))⟩ (X.span.cover side)

private def lowerRaw : SpanMove ends (pathSpan f) X.span := ⟨lowerMap f, fun _ => rfl⟩

private theorem jointRead : joint (pathSpan f) = (decoded f).projection :=
  (joint_commutes (lowerRaw f)).symm.trans (originalLeg_signed f X (first (read f)))

/-- The profile and the two sign legs of the actual relative mapping
    path make it a jointly fibrant native span over the fixed prefix. -/
def path : ReedySpan ends where
  span := pathSpan f
  kan := (congrArg FamilyMap.value (jointRead f)).symm ▸ (decoded f).kan

def lower : (category ends).Hom (path f) X := lowerRaw f

def upper : (category ends).Hom (path f) Y where
  value := upperMap f
  commutes side := (congrArg (upperMap f).thenFamily (joint_coordinate Y.span side)).symm.trans
    ((congrArg (fun map => map.thenFamily (endpointProjection side)) (originalLeg_signed f Y (last (read f)))).trans
      ((congrArg (fun map => map.thenFamily (endpointProjection side)) (jointRead f)).symm.trans
        (joint_coordinate (pathSpan f) side)))

theorem lower_marked : Marked (lower f).value :=
  ⟨originalLegUniform f X (first (read f)) (firstUniform (read f))⟩

theorem upper_marked : Marked (upper f).value :=
  ⟨originalLegUniform f Y (last (read f)) (relativeLastUniform f)⟩

private def graphMap : Arrow X.span.apex (path f).span.apex where
  value := (pack (relativeModel X)).thenMap ((graph (read f)).value.thenMap (chart f).forward)
  over point := (congrArg Sigma.fst ((graph (read f)).over ((pack (relativeModel X)).apply point))).trans
    ((joint X.span).over point)

private theorem graph_lower_value : (graphMap f).thenFamily (lower f).value = FamilyMap.identityFamily X.span.apex.family.projection := by
  apply FamilyMap.equal_of_value_eq
  intro d point
  let x := (pack (relativeModel X)).apply point
  exact (congrArg (fun item => (unpack (relativeModel X)).apply ((first (read f)).value.apply item))
    ((chart f).backward_forward ((graph (read f)).value.apply x))).trans
    ((congrArg (fun map => (unpack (relativeModel X)).apply (map.value.apply x)) (graph_first (read f))).trans
      (unpack_pack (relativeModel X) point))

private theorem graph_upper_value : (graphMap f).thenFamily (upper f).value = f.value := by
  apply FamilyMap.equal_of_value_eq
  intro d point
  let x := (pack (relativeModel X)).apply point
  exact (congrArg (fun item => (unpack (relativeModel Y)).apply ((last (read f)).value.apply item))
    ((chart f).backward_forward ((graph (read f)).value.apply x))).trans
    ((congrArg (fun map => (unpack (relativeModel Y)).apply (map.value.apply x)) (graph_last (read f))).trans
      ((congrArg (fun map => map.apply x) (SignatureNativeFixedSpanRelativeEquivalence.read_unpacked f)).trans
        (congrArg f.value.value.apply (unpack_pack (relativeModel X) point))))

def insert : (category ends).Hom X (path f) where
  value := graphMap f
  commutes side := congrArg (fun move => move.thenFamily (X.span.leg side)) (graph_lower_value f)

theorem insert_lower : (category ends).thenDo (insert f) (lower f) = (category ends).id X :=
  SpanMove.ext ends (graph_lower_value f)

theorem insert_upper : (category ends).thenDo (insert f) (upper f) = f :=
  SpanMove.ext ends (graph_upper_value f)

/-- Both original marked projections and the constant graph make the
    relative mapping path a split functional-factor candidate. -/
def factor : MarkedFactor (C := category ends) (SignatureNativeReedyEndpointSpans.marks ends) f :=
  ⟨path f, insert f, lower f, upper f, insert_lower f, insert_upper f, lower_marked f, upper_marked f⟩

section JointTarget

open SignatureNativeUniverseMappingPaths (paired leftPoint rightPoint pairOf smallPath)

private def flattenPair {P : Context.{u}} (D E : Fibrant.{u+1,u} P) :
    Map (E.reindex D.family.projection).family.total (paired D E).family.total :=
  ⟨fun point => ⟨point.1.1, ⟨point.1.2, point.2⟩⟩, fun _ _ => rfl⟩

def joined {P : Context.{u}} {R D E : Fibrant.{u+1,u} P}
    (l : Arrow R D) (r : Arrow R E) : Map R.family.total (paired D E).family.total :=
  (liftMap (E.family.reindexLift D.family.projection) l.value r.value
    (fun point => (r.over point).trans (l.over point).symm)).thenMap (flattenPair D E)

theorem joined_left {P : Context.{u}} {R D E : Fibrant.{u+1,u} P}
    (l : Arrow R D) (r : Arrow R E) : (joined l r).thenMap leftPoint = l.value := rfl

theorem joined_right {P : Context.{u}} {R D E : Fibrant.{u+1,u} P}
    (l : Arrow R D) (r : Arrow R E) : (joined l r).thenMap rightPoint = r.value :=
  Map.equal_of_apply_eq fun point =>
    (E.family.reindexLift D.family.projection).lift_value (l.value.apply point) (r.value.apply point)
      ((r.over point).trans (l.over point).symm)

theorem pair_ext {P : Context.{u}} {D E : Fibrant.{u+1,u} P}
    {d : Nat} {x y : (paired D E).family.total.At d}
    (l : leftPoint.apply x = leftPoint.apply y) (r : rightPoint.apply x = rightPoint.apply y) : x = y :=
  let iso := D.family.sigmaNested (E.reindex D.family.projection).family
  congrArg (flattenPair D E).apply ((E.family.reindexLift D.family.projection).ext
    (left := iso.value.apply x) (right := iso.value.apply y) l r)

private def readPath : Arrow (family (path f)) (relative f) where
  value := (unpack (relativeModel (path f))).thenMap (chart f).backward
  over point := (congrArg (fun map => map.value.apply ((unpack (relativeModel (path f))).apply point)) (jointRead f)).symm.trans
    point.2.property

private def pathIso : Iso (family (path f)).family.total (relative f).family.total where
  forward := (readPath f).value
  backward := (chart f).forward.thenMap (pack (relativeModel (path f)))
  backward_forward point := (congrArg (pack (relativeModel (path f))).apply
    ((chart f).forward_backward ((unpack (relativeModel (path f))).apply point))).trans (pack_unpack _ point)
  forward_backward point := (congrArg (chart f).backward.apply
    (unpack_pack (relativeModel (path f)) ((chart f).forward.apply point))).trans ((chart f).backward_forward point)

private theorem lower_read : read (lower f) = (readPath f).thenFamily (first (read f)) :=
  FamilyMap.equal_of_value_eq fun point =>
    pack_unpack (relativeModel X) ((first (read f)).value.apply ((readPath f).value.apply point))

private theorem upper_read : read (upper f) = (readPath f).thenFamily (last (read f)) :=
  FamilyMap.equal_of_value_eq fun point =>
    pack_unpack (relativeModel Y) ((last (read f)).value.apply ((readPath f).value.apply point))

private theorem join_path :
    joined (read (lower f)) (read (upper f)) = (readPath f).value.thenMap (pairOf (read f)) := by
  apply Map.equal_of_apply_eq
  intro d point
  apply pair_ext
  · exact (congrArg (fun map => map.apply point) (joined_left (read (lower f)) (read (upper f)))).trans
      (congrArg (fun map => map.value.apply point) (lower_read f))
  · exact (congrArg (fun map => map.apply point) (joined_right (read (lower f)) (read (upper f)))).trans
      (congrArg (fun map => map.value.apply point) (upper_read f))

private def pairKan : Kan Cofibrations.original (pairOf (read f)) :=
  let flatten : Map (smallPath (read f)).family.total (relative f).family.total :=
    ⟨fun point => ⟨point.1.1, ⟨point.1.2, point.2⟩⟩, fun _ _ => rfl⟩
  let iso : Iso (relative f).family.total (smallPath (read f)).family.total :=
    ⟨((paired (family X) (family Y)).family.sigmaNested (smallPath (read f)).family).value,
      flatten, fun _ => rfl, fun _ => rfl⟩
  iso.readKan (pairOf (read f)) (smallPath (read f)).kan

/-- The functional condition uses the common endpoint profile. Its
    paired input is an ambient display over that profile. -/
def Functional {R X Y : ReedySpan ends} (cover : (category ends).Hom R Y) (exit : (category ends).Hom R X) : Prop :=
  Nonempty (Kan Cofibrations.original (joined (read exit) (read cover)))

/-- Both original projections of the chosen path form an actual Kan
    map to pairs of compatible source and target cubes. -/
def functionalKan : Kan Cofibrations.original (joined (read (lower f)) (read (upper f))) := by
  let iso := pathIso f
  have read : iso.over (joined (read (lower f)) (read (upper f))) = pairOf (read f) :=
    Map.equal_of_apply_eq fun point =>
      (congrArg (fun map => map.apply (iso.backward.apply point)) (join_path f)).trans
        (congrArg (pairOf (read f)).apply (iso.forward_backward point))
  exact iso.readKan _ (read.symm ▸ pairKan f)

/-- All maps in this actual fixed-profile Reedy category admit the
    displayed relative inverses, so they can serve as weak rows. -/
def allWeak (ends : Bool → Model A) : Marking (category ends) where
  weak _ := True
  identity _ := trivial
  compose _ _ := trivial

/-- An actual centre object for the functional reversal category of
    every strict map at the fixed signed endpoints. -/
def reversal (arrow : Reversals.WeakArrow (allWeak ends)) :
    Reversals.Reversal (SignatureNativeReedyEndpointSpans.marks ends) Functional arrow :=
  ⟨path arrow.value, upper arrow.value, upper_marked arrow.value,
    lower arrow.value, ⟨functionalKan arrow.value⟩, insert arrow.value, trivial,
    insert_upper arrow.value, insert_lower arrow.value⟩

end JointTarget
end
end NatCubical.Glue.Sections.SignatureNativeFixedSpanMappingPaths
