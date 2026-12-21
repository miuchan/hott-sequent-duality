import CubicalSignatureNativeVaryingReedySpans
import CubicalSignatureNativeCodeLinePairedMatching
import CubicalSignatureNativeCodeLineMatchingReindex
import CubicalSignatureNativePrefixMarkCancellation
import CubicalSignatureAdaptiveRoofNerves

namespace NatCubical.Glue.Sections.SignatureNativeMarkedSpanReindexing

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixUniverseModels (Model Arrow matchingTarget matchingMap)
open SignatureNativePrefixUniverseVerticalMaps (hold write write_marked)
open SignatureNativeVaryingReedySpans (JointSpan)
open SignatureNativeVaryingSignedSpanCategory (Span Move Marked)
open SignatureNativeVaryingSpanFixedComparison (readSpan)
open SignatureNativeEndpointSpanReedyReplacement (endpointProjection endpointPair joint joint_coordinate endpointPair_ext)
open SignatureNativePrefixUniversePullbacks (model left right leftUniform square presheafTotal)
open SignatureNativePrefixShapePullbacks (AtPullback)
open SignatureNativeGuardedCellModelsPullbacks (TotalPullback)
open SignatureNativePrefixMarkCancellation (matching)
open SignatureNativePrefixUniverseMatchingComposition (composeUniform)
open SignatureNativeCodeLinePairedMatching (pairUniform)
open SignatureNativeCodeLineMatchingReindex (reindexArrow reads)
open SignatureNativePrefixSigmaEndpoints (pairMap pairMap_first)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Pullback)
open CubicalMaps (Iso)
open BrownDenominators (UniformFillers)
open BrownMappingPathFibration (pullbackKan)

universe u

noncomputable section

private def pairChart {A : Context.{u}} (ends : Bool → Fibrant.{u+1,u} A) :
    Iso (endpointPair ends).family.total
      ((ends true).family.projection.pullback (ends false).family.projection) where
  forward := ⟨fun point => ⟨((endpointProjection false).value.apply point, (endpointProjection true).value.apply point), rfl⟩,
    fun point sub => Subtype.ext (Prod.ext ((endpointProjection false).value.natural point sub)
      ((endpointProjection true).value.natural point sub))⟩
  backward := ⟨fun point => ⟨point.val.1.1,
    ⟨point.val.1.2, cast (congrArg (ends true).family.fibre point.property) point.val.2.2⟩⟩,
    fun point sub => by
      rcases point with ⟨⟨⟨a, x⟩, ⟨b, y⟩⟩, same⟩
      change b = a at same
      cases same
      rfl⟩
  backward_forward point := by rcases point with ⟨p, x, y⟩; rfl
  forward_backward point := by
    rcases point with ⟨⟨⟨a, x⟩, ⟨b, y⟩⟩, same⟩
    change b = a at same
    cases same
    rfl

/-- Read the two signed values over their common arity as a literal
    presheaf pullback, with both original coordinate maps. -/
abbrev endpointPairChart {A : Context.{u}} (ends : Bool → Fibrant.{u+1,u} A) := pairChart ends

private def swapIso {D E K : Context.{u}} (a : Map D K) (b : Map E K) :
    Iso (a.pullback b) (b.pullback a) where
  forward := ⟨fun p => ⟨(p.val.2, p.val.1), p.property.symm⟩, fun _ _ => rfl⟩
  backward := ⟨fun p => ⟨(p.val.2, p.val.1), p.property.symm⟩, fun _ _ => rfl⟩
  backward_forward _ := rfl
  forward_backward _ := rfl

private def pairKan {A : Context.{u}} (ends : Bool → Fibrant.{u+1,u} A) (side : Bool) :
    Kan Cofibrations.original (endpointProjection (ends := ends) side).value := by
  let e := pairChart ends
  cases side with
  | false =>
    exact e.readKan _ (pullbackKan (ends true).family.projection (ends false).family.projection (ends true).kan)
  | true =>
    let swap := swapIso (ends true).family.projection (ends false).family.projection
    have computes : swap.over (e.over (endpointProjection (ends := ends) true).value) =
        (ends false).family.projection.pullbackProjection (ends true).family.projection :=
      Map.equal_of_apply_eq fun point =>
        congrArg (fun data => data.val.2) (e.forward_backward (swap.backward.apply point))
    exact e.readKan _ (swap.readKan _
      (computes.symm ▸ pullbackKan (ends false).family.projection (ends true).family.projection (ends false).kan))

def endpointProjectionKan {A : Context.{u}} (ends : Bool → Fibrant.{u+1,u} A) (side : Bool) :
    Kan Cofibrations.original (endpointProjection (ends := ends) side).value :=
  pairKan ends side

section VerticalKan

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} {X : P.models.Obj}
  {D E : Model S} (v : Arrow D E) (domain : D.old = X) (target : E.old = X)
  (identity : HEq v.old (P.models.id X))

private def straightChart {D' E' : Fibrant.{u+1,u} (S.space X)}
    (v : Arrow (hold X D') (hold X E')) (overId : v.old = P.models.id X) :
    Iso (matchingTarget v) E'.family.total where
  forward := ⟨fun point => point.val.1, fun _ _ => rfl⟩
  backward := ⟨fun point => ⟨(point, point.1),
    (congrArg (fun m => (S.change m).apply point.1) overId).trans (congrArg (fun map => map.apply point.1) (S.change_id X))⟩,
    fun _ _ => Subtype.ext rfl⟩
  backward_forward point := Subtype.ext (Prod.ext rfl
    (point.property.symm.trans ((congrArg (fun m => (S.change m).apply point.val.2) overId).trans
      (congrArg (fun map => map.apply point.val.2) (S.change_id X)))))
  forward_backward _ := rfl

private def verticalChart : Iso (matchingTarget v) E.total := by
  cases D with
  | mk old family =>
    cases E with
    | mk next chosen =>
      dsimp at domain target
      subst old
      subst next
      exact straightChart v (eq_of_heq identity)

private def isoKan {A D : Context.{u}} (iso : Iso A D) : Kan Cofibrations.original iso.forward :=
  (UniformFillers.retract (larger := Map.identityMap D) {
    intoDomain := iso.forward
    backDomain := iso.backward
    intoBase := Map.identityMap _
    backBase := Map.identityMap _
    intoSquare _ := rfl
    backSquare := iso.forward_backward
    domainCancel := iso.backward_forward
    baseCancel _ := rfl } (UniformFillers.identity D Cofibrations.original)).kan

/-- With earlier identity, the absolute and relative Kan tests are the
    same up to the actual matching-target chart. -/
def verticalKan (chosen : Kan Cofibrations.original v.value.value) :
    Kan Cofibrations.original (matchingMap v) := by
  let e := verticalChart v domain target identity
  have same : v.value.value.thenMap e.backward = matchingMap v := by
    cases D with
    | mk old family =>
      cases E with
      | mk next chosen =>
        dsimp at domain target
        subst old
        subst next
        apply Map.equal_of_apply_eq
        intro d point
        apply Subtype.ext
        change (v.value.value.apply point, (v.value.value.apply point).1) = (v.value.value.apply point, point.1)
        exact Prod.ext rfl ((v.value.over point).trans
          ((congrArg (fun m => (S.change m).apply point.1) (eq_of_heq identity)).trans
            (congrArg (fun map => map.apply point.1) (S.change_id X))))
  exact (congrArg (Kan Cofibrations.original) same).mp (DependentSum.composedKan (isoKan e.symm) chosen)

def matchingKanOfVertical (chosen : Kan Cofibrations.original v.value.value) :
    Kan Cofibrations.original (matchingMap v) :=
  verticalKan v domain target identity chosen

end VerticalKan

section Pair

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} (ends : Bool → Endpoint S)
  {X Y : P.models.Obj} (f : P.models.Hom X Y)

private abbrev atOld (X : P.models.Obj) (side : Bool) := (ends side).family X

private abbrev first := (ends false).change f
private abbrev next := (ends true).change f
private abbrev before := (atOld ends X false).family.projection
private abbrev after := (atOld ends Y false).family.projection

private theorem pairSquare :
    (before ends).thenMap (S.change f) = (first ends f).value.thenMap (after ends) :=
  Map.equal_of_apply_eq fun point => ((first ends f).over point).symm

private def pairArrow :
    Arrow (hold X (endpointPair (atOld ends X))) (hold Y (endpointPair (atOld ends Y))) :=
  ⟨f, pairMap (first ends f)
    (reindexArrow (next ends f) (before ends) (after ends) (first ends f).value (pairSquare ends f))⟩

private theorem pair_reads (side : Bool) {d : Nat} (point : (endpointPair (atOld ends X)).family.total.At d) :
    (endpointProjection (ends := atOld ends Y) side).value.apply ((pairArrow ends f).value.value.apply point) =
      ((ends side).change f).value.apply ((endpointProjection (ends := atOld ends X) side).value.apply point) := by
  cases side with
  | false =>
    exact congrArg (fun map => map.apply point)
      (pairMap_first (body := (atOld ends Y true).reindex (after ends)) (first ends f)
        (reindexArrow (next ends f) (before ends) (after ends) (first ends f).value (pairSquare ends f)))
  | true =>
    exact reads (next ends f) (before ends) (after ends) (first ends f).value (pairSquare ends f) _

private def pairUniform (fill : ∀ side, UniformFillers
    (over := matchingMap (SignatureNativePrefixCodeLineEndpointPaths.interpretedArrow (ends side) f)) Cofibrations.original) :
    UniformFillers (over := matchingMap (pairArrow ends f)) Cofibrations.original :=
  SignatureNativeCodeLinePairedMatching.pairUniform (fun side => (ends side).change f) (pairArrow ends f).value
    (fun side {d} point => by
      cases side
      · exact pair_reads ends f false point
      · exact pair_reads ends f true point) fill

end Pair

section Change

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} {ends : Bool → Endpoint S}
  {X : P.models.Obj} (Y : JointSpan ends) (f : P.models.Hom X Y.span.middle.old)

private abbrev raw (Y : JointSpan ends) := readSpan ends Y.span
private abbrev down (Y : JointSpan ends) := write Y.span.middle.old (joint (raw Y))
private abbrev across := pairArrow ends f

private def oldCone : Pullback (D := P.models) (P.models.id Y.span.middle.old) f where
  apex := X
  left := f
  right := P.models.id X
  square := (P.models.then_id f).trans (P.models.id_then f).symm
  lift _ q _ := q
  lift_left p _ agrees := agrees.symm.trans (P.models.then_id p)
  lift_right _ _ _ := P.models.then_id _
  unique _ _ _ candidate _ reads := (P.models.then_id candidate).symm.trans reads

private def arityCone : AtPullback S (oldCone Y f) where
  square := congrArg S.change (oldCone Y f).square |>.trans (S.change_comp _ _) |>
    fun equal => (S.change_comp _ _).symm.trans equal
  unpack := (S.change f).pullbackForget (S.change (P.models.id Y.span.middle.old))
  unpack_left := Map.equal_of_apply_eq fun point => point.property.trans
    (congrArg (fun map => map.apply point.val.1) (S.change_id Y.span.middle.old))
  unpack_right := Map.equal_of_apply_eq fun point =>
    congrArg (fun map => map.apply point.val.2) (S.change_id X)
  unpack_pair point :=
    congrArg (fun map => map.apply point) (S.change_id X)

variable
  (relative : ∀ side, UniformFillers
    (over := matchingMap (SignatureNativePrefixCodeLineEndpointPaths.interpretedArrow (ends side) f)) Cofibrations.original)

private abbrev acrossKan := (pairUniform ends f relative).kan

private abbrev carrier := model (down Y) (across Y f) (oldCone Y f) (acrossKan Y f relative)
private abbrev toOldSpan := left (down Y) (across Y f) (oldCone Y f) (acrossKan Y f relative)
private abbrev toNewPair := right (down Y) (across Y f) (oldCone Y f) (acrossKan Y f relative)

private abbrev totalCone := presheafTotal (down Y) (across Y f) (oldCone Y f) (acrossKan Y f relative) (arityCone Y f)

private def reverseChart : Iso (carrier Y f relative).total
    ((down Y).value.value.pullback (across Y f).value.value) where
  forward := TotalPullback.pair (toNewPair Y f relative).value.value (toOldSpan Y f relative).value.value (totalCone Y f relative).square.symm
  backward := (swapIso (down Y).value.value (across Y f).value.value).forward.thenMap (totalCone Y f relative).unpack
  backward_forward := (totalCone Y f relative).unpack_pair
  forward_backward point := by
    apply Subtype.ext
    let permuted := (swapIso (down Y).value.value (across Y f).value.value).forward.apply point
    exact Prod.ext
      (congrArg (fun map => map.apply permuted) (totalCone Y f relative).unpack_right)
      (congrArg (fun map => map.apply permuted) (totalCone Y f relative).unpack_left)

private def jointKan : Kan Cofibrations.original (toNewPair Y f relative).value.value := by
  let chart := reverseChart Y f relative
  have reads : chart.over (toNewPair Y f relative).value.value =
      (down Y).value.value.pullbackProjection (across Y f).value.value :=
    Map.equal_of_apply_eq fun point => congrArg (fun data => data.val.1) (chart.forward_backward point)
  exact chart.readKan _ (reads.symm ▸ pullbackKan (down Y).value.value (across Y f).value.value Y.kan)

private abbrev newLeg (side : Bool) :=
  (toNewPair Y f relative).thenMap (write X (endpointProjection (ends := atOld ends X) side))

private theorem newLeg_old (side : Bool) : (newLeg Y f relative side).old = P.models.id X :=
  P.models.id_then _

private def legKan (side : Bool) : Kan Cofibrations.original (matchingMap (newLeg Y f relative side)) :=
  verticalKan (newLeg Y f relative side) rfl rfl (heq_of_eq (newLeg_old Y f relative side))
    (DependentSum.composedKan (pairKan (atOld ends X) side) (jointKan Y f relative))

private theorem endpoint_square (side : Bool) :
    (toOldSpan Y f relative).thenMap (Y.span.leg side) =
      (newLeg Y f relative side).thenMap (SignatureNativePrefixCodeLineEndpointPaths.interpretedArrow (ends side) f) := by
  have middle := square (down Y) (across Y f) (oldCone Y f) (acrossKan Y f relative)
  apply SignatureNativePrefixUniverseModels.Arrow.ext
  · exact ((congrArg (P.models.thenDo f) (Y.span.overId side)).trans (P.models.then_id f)).trans
      (((congrArg (fun old => P.models.thenDo old f) (newLeg_old Y f relative side)).trans (P.models.id_then f)).symm)
  · apply Map.equal_of_apply_eq
    intro d point
    have same := congrArg (fun move => (Arrow.value move).value.apply point) middle
    have projection := congrArg (fun arrow => arrow.value.apply ((toOldSpan Y f relative).value.value.apply point))
      (joint_coordinate (raw Y) side)
    exact projection.symm.trans
      ((congrArg (endpointProjection (ends := atOld ends Y.span.middle.old) side).value.apply same).trans
        (pair_reads ends f side ((toNewPair Y f relative).value.value.apply point)))

private abbrev oldSpan_uniform := leftUniform (down Y) (across Y f) (oldCone Y f) (acrossKan Y f relative)
  (pairUniform ends f relative)

private theorem newLeg_marked (side : Bool) : (P.adjoinUniverse S).Marked (newLeg Y f relative side) := by
  let target := SignatureNativePrefixCodeLineEndpointPaths.interpretedArrow (ends side) f
  have before : UniformFillers (over := matchingMap ((newLeg Y f relative side).thenMap target)) Cofibrations.original :=
    (endpoint_square Y f relative side) ▸
      composeUniform (toOldSpan Y f relative) (Y.span.leg side)
        (oldSpan_uniform Y f relative) (Classical.choice (Y.span.legMarked side).2)
  exact ⟨(newLeg_old Y f relative side).symm ▸ P.identityMarked X,
    ⟨matching (newLeg Y f relative side) target before (relative side) (legKan Y f relative side)⟩⟩

private def span : Span ends where
  middle := carrier Y f relative
  leg := newLeg Y f relative
  overId := newLeg_old Y f relative
  legMarked := newLeg_marked Y f relative

/-- Pull back the previous middle together with BOTH original new
    endpoint names. The endpoint maps need only their actual relative
    uniform operations, without a Cartesian lift or an earlier mark. -/
def relativeObject : JointSpan ends where
  span := span Y f relative
  kan := by
    have comparison : (joint (readSpan ends (span Y f relative))).value = (toNewPair Y f relative).value.value := by
      apply Map.equal_of_apply_eq
      intro d point
      apply endpointPair_ext
      · exact congrArg (fun map => map.value.apply point) (joint_coordinate (readSpan ends (span Y f relative)) false)
      · exact congrArg (fun map => map.value.apply point) (joint_coordinate (readSpan ends (span Y f relative)) true)
    exact comparison.symm ▸ jointKan Y f relative

/-- The comparison with the original receiving span is the untouched
    previous apex map, with both exact signed triangles. -/
def relativeProject : (SignatureNativeVaryingReedySpans.category ends).Hom (relativeObject Y f relative) Y where
  middle := toOldSpan Y f relative
  signed := endpoint_square Y f relative

def object (_priorMark : P.Marked f) : JointSpan ends :=
  relativeObject Y f relative

variable (priorMark : P.Marked f)

def project : (SignatureNativeVaryingReedySpans.category ends).Hom (object Y f relative priorMark) Y :=
  relativeProject Y f relative

theorem project_marked : Marked ends (project Y f relative priorMark) :=
  ⟨priorMark, ⟨oldSpan_uniform Y f relative⟩⟩

section Factor

private abbrev models := SignatureNativeVaryingReedySpans.category ends

variable {Z : JointSpan ends} (g : (models (ends := ends)).Hom Z Y)
  (k : P.models.Hom Z.span.middle.old X) (factors : g.middle.old = P.models.thenDo k f)

private abbrev pairOfSource := (down Z).thenMap (pairArrow ends k)

private theorem joint_natural :
    g.middle.thenMap (down Y) = (down Z).thenMap (pairArrow ends g.middle.old) := by
  refine Arrow.ext ((P.models.then_id g.middle.old).trans (P.models.id_then g.middle.old).symm) ?_
  apply Map.equal_of_apply_eq
  intro d point
  have observes (side : Bool) :
      (endpointProjection (ends := atOld ends Y.span.middle.old) side).value.apply
        ((down Y).value.value.apply (g.middle.value.value.apply point)) =
      (endpointProjection (ends := atOld ends Y.span.middle.old) side).value.apply
        ((pairArrow ends g.middle.old).value.value.apply ((down Z).value.value.apply point)) :=
    (congrArg (fun arrow => arrow.value.apply (g.middle.value.value.apply point))
      (joint_coordinate (raw Y) side)).trans
      ((congrArg (fun arrow => (Arrow.value arrow).value.apply point) (g.signed side)).trans
        (((pair_reads ends g.middle.old side ((down Z).value.value.apply point)).trans
          (congrArg ((ends side).change g.middle.old).value.apply
            (congrArg (fun arrow => arrow.value.apply point) (joint_coordinate (raw Z) side)))).symm))
  exact endpointPair_ext (observes false) (observes true)

theorem joint_map_read :
    g.middle.value.value.thenMap (joint (readSpan ends Y.span)).value =
      (joint (readSpan ends Z.span)).value.thenMap (pairArrow ends g.middle.old).value.value :=
  congrArg (fun arrow => (Arrow.value arrow).value) (joint_natural Y g)

private theorem pairArrow_comp {A C D : P.models.Obj} (first : P.models.Hom A C) (next : P.models.Hom C D) :
    pairArrow ends (P.models.thenDo first next) = (pairArrow ends first).thenMap (pairArrow ends next) := by
  refine Arrow.ext rfl (Map.equal_of_apply_eq fun point => ?_)
  have observes (side : Bool) :
      (endpointProjection (ends := atOld ends D) side).value.apply
        ((pairArrow ends (P.models.thenDo first next)).value.value.apply point) =
      (endpointProjection (ends := atOld ends D) side).value.apply
        ((pairArrow ends next).value.value.apply ((pairArrow ends first).value.value.apply point)) :=
    (pair_reads ends (P.models.thenDo first next) side point).trans
      ((congrArg (fun map => map.apply ((endpointProjection side).value.apply point)) ((ends side).map_comp first next)).trans
        (((pair_reads ends next side _).trans
          (congrArg ((ends side).change next).value.apply (pair_reads ends first side point))).symm))
  exact endpointPair_ext (observes false) (observes true)

include factors in
private theorem pull_fit : g.middle.thenMap (down Y) = (pairOfSource (Z := Z) k).thenMap (across Y f) :=
  (joint_natural Y g).trans
    ((congrArg (fun old => (down Z).thenMap (pairArrow ends old)) factors).trans
      ((congrArg (down Z).thenMap (pairArrow_comp k f)).trans
        (((SignatureNativePrefixUniverseModels.category S).assoc (down Z) (pairArrow ends k) (pairArrow ends f)).symm)))

private abbrev pull :=
  SignatureNativePrefixUniversePullbacks.chosenPullback (down Y) (across Y f) (oldCone Y f) (acrossKan Y f relative)

private def factorMiddle : Arrow Z.span.middle (carrier Y f relative) :=
  (pull Y f relative).lift g.middle (pairOfSource k) (pull_fit Y f g k factors)

private theorem factorMiddle_earlier : (factorMiddle Y f relative g k factors).old = k :=
  P.models.id_then k

private theorem factorSide (side : Bool) :
    (factorMiddle Y f relative g k factors).thenMap (newLeg Y f relative side) =
      (Z.span.leg side).thenMap (SignatureNativePrefixCodeLineEndpointPaths.interpretedArrow (ends side)
        (factorMiddle Y f relative g k factors).old) := by
  let route := factorMiddle Y f relative g k factors
  refine Arrow.ext ?_ (Map.equal_of_apply_eq fun point => ?_)
  · exact ((congrArg (P.models.thenDo route.old) (newLeg_old Y f relative side)).trans (P.models.then_id _)).trans
      ((congrArg (fun old => P.models.thenDo old route.old) (Z.span.overId side)).trans (P.models.id_then _)).symm
  · have readPair := congrArg (fun arrow => (Arrow.value arrow).value.apply point)
      ((pull Y f relative).lift_right g.middle (pairOfSource k) (pull_fit Y f g k factors))
    exact (congrArg (endpointProjection (ends := atOld ends X) side).value.apply readPair).trans
      ((pair_reads ends k side ((down Z).value.value.apply point)).trans
        ((congrArg ((ends side).change k).value.apply
          (congrArg (fun arrow => arrow.value.apply point) (joint_coordinate (raw Z) side))).trans
            (congrArg (fun old => ((ends side).change old).value.apply ((Z.span.leg side).value.value.apply point))
              (factorMiddle_earlier Y f relative g k factors).symm)))

/-- Any actual span route whose earlier arrow factors through the
    supplied change lifts uniquely through the mixed endpoint-pair pullback.
    The lifted signed squares are the original ones in the fibres. -/
def relativeFactor : (models (ends := ends)).Hom Z (relativeObject Y f relative) where
  middle := factorMiddle Y f relative g k factors
  signed := factorSide Y f relative g k factors

def factor : (models (ends := ends)).Hom Z (object Y f relative priorMark) :=
  relativeFactor Y f relative g k factors

theorem relativeFactor_earlier : (relativeFactor Y f relative g k factors).middle.old = k :=
  factorMiddle_earlier Y f relative g k factors

theorem relativeFactor_reads :
    (models (ends := ends)).thenDo (relativeFactor Y f relative g k factors) (relativeProject Y f relative) = g :=
  Move.ext ends ((pull Y f relative).lift_left g.middle (pairOfSource k) (pull_fit Y f g k factors))

theorem factor_earlier : (factor Y f relative priorMark g k factors).middle.old = k :=
  relativeFactor_earlier Y f relative g k factors

theorem factor_reads :
    (models (ends := ends)).thenDo (factor Y f relative priorMark g k factors) (project Y f relative priorMark) = g :=
  relativeFactor_reads Y f relative g k factors

private theorem factorPair (candidate : (models (ends := ends)).Hom Z (relativeObject Y f relative))
    (same : candidate.middle.old = k) :
    candidate.middle.thenMap (toNewPair Y f relative) = pairOfSource k := by
  refine Arrow.ext ((congrArg (fun old => P.models.thenDo old (P.models.id X)) same).trans
    ((P.models.then_id k).trans (P.models.id_then k).symm)) ?_
  apply Map.equal_of_apply_eq
  intro d point
  have observes (side : Bool) :
      (endpointProjection (ends := atOld ends X) side).value.apply
        ((toNewPair Y f relative).value.value.apply (candidate.middle.value.value.apply point)) =
      (endpointProjection (ends := atOld ends X) side).value.apply
        ((pairArrow ends k).value.value.apply ((down Z).value.value.apply point)) :=
    (congrArg (fun arrow => (Arrow.value arrow).value.apply point) (candidate.signed side)).trans
      ((congrArg (fun old => ((ends side).change old).value.apply ((Z.span.leg side).value.value.apply point)) same).trans
        (((pair_reads ends k side ((down Z).value.value.apply point)).trans
          (congrArg ((ends side).change k).value.apply
            (congrArg (fun arrow => arrow.value.apply point) (joint_coordinate (raw Z) side)))).symm))
  exact endpointPair_ext (observes false) (observes true)

theorem relativeFactor_unique (candidate : (models (ends := ends)).Hom Z (relativeObject Y f relative))
    (same : candidate.middle.old = k)
    (reads : (models (ends := ends)).thenDo candidate (relativeProject Y f relative) = g) :
    candidate = relativeFactor Y f relative g k factors :=
  Move.ext ends ((pull Y f relative).unique g.middle (pairOfSource k) (pull_fit Y f g k factors)
    candidate.middle (congrArg Move.middle reads) (factorPair Y f relative k candidate same))

theorem factor_unique (candidate : (models (ends := ends)).Hom Z (object Y f relative priorMark))
    (same : candidate.middle.old = k)
    (reads : (models (ends := ends)).thenDo candidate (project Y f relative priorMark) = g) :
    candidate = factor Y f relative priorMark g k factors :=
  relativeFactor_unique Y f relative g k factors candidate same reads

/-- If the exact mixed factor has the original chosen matching Kan
    operation, cancellation of the actual marked previous leg makes
    the chosen factor itself originally marked. -/
theorem factor_marked (mark : Marked ends g) (earlier : P.Marked k)
    (chosen : Kan Cofibrations.original (matchingMap (factor Y f relative priorMark g k factors).middle)) :
    Marked ends (factor Y f relative priorMark g k factors) := by
  let result := factor Y f relative priorMark g k factors
  have composite : (result.middle.thenMap (project Y f relative priorMark).middle) = g.middle :=
    congrArg Move.middle (factor_reads Y f relative priorMark g k factors)
  exact ⟨(factor_earlier Y f relative priorMark g k factors).symm ▸ earlier,
    ⟨matching result.middle (project Y f relative priorMark).middle
      (Classical.choice (composite.symm ▸ mark.2))
      (Classical.choice (project_marked Y f relative priorMark).2) chosen⟩⟩

end Factor

private theorem joint_projection :
    (joint (readSpan ends (object Y f relative priorMark).span)).value = (toNewPair Y f relative).value.value := by
  apply Map.equal_of_apply_eq
  intro d point
  exact endpointPair_ext
    (congrArg (fun arrow => arrow.value.apply point) (joint_coordinate (readSpan ends (object Y f relative priorMark).span) false))
    (congrArg (fun arrow => arrow.value.apply point) (joint_coordinate (readSpan ends (object Y f relative priorMark).span) true))

/-- The marked mixed reindexing is the actual total pullback of
    the receiving joint projection along both source values. -/
def project_jointPullback :
    TotalPullback (joint (raw Y)).value (pairArrow ends f).value.value
      (project Y f relative priorMark).middle.value.value
      (joint (readSpan ends (object Y f relative priorMark).span)).value := by
  rw [joint_projection]
  exact totalCone Y f relative

theorem joint_read {Z : JointSpan ends} (g : (SignatureNativeVaryingReedySpans.category ends).Hom Z Y)
    (k : P.models.Hom Z.span.middle.old X) (agrees : g.middle.old = P.models.thenDo k f) :
    ((factor Y f relative priorMark g k agrees).middle.value.value).thenMap
      (joint (readSpan ends (object Y f relative priorMark).span)).value =
    (joint (readSpan ends Z.span)).value.thenMap (pairArrow ends k).value.value := by
  rw [joint_projection Y f relative priorMark]
  exact congrArg (fun move => (Arrow.value move).value)
    ((pull Y f relative).lift_right g.middle (pairOfSource k) (pull_fit Y f g k agrees))

end Change

section Vertical

/-- The actual selected pair of varying endpoint maps on the
    displayed total spaces. -/
abbrev endpointPairArrow {B : Context.{u}} {P : Prefix B} {S : Shape P.paths}
    (ends : Bool → Endpoint S) {X Y : P.models.Obj} (f : P.models.Hom X Y) :=
  pairArrow ends f

theorem endpointPairArrow_coordinate {B : Context.{u}} {P : Prefix B} {S : Shape P.paths}
    (ends : Bool → Endpoint S) {X Y : P.models.Obj} (f : P.models.Hom X Y) (side : Bool)
    {d : Nat} (point : (endpointPair (atOld ends X)).family.total.At d) :
    (endpointProjection (ends := atOld ends Y) side).value.apply ((endpointPairArrow ends f).value.value.apply point) =
      ((ends side).change f).value.apply ((endpointProjection (ends := atOld ends X) side).value.apply point) :=
  pair_reads ends f side point

private def cancelledPullback {A B I K U V : Presheaf.{u}}
    {aa : Map A K} {bb : Map B K} {i : Map I K}
    {p : Map U A} {q : Map U I} {r : Map V B} {s : Map V I}
    (leftCone : TotalPullback aa i p q) (rightCone : TotalPullback bb i r s)
    (earlier : Map A B) (later : Map U V) (outer : earlier.thenMap bb = aa)
    (top : later.thenMap r = p.thenMap earlier) (bottom : later.thenMap s = q) :
    TotalPullback earlier r p later := by
  have data : (r.pullbackProjection earlier).thenMap aa =
      ((r.pullbackForget earlier).thenMap s).thenMap i :=
    Map.equal_of_apply_eq fun (point : (r.pullback earlier).At _) =>
      (congrArg (fun map => map.apply point.val.1) outer).symm.trans
        ((congrArg bb.apply point.property.symm).trans (congrArg (fun map => map.apply point.val.2) rightCone.square))
  let pull := leftCone.lift (r.pullbackProjection earlier) ((r.pullbackForget earlier).thenMap s) data
  have left := leftCone.lift_left (r.pullbackProjection earlier) ((r.pullbackForget earlier).thenMap s) data
  have right := leftCone.lift_right (r.pullbackProjection earlier) ((r.pullbackForget earlier).thenMap s) data
  have compare : pull.thenMap later = r.pullbackForget earlier := by
    apply rightCone.hom_ext
    · exact (congrArg pull.thenMap top).trans ((congrArg (fun map => map.thenMap earlier) left).trans
        (Map.equal_of_apply_eq fun (point : (r.pullback earlier).At _) => point.property.symm))
    · exact (congrArg pull.thenMap bottom).trans right
  refine ⟨top.symm, pull, left, compare, fun point => ?_⟩
  apply leftCone.ext_at
  · exact congrArg (fun map => map.apply ⟨(p.apply point, later.apply point),
      congrArg (fun map => map.apply point) top⟩) left
  · exact (congrArg (fun map => map.apply ⟨(p.apply point, later.apply point),
      congrArg (fun map => map.apply point) top⟩) right).trans (congrArg (fun map => map.apply point) bottom)

private def pullbackUniform {A B K U : Presheaf.{u}} {f : Map A K} {g : Map B K}
    {p : Map U A} {q : Map U B} (cone : TotalPullback f g p q)
    (uniform : UniformFillers (over := f) Cofibrations.original) :
    UniformFillers (over := q) Cofibrations.original :=
  let flip : Map (f.pullback g) (g.pullback f) :=
    ⟨fun point => ⟨(point.val.2, point.val.1), point.property.symm⟩, fun _ _ => rfl⟩
  UniformFillers.retract (larger := f.pullbackProjection g) {
    intoDomain := TotalPullback.pair q p cone.square.symm
    backDomain := flip.thenMap cone.unpack
    intoBase := Map.identityMap _
    backBase := Map.identityMap _
    intoSquare _ := rfl
    backSquare {d} point := by
      change q.apply (cone.unpack.apply (flip.apply point)) = point.val.1
      exact (congrArg (fun map : Map (g.pullback f) B => map.apply (flip.apply (point : (f.pullback g).At d)))
        cone.unpack_right).trans rfl
    domainCancel point := by
      change cone.unpack.apply (flip.apply ((TotalPullback.pair q p cone.square.symm).apply point)) = point
      exact (congrArg cone.unpack.apply (Subtype.ext (Prod.ext rfl rfl))).trans (cone.unpack_pair point)
    baseCancel _ := rfl } (uniform.pullback g)

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} {ends : Bool → Endpoint S}
  {prior new : P.models.Obj}
  {A D : SignatureNativeEndpointSpanReedyFunctor.ReedySpan (fun side => (ends side).family prior)}
  (h : P.models.Hom new prior) (mark : P.Marked h)
  (relative : ∀ side, UniformFillers (over :=
    matchingMap (SignatureNativePrefixCodeLineEndpointPaths.interpretedArrow (ends side) h)) Cofibrations.original)

private abbrev original (A : SignatureNativeEndpointSpanReedyFunctor.ReedySpan (fun side => (ends side).family prior)) :=
  (SignatureNativeVaryingReedySpans.includeFixed ends prior).obj A

private abbrev previous (A : SignatureNativeEndpointSpanReedyFunctor.ReedySpan (fun side => (ends side).family prior)) :=
  project (original A) h relative mark

private abbrev newer (A : SignatureNativeEndpointSpanReedyFunctor.ReedySpan (fun side => (ends side).family prior)) :=
  object (original A) h relative mark

variable (g : (SignatureNativeVaryingReedySpans.category ends).Hom (original A) (original D))
  (g_old : g.middle.old = P.models.id prior)

private abbrev nextOld :=
  (SignatureNativeVaryingReedySpans.category ends).thenDo (previous h mark relative A) g

include g_old in
private theorem previous_fits : (nextOld h mark relative g).middle.old = P.models.thenDo (P.models.id new) h :=
  (congrArg (P.models.thenDo h) g_old).trans ((P.models.then_id h).trans (P.models.id_then h).symm)

/-- Reindex the actual vertical refinement by the mixed pullback's
    universal property, with its unchanged earlier identity. -/
def reindexVertical :
    (SignatureNativeVaryingReedySpans.category ends).Hom (newer h mark relative A) (newer h mark relative D) :=
  factor (original D) h relative mark (nextOld h mark relative g) (P.models.id new) (previous_fits h mark relative g g_old)

private theorem pairArrow_id (X : P.models.Obj) :
    (pairArrow ends (P.models.id X)).value.value = Map.identityMap _ := by
  apply Map.equal_of_apply_eq
  intro d point
  apply endpointPair_ext
  · exact (pair_reads ends (P.models.id X) false point).trans
      (congrArg (fun map => map.apply ((endpointProjection false).value.apply point)) ((ends false).map_id X))
  · exact (pair_reads ends (P.models.id X) true point).trans
      (congrArg (fun map => map.apply ((endpointProjection true).value.apply point)) ((ends true).map_id X))

/-- Reindexing over the marked non-Cartesian earlier map preserves
    every original marked vertical refinement. Its middle square is
    another literal pullback, by cancellation of the two mixed pair
    pullbacks. No Kan assumption on the induced factor is needed. -/
theorem reindexVertical_marked (covered : Marked ends g) :
    Marked ends (reindexVertical h mark relative g g_old) := by
  let change := reindexVertical h mark relative g g_old
  have source_eq : (g.middle.value.value).thenMap (down (original D)).value.value = (down (original A)).value.value :=
    (congrArg (fun arrow => arrow.value.value) (joint_natural (original D) g)).trans
      ((congrArg (fun old => (down (original A)).value.value.thenMap (pairArrow ends old).value.value) g_old).trans
        ((congrArg (down (original A)).value.value.thenMap (pairArrow_id (ends := ends) prior))))
  have left_eq : change.middle.value.value.thenMap (previous h mark relative D).middle.value.value =
      (previous h mark relative A).middle.value.value.thenMap g.middle.value.value :=
    congrArg (fun move => (Move.middle move).value.value)
      (factor_reads (original D) h relative mark (nextOld h mark relative g) _ (previous_fits h mark relative g g_old))
  have right_eq : change.middle.value.value.thenMap (toNewPair (original D) h relative).value.value =
      (toNewPair (original A) h relative).value.value := by
    have names := joint_read (original D) h relative mark (nextOld h mark relative g) (P.models.id new)
      (previous_fits h mark relative g g_old)
    rw [joint_projection (original D) h relative mark, joint_projection (original A) h relative mark] at names
    exact names.trans (congrArg (toNewPair (original A) h relative).value.value.thenMap
      (pairArrow_id (ends := ends) new))
  let sq := cancelledPullback (totalCone (original A) h relative) (totalCone (original D) h relative)
    g.middle.value.value change.middle.value.value source_eq left_eq right_eq
  have oldIdentity : change.middle.old = P.models.id new :=
    factor_earlier (original D) h relative mark (nextOld h mark relative g) _ (previous_fits h mark relative g g_old)
  let oldVertical := SignatureNativePrefixUniverseVerticalMaps.read prior g.middle g_old
  have wasUniform : UniformFillers (over := g.middle.value.value) Cofibrations.original := by
    apply Classical.choice
    change SignatureNativeUniverseRoofs.Marked oldVertical
    exact (write_marked prior oldVertical).mp
      ((SignatureNativePrefixUniverseVerticalMaps.write_read prior g.middle g_old).symm ▸ covered)
  let newVertical := SignatureNativePrefixUniverseVerticalMaps.read new change.middle oldIdentity
  have newMark : (P.adjoinUniverse S).Marked (write new newVertical) :=
    (write_marked new newVertical).mpr ⟨pullbackUniform sq wasUniform⟩
  exact Eq.mp (congrArg (fun move => (P.adjoinUniverse S).Marked move)
    (SignatureNativePrefixUniverseVerticalMaps.write_read new change.middle oldIdentity)) newMark

end Vertical


end
end NatCubical.Glue.Sections.SignatureNativeMarkedSpanReindexing
