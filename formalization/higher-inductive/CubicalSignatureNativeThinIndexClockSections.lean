import CubicalSignatureNativeCarrierClockCharacterization
import CubicalSignatureNativePiClockObstruction

namespace NatCubical.Glue.Sections.SignatureNativeThinIndexClockSections

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePiClockComparison (evaluate evaluate_pre evaluate_signed clocked lowerDrop lowerDropLift argumentClock)
open SignatureNativePiClockReindex (originalClock)
open SignatureNativeCodeLineGeometry (cylinderMap)
open SignatureNativeCodeLinePullbacks (Cylinder endpointMap)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open BrownMappingPaths (paths constant endpoint)
open DependentProduct (ArgumentSection matchingArgument)

universe u x y

noncomputable section
set_option maxHeartbeats 1200000

private theorem evaluate_constant {A D : Context.{u}} (move : Map A D) {d : Nat}
    (point : (Cylinder A).At d) :
    (evaluate (move.thenMap (constant D))).apply point = move.apply point.1 := by
  obtain ⟨parameter, time⟩ := point
  induction time using Quot.ind with
  | mk time =>
    change D.restrict (D.restrict (move.apply parameter) CubeSub.weaken) (substituteNewest (time 0)) =
      move.apply parameter
    rw [D.compose]
    exact D.identity _

section Native

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier} {S : Shape P}
  (entry : Endpoint S) (motion : Motions entry) {X Y : C.Obj} (f : C.Hom X Y)
  (ordinary : ArgumentSection (entry.change f))
  (targetThin : ∀ {d}, Subsingleton ((S.space Y).At d))
  (apexThin : ∀ {d}, Subsingleton ((S.space (P f).apex).At d))

private abbrev localApex := entry.family (P f).apex
private abbrev base := evaluate (S.motion f)

abbrev Request := (entry.family Y).family.projection.pullback (base f)

/-- Read the ordinary argument request from the actual clock request
    using the original left leg of the mapping path. -/
def ordinaryRequest : Map (Request entry f) ((entry.family Y).family.projection.pullback (S.change f)) where
  apply request :=
    ⟨((S.change (P f).left).apply request.val.1.1, request.val.2), @Subsingleton.elim _ targetThin _ _⟩
  natural request sub := Subtype.ext (Prod.ext ((S.change (P f).left).natural request.val.1.1 sub) rfl)

private abbrev stationaryMember :=
  ((ordinaryRequest entry f targetThin).thenMap ordinary.choose).thenMap (entry.change (P f).graph).value

include apexThin in
private theorem stationary_fits {d : Nat} (request : (Request entry f).At d) :
    (localApex entry f).family.projection.apply ((stationaryMember entry f ordinary targetThin).apply request) = request.val.1.1 :=
  @Subsingleton.elim _ apexThin _ _

private def nameAtClock : Map (Request entry f) (clocked (localApex entry f)).family.total :=
  liftMap (lowerDropLift (localApex entry f))
    ((entry.family Y).family.projection.pullbackProjection (base f))
    (stationaryMember entry f ordinary targetThin)
    (stationary_fits entry f ordinary targetThin apexThin)

private theorem name_parameter {d : Nat} (request : (Request entry f).At d) :
    (clocked (localApex entry f)).family.projection.apply
      ((nameAtClock entry f ordinary targetThin apexThin).apply request) = request.val.1 :=
  (lowerDropLift (localApex entry f)).lift_parameter _ _ (stationary_fits entry f ordinary targetThin apexThin request)

private theorem name_payload {d : Nat} (request : (Request entry f).At d) :
    (lowerDrop (localApex entry f)).value.apply ((nameAtClock entry f ordinary targetThin apexThin).apply request) =
      (stationaryMember entry f ordinary targetThin).apply request :=
  (lowerDropLift (localApex entry f)).lift_value _ _ (stationary_fits entry f ordinary targetThin apexThin request)

private theorem name_clock {d : Nat} (request : (Request entry f).At d) :
    (argumentClock (localApex entry f)).apply ((nameAtClock entry f ordinary targetThin apexThin).apply request) =
      ((stationaryMember entry f ordinary targetThin).apply request, request.val.1.2) :=
  Prod.ext (name_payload entry f ordinary targetThin apexThin request)
    (congrArg (fun p : (Cylinder (S.space (P f).apex)).At d => p.2) (name_parameter entry f ordinary targetThin apexThin request))

private theorem graph_evaluated {d : Nat} (point : (Cylinder (entry.family X).family.total).At d) :
    (evaluate (motion.value f)).apply ((cylinderMap (entry.change (P f).graph).value).apply point) =
      (entry.change f).value.apply point.1 :=
  (congrArg (fun map => map.apply point) (evaluate_pre (entry.change (P f).graph).value (motion.value f))).symm.trans
    ((congrArg (fun line => (evaluate line).apply point) (motion.graph f)).trans
      (evaluate_constant (entry.change f).value point))

private theorem name_argument {d : Nat} (request : (Request entry f).At d) :
    (originalClock entry motion f).value.apply ((nameAtClock entry f ordinary targetThin apexThin).apply request) = request.val.2 :=
  (congrArg (evaluate (motion.value f)).apply (name_clock entry f ordinary targetThin apexThin request)).trans
    ((graph_evaluated entry motion f (ordinary.choose.apply ((ordinaryRequest entry f targetThin).apply request), request.val.1.2)).trans
      (ordinary.argument ((ordinaryRequest entry f targetThin).apply request)))

/-- The stationary whole graph of the ordinary chosen argument is a
    natural clock section on an actual path with thin index. Its
    carrier members may be nonthin. -/
def clockSection : ArgumentSection (originalClock entry motion f) where
  choose := nameAtClock entry f ordinary targetThin apexThin
  reads := Map.equal_of_apply_eq fun request =>
    Subtype.ext (Prod.ext (name_parameter entry f ordinary targetThin apexThin request)
      (name_argument entry motion f ordinary targetThin apexThin request))

private theorem left_base :
    (S.change (P f).graph).thenMap (S.change (P f).left) = Map.identityMap (S.space X) :=
  (S.change_comp (P f).graph (P f).left).symm.trans
    ((congrArg S.change (P f).graph_left).trans (S.change_id X))

private theorem graph_lower :
    (entry.change (P f).graph).value.thenMap (entry.change (P f).left).value =
      Map.identityMap (entry.family X).family.total :=
  (entry.map_comp (P f).graph (P f).left).symm.trans
    ((congrArg (fun move => (entry.change move).value) (P f).graph_left).trans (entry.map_id X))

private theorem graph_upper :
    (entry.change (P f).graph).value.thenMap (entry.change (P f).right).value = (entry.change f).value :=
  (entry.map_comp (P f).graph (P f).right).symm.trans (congrArg (fun move => (entry.change move).value) (P f).graph_right)

def signedBase (side : Bool) : Map (S.space (P f).apex) (S.space Y) :=
  if side then S.change (P f).right else (S.change (P f).left).thenMap (S.change f)

def signedMap (side : Bool) : FamilyMap (localApex entry f).family.projection
    (entry.family Y).family.projection (signedBase f side) :=
  match side with
  | false => (entry.change (P f).left).thenFamily (entry.change f)
  | true => entry.change (P f).right

abbrev SignedRequest (side : Bool) := (entry.family Y).family.projection.pullback (signedBase f side)

/-- Include the literal request for either signed comparison in the
    whole clock request space. -/
def signedRequest (side : Bool) : Map (SignedRequest entry f side) (Request entry f) where
  apply point := ⟨((endpointMap (S.space (P f).apex) side).apply point.val.1, point.val.2), @Subsingleton.elim _ targetThin _ _⟩
  natural point sub := Subtype.ext (Prod.ext ((endpointMap (S.space (P f).apex) side).natural point.val.1 sub) rfl)

/-- At both signed comparisons select the very same stationary member
    of the original mapping-path apex. -/
def signedSection (side : Bool) : ArgumentSection (signedMap entry f side) where
  choose := (signedRequest entry f targetThin side).thenMap (stationaryMember entry f ordinary targetThin)
  reads := Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext
    (@Subsingleton.elim _ apexThin _ _) (by
      let request := (ordinaryRequest entry f targetThin).apply ((signedRequest entry f targetThin side).apply point)
      let chosen := ordinary.choose.apply request
      cases side
      · exact (congrArg (entry.change f).value.apply (congrArg (fun map => map.apply chosen) (graph_lower entry f))).trans
          (ordinary.argument request)
      · exact (congrArg (fun map => map.apply chosen) (graph_upper entry f)).trans (ordinary.argument request)))

/-- The constructed whole section restricts strictly to the two
    prescribed signed sections when the extra clock is forgotten. -/
theorem signed_read (side : Bool) :
    ((signedRequest entry f targetThin side).thenMap (clockSection entry motion f ordinary targetThin apexThin).choose).thenMap
      (lowerDrop (localApex entry f)).value = (signedSection entry f ordinary targetThin apexThin side).choose :=
  Map.equal_of_apply_eq fun point =>
    name_payload entry f ordinary targetThin apexThin ((signedRequest entry f targetThin side).apply point)

theorem signed_base_read (side : Bool) :
    (S.motion f).thenMap (endpoint (S.space Y) side) = signedBase f side := by
  cases side
  · exact S.motion_lower f
  · exact S.motion_upper f

/-- The constructed signed sections satisfy the exact compact product
    comparison interface for both signs. -/
theorem signed_agreement (side : Bool) :
    SignatureNativePiClockComparison.SignedChoiceAgreement (S.motion f) (motion.value f)
      (motion.projects f) side (signedMap entry f side) (signed_base_read f side)
      (clockSection entry motion f ordinary targetThin apexThin)
      (signedSection entry f ordinary targetThin apexThin side) := by
  intro d parameter arg fits
  exact congrArg (fun map => map.apply ⟨(parameter, arg), fits⟩)
    (signed_read entry motion f ordinary targetThin apexThin side)

/-- Move an ordinary argument request through the actual stationary
    model graph, keeping its independent clock. -/
def graphRequest :
    Map (Cylinder ((entry.family Y).family.projection.pullback (S.change f))) (Request entry f) where
  apply point :=
    ⟨((S.change (P f).graph |>.apply point.1.val.1, point.2), point.1.val.2), @Subsingleton.elim _ targetThin _ _⟩
  natural point sub := Subtype.ext (Prod.ext (Prod.ext ((S.change (P f).graph).natural point.1.val.1 sub) rfl) rfl)

private theorem graph_request_read {d : Nat}
    (point : (Cylinder ((entry.family Y).family.projection.pullback (S.change f))).At d) :
    (ordinaryRequest entry f targetThin).apply ((graphRequest entry f targetThin).apply point) = point.1 :=
  Subtype.ext (Prod.ext (congrArg (fun map => map.apply point.1.val.1) (left_base f)) rfl)

/-- On the actual stationary model graph the chosen whole proof is
    literally the graph of the original argument selected by f. -/
theorem graph_read {d : Nat}
    (point : (Cylinder ((entry.family Y).family.projection.pullback (S.change f))).At d) :
    (argumentClock (localApex entry f)).apply
      ((clockSection entry motion f ordinary targetThin apexThin).choose.apply ((graphRequest entry f targetThin).apply point)) =
      ((entry.change (P f).graph).value.apply (ordinary.choose.apply point.1), point.2) :=
  (name_clock entry f ordinary targetThin apexThin ((graphRequest entry f targetThin).apply point)).trans
    (Prod.ext (congrArg (fun p => (entry.change (P f).graph).value.apply (ordinary.choose.apply p))
      (graph_request_read entry f targetThin point)) rfl)

/-- The selected clock argument satisfies the restricted compact product
    graph comparison on every original generalized request. -/
theorem graph_arguments :
    SignatureNativePiClockComparison.GraphArguments (S.motion f) (motion.value f) (motion.projects f)
      (entry.change (P f).graph) (entry.change f)
      (clockSection entry motion f ordinary targetThin apexThin) ordinary := by
  intro d parameter arg clockFits endFits
  exact congrArg Prod.fst (graph_read entry motion f ordinary targetThin apexThin
    (⟨(parameter.1, arg), endFits⟩, parameter.2))

end Native

namespace BooleanTables

open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativeGuardedCellCorners (onePoint)
open SignatureNativePrefixPaths (Name)
open SignatureNativePrefixExpressions (indices)
open SignatureNativePrefixDisplayPresentation (native)
open SignatureNativePointedRoofs (unit)
open SignatureNativePiClockObstruction (noClock_of_names)
open SignatureNativeNonSingletonEndpointUniformExample (different_labels)
open SignatureNativeUniverseMappingPaths (model_family pack unpack unpack_pack)

private abbrev fixedBase : Context.{0} := onePoint.{1}
private abbrev old := Prefix.native fixedBase
private abbrev model := SignatureNativePiClockObstruction.BooleanTables.model
private abbrev arrow := old.models.id model
private abbrev path := old.paths arrow
private abbrev display := native old.paths

private theorem thinIndex {d : Nat} : Subsingleton (model.index.family.total.At d) :=
  ⟨fun first next => Sigma.ext (Subsingleton.elim (α := PUnit.{2}) first.1 next.1)
    (heq_of_eq (Subsingleton.elim (α := PUnit.{1}) _ _))⟩

private theorem thinApex {d : Nat} : Subsingleton (path.apex.index.family.total.At d) := by
  change Subsingleton ((SignatureNativeUniverseMappingPaths.model arrow.index).family.family.total.At d)
  rw [model_family]
  constructor
  intro first last
  let named := pack arrow.index
  have same : named.apply first = named.apply last :=
    Subtype.ext (Prod.ext (@Subsingleton.elim _ thinIndex _ _) (@Subsingleton.elim _ thinIndex _ _))
  exact (unpack_pack arrow.index first).symm.trans
    ((congrArg (unpack arrow.index).apply same).trans (unpack_pack arrow.index last))

private def ordinaryLift : (display.endpoint.change arrow).Lift where
  lift _ value _ := value
  lift_parameter _ _ fits := fits
  lift_value _ value _ := congrArg (fun map => map.apply value) (display.endpoint.map_id model)
  ext := by
    intro d first last _ names
    let reads (p : (display.family model).family.total.At d) :=
      congrArg (fun (map : Map (display.family model).family.total (display.family model).family.total) => map.apply p)
        (display.endpoint.map_id model)
    exact (reads first).symm.trans (names.trans (reads last))

private abbrev ordinary := ArgumentSection.ofLift ordinaryLift

/-- A coherent natural choice at each clock of the actual native
    identity comparison on the nonthin Boolean-table family. -/
def chosen : ArgumentSection (originalClock display.endpoint display.motions arrow) :=
  clockSection display.endpoint display.motions arrow ordinary (@thinIndex) (@thinApex)

def signed (side : Bool) : ArgumentSection (signedMap display.endpoint arrow side) :=
  signedSection display.endpoint arrow ordinary (@thinIndex) (@thinApex) side

theorem chosen_signed (side : Bool) :
    ((signedRequest display.endpoint arrow (@thinIndex) side).thenMap chosen.choose).thenMap
      (lowerDrop (display.family path.apex)).value = (signed side).choose :=
  signed_read display.endpoint display.motions arrow ordinary (@thinIndex) (@thinApex) side

theorem chosen_signed_agreement (side : Bool) :
    SignatureNativePiClockComparison.SignedChoiceAgreement ((indices old.paths).motion arrow)
      (display.motions.value arrow) (display.motions.projects arrow) side (signedMap display.endpoint arrow side)
      (signed_base_read arrow side) chosen (signed side) :=
  signed_agreement display.endpoint display.motions arrow ordinary (@thinIndex) (@thinApex) side

theorem chosen_graph {d : Nat}
    (point : (Cylinder ((display.family model).family.projection.pullback ((indices old.paths).change arrow))).At d) :
    (argumentClock (display.family path.apex)).apply
      (chosen.choose.apply ((graphRequest display.endpoint arrow (@thinIndex)).apply point)) =
      ((display.endpoint.change path.graph).value.apply (ordinary.choose.apply point.1), point.2) :=
  graph_read display.endpoint display.motions arrow ordinary (@thinIndex) (@thinApex) point

theorem chosen_graph_arguments :
    SignatureNativePiClockComparison.GraphArguments ((indices old.paths).motion arrow)
      (display.motions.value arrow) (display.motions.projects arrow)
      (display.endpoint.change path.graph) (display.endpoint.change arrow) chosen ordinary :=
  graph_arguments display.endpoint display.motions arrow ordinary (@thinIndex) (@thinApex)

private def point (side : Bool) : Map fixedBase model.total.family.total :=
  ⟨fun parameter => ⟨parameter, fun _ => side⟩, fun _ _ => rfl⟩

private def moving : Map fixedBase (paths model.total.family.total) :=
  ⟨fun _ => ⟨PUnit.unit, fun vertex => vertex 0⟩, fun _ _ => rfl⟩

private abbrev nameIndex := (unit fixedBase).point.thenMap path.graph.index.value

private def stationaryName : Name (old.carrier.map arrow) (old.carrier.map path.left) path.indexLine fixedBase where
  index := nameIndex
  value := point false
  line := (point false).thenMap (constant _)
  over := Map.equal_of_apply_eq fun _ => @Subsingleton.elim _ thinIndex _ _
  starts := rfl
  projects := Map.equal_of_apply_eq fun _ => @Subsingleton.elim _ thinIndex _ _

private def movingName : Name (old.carrier.map arrow) (old.carrier.map path.left) path.indexLine fixedBase where
  index := nameIndex
  value := point false
  line := moving
  over := Map.equal_of_apply_eq fun _ => @Subsingleton.elim _ thinIndex _ _
  starts := rfl
  projects := Map.equal_of_apply_eq fun _ => @Subsingleton.elim _ thinIndex _ _

/-- This very clock square has distinct whole apex paths over the same
    lower request. The displayed choice above is a section with exact
    signed and graph behavior on this non-Cartesian square. -/
theorem chosen_not_cartesian : ¬ Nonempty ((originalClock display.endpoint display.motions arrow).Lift) :=
  noClock_of_names arrow stationaryName movingName rfl rfl fun equality =>
    different_labels (A := fixedBase) PUnit.unit
      (congrArg (fun (line : Map fixedBase (paths model.total.family.total)) =>
        (endpoint model.total.family.total true).apply (line.apply (d := 0) PUnit.unit)) equality)

end BooleanTables

end
end NatCubical.Glue.Sections.SignatureNativeThinIndexClockSections
