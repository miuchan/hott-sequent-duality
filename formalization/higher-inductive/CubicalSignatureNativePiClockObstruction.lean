import CubicalSignatureNativePiClockReindex
import CubicalSignatureNativeNonSingletonEndpointUniformExample

namespace NatCubical.Glue.Sections.SignatureNativePiClockObstruction

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixPaths (Name)
open SignatureNativePrefixExpressions (indices totals)
open SignatureNativePrefixDisplayPresentation (native)
open SignatureNativePiClockReindex (CarrierClockLifts originalClock)
open SignatureNativePiClockComparison (clockLower clocked lowerDropLift argumentClock evaluate evaluate_signed)
open SignatureNativeCodeLinePullbacks (Cylinder endpointMap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths endpoint constant applyPaths)

universe u

noncomputable section
set_option maxHeartbeats 1300000

section Signed

variable {A D : Context.{u}} {U : Fibrant.{u+1,u} A} {V : Fibrant.{u+1,u} D}

/-- Name a point in the clocked family at the actual lower clock. -/
private def atLower (point : U.family.total.At d) : (clocked U).family.total.At d :=
  (lowerDropLift U).lift ((endpointMap A false).apply (U.family.projection.apply point)) point rfl

private theorem atLower_base (point : U.family.total.At d) :
    (clocked U).family.projection.apply (atLower point) =
      (endpointMap A false).apply (U.family.projection.apply point) :=
  (lowerDropLift U).lift_parameter _ _ rfl

private theorem atLower_coordinates (point : U.family.total.At d) :
    (argumentClock U).apply (atLower point) = (endpointMap U.family.total false).apply point := by
  refine Prod.ext ((lowerDropLift U).lift_value _ _ rfl) ?_
  exact congrArg (fun site : (Cylinder A).At d => site.2) (atLower_base point)

private theorem clock_atLower (base : Map A (paths D)) (lower : Map U.family.total (paths V.family.total))
    (fits : lower.thenMap (applyPaths V.family.projection) = U.family.projection.thenMap base)
    (point : U.family.total.At d) :
    (clockLower base lower fits).value.apply (atLower point) =
      (endpoint V.family.total false).apply (lower.apply point) :=
  (congrArg (evaluate lower).apply (atLower_coordinates point)).trans
    (congrArg (fun map => map.apply point) (evaluate_signed lower false))

end Signed

section Names

variable {B : Context.{u}} {P : Prefix B} {X Y : P.models.Obj} (f : P.models.Hom X Y)

private abbrev diagram := P.paths f
private abbrev display := native P.paths

/-- A Cartesian lower-clock comparison forces each pair of original
    apex members with the same index and lower value to be equal. -/
theorem lower_injective
    (lift : (originalClock display.endpoint display.motions f).Lift)
    {d : Nat} (first next : ((totals P.paths).space (diagram f).apex).At d)
    (sameIndex : ((P.carrier.obj (diagram f).apex).projection.value.apply first) =
      (P.carrier.obj (diagram f).apex).projection.value.apply next)
    (sameLower : (P.carrier.map (diagram f).left).total.value.apply first =
      (P.carrier.map (diagram f).left).total.value.apply next) : first = next := by
  let pack := (display (P := P)).pack
  let atApex := pack.map (diagram f).apex
  let a := atApex.apply first
  let b := atApex.apply next
  have baseSame : ((display (P := P)).family (diagram f).apex).family.projection.apply a =
      ((display (P := P)).family (diagram f).apex).family.projection.apply b :=
    (congrArg (fun map => map.apply first) ((display (P := P)).backward_over (diagram f).apex)).trans
      (sameIndex.trans (congrArg (fun map => map.apply next) ((display (P := P)).backward_over (diagram f).apex)).symm)
  have capSame : ((display (P := P)).endpoint.change (diagram f).left).value.apply a =
      ((display (P := P)).endpoint.change (diagram f).left).value.apply b :=
    (congrArg (fun map => map.apply first) (pack.natural (diagram f).left)).trans
      ((congrArg (pack.map X).apply sameLower).trans
        (congrArg (fun map => map.apply next) (pack.natural (diagram f).left)).symm)
  have clockBase := (atLower_base a).trans (congrArg (endpointMap ((indices P.paths).space (diagram f).apex) false).apply
    baseSame |>.trans (atLower_base b).symm)
  have clockValue := (clock_atLower _ _ ((display (P := P)).motions.projects f) a).trans
    ((congrArg (fun map => map.apply a) ((display (P := P)).motions.lower f)).trans
      ((congrArg ((display (P := P)).endpoint.change f).value.apply capSame).trans
        ((congrArg (fun map => map.apply b) ((display (P := P)).motions.lower f)).symm.trans
          (clock_atLower _ _ ((display (P := P)).motions.projects f) b).symm)))
  have sameAtClock := lift.ext clockBase clockValue
  have sameBefore := (lowerDropLift ((display (P := P)).family (diagram f).apex)).lift_value
    ((endpointMap ((indices P.paths).space (diagram f).apex) false).apply
      (((display (P := P)).family (diagram f).apex).family.projection.apply a)) a rfl
  have sameAfter := (lowerDropLift ((display (P := P)).family (diagram f).apex)).lift_value
    ((endpointMap ((indices P.paths).space (diagram f).apex) false).apply
      (((display (P := P)).family (diagram f).apex).family.projection.apply b)) b rfl
  have values : a = b := sameBefore.symm.trans ((congrArg (SignatureNativePiClockComparison.lowerDrop
    ((display (P := P)).family (diagram f).apex)).value.apply sameAtClock).trans sameAfter)
  let reads := (display (P := P)).read (diagram f).apex
  exact (reads.forward_backward first).symm.trans ((congrArg reads.forward.apply values).trans (reads.forward_backward next))

/-- The source of the failed inversion belongs to the actual native
    path diagram. Its two names agree on the whole index and lower
    value while their represented trajectories differ. -/
theorem noClock_of_names {Q : Context.{u}}
    (first next : Name (P.carrier.map f) (P.carrier.map (diagram f).left) (diagram f).indexLine Q)
    (sameIndex : first.index = next.index) (sameValue : first.value = next.value)
    (different : first.line ≠ next.line) :
    ¬ Nonempty (originalClock (display (P := P)).endpoint (display (P := P)).motions f).Lift := by
  rintro ⟨lift⟩
  have same : (diagram f).read first = (diagram f).read next := by
    apply Map.equal_of_apply_eq
    intro d point
    apply lower_injective f lift
    · exact congrArg (fun map => map.apply point)
        (((diagram f).read_index first).trans (sameIndex.trans ((diagram f).read_index next).symm))
    · exact congrArg (fun map => map.apply point)
        (((diagram f).read_left first).trans (sameValue.trans ((diagram f).read_left next).symm))
  exact different (((diagram f).read_line first).symm.trans
    ((congrArg (fun map => map.thenMap (diagram f).totalLine) same).trans ((diagram f).read_line next)))

end Names

namespace BooleanTables

open SignatureNativeGuardedCellCorners (onePoint)
open SignatureNativeGuardedTerminal (toUnit toUnitKan)
open SignatureNativeNonSingletonEndpointUniformExample (labels different_labels)
open SignatureNativePointedRoofs (unitFamily)

private abbrev base : Context.{0} := onePoint.{1}
private abbrev basePrefix := Prefix.native base

/-- The native dependent sort has one index and the actual fibrant
    presheaf of Boolean vertex tables as its total. -/
def model : SignatureNativeDependentSorts.Model base :=
  ⟨unitFamily base, labels base, toUnit (labels base), toUnitKan (labels base)⟩

private abbrev arrow := basePrefix.models.id model
private abbrev path := basePrefix.paths arrow

private def point (side : Bool) : Map base model.total.family.total :=
  ⟨fun parameter => ⟨parameter, fun _ => side⟩, fun _ _ => rfl⟩

private def moving : Map base (paths model.total.family.total) :=
  ⟨fun _ => ⟨PUnit.unit, fun vertex => vertex 0⟩, fun _ _ => rfl⟩

private theorem moving_face (side : Bool) : moving.thenMap (endpoint model.total.family.total side) = point side := by
  cases side <;> rfl

private abbrev stationary := (point false).thenMap (constant model.total.family.total)

private abbrev graphIndex := ((point false).thenMap path.graph.total.value).thenMap path.apex.projection.value

private theorem graphIndex_read : graphIndex = ((point false).thenMap model.projection.value).thenMap path.graph.index.value :=
  (congrArg (fun map => (point false).thenMap map.value) path.graph.commutes).symm

private theorem atIndex : (point false).thenMap model.projection.value = graphIndex.thenMap path.left.index.value := by
  have inverse := congrArg (fun move : SignatureNativeDependentSorts.Arrow model model => move.index.value) path.graph_left
  calc
    _ = ((point false).thenMap model.projection.value).thenMap
        (path.graph.index.value.thenMap path.left.index.value) :=
      (congrArg ((point false).thenMap model.projection.value).thenMap inverse).symm
    _ = _ := congrArg (fun map => map.thenMap path.left.index.value) graphIndex_read.symm

private theorem atLine : graphIndex.thenMap path.indexLine =
    ((point false).thenMap model.projection.value).thenMap (constant model.index.family.total) :=
  (congrArg (fun map => map.thenMap path.indexLine) graphIndex_read).trans
    (congrArg ((point false).thenMap model.projection.value).thenMap path.index_graph)

private def stationaryName :
    Name (basePrefix.carrier.map arrow) (basePrefix.carrier.map path.left) path.indexLine base where
  index := graphIndex
  value := point false
  line := stationary
  over := atIndex
  starts := rfl
  projects := atLine.symm

private def movingName :
    Name (basePrefix.carrier.map arrow) (basePrefix.carrier.map path.left) path.indexLine base where
  index := graphIndex
  value := point false
  line := moving
  over := atIndex
  starts := moving_face false
  projects := atLine.symm

private theorem distinctLines : stationaryName.line ≠ movingName.line := by
  intro equality
  have faces := congrArg (fun line => line.thenMap (endpoint model.total.family.total true)) equality
  change point false = moving.thenMap (endpoint model.total.family.total true) at faces
  rw [moving_face] at faces
  exact different_labels (A := base) PUnit.unit
    (congrArg (fun map : Map base model.total.family.total => map.apply (d := 0) PUnit.unit) faces)

/-- The original native mapping path on a genuine Boolean-table
    model already fails the ambient clock-lift hypothesis at the
    identity arrow. The two cap readings coincide but their whole
    trajectories have different upper labels. -/
theorem no_ambientClock : ¬ Nonempty (CarrierClockLifts basePrefix) := by
  rintro ⟨lifts⟩
  exact noClock_of_names arrow stationaryName movingName rfl rfl distinctLines ⟨lifts arrow⟩

end BooleanTables

end
end NatCubical.Glue.Sections.SignatureNativePiClockObstruction
