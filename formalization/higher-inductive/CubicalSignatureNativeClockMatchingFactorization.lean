import CubicalSignatureNativePiClockReindex
import CubicalSignatureNativePathInputRule
import CubicalSignatureNativeCompactPiPathAssembly


namespace NatCubical.Glue.Sections.SignatureNativeClockMatchingFactorization

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths Index Total Name)
open SignatureNativePrefixDisplayPresentation (native)
open SignatureNativeCodeLinePullbacks (Cylinder)
open SignatureNativeCodeLineGeometry (cylinderMap)
open SignatureNativeCompactPiPathAssembly (drop)
open SignatureNativePiClockComparison (evaluate clocked lowerDrop lowerDropLift argumentClock)
open SignatureNativePiClockReindex (originalClock)
open SignatureNativePathInputRule (evaluateCube evaluateCube_natural evaluateCube_map evaluateCube_endpoint evaluateCube_constant)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths endpoint applyPaths)
open BrownDenominators (UniformFillers)
open RoofLocalization (Functor)
open CubicalMaps (Iso)
open DependentProduct (matchingArgument)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)

universe u x y

noncomputable section

set_option maxHeartbeats 2000000

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} (P : Paths carrier)
  {X Y : C.Obj} (f : C.Hom X Y)

private abbrev source := carrier.obj X
private abbrev target := carrier.obj Y
private abbrev apex := carrier.obj (P f).apex
private abbrev moved := carrier.map f
private abbrev left := carrier.map (P f).left

/-- The actual original comparison of native members over their indices. -/
def ordinary : FamilyMap (source (carrier := carrier) (X := X)).projection.value
    (target (carrier := carrier) (Y := Y)).projection.value (moved f).index.value :=
  ⟨(moved f).total.value, fun point => ((moved f).commutes_at point).symm⟩

/-- A target trajectory carries the whole native index line and its
    actual clock. It has no chosen source member at its lower end. -/
abbrev TargetTracks :=
  (applyPaths (target (carrier := carrier) (Y := Y)).projection.value).pullback
    ((drop (Index (apex P f))).thenMap (P f).indexLine)

abbrev ClockRequests :=
  (target (carrier := carrier) (Y := Y)).projection.value.pullback (evaluate (P f).indexLine)

private theorem eval_apply {A D : Context.{u}} (whole : Map A (paths D)) {d : Nat} (point : (Cylinder A).At d) :
    (evaluate whole).apply point = evaluateCube D (whole.apply point.1) point.2 := by
  obtain ⟨position, time⟩ := point
  induction time using Quot.ind
  rfl

/-- Read the target member of the full retained trajectory at the original clock. -/
def trackMatching : Map (TargetTracks P f) (ClockRequests P f) where
  apply track := ⟨(track.val.1, evaluateCube (Total (target (carrier := carrier) (Y := Y))) track.val.2 track.val.1.2),
    (evaluateCube_map (target (carrier := carrier) (Y := Y)).projection.value track.val.2 track.val.1.2).trans
      ((congrArg (fun line => evaluateCube (Index (target (carrier := carrier) (Y := Y))) line track.val.1.2)
        track.property).trans (eval_apply (P f).indexLine track.val.1).symm)⟩
  natural track sub := Subtype.ext (Prod.ext rfl (evaluateCube_natural (Total (target (carrier := carrier) (Y := Y))) track.val.2 track.val.1.2 sub))

/-- The true lower-end request uses the source index of the whole
    index path and the lower target value of the stored trajectory. -/
def capRequest : Map (TargetTracks P f)
    ((target (carrier := carrier) (Y := Y)).projection.value.pullback (moved f).index.value) where
  apply track :=
    let lower := (endpoint (Total (target (carrier := carrier) (Y := Y))) false).apply track.val.2
    ⟨((left P f).index.value.apply track.val.1.1, lower),
      ((target (carrier := carrier) (Y := Y)).projection.value.natural track.val.2 (CubeSub.close false)).symm.trans
        ((congrArg (endpoint (Index (target (carrier := carrier) (Y := Y))) false).apply track.property).trans
          (congrArg (fun map => map.apply track.val.1.1) (P f).index_lower))⟩
  natural track sub := Subtype.ext (Prod.ext ((left P f).index.value.natural track.val.1.1 sub)
    ((endpoint (Total (target (carrier := carrier) (Y := Y))) false).natural track.val.2 sub))

abbrev RawClock := Cylinder (Total (apex P f))

/-- Forget only the source cap. The target trajectory is the original
    whole trajectory at the same native apex member. -/
def retainTrack : Map (RawClock P f) (TargetTracks P f) where
  apply point := ⟨(((apex P f).projection.value.apply point.1, point.2), (P f).totalLine.apply point.1),
    congrArg (fun map => map.apply point.1) (P f).projects⟩
  natural point sub := Subtype.ext (Prod.ext (Prod.ext ((apex P f).projection.value.natural point.1 sub) rfl)
    ((P f).totalLine.natural point.1 sub))

abbrev RawMatching := (retainTrack P f).thenMap (trackMatching P f)

private abbrev NamedCaps := (matchingArgument (ordinary (carrier := carrier) f)).pullback (capRequest P f)

private theorem cap_fits {d : Nat} (point : (RawClock P f).At d) :
    (matchingArgument (ordinary (carrier := carrier) f)).apply ((left P f).total.value.apply point.1) =
      (capRequest P f).apply ((retainTrack P f).apply point) :=
  Subtype.ext (Prod.ext ((left P f).commutes_at point.1).symm
    (congrArg (fun map => map.apply point.1) (P f).total_lower).symm)

private def intoCaps : Map (RawClock P f) (NamedCaps P f) where
  apply point := ⟨((retainTrack P f).apply point, (left P f).total.value.apply point.1), cap_fits P f point⟩
  natural point sub := Subtype.ext (Prod.ext ((retainTrack P f).natural point sub) ((left P f).total.value.natural point.1 sub))

private def capIndex : Map (NamedCaps P f) (Index (apex P f)) where
  apply point := point.val.1.val.1.1
  natural _ _ := rfl

private def capMember : Map (NamedCaps P f) (Total (source (carrier := carrier) (X := X))) where
  apply point := point.val.2
  natural _ _ := rfl

private def capTrajectory : Map (NamedCaps P f) (paths (Total (target (carrier := carrier) (Y := Y)))) where
  apply point := point.val.1.val.2
  natural _ _ := rfl

private def capName : Name (moved f) (left P f) (P f).indexLine (NamedCaps P f) where
  index := capIndex P f
  value := capMember P f
  line := capTrajectory P f
  over := Map.equal_of_apply_eq fun point => congrArg (fun value => value.val.1) point.property
  starts := Map.equal_of_apply_eq fun point => (congrArg (fun value => value.val.2) point.property).symm
  projects := Map.equal_of_apply_eq fun point => point.val.1.property

private def readCaps : Map (NamedCaps P f) (RawClock P f) where
  apply point := ((P f).read (capName P f) |>.apply point, point.val.1.val.1.2)
  natural point sub := Prod.ext (((P f).read (capName P f)).natural point sub) rfl

private theorem readCaps_round :
    (intoCaps P f).thenMap ((P f).read (capName P f)) =
      (drop (Total (apex P f))) := by
  apply (P f).ext
  · exact (congrArg (intoCaps P f).thenMap ((P f).read_index (capName P f))).trans
      (Map.equal_of_apply_eq fun _ => rfl)
  · exact (congrArg (intoCaps P f).thenMap ((P f).read_left (capName P f))).trans
      (Map.equal_of_apply_eq fun _ => rfl)
  · exact (congrArg (intoCaps P f).thenMap ((P f).read_line (capName P f))).trans
      (Map.equal_of_apply_eq fun _ => rfl)

/-- Forgetting the lower source cap is the literal pullback of ordinary
    matching at that cap request. The inverse names the original apex member. -/
def capIso : Iso (RawClock P f) (NamedCaps P f) where
  forward := intoCaps P f
  backward := readCaps P f
  backward_forward point := Prod.ext (congrArg (fun map => map.apply point) (readCaps_round P f)) rfl
  forward_backward point := Subtype.ext (Prod.ext
    (Subtype.ext (Prod.ext (Prod.ext
      (congrArg (fun map => map.apply point) ((P f).read_index (capName P f))) rfl)
      (congrArg (fun map => map.apply point) ((P f).read_line (capName P f)))))
    (congrArg (fun map => map.apply point) ((P f).read_left (capName P f))))

theorem capIso_over :
    (capIso P f).forward.thenMap ((matchingArgument (ordinary (carrier := carrier) f)).pullbackProjection (capRequest P f)) =
      retainTrack P f :=
  Map.equal_of_apply_eq fun _ => rfl

variable {cof : Cofibrations}

def retainTrackUniform (ordinaryFill : UniformFillers (over := matchingArgument (ordinary (carrier := carrier) f)) cof) :
    UniformFillers (over := retainTrack P f) cof := by
  let iso := capIso P f
  exact UniformFillers.retract (larger := (matchingArgument (ordinary (carrier := carrier) f)).pullbackProjection (capRequest P f)) {
    intoDomain := iso.forward
    backDomain := iso.backward
    intoBase := Map.identityMap _
    backBase := Map.identityMap _
    intoSquare _ := rfl
    backSquare point := congrArg Subtype.val (iso.forward_backward point) |> congrArg Prod.fst
    domainCancel := iso.backward_forward
    baseCancel _ := rfl } (ordinaryFill.pullback (capRequest P f))

/-- Uniform fillers for ordinary matching and for bare target
    trajectory evaluation fill the full native clock comparison. -/
def rawUniform (ordinaryFill : UniformFillers (over := matchingArgument (ordinary (carrier := carrier) f)) cof)
    (trajectoryFill : UniformFillers (over := trackMatching P f) cof) :
    UniformFillers (over := RawMatching P f) cof :=
  (retainTrackUniform P f ordinaryFill).compose trajectoryFill

section Displayed

private abbrev displayed := native P
private abbrev displayApex := (displayed P).family (P f).apex
private abbrev displayTarget := (displayed P).family Y
private abbrev displayClock := originalClock (displayed P).endpoint (displayed P).motions f

abbrev Matching := matchingArgument (displayClock P f)

private def rawToClock : Map (RawClock P f) (clocked (displayApex P f)).family.total :=
  let read := ((displayed P).read (P f).apex).backward
  let parameter := cylinderMap (apex P f).projection.value
  liftMap (lowerDropLift (displayApex P f)) parameter ((drop _).thenMap read)
    (fun point => congrArg (fun map => map.apply point.1) ((displayed P).backward_over (P f).apex))

private theorem rawToClock_parameter {d : Nat} (point : (RawClock P f).At d) :
    ((clocked (displayApex P f)).family.projection).apply ((rawToClock P f).apply point) =
      ((apex P f).projection.value.apply point.1, point.2) :=
  (lowerDropLift (displayApex P f)).lift_parameter _ _ (congrArg (fun map => map.apply point.1)
    ((displayed P).backward_over (P f).apex))

private theorem rawToClock_member {d : Nat} (point : (RawClock P f).At d) :
    (lowerDrop (displayApex P f)).value.apply ((rawToClock P f).apply point) =
      ((displayed P).read (P f).apex).backward.apply point.1 :=
  (lowerDropLift (displayApex P f)).lift_value _ _ (congrArg (fun map => map.apply point.1)
    ((displayed P).backward_over (P f).apex))

private def clockToRaw : Map (clocked (displayApex P f)).family.total (RawClock P f) :=
  (argumentClock (displayApex P f)).thenMap (cylinderMap ((displayed P).read (P f).apex).forward)

/-- The chosen display only changes the naming of the native member.
    The complete original clock coordinate is unchanged. -/
def clockIso : Iso (clocked (displayApex P f)).family.total (RawClock P f) where
  forward := clockToRaw P f
  backward := rawToClock P f
  backward_forward point := by
    apply (lowerDropLift (displayApex P f)).ext
    · exact (rawToClock_parameter P f _).trans (Prod.ext
        (congrArg (fun map => map.apply ((lowerDrop (displayApex P f)).value.apply point))
          ((displayed P).over (P f).apex)) rfl)
    · exact (rawToClock_member P f _).trans (((displayed P).read (P f).apex).backward_forward _)
  forward_backward point :=
    Prod.ext ((congrArg ((displayed P).read (P f).apex).forward.apply (rawToClock_member P f point)).trans
      (((displayed P).read (P f).apex).forward_backward point.1))
      (congrArg (fun time : (Cylinder (Index (apex P f))).At _ => time.2) (rawToClock_parameter P f point))

/-- Rename just the requested target member in the displayed matching request. -/
def requestsIso : Iso
    ((displayTarget P (Y := Y)).family.projection.pullback (evaluate (P f).indexLine)) (ClockRequests P f) where
  forward := {
    apply point := ⟨(point.val.1, ((displayed P).read Y).forward.apply point.val.2),
      (congrArg (fun map => map.apply point.val.2) ((displayed P).over Y)).trans point.property⟩
    natural point sub := Subtype.ext (Prod.ext rfl (((displayed P).read Y).forward.natural point.val.2 sub)) }
  backward := {
    apply point := ⟨(point.val.1, ((displayed P).read Y).backward.apply point.val.2),
      (congrArg (fun map => map.apply point.val.2) ((displayed P).backward_over Y)).trans point.property⟩
    natural point sub := Subtype.ext (Prod.ext rfl (((displayed P).read Y).backward.natural point.val.2 sub)) }
  backward_forward point := Subtype.ext (Prod.ext rfl (((displayed P).read Y).backward_forward point.val.2))
  forward_backward point := Subtype.ext (Prod.ext rfl (((displayed P).read Y).forward_backward point.val.2))

private theorem displayed_line {d : Nat} (point : (displayApex P f).family.total.At d) :
    ((displayed P).read Y).forward.apply ((displayed P).motions.value f |>.apply point) =
      (P f).totalLine.apply (((displayed P).read (P f).apex).forward.apply point) :=
  ((displayed P).read Y).forward_backward _

theorem clockIso_commutes {d : Nat} (point : (clocked (displayApex P f)).family.total.At d) :
    (RawMatching P f).apply ((clockIso P f).forward.apply point) =
      (requestsIso P f).forward.apply ((Matching P f).apply point) := by
  apply Subtype.ext
  refine Prod.ext (Prod.ext ?_ rfl) ?_
  · exact congrArg (fun map => map.apply ((lowerDrop (displayApex P f)).value.apply point))
      ((displayed P).over (P f).apex)
  · let clock := (argumentClock (displayApex P f)).apply point
    have evaluates := eval_apply ((displayed P).motions.value f) clock
    have renames := (evaluateCube_map ((displayed P).read Y).forward
      ((displayed P).motions.value f |>.apply clock.1) clock.2).trans
        (congrArg (fun line => evaluateCube (Total (target (carrier := carrier) (Y := Y))) line clock.2)
          (displayed_line P f clock.1))
    exact ((congrArg ((displayed P).read Y).forward.apply evaluates).trans renames).symm

private def uniformThroughCharts {A D E F : Context.{u}} {small : Map A E} {large : Map D F}
    (domain : Iso A D) (base : Iso E F)
    (commutes : ∀ {d} (point : A.At d), large.apply (domain.forward.apply point) = base.forward.apply (small.apply point))
    (uniform : UniformFillers (over := large) cof) : UniformFillers (over := small) cof :=
  UniformFillers.retract {
    intoDomain := domain.forward
    backDomain := domain.backward
    intoBase := base.forward
    backBase := base.backward
    intoSquare := commutes
    backSquare point := (base.backward_forward (small.apply (domain.backward.apply point))).symm.trans
      ((congrArg base.backward.apply (commutes (domain.backward.apply point)).symm).trans
        (congrArg (fun value => base.backward.apply (large.apply value)) (domain.forward_backward point)))
    domainCancel := domain.backward_forward
    baseCancel := base.backward_forward } uniform

/-- An arbitrary native strict arrow needs ordinary cap matching and
    target-only evaluation fillers. This returns the actual displayed
    comparison used by the mixed history theorem. -/
def uniform (ordinaryFill : UniformFillers (over := matchingArgument (ordinary (carrier := carrier) f)) cof)
    (trajectoryFill : UniformFillers (over := trackMatching P f) cof) :
    UniformFillers (over := Matching P f) cof :=
  uniformThroughCharts (clockIso P f) (requestsIso P f) (clockIso_commutes P f)
    (rawUniform P f ordinaryFill trajectoryFill)

private def inverseChart {A D : Context.{u}} (original : Iso A D) : Iso D A :=
  ⟨original.backward, original.forward, original.forward_backward, original.backward_forward⟩

def rawUniformOfDisplayed (fills : UniformFillers (over := Matching P f) cof) :
    UniformFillers (over := RawMatching P f) cof :=
  uniformThroughCharts (inverseChart (clockIso P f)) (inverseChart (requestsIso P f))
    (fun point => ((requestsIso P f).backward_forward _).symm.trans
      ((congrArg (requestsIso P f).backward.apply (clockIso_commutes P f ((clockIso P f).backward.apply point)).symm).trans
        (congrArg (fun value => (requestsIso P f).backward.apply ((RawMatching P f).apply value))
          ((clockIso P f).forward_backward point)))) fills

end Displayed

section LowerGraph

private abbrev graph := carrier.map (P f).graph
private abbrev OrdinaryRequests :=
  (target (carrier := carrier) (Y := Y)).projection.value.pullback (moved f).index.value

private abbrev lowerClock {d : Nat} : (representable 1).At d := RelativeMapHomotopy.endPosition false

private theorem index_at_graph {d : Nat} (point : (Index (source (carrier := carrier) (X := X))).At d) :
    (evaluate (P f).indexLine).apply ((graph P f).index.value.apply point, lowerClock) =
      (moved f).index.value.apply point := by
  have line := congrArg (fun map => map.apply point) (P f).index_graph
  exact (eval_apply (P f).indexLine ((graph P f).index.value.apply point, lowerClock)).trans
    ((congrArg (fun total => evaluateCube (Index (target (carrier := carrier) (Y := Y))) total lowerClock) line).trans
      (evaluateCube_constant _ ((moved f).index.value.apply point) lowerClock))

private def lowerRequest : Map (OrdinaryRequests (carrier := carrier) f) (ClockRequests P f) where
  apply point := ⟨(((graph P f).index.value.apply point.val.1, lowerClock), point.val.2),
    point.property.trans (index_at_graph P f point.val.1).symm⟩
  natural point sub := Subtype.ext (Prod.ext (Prod.ext ((graph P f).index.value.natural point.val.1 sub) rfl) rfl)

private def lowerMember : Map (Total (source (carrier := carrier) (X := X))) (RawClock P f) where
  apply point := ((graph P f).total.value.apply point, lowerClock)
  natural point sub := Prod.ext ((graph P f).total.value.natural point sub) rfl

private theorem lower_square {d : Nat} (point : (Total (source (carrier := carrier) (X := X))).At d) :
    (RawMatching P f).apply ((lowerMember P f).apply point) =
      (lowerRequest P f).apply ((matchingArgument (ordinary (carrier := carrier) f)).apply point) := by
  apply Subtype.ext
  refine Prod.ext (Prod.ext ((graph P f).commutes_at point).symm rfl) ?_
  have line := congrArg (fun map => map.apply point) (P f).total_graph
  exact (congrArg (fun total => evaluateCube (Total (target (carrier := carrier) (Y := Y))) total lowerClock) line).trans
    (evaluateCube_constant _ ((moved f).total.value.apply point) lowerClock)

private abbrev OnLowerGraph := (RawMatching P f).pullback (lowerRequest P f)

private def putOnLower : Map (Total (source (carrier := carrier) (X := X))) (OnLowerGraph P f) where
  apply point := ⟨((matchingArgument (ordinary (carrier := carrier) f)).apply point, (lowerMember P f).apply point),
    lower_square P f point⟩
  natural point sub := Subtype.ext (Prod.ext ((matchingArgument (ordinary (carrier := carrier) f)).natural point sub)
    ((lowerMember P f).natural point sub))

private def readOnLower : Map (OnLowerGraph P f) (Total (source (carrier := carrier) (X := X))) where
  apply point := (left P f).total.value.apply point.val.2.1
  natural point sub := (left P f).total.value.natural point.val.2.1 sub

private theorem graph_left_index :
    (graph P f).index.value.thenMap (left P f).index.value = Map.identityMap (Index (source (carrier := carrier) (X := X))) :=
  (congrArg (fun arrow => arrow.index.value) (carrier.map_comp (P f).graph (P f).left)).symm.trans
    ((congrArg (fun arrow => (carrier.map arrow).index.value) (P f).graph_left).trans
      (congrArg (fun arrow => arrow.index.value) (carrier.map_id X)))

private theorem graph_left_total :
    (graph P f).total.value.thenMap (left P f).total.value = Map.identityMap (Total (source (carrier := carrier) (X := X))) :=
  (congrArg (fun arrow => arrow.total.value) (carrier.map_comp (P f).graph (P f).left)).symm.trans
    ((congrArg (fun arrow => (carrier.map arrow).total.value) (P f).graph_left).trans
      (congrArg (fun arrow => arrow.total.value) (carrier.map_id X)))

private theorem readOnLower_reads {d : Nat} (point : (OnLowerGraph P f).At d) :
    (matchingArgument (ordinary (carrier := carrier) f)).apply ((readOnLower P f).apply point) = point.val.1 := by
  have readsIndex : (apex P f).projection.value.apply point.val.2.1 =
      (graph P f).index.value.apply point.val.1.val.1 :=
    congrArg (fun request => request.val.1.1) point.property
  have readsClock : point.val.2.2 = lowerClock := congrArg (fun request => request.val.1.2) point.property
  have readsValue : evaluateCube (Total (target (carrier := carrier) (Y := Y))) ((P f).totalLine.apply point.val.2.1)
      point.val.2.2 = point.val.1.val.2 := congrArg (fun request => request.val.2) point.property
  apply Subtype.ext
  refine Prod.ext (((left P f).commutes_at point.val.2.1).symm.trans
    ((congrArg (left P f).index.value.apply readsIndex).trans
      (congrArg (fun map => map.apply point.val.1.val.1) (graph_left_index P f)))) ?_
  have endpointRead := congrArg (fun map => map.apply point.val.2.1) (P f).total_lower
  exact endpointRead.symm.trans
    ((evaluateCube_endpoint (Total (target (carrier := carrier) (Y := Y))) ((P f).totalLine.apply point.val.2.1) false).symm.trans
      ((congrArg (evaluateCube (Total (target (carrier := carrier) (Y := Y))) ((P f).totalLine.apply point.val.2.1))
        readsClock.symm).trans readsValue))

/-- Ordinary matching is a retract of clock matching pulled back to
    the stationary graph at the original lower endpoint. This works
    for any admitted class of exterior extents. -/
def ordinaryUniformOfRaw (fills : UniformFillers (over := RawMatching P f) cof) :
    UniformFillers (over := matchingArgument (ordinary (carrier := carrier) f)) cof :=
  UniformFillers.retract (larger := (RawMatching P f).pullbackProjection (lowerRequest P f)) {
    intoDomain := putOnLower P f
    backDomain := readOnLower P f
    intoBase := Map.identityMap _
    backBase := Map.identityMap _
    intoSquare _ := rfl
    backSquare := readOnLower_reads P f
    domainCancel point := congrArg (fun map => map.apply point) (graph_left_total P f)
    baseCancel _ := rfl } (fills.pullback (lowerRequest P f))

/-- The same necessary condition applies to the actual displayed native clock. -/
def ordinaryUniform (fills : UniformFillers (over := Matching P f) cof) :
    UniformFillers (over := matchingArgument (ordinary (carrier := carrier) f)) cof :=
  ordinaryUniformOfRaw P f (rawUniformOfDisplayed P f fills)


/-- Once target trajectory evaluation has uniform fillers, the
    remaining uniformity condition on the original clock is precisely
    ordinary relative matching at its lower source cap. -/
theorem uniform_iff_ordinary (trajectoryFill : UniformFillers (over := trackMatching P f) cof) :
    Nonempty (UniformFillers (over := Matching P f) cof) ↔
      Nonempty (UniformFillers (over := matchingArgument (ordinary (carrier := carrier) f)) cof) :=
  ⟨fun ⟨fills⟩ => ⟨ordinaryUniform P f fills⟩,
    fun ⟨fills⟩ => ⟨uniform P f fills trajectoryFill⟩⟩

end LowerGraph

end
end NatCubical.Glue.Sections.SignatureNativeClockMatchingFactorization
