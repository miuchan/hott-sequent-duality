import CubicalSignatureNativeBooleanPathBodyGraph
import CubicalSignatureNativeDependentPathNames
import CubicalSignatureNativePrefixDisplayPresentation
import CubicalSignatureNativePiClockReindex
import CubicalSignatureNativeVertexExtentFilling
import CubicalSignatureNativeThinIndexClockSections
import CubicalSignatureNativeClockPrescriptionForPaths

namespace NatCubical.Glue.Sections.SignatureNativeMovingIndexClockTable

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (indices)
open SignatureNativePrefixDisplayPresentation (native)
open SignatureNativePrefixPaths (Name)
open SignatureNativeDependentSortDisplays (ofDisplay sigmaIso)
open SignatureNativeNonSingletonEndpointUniformExample (labels)
open SignatureNativeBooleanPathBodyGraph (tablePaths realizeBody pathBodyIso)
open SignatureNativePiClockComparison (evaluate evaluate_pre evaluate_post evaluate_signed clocked lowerDrop lowerDropLift argumentClock
  GraphArguments SignedChoiceAgreement signedRequest)
open SignatureNativePiClockReindex (originalClock)
open SignatureNativeCodeLinePullbacks (Cylinder endpointMap)
open SignatureNativeCodeLineGeometry (cylinderMap)
open SignatureNativeThinIndexClockSections (signedMap signed_base_read SignedRequest)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths constant endpoint applyPaths)
open BrownDenominators (UniformFillers)
open CubicalMaps (Iso)
open DependentProduct (ArgumentSection matchingArgument)
open VertexLabelKernel (Vertex pre evaluate_subst pre_congruent)

noncomputable section
set_option maxHeartbeats 1800000

variable {B : Context.{0}} (I : Fibrant.{1,0} B)

abbrev model := ofDisplay I (labels I.family.total)
abbrev nativePrefix := Prefix.native B
abbrev identity := (nativePrefix (B := B)).models.id (model I)
abbrev path := (nativePrefix (B := B)).paths (identity I)
abbrev display := native (nativePrefix (B := B)).paths
abbrev earlier := (display (B := B)).family (model I)
abbrev apex := (display (B := B)).family (path I).apex
abbrev IndexApex := (path I).apex.index.family.total
abbrev tables := tablePaths (IndexApex I)

private abbrev rawTarget := (model I).total.family.total
private abbrev rawApex := (path I).apex.total.family.total
private abbrev labelBody := labels I.family.total
private abbrev rawLabel := sigmaIso I (labelBody I)
private abbrev putApex := ((display (B := B)).read (path I).apex).backward
private abbrev getApex := ((display (B := B)).read (path I).apex).forward

/-- The original displayed member is presented by its independent Boolean
    table over the actual decoded index. -/
def targetChart : Iso (earlier I).family.total (labelBody I).family.total where
  forward := ((display (B := B)).read (model I)).forward.thenMap (rawLabel I).backward
  backward := (rawLabel I).forward.thenMap ((display (B := B)).read (model I)).backward
  backward_forward point :=
    (congrArg ((display (B := B)).read (model I)).backward.apply
      ((rawLabel I).forward_backward (((display (B := B)).read (model I)).forward.apply point))).trans
      (((display (B := B)).read (model I)).backward_forward point)
  forward_backward point :=
    (congrArg (rawLabel I).backward.apply
      (((display (B := B)).read (model I)).forward_backward ((rawLabel I).forward.apply point))).trans
      ((rawLabel I).backward_forward point)

theorem targetChart_project :
    (targetChart I).forward.thenMap (labelBody I).family.projection = (earlier I).family.projection := by
  change ((display (B := B)).read (model I)).forward.thenMap (model I).projection.value = (earlier I).family.projection
  exact (display (B := B)).over (model I)

private abbrev line := (path I).indexLine
private abbrev relativeChart := pathBodyIso (line I)
private abbrev RawRequest := (applyPaths (labelBody I).family.projection).pullback (line I)

private def readRaw : Map (rawApex I) (RawRequest I) where
  apply point := ⟨((path I).apex.projection.value.apply point,
    (rawLabel I).backward.apply ((path I).totalLine.apply point)),
    congrArg (fun map => map.apply point) (path I).projects⟩
  natural point sub := Subtype.ext (Prod.ext ((path I).apex.projection.value.natural point sub)
    (((path I).totalLine.thenMap (applyPaths (rawLabel I).backward)).natural point sub))

private def toWhole : Map (tables I).family.total (paths (rawTarget I)) :=
  (realizeBody (line I)).thenMap (applyPaths (rawLabel I).forward)

private def nativeName : Name ((nativePrefix (B := B)).carrier.map (identity I))
    ((nativePrefix (B := B)).carrier.map (path I).left) (line I) (tables I).family.total where
  index := (tables I).family.projection
  value := (toWhole I).thenMap (endpoint (rawTarget I) false)
  line := toWhole I
  over := Map.equal_of_apply_eq fun point =>
    congrArg (fun map => map.apply point.1) (path I).index_lower
  starts := rfl
  projects := rfl

private abbrev nameRaw := (path I).read (nativeName I)
private abbrev readTables := (readRaw I).thenMap (relativeChart I).backward

private theorem readRaw_name :
    (nameRaw I).thenMap (readRaw I) = (relativeChart I).forward := by
  apply Map.equal_of_apply_eq
  intro d point
  refine Subtype.ext (Prod.ext ?_ ?_)
  · exact congrArg (fun map => map.apply point) ((path I).read_index (nativeName I))
  · exact (congrArg (rawLabel I).backward.apply (congrArg (fun map => map.apply point) ((path I).read_line (nativeName I)))).trans
      ((rawLabel I).backward_forward ((realizeBody (line I)).apply point))

private theorem named_trajectory :
    (readTables I).thenMap (toWhole I) = (path I).totalLine := by
  apply Map.equal_of_apply_eq
  intro d point
  have reads := congrArg (fun pair => pair.val.2) ((relativeChart I).forward_backward ((readRaw I).apply point))
  exact (congrArg (rawLabel I).forward.apply reads).trans
    ((rawLabel I).forward_backward ((path I).totalLine.apply point))

private theorem named_index :
    (readTables I).thenMap (tables I).family.projection = (path I).apex.projection.value :=
  Map.equal_of_apply_eq fun point => congrArg (fun req => req.val.1) ((relativeChart I).forward_backward ((readRaw I).apply point))

private theorem nameReadRaw : (readTables I).thenMap (nameRaw I) = Map.identityMap (rawApex I) := by
  apply (path I).ext
  · exact (congrArg (readTables I).thenMap ((path I).read_index (nativeName I))).trans (named_index I)
  · exact (congrArg (readTables I).thenMap ((path I).read_left (nativeName I))).trans
      ((congrArg (fun map => map.thenMap (endpoint (rawTarget I) false)) (named_trajectory I)).trans (path I).total_lower)
  · exact (congrArg (readTables I).thenMap ((path I).read_line (nativeName I))).trans (named_trajectory I)

/-- A member of the actual native path-apex argument family is the full
    two-slice Boolean table over its retained, possibly moving index. -/
def apexChart : Iso (apex I).family.total (tables I).family.total where
  forward := (getApex I).thenMap (readTables I)
  backward := (nameRaw I).thenMap (putApex I)
  backward_forward point :=
    (congrArg (fun (map : Map (rawApex I) (rawApex I)) => (putApex I).apply (map.apply ((getApex I).apply point))) (nameReadRaw I)).trans
      (((display (B := B)).read (path I).apex).backward_forward point)
  forward_backward point :=
    (congrArg (readTables I).apply (((display (B := B)).read (path I).apex).forward_backward ((nameRaw I).apply point))).trans
      ((congrArg (fun (map : Map (tables I).family.total (RawRequest I)) => (relativeChart I).backward.apply (map.apply point)) (readRaw_name I)).trans
        ((relativeChart I).backward_forward point))

theorem apexChart_project :
    (apexChart I).forward.thenMap (tables I).family.projection = (apex I).family.projection :=
  (congrArg (getApex I).thenMap (named_index I)).trans ((display (B := B)).over (path I).apex)

theorem apexChart_trajectory :
    ((display (B := B)).motions.value (identity I)).thenMap (applyPaths (targetChart I).forward) =
      (apexChart I).forward.thenMap (realizeBody (line I)) := by
  apply Map.equal_of_apply_eq
  intro d point
  let raw := (getApex I).apply point
  let value := (path I).totalLine.apply raw
  have reads : (realizeBody (line I)).apply ((readTables I).apply raw) = (rawLabel I).backward.apply value :=
    congrArg (fun pair => pair.val.2) ((relativeChart I).forward_backward ((readRaw I).apply raw))
  change (rawLabel I).backward.apply
      (((display (B := B)).read (model I)).forward.apply (((display (B := B)).read (model I)).backward.apply value)) =
    (realizeBody (line I)).apply ((readTables I).apply raw)
  exact (congrArg (rawLabel I).backward.apply (((display (B := B)).read (model I)).forward_backward value)).trans reads.symm

private def clockTruth {d : Nat} (clock : (representable 1).At d) (vertex : Vertex d) : Bool :=
  Quot.lift (fun map : BoundSides.CubeSub 1 d => pre map vertex 0)
    (fun _ _ same => congrArg (fun value => value 0) (pre_congruent same vertex)) clock

private theorem clockTruth_natural {d e : Nat} (clock : (representable 1).At d)
    (sub : BoundSides.CubeSub d e) (vertex : Vertex e) :
    clockTruth ((representable 1).restrict clock sub) vertex = clockTruth clock (pre sub vertex) := by
  induction clock using Quot.ind with
  | mk raw => exact evaluate_subst (raw 0) sub vertex

private def slice (time : Bool) (value : Bool × Bool) : Bool := if time then value.2 else value.1

private abbrev clockMove := originalClock (display (B := B)).endpoint (display (B := B)).motions (identity I)
private abbrev baseMotion := evaluate (line I)
/-- Actual native matching requests, keeping the full index path and the
    independent generalized clock alongside the requested argument. -/
abbrev ClockRequests := (earlier I).family.projection.pullback (baseMotion I)

private abbrev clockProjection := (clocked (apex I)).family.projection
private abbrev projectRequest := (earlier I).family.projection.pullbackProjection (baseMotion I)
private abbrev forgetRequested := (earlier I).family.projection.pullbackForget (baseMotion I)
private abbrev givenTable := (forgetRequested I).thenMap (targetChart I).forward
private abbrev readClockTable := (lowerDrop (apex I)).value.thenMap (apexChart I).forward

private theorem clocked_slice {d : Nat} (point : (clocked (apex I)).family.total.At d) (vertex : Vertex d) :
    ((targetChart I).forward.apply ((clockMove I).value.apply point)).2 vertex =
      slice (clockTruth ((clockProjection I).apply point).2 vertex) (((readClockTable I).apply point).2 vertex) := by
  let clock := (argumentClock (apex I)).apply point
  let coordinate := ((targetChart I).forward).apply ((clockMove I).value.apply point)
  have reads : coordinate =
      (evaluate (realizeBody (line I))).apply (((readClockTable I).apply point), ((clockProjection I).apply point).2) :=
    (congrArg (fun map => map.apply clock) (evaluate_post ((display (B := B)).motions.value (identity I))
      (targetChart I).forward)).symm.trans
      ((congrArg (fun map => (evaluate map).apply clock) (apexChart_trajectory I)).trans
        (congrArg (fun map => map.apply clock) (evaluate_pre (apexChart I).forward (realizeBody (line I)))))
  refine (congrArg (fun value : (labelBody I).family.total.At d => value.2 vertex) reads).trans ?_
  generalize ((clockProjection I).apply point).2 = time
  induction time using Quot.ind with
  | mk raw => rfl

private theorem apexChart_backward_project {d : Nat} (table : (tables I).family.total.At d) :
    (apex I).family.projection.apply ((apexChart I).backward.apply table) = table.1 :=
  (congrArg (fun map => map.apply ((apexChart I).backward.apply table)) (apexChart_project I)).symm.trans
    (congrArg Sigma.fst ((apexChart I).forward_backward table))

private def joinSlices : Map (labels (ClockRequests I)).family.total (tables I).family.total where
  apply point := ⟨point.1.val.1.1, fun vertex =>
    let given := ((givenTable I).apply point.1).2 vertex
    if clockTruth point.1.val.1.2 vertex then (point.2 vertex, given) else (given, point.2 vertex)⟩
  natural point sub := by
    refine Sigma.ext rfl (heq_of_eq ?_)
    funext vertex
    have given := congrArg (fun item : (labelBody I).family.total.At _ => item.2 vertex)
      ((givenTable I).natural point.1 sub)
    have clockRead := clockTruth_natural point.1.val.1.2 sub vertex
    change (if clockTruth point.1.val.1.2 (pre sub vertex) then
      (point.2 (pre sub vertex), ((givenTable I).apply point.1).2 (pre sub vertex)) else
      (((givenTable I).apply point.1).2 (pre sub vertex), point.2 (pre sub vertex))) =
      (if clockTruth ((Cylinder (IndexApex I)).restrict point.1.val.1 sub).2 vertex then
      (point.2 (pre sub vertex), ((givenTable I).apply ((ClockRequests I).restrict point.1 sub)).2 vertex) else
      (((givenTable I).apply ((ClockRequests I).restrict point.1 sub)).2 vertex, point.2 (pre sub vertex)))
    change ((givenTable I).apply point.1).2 (pre sub vertex) =
      ((givenTable I).apply ((ClockRequests I).restrict point.1 sub)).2 vertex at given
    change clockTruth ((Cylinder (IndexApex I)).restrict point.1.val.1 sub).2 vertex =
      clockTruth point.1.val.1.2 (pre sub vertex) at clockRead
    rw [clockRead, given]

private def takeArgument : Map (labels (ClockRequests I)).family.total (apex I).family.total :=
  (joinSlices I).thenMap (apexChart I).backward

private def takeClock : Map (labels (ClockRequests I)).family.total (Cylinder (IndexApex I)) :=
  (labels (ClockRequests I)).family.projection.thenMap (projectRequest I)

private theorem joins_over {d : Nat} (point : (labels (ClockRequests I)).family.total.At d) :
    (apex I).family.projection.apply ((takeArgument I).apply point) = ((takeClock I).apply point).1 :=
  apexChart_backward_project I ((joinSlices I).apply point)

private def joinClock : Map (labels (ClockRequests I)).family.total (clocked (apex I)).family.total :=
  liftMap (lowerDropLift (apex I)) (takeClock I) (takeArgument I) (joins_over I)

private theorem joinClock_site {d : Nat} (point : (labels (ClockRequests I)).family.total.At d) :
    (clockProjection I).apply ((joinClock I).apply point) = point.1.val.1 :=
  (lowerDropLift (apex I)).lift_parameter _ _ (joins_over I point)

private theorem joinClock_table {d : Nat} (point : (labels (ClockRequests I)).family.total.At d) :
    (readClockTable I).apply ((joinClock I).apply point) = (joinSlices I).apply point :=
  (congrArg (apexChart I).forward.apply ((lowerDropLift (apex I)).lift_value _ _ (joins_over I point))).trans
    ((apexChart I).forward_backward ((joinSlices I).apply point))

private theorem joinClock_requested {d : Nat} (point : (labels (ClockRequests I)).family.total.At d) :
    (clockMove I).value.apply ((joinClock I).apply point) = point.1.val.2 := by
  apply (fun left right same =>
    ((targetChart I).backward_forward left).symm.trans
      ((congrArg (targetChart I).backward.apply same).trans ((targetChart I).backward_forward right)))
  refine Sigma.ext ?_ (heq_of_eq ?_)
  · let actual := (clockMove I).value.apply ((joinClock I).apply point)
    have left := congrArg (fun (map : Map (earlier I).family.total I.family.total) => map.apply actual)
      (targetChart_project I)
    have right := congrArg (fun (map : Map (earlier I).family.total I.family.total) => map.apply point.1.val.2)
      (targetChart_project I)
    exact left.trans (((clockMove I).over ((joinClock I).apply point)).trans
      ((congrArg (baseMotion I).apply (joinClock_site I point)).trans (point.1.property.symm.trans right.symm)))

  · funext vertex
    refine (clocked_slice I ((joinClock I).apply point) vertex).trans ?_
    rw [joinClock_site I point, joinClock_table I point]
    change slice (clockTruth point.1.val.1.2 vertex)
      (if clockTruth point.1.val.1.2 vertex then (point.2 vertex, ((givenTable I).apply point.1).2 vertex) else
        (((givenTable I).apply point.1).2 vertex, point.2 vertex)) = ((givenTable I).apply point.1).2 vertex
    cases clockTruth point.1.val.1.2 vertex <;> rfl

private theorem joinClock_matches {d : Nat} (point : (labels (ClockRequests I)).family.total.At d) :
    (matchingArgument (clockMove I)).apply ((joinClock I).apply point) = point.1 :=
  Subtype.ext (Prod.ext (joinClock_site I point) (joinClock_requested I point))

private def splitClock : Map (clocked (apex I)).family.total (labels (ClockRequests I)).family.total where
  apply point := ⟨(matchingArgument (clockMove I)).apply point, fun vertex =>
    slice (!clockTruth ((clockProjection I).apply point).2 vertex) (((readClockTable I).apply point).2 vertex)⟩
  natural point sub := by
    refine Sigma.ext ((matchingArgument (clockMove I)).natural point sub) (heq_of_eq ?_)
    funext vertex
    have clockRead := congrArg (fun position => clockTruth position.2 vertex) ((clockProjection I).natural point sub)
    have labelRead := congrArg (fun value : (tables I).family.total.At _ => value.2 vertex)
      ((readClockTable I).natural point sub)
    change slice (!clockTruth ((clockProjection I).apply point).2 (pre sub vertex))
      (((readClockTable I).apply point).2 (pre sub vertex)) =
      slice (!clockTruth ((clockProjection I).apply ((clocked (apex I)).family.total.restrict point sub)).2 vertex)
        (((readClockTable I).apply ((clocked (apex I)).family.total.restrict point sub)).2 vertex)
    exact (congrArg (fun time => slice (!time) (((readClockTable I).apply point).2 (pre sub vertex)))
      ((clockTruth_natural ((clockProjection I).apply point).2 sub vertex).symm.trans clockRead)).trans
      (congrArg (slice (!clockTruth ((clockProjection I).apply ((clocked (apex I)).family.total.restrict point sub)).2 vertex)) labelRead)

private theorem split_join {d : Nat} (point : (labels (ClockRequests I)).family.total.At d) :
    (splitClock I).apply ((joinClock I).apply point) = point := by
  refine Sigma.ext (joinClock_matches I point) (heq_of_eq ?_)
  funext vertex
  change slice (!clockTruth ((clockProjection I).apply ((joinClock I).apply point)).2 vertex)
    (((readClockTable I).apply ((joinClock I).apply point)).2 vertex) = point.2 vertex
  rw [joinClock_site I point, joinClock_table I point]
  change slice (!clockTruth point.1.val.1.2 vertex)
    (if clockTruth point.1.val.1.2 vertex then (point.2 vertex, ((givenTable I).apply point.1).2 vertex) else
      (((givenTable I).apply point.1).2 vertex, point.2 vertex)) = point.2 vertex
  cases clockTruth point.1.val.1.2 vertex <;> rfl

private theorem join_split {d : Nat} (point : (clocked (apex I)).family.total.At d) :
    (joinClock I).apply ((splitClock I).apply point) = point := by
  apply (lowerDropLift (apex I)).ext
  · exact joinClock_site I ((splitClock I).apply point)
  · let original := (lowerDrop (apex I)).value.apply point
    let rebuilt := (joinClock I).apply ((splitClock I).apply point)
    suffices reads : (readClockTable I).apply rebuilt = (readClockTable I).apply point from
      (((apexChart I).backward_forward ((lowerDrop (apex I)).value.apply rebuilt)).symm.trans
        ((congrArg (apexChart I).backward.apply reads).trans ((apexChart I).backward_forward original)))
    refine (joinClock_table I ((splitClock I).apply point)).trans ?_
    refine Sigma.ext ?_ (heq_of_eq ?_)
    · exact ((lowerDrop (apex I)).over point).symm.trans
        (congrArg (fun map => map.apply original) (apexChart_project I)).symm
    · funext vertex
      change (if clockTruth ((clockProjection I).apply point).2 vertex then
        (slice (!clockTruth ((clockProjection I).apply point).2 vertex) (((readClockTable I).apply point).2 vertex),
          ((targetChart I).forward.apply ((clockMove I).value.apply point)).2 vertex) else
        (((targetChart I).forward.apply ((clockMove I).value.apply point)).2 vertex,
          slice (!clockTruth ((clockProjection I).apply point).2 vertex) (((readClockTable I).apply point).2 vertex))) =
        ((readClockTable I).apply point).2 vertex
      rw [clocked_slice I point vertex]
      cases clockTruth ((clockProjection I).apply point).2 vertex <;> rfl

/-- Actual clock matching is the projection of one independent Boolean
    table. This chart is natural in every generalized cubical clock. -/
def clockMatchingIso :
    Iso (clocked (apex I)).family.total (labels (ClockRequests I)).family.total :=
  ⟨splitClock I, joinClock I, join_split I, split_join I⟩

theorem clockMatchingIso_reads :
    (clockMatchingIso I).forward.thenMap (labels (ClockRequests I)).family.projection =
      matchingArgument (clockMove I) := rfl

/-- The original clock matching for a genuinely varying index has
    uniform original-face fills by the independent remaining table. -/
def clockUniform (cof : Cofibrations) : UniformFillers (over := matchingArgument (clockMove I)) cof :=
  UniformFillers.retract (larger := (labels (ClockRequests I)).family.projection) {
    intoDomain := (clockMatchingIso I).forward
    backDomain := (clockMatchingIso I).backward
    intoBase := Map.identityMap _
    backBase := Map.identityMap _
    intoSquare _ := rfl
    backSquare := joinClock_matches I
    domainCancel := join_split I
    baseCancel _ := rfl } (SignatureNativeVertexExtentFilling.uniform cof false)

private abbrev draw := (display (B := B)).endpoint.change (path I).graph
private abbrev finish := (display (B := B)).endpoint.change (identity I)
private abbrev trajectory := (display (B := B)).motions.value (identity I)
private abbrev drawBase := (indices (nativePrefix (B := B)).paths).change (path I).graph

private def duplicate : Map (ClockRequests I) (labels (ClockRequests I)).family.total where
  apply point := ⟨point, ((givenTable I).apply point).2⟩
  natural point sub := Sigma.ext rfl (heq_of_eq
    (congrArg (fun value : (labelBody I).family.total.At _ => value.2) ((givenTable I).natural point sub)))

/-- Select the remaining slice by duplicating the requested table. It
    remains independent of the generalized clock and moving index. -/
def chosen : ArgumentSection (clockMove I) where
  choose := (duplicate I).thenMap (joinClock I)
  reads := Map.equal_of_apply_eq fun point => joinClock_matches I ((duplicate I).apply point)

private def ordinaryLift : (finish I).Lift where
  lift _ value _ := value
  lift_parameter _ _ fits := fits
  lift_value _ value _ := congrArg (fun map => map.apply value) ((display (B := B)).endpoint.map_id (model I))
  ext := by
    intro d first next _ names
    let read (v : (earlier I).family.total.At d) :=
      congrArg (fun (map : Map (earlier I).family.total (earlier I).family.total) => map.apply v)
        ((display (B := B)).endpoint.map_id (model I))
    exact (read first).symm.trans (names.trans (read next))

abbrev ordinary := ArgumentSection.ofLift (ordinaryLift I)

private theorem chart_graph {d : Nat} (value : (earlier I).family.total.At d) :
    (apexChart I).forward.apply ((draw I).value.apply value) =
      ⟨(drawBase I).apply ((earlier I).family.projection.apply value), fun vertex =>
        (((targetChart I).forward.apply value).2 vertex, ((targetChart I).forward.apply value).2 vertex)⟩ := by
  let seen : (tables I).family.total.At d := ⟨(drawBase I).apply ((earlier I).family.projection.apply value),
    fun vertex => (((targetChart I).forward.apply value).2 vertex, ((targetChart I).forward.apply value).2 vertex)⟩
  apply (fun same =>
    ((relativeChart I).backward_forward _).symm.trans
      ((congrArg (relativeChart I).backward.apply same).trans ((relativeChart I).backward_forward seen)))
  refine Subtype.ext (Prod.ext ?_ ?_)
  · exact (congrArg (fun map => map.apply ((draw I).value.apply value)) (apexChart_project I)).trans
      ((draw I).over value)
  · have graph : (trajectory I).apply ((draw I).value.apply value) =
        (constant (earlier I).family.total).apply value :=
      (congrArg (fun map => map.apply value) ((display (B := B)).motions.graph (identity I))).trans
        (congrArg (fun map => (constant (earlier I).family.total).apply (map.apply value))
          ((display (B := B)).endpoint.map_id (model I)))
    have indexLine : (line I).apply seen.1 = (constant I.family.total).apply ((targetChart I).forward.apply value).1 :=
      (congrArg (fun map => map.apply ((earlier I).family.projection.apply value)) (path I).index_graph).trans
        (congrArg (constant I.family.total).apply
          (congrArg (fun map => map.apply value) (targetChart_project I)).symm)
    change (realizeBody (line I)).apply ((apexChart I).forward.apply ((draw I).value.apply value)) =
      (realizeBody (line I)).apply seen
    have read := congrArg (fun (map : Map (apex I).family.total (paths (labelBody I).family.total)) =>
      map.apply ((draw I).value.apply value)) (apexChart_trajectory I)
    have keep : (constant (labelBody I).family.total).apply ((targetChart I).forward.apply value) =
        (realizeBody (line I)).apply seen := by
      refine Sigma.ext indexLine.symm (heq_of_eq ?_)
      funext vertex
      change ((targetChart I).forward.apply value).2 (fun i => vertex i.succ) =
        slice (vertex 0) (((targetChart I).forward.apply value).2 (fun i => vertex i.succ),
          ((targetChart I).forward.apply value).2 (fun i => vertex i.succ))
      cases vertex 0 <;> rfl
    exact read.symm.trans ((congrArg (targetChart I).forward.apply graph).trans
      (((targetChart I).forward.natural value BoundSides.CubeSub.weaken).symm.trans keep))

theorem chosen_graph :
    GraphArguments (line I) (trajectory I) ((display (B := B)).motions.projects (identity I)) (draw I) (finish I)
      (chosen I) (ordinary I) := by
  intro d parameter target clockFits endFits
  let point : (ClockRequests I).At d := ⟨((cylinderMap (drawBase I)).apply parameter, target), clockFits⟩
  let chosenValue := (chosen I).choose.apply point
  have reads : (readClockTable I).apply chosenValue = (apexChart I).forward.apply ((draw I).value.apply target) := by
    refine (joinClock_table I ((duplicate I).apply point)).trans ?_
    refine Eq.trans ?_ (chart_graph I target).symm
    refine Sigma.ext (congrArg (drawBase I).apply endFits.symm) (heq_of_eq ?_)
    funext vertex
    change (if clockTruth parameter.2 vertex then
      (((targetChart I).forward.apply target).2 vertex, ((targetChart I).forward.apply target).2 vertex) else
      (((targetChart I).forward.apply target).2 vertex, ((targetChart I).forward.apply target).2 vertex)) = _
    cases clockTruth parameter.2 vertex <;> rfl
  exact (((apexChart I).backward_forward ((lowerDrop (apex I)).value.apply chosenValue)).symm.trans
    ((congrArg (apexChart I).backward.apply reads).trans ((apexChart I).backward_forward ((draw I).value.apply target))))

private abbrev signBase := signed_base_read (S := indices (nativePrefix (B := B)).paths) (identity I)
private abbrev signLower := signedMap (display (B := B)).endpoint (identity I)

private def insertSign (side : Bool) :
    Map (SignedRequest (display (B := B)).endpoint (identity I) side) (ClockRequests I) where
  apply point := signedRequest (line I) side (signBase I side) point.val.1 point.val.2 point.property
  natural point sub := Subtype.ext (Prod.ext ((endpointMap (IndexApex I) side).natural point.val.1 sub) rfl)

private theorem raw_end (side : Bool) :
    (trajectory I).thenMap (endpoint (earlier I).family.total side) = (signLower I side).value := by
  cases side
  · exact (display (B := B)).motions.lower (identity I)
  · exact (display (B := B)).motions.upper (identity I)

def chosenSigned (side : Bool) : ArgumentSection (signLower I side) where
  choose := ((insertSign I side).thenMap (chosen I).choose).thenMap (lowerDrop (apex I)).value
  reads := Map.equal_of_apply_eq fun point => by
    let here := (insertSign I side).apply point
    let clothed := (chosen I).choose.apply here
    let earlierValue := (lowerDrop (apex I)).value.apply clothed
    have atClock : (argumentClock (apex I)).apply clothed = (endpointMap (apex I).family.total side).apply earlierValue :=
      Prod.ext rfl (congrArg (fun value : (Cylinder (IndexApex I)).At _ => value.2) ((chosen I).parameter here))
    have compare : (clockMove I).value.apply clothed = (signLower I side).value.apply earlierValue :=
      (congrArg (evaluate (trajectory I)).apply atClock).trans
        (congrArg (fun map => map.apply earlierValue) ((evaluate_signed (trajectory I) side).trans (raw_end I side)))
    exact Subtype.ext (Prod.ext (congrArg (fun value : (Cylinder (IndexApex I)).At _ => value.1) ((chosen I).parameter here))
      (compare.symm.trans ((chosen I).argument here)))

theorem chosen_signed (side : Bool) :
    SignedChoiceAgreement (line I) (trajectory I) ((display (B := B)).motions.projects (identity I))
      side (signLower I side) (signBase I side) (chosen I) (chosenSigned I side) :=
  fun _ _ _ => rfl

open SignatureNativeClockPrescriptionForPaths (Compatible exists_choice_iff cofibrations)

private abbrev admittedUniform := clockUniform I (cofibrations (nativePrefix (B := B)) (identity I))

/-- The actual duplicated section proves the exact intersection equations
    for these two original signed choices and the ordinary graph. -/
theorem native_overlap :
    Compatible (nativePrefix (B := B)) (identity I) (ordinary I) (chosenSigned I) :=
  (exists_choice_iff (nativePrefix (B := B)) (identity I) (ordinary I) (chosenSigned I) (admittedUniform I)).mp
    ⟨chosen I, chosen_graph I, chosen_signed I⟩

/-- The general uniform filler on the adjoined original graph produces an
    actual section with the same signed and stationary prescriptions. -/
theorem choice_by_adjoined_filling :
    ∃ selected : ArgumentSection (clockMove I),
      GraphArguments (line I) (trajectory I) ((display (B := B)).motions.projects (identity I)) (draw I) (finish I)
        selected (ordinary I) ∧
      ∀ side, SignedChoiceAgreement (line I) (trajectory I) ((display (B := B)).motions.projects (identity I))
        side (signLower I side) (signBase I side) selected (chosenSigned I side) :=
  (exists_choice_iff (nativePrefix (B := B)) (identity I) (ordinary I) (chosenSigned I) (admittedUniform I)).mpr
    (native_overlap I)

section TripleNames

open SignatureNativeUniverseMappingPaths (readTriples nameTriples model_family triples)

variable {B : Context.{0}} {X Y : Fibrant.{1,0} B}
  (move : FamilyMap X.family.projection Y.family.projection (Map.identityMap B))

private theorem readTriple_cast {d : Nat} (point : (SignatureNativeUniverseMappingPaths.model move).family.family.total.At d) :
    (readTriples move).value.apply point = cast (congrArg (fun family : Fibrant.{1,0} B => family.family.total.At d)
      (model_family move)) point := by
  unfold readTriples
  generalize evidence : model_family move = equal
  clear evidence
  revert equal
  generalize triples move = named
  intro equal
  cases equal
  rfl

end TripleNames

namespace MovingIndex

open SignatureNativeGuardedCellCorners (onePoint)
open SignatureNativeUniverseMappingPaths (literal unpack pack pack_unpack readTriples model_family trajectory)

abbrev base : Context.{0} := onePoint.{1}
abbrev index := labels base
private abbrev move := (identity index).index

private def indexMember (side : Bool) : index.family.total.At 0 := ⟨PUnit.unit, fun _ => side⟩

private def indexLine : (paths index.family.total).At 0 := ⟨PUnit.unit, fun vertex => vertex 0⟩

private def original : (literal move).At 0 :=
  ⟨(indexMember false, indexLine), Subtype.ext (Prod.ext rfl rfl)⟩

/-- An actual native index path has distinct lower and upper Boolean
    labels, while its ambient parameter stays fixed. -/
def moving : (IndexApex index).At 0 :=
  cast (congrArg (fun family : Fibrant.{1,0} base => family.family.total.At 0) (model_family move).symm)
    ((unpack move).apply original)

theorem moving_line : (line index).apply moving = indexLine := by
  have named : (readTriples move).value.apply moving = (unpack move).apply original :=
    (readTriple_cast move moving).trans (cast_cast _ _ _)
  exact (congrArg (SignatureNativeUniverseMappingPaths.trajectory move).line named).trans
    (congrArg (fun value => value.val.2) (pack_unpack move original))

theorem clock_reads (side : Bool) :
    (baseMotion index).apply ((SignatureNativeCodeLinePullbacks.endpointMap (IndexApex index) side).apply moving) =
      indexMember side :=
  (congrArg (fun map => map.apply moving) (evaluate_signed (line index) side)).trans
    ((congrArg (endpoint index.family.total side).apply moving_line).trans (by cases side <;> rfl))

theorem index_moves :
    (baseMotion index).apply ((SignatureNativeCodeLinePullbacks.endpointMap (IndexApex index) false).apply moving) ≠
      (baseMotion index).apply ((SignatureNativeCodeLinePullbacks.endpointMap (IndexApex index) true).apply moving) := by
  rw [clock_reads false, clock_reads true]
  exact fun same => Bool.noConfusion (congrArg (fun point : index.family.total.At 0 => point.2 Fin.elim0) same)

end MovingIndex

end
end NatCubical.Glue.Sections.SignatureNativeMovingIndexClockTable
