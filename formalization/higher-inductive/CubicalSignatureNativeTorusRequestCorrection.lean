import CubicalSignatureNativeTorusAnchorHornCorrection
import CubicalSignatureNativeTorusRequestAttachment

namespace NatCubical.Glue.Sections.SignatureNativeTorusRequestCorrection

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeTorusCompositeSource (PrefixRead)
open SignatureNativeTorusCheckedFillers (data ambient)
open SignatureNativeTorusCheckedHornNames (selected wedgeMap)
open SignatureNativeTorusHornReads (ambientBox ambientAllowed)
open SignatureNativeTorusHornRequestImage (request request_named)
open SignatureNativeTorusRequestAttachment
  (Requests ordered requestEval visible guard attachGuard Horns hornsEval wedgeEval requestIn Fifth fifthGuard fifthBoundary horn_seed_lifts)
open SignatureNativeRawTorusProduct (ClockSquare geometricSquare)
open SignatureNativeNamedPathImage (surjective)
open SignatureNativeJointMappingPathFactorization (matchLeft)
open SignatureNativeJointAnchorConnector (finalPath)
open SignatureNativeJointAnchorChoice (anchorKan anchorOver)
open SignatureNativeJointAnchorMatching (comparisonEndpoints)
open SignatureNativeJointAnchorPathCorrection
  (relativeBox relativeBox_pull comparison_read request_upper boundary_output_read path_end_reads upperBoundary)
open SignatureNativeTorusAnchorHornCorrection (actualData pathRead atEnd)
open SignatureNativeRelativePathConstantFilling
  (StationaryData endpointFiller pull_stationary correction correction_lower correction_upper correction_on_side endpoint_correction_pull correction_fixes_endpoint correction_request)
open SignatureNativePrefixCellAttachment (descend ext seed cell)
open SignatureNativeUniformNameMotion (extend)
open SignatureNativeGuardedCellFilling (faceContext)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths constant endpoint)
open BrownMappingPathFibration (RelativeEnds relativeEnds relativeEndsMap relativeEndsKan)
open BrownDenominators (UniformFillers)

universe u

noncomputable section

variable {host : Host.{u}} {scope : Scope.{u}} (reader : PrefixRead host scope)

private theorem fromGeneric (order : Bool) {d : Nat} (tick : ClockSquare.{u}.At d) (p : scope.total.At d) :
    ∃ sub : CubeSub (d+2) d, ((request reader order).apply (tick, p)).val = (ambientBox reader order p).pull sub := by
  let chart := geometricSquare.{u}
  have retains := chart.backward_forward tick
  -- Read the actual chart value by quotient induction.
  let chosen := chart.forward.apply tick
  obtain ⟨probe, exactProbe⟩ := Quot.exists_rep chosen.down
  have identifies : (⟨Quot.mk _ probe⟩ : SignatureNativeTorusSquareCubeChart.ClockSquare.{u+1}.At d) =
      chart.forward.apply tick := congrArg ULift.up exactProbe
  have physical : chart.backward.apply ⟨Quot.mk _ probe⟩ = tick :=
    (congrArg chart.backward.apply identifies).trans retains
  rw [← physical]
  exact ⟨_, request_named reader order p probe⟩

variable {E Q L R A B : Context.{u}} {over : Map E Q}
  {leftOver : Map L A} {rightOver : Map R B} {leftBase : Map Q A} {rightBase : Map Q B}
  (left : FamilyMap over leftOver leftBase) (right : FamilyMap over rightOver rightBase)
  (oldKan : Kan Cofibrations.original over) (leftKan : Kan Cofibrations.original leftOver)
  (rightKan : Kan Cofibrations.original rightOver) (uniform : UniformFillers (over := matchLeft left) Cofibrations.original)
  (keepOld : left.Preserves oldKan leftKan)
  {change : Map scope.total Q} (chart : FamilyMap (data reader).over (anchorOver left right) change)
  (chosen : chart.Preserves (ambient reader) (anchorKan left right oldKan leftKan rightKan uniform keepOld))

variable
  (held : (wedgeMap reader).thenMap (pathRead reader left right chart) =
    (wedgeMap reader).thenMap ((atEnd reader left right chart false).thenMap (constant R)))
  (ends : (selected reader).thenMap (atEnd reader left right chart true) =
    (selected reader).thenMap (atEnd reader left right chart false))

private abbrev pathBox {d : Nat} (b : (Requests reader).At d) :=
  relativeBox left right oldKan leftKan rightKan uniform keepOld (chart.mapBox b.val.val) b.val.property

include chosen held ends in
private theorem request_data {d : Nat} (b : (Requests reader).At d) :
    StationaryData rightOver (pathBox reader left right oldKan leftKan rightKan uniform keepOld chart b)
      (endpointFiller rightOver (pathBox reader left right oldKan leftKan rightKan uniform keepOld chart b)) := by
  obtain ⟨⟨order, tick, param⟩, reads⟩ := surjective (ordered reader) d b
  obtain ⟨sub, requestEq⟩ := fromGeneric reader order tick param
  have actualBox : (ambientBox reader order param).pull sub = b.val.val :=
    requestEq.symm.trans (congrArg (fun x : (Requests reader).At d => x.val.val) reads)
  have rawReads := (chart.mapBox_pull (ambientBox reader order param) sub).trans (congrArg chart.mapBox actualBox)
  have compare := relativeBox_pull left right oldKan leftKan rightKan uniform keepOld
    (chart.mapBox (ambientBox reader order param)) (ambientAllowed reader order param) sub
    (chart.mapBox b.val.val) b.val.property rawReads
  exact (congrArg (fun request : Box (relativeEndsMap rightOver) d => StationaryData rightOver request
    (endpointFiller rightOver request)) compare).mp
    (pull_stationary rightOver _ (actualData reader left right oldKan leftKan rightKan uniform keepOld
      chart chosen held ends order param) sub)

private abbrev output {d : Nat} (b : (Requests reader).At d) :=
  correction rightOver (pathBox reader left right oldKan leftKan rightKan uniform keepOld chart b)
    (endpointFiller rightOver _) (request_data reader left right oldKan leftKan rightKan uniform keepOld chart chosen held ends b)
    rightKan b.val.property

/-- Use the literal common request as input to the correction.
    Multiple physical representatives of the box give one whole line. -/
def requestsCorrection : Map (Requests reader) (paths (paths R)) where
  apply := output reader left right oldKan leftKan rightKan uniform keepOld chart chosen held ends
  natural b sub := by
    let next := (Requests reader).restrict b sub
    have reads := relativeBox_pull left right oldKan leftKan rightKan uniform keepOld
      (chart.mapBox b.val.val) b.val.property sub (chart.mapBox next.val.val) next.val.property
      (chart.mapBox_pull b.val.val sub)
    exact endpoint_correction_pull _ _ _ _ _ _ _ _ sub reads

private abbrev rawRead (b : (Requests reader).At d) :=
  (pathRead reader left right chart).apply ((requestEval reader).apply b)

include chosen in
private theorem chosen_reads {d : Nat} (b : (Requests reader).At d) :
    (relativeEndsKan rightOver rightKan).compose
      (pathBox reader left right oldKan leftKan rightKan uniform keepOld chart b) b.val.property =
    rawRead reader left right chart b :=
  (comparison_read left right oldKan leftKan rightKan uniform keepOld (chart.mapBox b.val.val) b.val.property).symm.trans
    (congrArg (finalPath left right).apply (chosen b.val.val b.val.property).symm)

theorem request_start {d : Nat} (b : (Requests reader).At d) :
    (paths R).restrict ((requestsCorrection reader left right oldKan leftKan rightKan uniform keepOld
      chart chosen held ends).apply b) (CubeSub.close false) = rawRead reader left right chart b :=
  (correction_lower _ _ _ _ _ _).trans (chosen_reads reader left right oldKan leftKan rightKan uniform keepOld chart chosen b)

theorem request_end {d : Nat} (b : (Requests reader).At d) :
    (paths R).restrict ((requestsCorrection reader left right oldKan leftKan rightKan uniform keepOld
      chart chosen held ends).apply b) (CubeSub.close true) =
      (constant R).apply ((endpoint R false).apply (rawRead reader left right chart b)) := by
  let box := pathBox reader left right oldKan leftKan rightKan uniform keepOld chart b
  have endRead :
      R.restrict (box.parameter.point false) (CubeSub.close true) =
        (endpoint R false).apply (rawRead reader left right chart b) := by
    have requestReads :
        (relativeEndsMap rightOver).apply ((relativeEndsKan rightOver rightKan).compose box b.val.property) = box.upper :=
      (relativeEndsKan rightOver rightKan).atUpper box b.val.property
    exact (congrArg (fun value => value.point false) requestReads).symm.trans
      (congrArg (endpoint R false).apply (chosen_reads reader left right oldKan leftKan rightKan uniform keepOld chart chosen b))
  exact (correction_upper _ _ _ _ rightKan b.val.property).trans (congrArg (constant R).apply endRead)

theorem request_on_guard {d : Nat} (b : (Requests reader).At d)
    (active : (visible reader).Holds b) :
    (requestsCorrection reader left right oldKan leftKan rightKan uniform keepOld chart chosen held ends).apply b =
      (constant (paths R)).apply (rawRead reader left right chart b) := by
  let box := pathBox reader left right oldKan leftKan rightKan uniform keepOld chart b
  let value := output reader left right oldKan leftKan rightKan uniform keepOld chart chosen held ends b
  have correctionRead := correction_on_side rightOver box (endpointFiller rightOver box)
    (request_data reader left right oldKan leftKan rightKan uniform keepOld chart chosen held ends b)
    rightKan b.val.property CubeSub.identity active
  have full := (relativeEndsKan rightOver rightKan).full box b.val.property active
  change value = _
  rw [cube_lift_identity, (paths R).identity] at correctionRead
  exact correctionRead.trans (congrArg (constant (paths R)).apply
    (full.symm.trans (chosen_reads reader left right oldKan leftKan rightKan uniform keepOld chart chosen b)))

private abbrev wedgeCorrection := ((wedgeEval reader).thenMap (pathRead reader left right chart)).thenMap (constant (paths R))
private abbrev requestCorrection := requestsCorrection reader left right oldKan leftKan rightKan uniform keepOld chart chosen held ends

private theorem agrees :
    (attachGuard reader).thenMap (wedgeCorrection reader left right chart) =
      (guard reader).thenMap (requestCorrection reader left right oldKan leftKan rightKan uniform keepOld chart chosen held ends) :=
  Map.equal_of_apply_eq fun p =>
    (request_on_guard reader left right oldKan leftKan rightKan uniform keepOld chart chosen held ends p.val p.property).symm

/-- Both actual horn corrections glue to a single correction of the
    original recorded horns on their common request attachment. -/
def hornsCorrection : Map (Horns reader) (paths (paths R)) :=
  descend (guard reader) (attachGuard reader) (wedgeCorrection reader left right chart)
    (requestCorrection reader left right oldKan leftKan rightKan uniform keepOld chart chosen held ends)
    (agrees reader left right oldKan leftKan rightKan uniform keepOld chart chosen held ends)

private abbrev initialRead := (hornsEval reader).thenMap (pathRead reader left right chart)
private abbrev startCorrection := hornsCorrection reader left right oldKan leftKan rightKan uniform keepOld chart chosen held ends

theorem horns_begin :
    (startCorrection reader left right oldKan leftKan rightKan uniform keepOld chart chosen held ends).thenMap
      (endpoint (paths R) false) = initialRead reader left right chart := by
  apply ext (guard reader) (attachGuard reader)
  · exact Map.equal_of_apply_eq fun p => restrict_weaken_close (paths R)
      ((wedgeEval reader).thenMap (pathRead reader left right chart) |>.apply p) false
  · exact Map.equal_of_apply_eq (request_start reader left right oldKan leftKan rightKan uniform keepOld chart chosen held ends)

include held in
private theorem wedge_is_fixed {d : Nat} (p : (SignatureNativeTorusRequestAttachment.WedgeImage reader).At d) :
    (pathRead reader left right chart).apply ((wedgeEval reader).apply p) =
      (constant R).apply ((atEnd reader left right chart false).apply ((wedgeEval reader).apply p)) := by
  obtain ⟨probe, rfl⟩ := surjective (wedgeMap reader) d p
  exact congrArg (fun map => map.apply probe) held

/-- The complete horn correction finishes at the stationary comparison
    on the actual named wedge and both actual J requests. -/
theorem horns_finish :
    (startCorrection reader left right oldKan leftKan rightKan uniform keepOld chart chosen held ends).thenMap
      (endpoint (paths R) true) = (initialRead reader left right chart).thenMap
        ((endpoint R false).thenMap (constant R)) := by
  apply ext (guard reader) (attachGuard reader)
  · exact Map.equal_of_apply_eq fun p => (restrict_weaken_close (paths R)
      ((wedgeEval reader).thenMap (pathRead reader left right chart) |>.apply p) true).trans
      (wedge_is_fixed reader left right chart held p)
  · exact Map.equal_of_apply_eq (request_end reader left right oldKan leftKan rightKan uniform keepOld chart chosen held ends)

/-- Endpoint evaluation of a complete corrected named horn is
    constant at its original endpoint as a whole homotopy. -/
theorem horns_fix_endpoints (side : Bool) :
    (startCorrection reader left right oldKan leftKan rightKan uniform keepOld chart chosen held ends).thenMap
      (BrownMappingPaths.applyPaths (endpoint R side)) =
      ((initialRead reader left right chart).thenMap (endpoint R side)).thenMap (constant R) := by
  apply ext (guard reader) (attachGuard reader)
  · exact Map.equal_of_apply_eq fun p => ((endpoint R side).natural
      ((wedgeEval reader).thenMap (pathRead reader left right chart) |>.apply p) CubeSub.weaken).symm
  · apply Map.equal_of_apply_eq
    intro d b
    let box := pathBox reader left right oldKan leftKan rightKan uniform keepOld chart b
    have stationary := correction_fixes_endpoint rightOver box (endpointFiller rightOver box)
      (request_data reader left right oldKan leftKan rightKan uniform keepOld chart chosen held ends b)
      rightKan b.val.property side
    have overUpper := (relativeEndsKan rightOver rightKan).atUpper box b.val.property
    have namedUpper := congrArg (fun value : RelativeEnds rightOver d => value.point side) overUpper
    have raw := congrArg (endpoint R side).apply (chosen_reads reader left right oldKan leftKan rightKan uniform keepOld chart chosen b)
    exact stationary.trans (congrArg (fun value => R.restrict value CubeSub.weaken) (namedUpper.symm.trans raw))

theorem horns_fix_request :
    (startCorrection reader left right oldKan leftKan rightKan uniform keepOld chart chosen held ends).thenMap
      (BrownMappingPaths.applyPaths (relativeEndsMap rightOver)) =
      ((initialRead reader left right chart).thenMap (relativeEndsMap rightOver)).thenMap (constant (relativeEnds rightOver)) := by
  apply ext (guard reader) (attachGuard reader)
  · exact Map.equal_of_apply_eq fun p => ((relativeEndsMap rightOver).natural
      ((wedgeEval reader).thenMap (pathRead reader left right chart) |>.apply p) CubeSub.weaken).symm
  · apply Map.equal_of_apply_eq
    intro d b
    let box := pathBox reader left right oldKan leftKan rightKan uniform keepOld chart b
    have requestRead := correction_request rightOver box (endpointFiller rightOver box)
      (request_data reader left right oldKan leftKan rightKan uniform keepOld chart chosen held ends b)
      rightKan b.val.property
    have upper := (relativeEndsKan rightOver rightKan).atUpper box b.val.property
    have raw := congrArg (relativeEndsMap rightOver).apply
      (chosen_reads reader left right oldKan leftKan rightKan uniform keepOld chart chosen b)
    exact requestRead.trans (congrArg (fun value => (relativeEnds rightOver).restrict value CubeSub.weaken) (upper.symm.trans raw))

section FifthCell

private abbrev hornsIn := seed (fifthGuard (scope := scope)) (fifthBoundary reader)

variable (whole : Map (Fifth reader) (paths R))
  (wholeReads : (hornsIn reader).thenMap whole = initialRead reader left right chart)

private abbrev fullRequest := whole.thenMap (relativeEndsMap rightOver)

include wholeReads in
private def hornMotion :
    RelativeMapHomotopy ((hornsIn reader).thenMap (fullRequest reader whole)) (relativeEndsMap rightOver) where
  line := (startCorrection reader left right oldKan leftKan rightKan uniform keepOld chart chosen held ends).apply
  natural := (startCorrection reader left right oldKan leftKan rightKan uniform keepOld chart chosen held ends).natural
  lineAt p := (congrArg (fun f => f.apply p)
    (horns_fix_request reader left right oldKan leftKan rightKan uniform keepOld chart chosen held ends)).trans
    (congrArg (fun f => (relativeEnds rightOver).restrict ((f.thenMap (relativeEndsMap rightOver)).apply p) CubeSub.weaken)
      wholeReads.symm)

include wholeReads chosen held ends in
/-- Extend the common horn correction over the actual fifth square
    while keeping the whole original lower name and both endpoint
    requests. The upper name reads stationarily on the complete horns. -/
theorem extendFifth :
    ∃ moving : RelativeMapHomotopy (fullRequest reader whole) (relativeEndsMap rightOver),
      (moving.atEnd false).value = whole ∧
      (hornsIn reader).thenMap (moving.atEnd true).value =
        (initialRead reader left right chart).thenMap ((endpoint R false).thenMap (constant R)) := by
  let motion := hornMotion reader left right oldKan leftKan rightKan uniform keepOld chart chosen held ends whole wholeReads
  let start : FamilyMap (fullRequest reader whole) (relativeEndsMap rightOver) (Map.identityMap _) := ⟨whole, fun _ => rfl⟩
  have lower : (motion.atEnd false).value = (hornsIn reader).thenMap start.value :=
    (horns_begin reader left right oldKan leftKan rightKan uniform keepOld chart chosen held ends).trans wholeReads.symm
  obtain ⟨moving, begins, reflects⟩ := extend (hornsIn reader) start motion lower
    (horn_seed_lifts reader) (relativeEndsKan rightOver rightKan)
  refine ⟨moving, begins, ?_⟩
  exact (Map.equal_of_apply_eq fun p => congrArg (fun q => (paths R).restrict q (CubeSub.close true)) (reflects p)).trans
    (horns_finish reader left right oldKan leftKan rightKan uniform keepOld chart chosen held ends)

end FifthCell

end

end NatCubical.Glue.Sections.SignatureNativeTorusRequestCorrection
