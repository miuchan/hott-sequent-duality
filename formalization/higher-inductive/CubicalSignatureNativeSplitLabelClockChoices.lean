import CubicalSignatureNativeSplitLabelClocked

namespace NatCubical.Glue.Sections.SignatureNativeSplitLabelClockChoices

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixDisplayPresentation (native)
open SignatureNativePrefixExpressions (indices)
open SignatureNativeNonSingletonEndpointUniformExample (labels)
open SignatureNativeSplitLabelClock (source target sourcePath targetPath targetId base forget rawForget
  Source Target SourcePath TargetPath erase erase_index erase_cap erase_trajectory pathChart)
open SignatureNativeSplitLabelClocked (eraseClock eraseClock_site clockChart clockChart_reads clockMatching_factor)
open SignatureNativePiClockComparison (clocked lowerDrop lowerDropLift argumentClock evaluate evaluate_signed clockLower
  GraphArguments SignedChoiceAgreement signedRequest)
open SignatureNativePiClockReindex (originalClock)
open SignatureNativeCodeLinePullbacks (Cylinder endpointMap)
open SignatureNativeCodeLineGeometry (cylinderMap)
open SignatureNativeThinIndexClockSections (SignedRequest signedMap signed_base_read)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open CubicalMaps (Iso)
open BrownMappingPaths (paths constant endpoint applyPaths)
open DependentProduct (ArgumentSection matchingArgument)

noncomputable section
set_option maxHeartbeats 1300000

variable {B : Context.{0}} (I : Fibrant.{1,0} B)

private abbrev display := native (base (B := B)).paths
private abbrev S := indices (base (B := B)).paths
private abbrev leftOld := (display (B := B)).family (source I)
private abbrev rightOld := (display (B := B)).family (target I)
private abbrev leftApex := (display (B := B)).family (sourcePath I).apex
private abbrev rightApex := (display (B := B)).family (targetPath I).apex
private abbrev leftClock := originalClock (display (B := B)).endpoint (display (B := B)).motions (forget I)
private abbrev originalMap := (display (B := B)).endpoint.change (forget I)
private abbrev leftDraw := (display (B := B)).endpoint.change (sourcePath I).graph
private abbrev rightDraw := (display (B := B)).endpoint.change (targetPath I).graph
private abbrev originalRead := (display (B := B)).read (source I)
private abbrev targetRead := (display (B := B)).read (target I)
private abbrev sourceApexRead := (display (B := B)).read (sourcePath I).apex
private abbrev targetApexRead := (display (B := B)).read (targetPath I).apex

private abbrev hide {A : Context.{0}} : Map A (labels A).family.total :=
  ⟨fun point => ⟨point, fun _ => false⟩, fun _ _ => rfl⟩

private def transportChoice {Q A D : Context.{0}} (chosen : Map Q D)
    (chart : Iso A (labels D).family.total) : Map Q A :=
  (chosen.thenMap hide).thenMap chart.backward

private theorem transportChoice_chart {Q A D : Context.{0}} (selected : Map Q D)
    (chart : Iso A (labels D).family.total) :
    (transportChoice selected chart).thenMap chart.forward = selected.thenMap hide :=
  Map.equal_of_apply_eq fun point => chart.forward_backward ((hide (A := D)).apply (selected.apply point))

private theorem transportChoice_erases {Q A D : Context.{0}} (selected : Map Q D)
    (chart : Iso A (labels D).family.total) (erase : Map A D)
    (reads : chart.forward.thenMap (labels D).family.projection = erase) :
    (transportChoice selected chart).thenMap erase = selected :=
  (congrArg (transportChoice selected chart).thenMap reads).symm.trans
    (congrArg (fun map => map.thenMap (labels D).family.projection) (transportChoice_chart selected chart))

private theorem throughMatching {Q A D : Context.{0}} {left : Map Q A} {right : Map Q D} {erase : Map A D}
    {leftMatch : Map A Q} {rightMatch : Map D Q}
    (erases : left.thenMap erase = right) (factor : leftMatch = erase.thenMap rightMatch)
    (selected : right.thenMap rightMatch = Map.identityMap Q) :
    left.thenMap leftMatch = Map.identityMap Q :=
  (congrArg left.thenMap factor).trans
    ((congrArg (fun map => map.thenMap rightMatch) erases).trans selected)

private def restoreRaw : Map (Target I) (Source I) where
  apply value := ⟨value.1, ⟨value.2.1, fun vertex => (value.2.2 vertex, false)⟩⟩
  natural _ _ := rfl

private def restore : Map (rightOld I).family.total (leftOld I).family.total :=
  ((targetRead I).forward.thenMap (restoreRaw I)).thenMap (originalRead I).backward

private theorem restore_parameter :
    (restore I).thenMap (leftOld I).family.projection = (rightOld I).family.projection :=
  (congrArg ((targetRead I).forward.thenMap (restoreRaw I)).thenMap
    ((display (B := B)).backward_over (source I))).trans ((display (B := B)).over (target I))

private theorem restore_value :
    (restore I).thenMap (originalMap I).value = Map.identityMap (rightOld I).family.total := by
  apply Map.equal_of_apply_eq
  intro d point
  let raw := (targetRead I).forward.apply point
  change (targetRead I).backward.apply ((rawForget I).apply
    ((originalRead I).forward.apply ((originalRead I).backward.apply ((restoreRaw I).apply raw)))) = point
  exact (congrArg (fun value => (targetRead I).backward.apply ((rawForget I).apply value))
    ((originalRead I).forward_backward ((restoreRaw I).apply raw))).trans ((targetRead I).backward_forward point)

/-- At ordinary matching requests keep the requested target table and
    choose the hidden source table constantly false. -/
def ordinary : ArgumentSection (originalMap I) where
  choose := ((rightOld I).family.projection.pullbackForget ((S (B := B)).change (forget I))).thenMap (restore I)
  reads := Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext
    ((congrArg (fun map => map.apply point.val.2) (restore_parameter I)).trans point.property)
    (congrArg (fun map => map.apply point.val.2) (restore_value I)))

private abbrev requests := SignatureNativeMovingIndexClockTable.ClockRequests I
private abbrev rightChoice := SignatureNativeMovingIndexClockTable.chosen I

private def clockValue : Map (requests I) (clocked (leftApex I)).family.total :=
  transportChoice (rightChoice I).choose (clockChart I)

private theorem clockValue_chart :
    (clockValue I).thenMap (clockChart I).forward = (rightChoice I).choose.thenMap hide :=
  transportChoice_chart (rightChoice I).choose (clockChart I)

private theorem clockValue_erase :
    (clockValue I).thenMap (eraseClock I) = (rightChoice I).choose :=
  transportChoice_erases (rightChoice I).choose (clockChart I) (eraseClock I) (clockChart_reads I)

/-- Take the existing native choice in the target path, keeping its
    original full clock, and fix the independent lower-cap table false. -/
def chosen : ArgumentSection (leftClock I) where
  choose := clockValue I
  reads := throughMatching (clockValue_erase I) (clockMatching_factor I) (rightChoice I).reads

theorem chosen_erases : (chosen I).choose.thenMap (eraseClock I) = (rightChoice I).choose :=
  clockValue_erase I

private theorem graph_left_source :
    (sourcePath I).graph.total.value.thenMap (sourcePath I).left.total.value = Map.identityMap (Source I) :=
  congrArg (fun map : SignatureNativeDependentSorts.Arrow (source I) (source I) => map.total.value)
    (sourcePath I).graph_left

private theorem graph_left_target :
    (targetPath I).graph.total.value.thenMap (targetPath I).left.total.value = Map.identityMap (Target I) :=
  congrArg (fun map : SignatureNativeDependentSorts.Arrow (target I) (target I) => map.total.value)
    (targetPath I).graph_left

/-- The original native cap-forgetting square commutes on the actual raw
    graph, including the retained index and the whole target path. -/
theorem erase_graph :
    (sourcePath I).graph.total.value.thenMap (erase I) = (rawForget I).thenMap (targetPath I).graph.total.value := by
  apply (targetPath I).ext
  · refine (congrArg (sourcePath I).graph.total.value.thenMap (erase_index I)).trans ?_
    exact Map.equal_of_apply_eq fun point =>
      (((sourcePath I).graph.commutes_at point).symm).trans ((targetPath I).graph.commutes_at ((rawForget I).apply point))
  · exact (congrArg (sourcePath I).graph.total.value.thenMap (erase_cap I)).trans
      ((congrArg (fun map => map.thenMap (rawForget I)) (graph_left_source I)).trans
        (congrArg (rawForget I).thenMap (graph_left_target I)).symm)
  · exact (congrArg (sourcePath I).graph.total.value.thenMap (erase_trajectory I)).trans
      ((sourcePath I).total_graph.trans (congrArg (rawForget I).thenMap (targetPath I).total_graph).symm)

private abbrev indexLine := (S (B := B)).motion (forget I)
private abbrev trajectory := (display (B := B)).motions.value (forget I)
private abbrev signBase := signed_base_read (S := S (B := B)) (forget I)
private abbrev signLower := signedMap (display (B := B)).endpoint (forget I)

private theorem rawEnd (side : Bool) :
    (trajectory I).thenMap (endpoint (rightOld I).family.total side) = (signLower I side).value := by
  cases side
  · exact (display (B := B)).motions.lower (forget I)
  · exact (display (B := B)).motions.upper (forget I)

section Signed

open SignatureIdentityCompiler (Context)

variable {A D : Context.{0}} {U : Fibrant.{1,0} A} {V : Fibrant.{1,0} D}
  (base : Map A (paths D)) (lower : Map U.family.total (paths V.family.total))
  (over : lower.thenMap (applyPaths V.family.projection) = U.family.projection.thenMap base)
  (side : Bool) {atBase : Map A D}
  (atLower : FamilyMap U.family.projection V.family.projection atBase)
  (baseRead : base.thenMap (endpoint D side) = atBase)
  (lowerRead : lower.thenMap (endpoint V.family.total side) = atLower.value)
  (selected : ArgumentSection (clockLower base lower over))

private def nameSign :
    Map (V.family.projection.pullback atBase) (V.family.projection.pullback (evaluate base)) where
  apply point := signedRequest base side baseRead point.val.1 point.val.2 point.property
  natural point sub := Subtype.ext (Prod.ext ((endpointMap A side).natural point.val.1 sub) rfl)

private def selectSign : ArgumentSection atLower where
  choose := ((nameSign base side baseRead).thenMap selected.choose).thenMap (lowerDrop U).value
  reads := Map.equal_of_apply_eq fun point => by
    let here := (nameSign base side baseRead).apply point
    let clothed := selected.choose.apply here
    let earlierValue := (lowerDrop U).value.apply clothed
    have atClock : (argumentClock U).apply clothed = (endpointMap U.family.total side).apply earlierValue :=
      Prod.ext rfl (congrArg (fun value : (Cylinder A).At _ => value.2) (selected.parameter here))
    have compare : (evaluate lower).apply ((argumentClock U).apply clothed) = atLower.value.apply earlierValue :=
      (congrArg (evaluate lower).apply atClock).trans
        (congrArg (fun map => map.apply earlierValue) ((evaluate_signed lower side).trans lowerRead))
    exact Subtype.ext (Prod.ext (congrArg (fun value : (Cylinder A).At _ => value.1) (selected.parameter here))
      (compare.symm.trans (selected.argument here)))

end Signed

/-- The same chosen section reads the exact original lower and upper
    argument choices along the literal signed comparisons. -/
def chosenSigned (side : Bool) : ArgumentSection (signLower I side) :=
  selectSign (indexLine I) (trajectory I) ((display (B := B)).motions.projects (forget I))
    side (signLower I side) (signBase I side) (rawEnd I side) (chosen I)

theorem chosen_signed (side : Bool) :
    SignedChoiceAgreement (indexLine I) (trajectory I) ((display (B := B)).motions.projects (forget I))
      side (signLower I side) (signBase I side) (chosen I) (chosenSigned I side) :=
  fun _ _ _ => rfl

end
end NatCubical.Glue.Sections.SignatureNativeSplitLabelClockChoices
