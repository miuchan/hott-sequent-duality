import CubicalSignatureNativeRelabelClock
import CubicalSignatureNativeClockGraphChoice
import CubicalSignatureNativeClockPrescriptionForPaths
import CubicalSignatureNativeClockChoiceCoherence

namespace NatCubical.Glue.Sections.SignatureNativeRelabelGraphChoice

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixDisplayPresentation (native)
open SignatureNativePrefixExpressions (indices)
open SignatureNativeRelabelClock (model arrow path clockArrow ClockRequests clockUniform)
open SignatureNativeVertexExtentFilling (family)
open SignatureNativeDependentSortDisplays (sigmaIso)
open SignatureNativePiClockComparison (GraphArguments SignedChoiceAgreement)
open SignatureNativeThinIndexClockSections (signedMap signed_base_read)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open CubicalMaps (Iso)
open BrownDenominators (UniformFillers ContractedFibres)
open BrownMappingPaths (endpoint)
open DependentProduct (ArgumentSection matchingArgument)

noncomputable section
set_option maxHeartbeats 1700000

variable {B : Context.{0}} (I : Fibrant.{1,0} B) {L M : Type} (relabel : L → M)

private abbrev P := Prefix.native B
private abbrev E := native (P (B := B)).paths
private abbrev S := indices (P (B := B)).paths
private abbrev finish := (E (B := B)).endpoint.change (arrow I relabel)
private abbrev draw := (E (B := B)).endpoint.change (path I relabel).graph
private abbrev sourceFamily := (E (B := B)).family (model I L)
private abbrev targetFamily := (E (B := B)).family (model I M)

private def memberChart (Label : Type) :
    Iso ((E (B := B)).family (model I Label)).family.total (family I.family.total Label).family.total where
  forward := ((E (B := B)).read (model I Label)).forward.thenMap (sigmaIso I (family I.family.total Label)).backward
  backward := (sigmaIso I (family I.family.total Label)).forward.thenMap ((E (B := B)).read (model I Label)).backward
  backward_forward value :=
    (congrArg ((E (B := B)).read (model I Label)).backward.apply
      ((sigmaIso I (family I.family.total Label)).forward_backward
        (((E (B := B)).read (model I Label)).forward.apply value))).trans
      (((E (B := B)).read (model I Label)).backward_forward value)
  forward_backward value :=
    (congrArg (sigmaIso I (family I.family.total Label)).backward.apply
      (((E (B := B)).read (model I Label)).forward_backward ((sigmaIso I (family I.family.total Label)).forward.apply value))).trans
      ((sigmaIso I (family I.family.total Label)).backward_forward value)

private theorem memberChart_over (Label : Type) :
    (memberChart I Label).forward.thenMap (family I.family.total Label).family.projection =
      ((E (B := B)).family (model I Label)).family.projection :=
  (E (B := B)).over (model I Label)

private theorem memberChart_backward_over (Label : Type) :
    (memberChart I Label).backward.thenMap ((E (B := B)).family (model I Label)).family.projection =
      (family I.family.total Label).family.projection :=
  Map.equal_of_apply_eq fun point =>
    (congrArg (fun map => map.apply ((memberChart I Label).backward.apply point)) (memberChart_over I Label)).symm.trans
      (congrArg (family I.family.total Label).family.projection.apply ((memberChart I Label).forward_backward point))

private def tablesMap : Map (family I.family.total L).family.total (family I.family.total M).family.total where
  apply point := ⟨point.1, fun vertex => relabel (point.2 vertex)⟩
  natural _ _ := rfl

private theorem ordinaryChart :
    (finish I relabel).value.thenMap (memberChart I M).forward =
      (memberChart I L).forward.thenMap (tablesMap I relabel) := by
  apply Map.equal_of_apply_eq
  intro d point
  let readTarget := (E (B := B)).read (model I M)
  let raw := (arrow I relabel).total.value.apply (((E (B := B)).read (model I L)).forward.apply point)
  exact congrArg (sigmaIso I (family I.family.total M)).backward.apply (readTarget.forward_backward raw)

private def labelRequest (index : I.family.total.At 0) (label : M) :
    ((targetFamily I (M := M)).family.projection.pullback ((S (B := B)).change (arrow I relabel))).At 0 :=
  ⟨(index, (memberChart I M).backward.apply ⟨index, fun _ => label⟩),
    congrArg (fun map => map.apply ⟨index, fun _ => label⟩) (memberChart_backward_over I M)⟩

/-- The old selected arguments already choose a right inverse of the label
    map on any original index vertex. -/
def labelSection (index : I.family.total.At 0) (ordinary : ArgumentSection (finish I relabel)) : M → L :=
  fun label => ((memberChart I L).forward.apply (ordinary.choose.apply (labelRequest I relabel index label))).2 Fin.elim0

theorem labelSection_reads (index : I.family.total.At 0) (ordinary : ArgumentSection (finish I relabel))
    (label : M) : relabel (labelSection I relabel index ordinary label) = label := by
  let request := labelRequest I relabel index label
  have read := (congrArg (fun map => map.apply (ordinary.choose.apply request)) (ordinaryChart I relabel)).symm.trans
    ((congrArg (memberChart I M).forward.apply (ordinary.argument request)).trans
      ((memberChart I M).forward_backward ⟨index, fun _ => label⟩))
  exact congrArg (fun point : (family I.family.total M).family.total.At 0 => point.2 Fin.elim0) read

private def liftLabels (inverse : M → L) : Map (family I.family.total M).family.total (family I.family.total L).family.total :=
  ⟨fun point => ⟨point.1, fun vertex => inverse (point.2 vertex)⟩, fun _ _ => rfl⟩

private def restore (inverse : M → L) : Map (targetFamily I (M := M)).family.total (sourceFamily I (L := L)).family.total :=
  (((memberChart I M).forward.thenMap (liftLabels I inverse)).thenMap (memberChart I L).backward)

private theorem restore_parameter (inverse : M → L) :
    (restore I inverse).thenMap (sourceFamily I (L := L)).family.projection = (targetFamily I (M := M)).family.projection :=
  (congrArg ((memberChart I M).forward.thenMap (liftLabels I inverse)).thenMap (memberChart_backward_over I L)).trans
    (memberChart_over I M)

private theorem restore_read (inverse : M → L) (reads : ∀ value, relabel (inverse value) = value) :
    (restore I inverse).thenMap (finish I relabel).value = Map.identityMap (targetFamily I (M := M)).family.total := by
  apply Map.equal_of_apply_eq
  intro d point
  let restored := (restore I inverse).apply point
  let returned := (finish I relabel).value.apply restored
  let recorded := (memberChart I M).forward.apply point
  have labels : (memberChart I M).forward.apply returned = recorded := by
    have chartRead := congrArg (fun map => map.apply restored) (ordinaryChart I relabel)
    have sourceRead := (memberChart I L).forward_backward ((liftLabels I inverse).apply recorded)
    exact chartRead.trans ((congrArg (tablesMap I relabel).apply sourceRead).trans
      (Sigma.ext rfl (heq_of_eq (funext fun vertex => reads (recorded.2 vertex)))))
  exact ((memberChart I M).backward_forward returned).symm.trans
    ((congrArg (memberChart I M).backward.apply labels).trans ((memberChart I M).backward_forward point))

/-- A label section produces the actual ordinary native matching
    section by restoring each target vertex label over its original index. -/
def ordinaryFromLabels (inverse : M → L) (reads : ∀ value, relabel (inverse value) = value) :
    ArgumentSection (finish I relabel) where
  choose := ((targetFamily I (M := M)).family.projection.pullbackForget ((S (B := B)).change (arrow I relabel))).thenMap
    (restore I inverse)
  reads := Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext
    ((congrArg (fun map => map.apply point.val.2) (restore_parameter I inverse)).trans point.property)
    (congrArg (fun map => map.apply point.val.2) (restore_read I relabel inverse reads)))

theorem ordinary_iff_label_section (index : I.family.total.At 0) :
    Nonempty (ArgumentSection (finish I relabel)) ↔ ∃ inverse : M → L, ∀ label, relabel (inverse label) = label := by
  constructor
  · rintro ⟨ordinary⟩
    exact ⟨labelSection I relabel index ordinary, labelSection_reads I relabel index ordinary⟩
  · rintro ⟨inverse, reads⟩
    exact ⟨ordinaryFromLabels I relabel inverse reads⟩

private def uniformOnEmpty {A D : Context.{0}} {map : Map A D}
    (empty : ∀ {d}, D.At d → False) (cof : Cofibrations) : UniformFillers (over := map) cof where
  lifts _ _ point _ _ := (empty point).elim
  natural _ point _ _ _ _ := (empty point).elim

/-- The known ordinary section suffices for clock matching in every
    cofibration class. A chosen index vertex recovers a label inverse;
    an index without vertices has no clock requests in any degree. -/
def uniformFromOrdinary (ordinary : ArgumentSection (finish I relabel)) (cof : Cofibrations) :
    UniformFillers (over := matchingArgument (clockArrow I relabel)) cof := by
  classical
  by_cases existsVertex : Nonempty (I.family.total.At 0)
  · let index := Classical.choice existsVertex
    exact clockUniform I relabel (labelSection I relabel index ordinary) (labelSection_reads I relabel index ordinary) cof
  · refine uniformOnEmpty (D := ClockRequests I relabel) ?_ cof
    intro d point
    let original := (path I relabel).left.index.value.apply point.val.1.1
    exact existsVertex ⟨I.family.total.restrict original (fun _ => .bottom)⟩

private abbrev line := (S (B := B)).motion (arrow I relabel)
private abbrev trajectory := (E (B := B)).motions.value (arrow I relabel)
private abbrev projects := (E (B := B)).motions.projects (arrow I relabel)
private abbrev baseGraph := (S (B := B)).motion_graph (arrow I relabel)
private abbrev lowerGraph := (E (B := B)).motions.graph (arrow I relabel)

private theorem nativeGraph_mono {d : Nat} {first next : I.family.total.At d}
    (same : ((S (B := B)).change (path I relabel).graph).apply first =
      ((S (B := B)).change (path I relabel).graph).apply next) : first = next := by
  let shape := S (B := B)
  have split : (shape.change (path I relabel).graph).thenMap (shape.change (path I relabel).left) =
      Map.identityMap I.family.total :=
    (shape.change_comp (path I relabel).graph (path I relabel).left).symm.trans
      ((congrArg shape.change (path I relabel).graph_left).trans (shape.change_id (model I L)))
  have old := congrArg (fun map => map.apply first) split
  have new := congrArg (fun map => map.apply next) split
  exact old.symm.trans ((congrArg (shape.change (path I relabel).left).apply same).trans new)

private abbrev graphUniform (ordinary : ArgumentSection (finish I relabel)) :=
  uniformFromOrdinary I relabel ordinary (SignatureNativeClockPrescriptionForPaths.cofibrations (P (B := B)) (arrow I relabel))

/-- Hold any supplied ordinary choice on the actual native stationary
    graph, filling its original clock matching on the admitted extent. -/
def chosen (ordinary : ArgumentSection (finish I relabel)) : ArgumentSection (clockArrow I relabel) :=
  SignatureNativeClockGraphChoice.choose (line I relabel) (trajectory I relabel) (projects I relabel) (draw I relabel)
    (finish I relabel) (baseGraph I relabel) (lowerGraph I relabel) ordinary (nativeGraph_mono I relabel)
    (graphUniform I relabel ordinary)

theorem chosen_graph (ordinary : ArgumentSection (finish I relabel)) :
    GraphArguments (line I relabel) (trajectory I relabel) (projects I relabel) (draw I relabel) (finish I relabel)
      (chosen I relabel ordinary) ordinary :=
  SignatureNativeClockGraphChoice.choose_graph (line I relabel) (trajectory I relabel) (projects I relabel) (draw I relabel)
    (finish I relabel) (baseGraph I relabel) (lowerGraph I relabel) ordinary (nativeGraph_mono I relabel)
    (graphUniform I relabel ordinary)

private abbrev signBase := signed_base_read (S := S (B := B)) (arrow I relabel)
private abbrev signLower := signedMap (E (B := B)).endpoint (arrow I relabel)

private theorem rawEnd (side : Bool) :
    (trajectory I relabel).thenMap (endpoint (targetFamily I (M := M)).family.total side) =
      (signLower I relabel side).value := by
  cases side
  · exact (E (B := B)).motions.lower (arrow I relabel)
  · exact (E (B := B)).motions.upper (arrow I relabel)

/-- Both exact signed choices are induced by the same graph filler. -/
def chosenSigned (ordinary : ArgumentSection (finish I relabel)) (side : Bool) : ArgumentSection (signLower I relabel side) :=
  SignatureNativeClockGraphChoice.restrictSigned (line I relabel) (trajectory I relabel) (projects I relabel)
    (chosen I relabel ordinary) side (signLower I relabel side) (signBase I relabel side) (rawEnd I relabel side)

theorem chosen_signed (ordinary : ArgumentSection (finish I relabel)) (side : Bool) :
    SignedChoiceAgreement (line I relabel) (trajectory I relabel) (projects I relabel)
      side (signLower I relabel side) (signBase I relabel side) (chosen I relabel ordinary) (chosenSigned I relabel ordinary side) :=
  SignatureNativeClockGraphChoice.restrictSigned_agrees (line I relabel) (trajectory I relabel) (projects I relabel)
    (chosen I relabel ordinary) side (signLower I relabel side) (signBase I relabel side) (rawEnd I relabel side)

/-- Two independently specified signed sections extend with the actual
    graph exactly when their reads agree on the original intersections. -/
theorem prescribed_iff (ordinary : ArgumentSection (finish I relabel))
    (signed : ∀ side, ArgumentSection (signLower I relabel side)) :
    (∃ selected : ArgumentSection (clockArrow I relabel),
      GraphArguments (line I relabel) (trajectory I relabel) (projects I relabel) (draw I relabel) (finish I relabel) selected ordinary ∧
      ∀ side, SignedChoiceAgreement (line I relabel) (trajectory I relabel) (projects I relabel) side
        (signLower I relabel side) (signBase I relabel side) selected (signed side)) ↔
      SignatureNativeClockPrescriptionForPaths.Compatible (P (B := B)) (arrow I relabel) ordinary signed :=
  SignatureNativeClockPrescriptionForPaths.exists_choice_iff (P (B := B)) (arrow I relabel) ordinary signed
    (graphUniform I relabel ordinary)

section PrescribedChoices

open SignatureNativeClockPrescriptionForPaths (Compatible signedData cofibrations)
open SignatureNativeClockChoiceCoherence (Preserves space pointProjection uniformSpace contracted section_vertex)

variable (ordinary : ArgumentSection (finish I relabel))
  (signed : ∀ side, ArgumentSection (signLower I relabel side))
  (compatible : Compatible (P (B := B)) (arrow I relabel) ordinary signed)

private abbrev bothSigns := signedData (P (B := B)) (arrow I relabel) signed

/-- Extend the specified lower, upper and graph choices simultaneously
    using the exact original overlaps and the native matching filler. -/
def prescribedAnchor : ArgumentSection (clockArrow I relabel) :=
  SignatureNativeClockGraphPrescription.choose (line I relabel) (trajectory I relabel) (projects I relabel)
    (draw I relabel) (finish I relabel) (baseGraph I relabel) (lowerGraph I relabel) ordinary
    (bothSigns I relabel signed) (nativeGraph_mono I relabel) compatible (graphUniform I relabel ordinary)

theorem prescribedAnchor_agrees :
    Preserves (line I relabel) (trajectory I relabel) (projects I relabel) (draw I relabel) (finish I relabel)
      (bothSigns I relabel signed) ordinary (prescribedAnchor I relabel ordinary signed compatible) :=
  ⟨SignatureNativeClockGraphPrescription.choose_graph (line I relabel) (trajectory I relabel) (projects I relabel)
    (draw I relabel) (finish I relabel) (baseGraph I relabel) (lowerGraph I relabel) ordinary
    (bothSigns I relabel signed) (nativeGraph_mono I relabel) compatible (graphUniform I relabel ordinary),
    SignatureNativeClockGraphPrescription.choose_signed (line I relabel) (trajectory I relabel) (projects I relabel)
      (draw I relabel) (finish I relabel) (baseGraph I relabel) (lowerGraph I relabel) ordinary
      (bothSigns I relabel signed) (nativeGraph_mono I relabel) compatible (graphUniform I relabel ordinary)⟩

/-- Every degree keeps the actual entire clock matching choices and
    fixes all three prescribed boundary parts. -/
abbrev prescribedSpace :=
  space (line I relabel) (trajectory I relabel) (projects I relabel) (baseGraph I relabel)
    (prescribedAnchor I relabel ordinary signed compatible)

abbrev prescribedSpaceProjection :=
  pointProjection (line I relabel) (trajectory I relabel) (projects I relabel) (baseGraph I relabel)
    (prescribedAnchor I relabel ordinary signed compatible)

/-- Fill every exterior cube of sections for the class containing the
    actual native stationary graph and original signed extents. -/
def uniformPrescribedSpace :
    UniformFillers (over := prescribedSpaceProjection I relabel ordinary signed compatible)
      (cofibrations (P (B := B)) (arrow I relabel)) :=
  uniformSpace (line I relabel) (trajectory I relabel) (projects I relabel) (baseGraph I relabel)
    (prescribedAnchor I relabel ordinary signed compatible) (graphUniform I relabel ordinary)

/-- The actual prescribed space of clock sections has a chosen natural
    contraction in all degrees. -/
def contractedPrescribedSpace :
    ContractedFibres (prescribedSpaceProjection I relabel ordinary signed compatible) :=
  contracted (line I relabel) (trajectory I relabel) (projects I relabel) (baseGraph I relabel)
    (prescribedAnchor I relabel ordinary signed compatible) (graphUniform I relabel ordinary)

/-- An independent chosen clock with the same exact reads names an actual
    vertex of this fixed-boundary space. -/
def prescribedVertex (selected : ArgumentSection (clockArrow I relabel))
    (selectedAgrees : Preserves (line I relabel) (trajectory I relabel) (projects I relabel)
      (draw I relabel) (finish I relabel) (bothSigns I relabel signed) ordinary selected) :
    (prescribedSpace I relabel ordinary signed compatible).At 0 :=
  section_vertex (line I relabel) (trajectory I relabel) (projects I relabel) (draw I relabel)
    (finish I relabel) (baseGraph I relabel) (bothSigns I relabel signed) ordinary
    (prescribedAnchor I relabel ordinary signed compatible) selected
    (prescribedAnchor_agrees I relabel ordinary signed compatible) selectedAgrees

end PrescribedChoices

end
end NatCubical.Glue.Sections.SignatureNativeRelabelGraphChoice
