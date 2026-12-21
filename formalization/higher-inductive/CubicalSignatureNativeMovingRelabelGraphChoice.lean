import CubicalSignatureNativeMovingRelabelClock
import CubicalSignatureNativeClockGraphChoice
import CubicalSignatureNativeClockPrescriptionForPaths
import CubicalSignatureNativeClockChoiceCoherence

namespace NatCubical.Glue.Sections.SignatureNativeMovingRelabelGraphChoice

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixDisplayPresentation (native)
open SignatureNativePrefixExpressions (indices)
open SignatureNativeMovingRelabelClock (arrow clockUniform)
open SignatureNativeVertexExtentFilling (family)
open SignatureNativeDependentSortDisplays (sigmaIso)
open SignatureNativePiClockReindex (originalClock)
open SignatureNativePiClockComparison (evaluate GraphArguments SignedChoiceAgreement)
open SignatureNativeThinIndexClockSections (signedMap signed_base_read SignedRequest)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open CubicalMaps (Iso)
open BrownDenominators (UniformFillers ContractedFibres)
open BrownMappingPaths (endpoint)
open DependentProduct (ArgumentSection matchingArgument)

noncomputable section
set_option maxHeartbeats 1700000

variable {B : Context.{0}} {I J : Fibrant.{1,0} B}
  (move : FamilyMap I.family.projection J.family.projection (Map.identityMap B)) {L M : Type} (relabel : L → M)

private abbrev P := Prefix.native B
private abbrev E := native (P (B := B)).paths
private abbrev S := indices (P (B := B)).paths
private abbrev labelModel := @SignatureNativeRelabelClock.model
private abbrev path := (P (B := B)).paths (arrow move relabel)
private abbrev finish := (E (B := B)).endpoint.change (arrow move relabel)
private abbrev draw := (E (B := B)).endpoint.change (path move relabel).graph
private abbrev clockArrow := originalClock (E (B := B)).endpoint (E (B := B)).motions (arrow move relabel)
private abbrev labelFamily (I : Fibrant.{1,0} B) (L : Type) := (E (B := B)).family (labelModel I L)

private def memberChart (I : Fibrant.{1,0} B) (Label : Type) :
    Iso (labelFamily I Label).family.total (family I.family.total Label).family.total where
  forward := ((E (B := B)).read (labelModel I Label)).forward.thenMap (sigmaIso I (family I.family.total Label)).backward
  backward := (sigmaIso I (family I.family.total Label)).forward.thenMap ((E (B := B)).read (labelModel I Label)).backward
  backward_forward point :=
    (congrArg ((E (B := B)).read (labelModel I Label)).backward.apply
      ((sigmaIso I (family I.family.total Label)).forward_backward
        (((E (B := B)).read (labelModel I Label)).forward.apply point))).trans
      (((E (B := B)).read (labelModel I Label)).backward_forward point)
  forward_backward point :=
    (congrArg (sigmaIso I (family I.family.total Label)).backward.apply
      (((E (B := B)).read (labelModel I Label)).forward_backward
        ((sigmaIso I (family I.family.total Label)).forward.apply point))).trans
      ((sigmaIso I (family I.family.total Label)).backward_forward point)

private theorem memberChart_over (I : Fibrant.{1,0} B) (Label : Type) :
    (memberChart I Label).forward.thenMap (family I.family.total Label).family.projection =
      (labelFamily I Label).family.projection :=
  (E (B := B)).over (labelModel I Label)

private theorem memberChart_backward_over (I : Fibrant.{1,0} B) (Label : Type) :
    (memberChart I Label).backward.thenMap (labelFamily I Label).family.projection =
      (family I.family.total Label).family.projection :=
  Map.equal_of_apply_eq fun point =>
    (congrArg (fun map => map.apply ((memberChart I Label).backward.apply point)) (memberChart_over I Label)).symm.trans
      (congrArg (family I.family.total Label).family.projection.apply ((memberChart I Label).forward_backward point))

private def tablesMap : Map (family I.family.total L).family.total (family J.family.total M).family.total :=
  ⟨fun point => ⟨move.value.apply point.1, fun vertex => relabel (point.2 vertex)⟩,
    fun point sub => Sigma.ext (move.value.natural point.1 sub) HEq.rfl⟩

private theorem ordinaryChart :
    (finish move relabel).value.thenMap (memberChart J M).forward =
      (memberChart I L).forward.thenMap (tablesMap move relabel) := by
  apply Map.equal_of_apply_eq
  intro d point
  let targetRead := (E (B := B)).read (labelModel J M)
  let raw := (arrow move relabel).total.value.apply (((E (B := B)).read (labelModel I L)).forward.apply point)
  exact (congrArg (sigmaIso J (family J.family.total M)).backward.apply (targetRead.forward_backward raw)).trans rfl

private abbrev OrdinaryRequest := (labelFamily J M).family.projection.pullback ((S (B := B)).change (arrow move relabel))

private def labelRequest (index : I.family.total.At 0) (label : M) : (OrdinaryRequest move relabel).At 0 :=
  ⟨(index, (memberChart J M).backward.apply ⟨move.value.apply index, fun _ => label⟩),
    congrArg (fun map => map.apply ⟨move.value.apply index, fun _ => label⟩) (memberChart_backward_over J M)⟩

/-- The original ordinary section recovers a label inverse by reading at
    the supplied index and requesting the label at its actual image. -/
def labelSection (index : I.family.total.At 0) (ordinary : ArgumentSection (finish move relabel)) : M → L :=
  fun label =>
    ((memberChart I L).forward.apply (ordinary.choose.apply (labelRequest move relabel index label))).2 Fin.elim0

theorem labelSection_reads (index : I.family.total.At 0) (ordinary : ArgumentSection (finish move relabel))
    (label : M) : relabel (labelSection move relabel index ordinary label) = label := by
  let request := labelRequest move relabel index label
  have read := (congrArg (fun map => map.apply (ordinary.choose.apply request)) (ordinaryChart move relabel)).symm.trans
    ((congrArg (memberChart J M).forward.apply (ordinary.argument request)).trans
      ((memberChart J M).forward_backward ⟨move.value.apply index, fun _ => label⟩))
  exact congrArg (fun point : (family J.family.total M).family.total.At 0 => point.2 Fin.elim0) read

private def restore (inverse : M → L) : Map (OrdinaryRequest move relabel) (family I.family.total L).family.total where
  apply point := ⟨point.val.1, fun vertex => inverse (((memberChart J M).forward.apply point.val.2).2 vertex)⟩
  natural point sub := Sigma.ext rfl (heq_of_eq (funext fun vertex =>
    congrArg (fun value : (family J.family.total M).family.total.At _ => inverse (value.2 vertex))
      ((memberChart J M).forward.natural point.val.2 sub)))

private abbrev restored (inverse : M → L) := (restore move relabel inverse).thenMap (memberChart I L).backward

/-- Restore the label at the supplied source index of the actual
    ordinary matching request. No section of index movement is needed. -/
def ordinaryFromLabels (inverse : M → L) (reads : ∀ value, relabel (inverse value) = value) :
    ArgumentSection (finish move relabel) where
  choose := restored move relabel inverse
  reads := Map.equal_of_apply_eq fun point => by
    let chosen := (restored move relabel inverse).apply point
    refine Subtype.ext (Prod.ext
      (congrArg (fun map => map.apply ((restore move relabel inverse).apply point)) (memberChart_backward_over I L)) ?_)
    have letters : (memberChart J M).forward.apply ((finish move relabel).value.apply chosen) =
        (memberChart J M).forward.apply point.val.2 := by
      have actual := congrArg (fun map => map.apply chosen) (ordinaryChart move relabel)
      have original := (memberChart I L).forward_backward ((restore move relabel inverse).apply point)
      refine actual.trans ((congrArg (tablesMap move relabel).apply original).trans ?_)
      refine Sigma.ext (point.property.symm.trans
        (congrArg (fun map => map.apply point.val.2) (memberChart_over J M)).symm) (heq_of_eq ?_)
      exact funext fun vertex => reads (((memberChart J M).forward.apply point.val.2).2 vertex)
    exact ((memberChart J M).backward_forward ((finish move relabel).value.apply chosen)).symm.trans
      ((congrArg (memberChart J M).backward.apply letters).trans ((memberChart J M).backward_forward point.val.2))

theorem ordinary_iff_label_section (index : I.family.total.At 0) :
    Nonempty (ArgumentSection (finish move relabel)) ↔ ∃ inverse : M → L, ∀ label, relabel (inverse label) = label := by
  constructor
  · rintro ⟨ordinary⟩
    exact ⟨labelSection move relabel index ordinary, labelSection_reads move relabel index ordinary⟩
  · rintro ⟨inverse, reads⟩
    exact ⟨ordinaryFromLabels move relabel inverse reads⟩

private def uniformOnEmpty {A D : Context.{0}} {map : Map A D}
    (empty : ∀ {d}, D.At d → False) (cof : Cofibrations) : UniformFillers (over := map) cof where
  lifts _ _ point _ _ := (empty point).elim
  natural _ point _ _ _ _ := (empty point).elim

/-- The old ordinary choice yields clock uniformity for every admitted
    extent. If the source index has no vertices, its actual lower endpoint
    excludes any clock request in every degree. -/
def uniformFromOrdinary (ordinary : ArgumentSection (finish move relabel)) (cof : Cofibrations) :
    UniformFillers (over := matchingArgument (clockArrow move relabel)) cof := by
  classical
  by_cases existsVertex : Nonempty (I.family.total.At 0)
  · let index := Classical.choice existsVertex
    exact clockUniform move relabel (labelSection move relabel index ordinary)
      (labelSection_reads move relabel index ordinary) cof
  · let targetProjection := (labelFamily J M).family.projection
    let matchBase := evaluate (path move relabel).indexLine
    refine uniformOnEmpty (D := targetProjection.pullback matchBase) ?_ cof
    intro d point
    let original := (path move relabel).left.index.value.apply point.val.1.1
    exact existsVertex ⟨I.family.total.restrict original (fun _ => .bottom)⟩

private abbrev line := (S (B := B)).motion (arrow move relabel)
private abbrev trajectory := (E (B := B)).motions.value (arrow move relabel)
private abbrev projects := (E (B := B)).motions.projects (arrow move relabel)
private abbrev baseGraph := (S (B := B)).motion_graph (arrow move relabel)
private abbrev lowerGraph := (E (B := B)).motions.graph (arrow move relabel)

private theorem nativeGraph_retract :
    ((S (B := B)).change (path move relabel).graph).thenMap ((S (B := B)).change (path move relabel).left) =
      Map.identityMap I.family.total :=
  let shape := S (B := B)
  ((shape.change_comp (path move relabel).graph (path move relabel).left).symm.trans
    ((congrArg shape.change (path move relabel).graph_left).trans (shape.change_id (labelModel I L))))

private theorem nativeGraph_mono {d : Nat} {first next : I.family.total.At d}
    (same : ((S (B := B)).change (path move relabel).graph).apply first =
      ((S (B := B)).change (path move relabel).graph).apply next) : first = next := by
  let shape := S (B := B)
  have split := nativeGraph_retract move relabel
  have old := congrArg (fun map => map.apply first) split
  have new := congrArg (fun map => map.apply next) split
  exact old.symm.trans ((congrArg (shape.change (path move relabel).left).apply same).trans new)

private abbrev graphUniform (ordinary : ArgumentSection (finish move relabel)) :=
  uniformFromOrdinary move relabel ordinary (SignatureNativeClockPrescriptionForPaths.cofibrations (P (B := B)) (arrow move relabel))

/-- Hold any supplied ordinary choice on the actual native stationary
    graph, filling its original clock matching on the admitted extent. -/
def chosen (ordinary : ArgumentSection (finish move relabel)) : ArgumentSection (clockArrow move relabel) :=
  SignatureNativeClockGraphChoice.choose (line move relabel) (trajectory move relabel) (projects move relabel) (draw move relabel)
    (finish move relabel) (baseGraph move relabel) (lowerGraph move relabel) ordinary (nativeGraph_mono move relabel)
    (graphUniform move relabel ordinary)

theorem chosen_graph (ordinary : ArgumentSection (finish move relabel)) :
    GraphArguments (line move relabel) (trajectory move relabel) (projects move relabel) (draw move relabel) (finish move relabel)
      (chosen move relabel ordinary) ordinary :=
  SignatureNativeClockGraphChoice.choose_graph (line move relabel) (trajectory move relabel) (projects move relabel) (draw move relabel)
    (finish move relabel) (baseGraph move relabel) (lowerGraph move relabel) ordinary (nativeGraph_mono move relabel)
    (graphUniform move relabel ordinary)

private abbrev signBase := signed_base_read (S := S (B := B)) (arrow move relabel)
private abbrev signLower := signedMap (E (B := B)).endpoint (arrow move relabel)

private theorem rawEnd (side : Bool) :
    (trajectory move relabel).thenMap (endpoint (labelFamily J M).family.total side) =
      (signLower move relabel side).value := by
  cases side
  · exact (E (B := B)).motions.lower (arrow move relabel)
  · exact (E (B := B)).motions.upper (arrow move relabel)

/-- Both exact signed choices are induced by the same graph filler. -/
def chosenSigned (ordinary : ArgumentSection (finish move relabel)) (side : Bool) : ArgumentSection (signLower move relabel side) :=
  SignatureNativeClockGraphChoice.restrictSigned (line move relabel) (trajectory move relabel) (projects move relabel)
    (chosen move relabel ordinary) side (signLower move relabel side) (signBase move relabel side) (rawEnd move relabel side)

theorem chosen_signed (ordinary : ArgumentSection (finish move relabel)) (side : Bool) :
    SignedChoiceAgreement (line move relabel) (trajectory move relabel) (projects move relabel)
      side (signLower move relabel side) (signBase move relabel side) (chosen move relabel ordinary) (chosenSigned move relabel ordinary side) :=
  SignatureNativeClockGraphChoice.restrictSigned_agrees (line move relabel) (trajectory move relabel) (projects move relabel)
    (chosen move relabel ordinary) side (signLower move relabel side) (signBase move relabel side) (rawEnd move relabel side)

private def graphLowerRequest :
    Map (OrdinaryRequest move relabel) (SignedRequest (E (B := B)).endpoint (arrow move relabel) false) where
  apply point :=
    ⟨(((S (B := B)).change (path move relabel).graph).apply point.val.1, point.val.2),
      point.property.trans (congrArg (fun map => ((S (B := B)).change (arrow move relabel)).apply
        (map.apply point.val.1)) (nativeGraph_retract move relabel)).symm⟩
  natural point sub := Subtype.ext (Prod.ext (((S (B := B)).change (path move relabel).graph).natural point.val.1 sub) rfl)

private abbrev lowerRead (selected : ArgumentSection (clockArrow move relabel)) :=
  SignatureNativeClockGraphChoice.restrictSigned (line move relabel) (trajectory move relabel) (projects move relabel)
    selected false (signLower move relabel false) (signBase move relabel false) (rawEnd move relabel false)

/-- Read an ordinary matching section from any whole clock section at the
    original graph's lower endpoint. -/
def ordinaryFromClock (selected : ArgumentSection (clockArrow move relabel)) :
    ArgumentSection (finish move relabel) where
  choose := ((graphLowerRequest move relabel).thenMap (lowerRead move relabel selected).choose).thenMap
    ((E (B := B)).endpoint.change (path move relabel).left).value
  reads := Map.equal_of_apply_eq fun point => by
    let request := (graphLowerRequest move relabel).apply point
    let lifted := (lowerRead move relabel selected).choose.apply request
    let left := (E (B := B)).endpoint.change (path move relabel).left
    refine Subtype.ext (Prod.ext ?_ ((lowerRead move relabel selected).argument request))
    exact (left.over lifted).trans
      ((congrArg ((S (B := B)).change (path move relabel).left).apply
        ((lowerRead move relabel selected).parameter request)).trans
        (congrArg (fun map => map.apply point.val.1) (nativeGraph_retract move relabel)))

theorem ordinary_iff_clock :
    Nonempty (ArgumentSection (finish move relabel)) ↔ Nonempty (ArgumentSection (clockArrow move relabel)) := by
  constructor
  · rintro ⟨ordinary⟩
    exact ⟨chosen move relabel ordinary⟩
  · rintro ⟨selected⟩
    exact ⟨ordinaryFromClock move relabel selected⟩

theorem ordinary_iff_original_clock_uniform :
    Nonempty (ArgumentSection (finish move relabel)) ↔
      Nonempty (UniformFillers (over := matchingArgument (clockArrow move relabel)) Cofibrations.original) := by
  constructor
  · rintro ⟨ordinary⟩
    exact ⟨uniformFromOrdinary move relabel ordinary Cofibrations.original⟩
  · rintro ⟨uniform⟩
    exact ⟨ordinaryFromClock move relabel (ArgumentSection.ofUniform uniform)⟩

/-- Two independently specified signed sections extend with the actual
    graph exactly when their reads agree on the original intersections. -/
theorem prescribed_iff (ordinary : ArgumentSection (finish move relabel))
    (signed : ∀ side, ArgumentSection (signLower move relabel side)) :
    (∃ selected : ArgumentSection (clockArrow move relabel),
      GraphArguments (line move relabel) (trajectory move relabel) (projects move relabel) (draw move relabel) (finish move relabel) selected ordinary ∧
      ∀ side, SignedChoiceAgreement (line move relabel) (trajectory move relabel) (projects move relabel) side
        (signLower move relabel side) (signBase move relabel side) selected (signed side)) ↔
      SignatureNativeClockPrescriptionForPaths.Compatible (P (B := B)) (arrow move relabel) ordinary signed :=
  SignatureNativeClockPrescriptionForPaths.exists_choice_iff (P (B := B)) (arrow move relabel) ordinary signed
    (graphUniform move relabel ordinary)

section PrescribedChoices

open SignatureNativeClockPrescriptionForPaths (Compatible signedData cofibrations)
open SignatureNativeClockChoiceCoherence (Preserves space pointProjection uniformSpace contracted section_vertex)

variable (ordinary : ArgumentSection (finish move relabel))
  (signed : ∀ side, ArgumentSection (signLower move relabel side))
  (compatible : Compatible (P (B := B)) (arrow move relabel) ordinary signed)

private abbrev bothSigns := signedData (P (B := B)) (arrow move relabel) signed

/-- Extend the specified lower, upper and graph choices simultaneously
    using the exact original overlaps and the native matching filler. -/
def prescribedAnchor : ArgumentSection (clockArrow move relabel) :=
  SignatureNativeClockGraphPrescription.choose (line move relabel) (trajectory move relabel) (projects move relabel)
    (draw move relabel) (finish move relabel) (baseGraph move relabel) (lowerGraph move relabel) ordinary
    (bothSigns move relabel signed) (nativeGraph_mono move relabel) compatible (graphUniform move relabel ordinary)

theorem prescribedAnchor_agrees :
    Preserves (line move relabel) (trajectory move relabel) (projects move relabel) (draw move relabel) (finish move relabel)
      (bothSigns move relabel signed) ordinary (prescribedAnchor move relabel ordinary signed compatible) :=
  ⟨SignatureNativeClockGraphPrescription.choose_graph (line move relabel) (trajectory move relabel) (projects move relabel)
    (draw move relabel) (finish move relabel) (baseGraph move relabel) (lowerGraph move relabel) ordinary
    (bothSigns move relabel signed) (nativeGraph_mono move relabel) compatible (graphUniform move relabel ordinary),
    SignatureNativeClockGraphPrescription.choose_signed (line move relabel) (trajectory move relabel) (projects move relabel)
      (draw move relabel) (finish move relabel) (baseGraph move relabel) (lowerGraph move relabel) ordinary
      (bothSigns move relabel signed) (nativeGraph_mono move relabel) compatible (graphUniform move relabel ordinary)⟩

/-- Every degree keeps the actual entire clock matching choices and
    fixes all three prescribed boundary parts. -/
abbrev prescribedSpace :=
  space (line move relabel) (trajectory move relabel) (projects move relabel) (baseGraph move relabel)
    (prescribedAnchor move relabel ordinary signed compatible)

abbrev prescribedSpaceProjection :=
  pointProjection (line move relabel) (trajectory move relabel) (projects move relabel) (baseGraph move relabel)
    (prescribedAnchor move relabel ordinary signed compatible)

/-- Fill every exterior cube of sections for the class containing the
    actual native stationary graph and original signed extents. -/
def uniformPrescribedSpace :
    UniformFillers (over := prescribedSpaceProjection move relabel ordinary signed compatible)
      (cofibrations (P (B := B)) (arrow move relabel)) :=
  uniformSpace (line move relabel) (trajectory move relabel) (projects move relabel) (baseGraph move relabel)
    (prescribedAnchor move relabel ordinary signed compatible) (graphUniform move relabel ordinary)

/-- The actual prescribed space of clock sections has a chosen natural
    contraction in all degrees. -/
def contractedPrescribedSpace :
    ContractedFibres (prescribedSpaceProjection move relabel ordinary signed compatible) :=
  contracted (line move relabel) (trajectory move relabel) (projects move relabel) (baseGraph move relabel)
    (prescribedAnchor move relabel ordinary signed compatible) (graphUniform move relabel ordinary)

/-- An independent chosen clock with the same exact reads names an actual
    vertex of this fixed-boundary space. -/
def prescribedVertex (selected : ArgumentSection (clockArrow move relabel))
    (selectedAgrees : Preserves (line move relabel) (trajectory move relabel) (projects move relabel)
      (draw move relabel) (finish move relabel) (bothSigns move relabel signed) ordinary selected) :
    (prescribedSpace move relabel ordinary signed compatible).At 0 :=
  section_vertex (line move relabel) (trajectory move relabel) (projects move relabel) (draw move relabel)
    (finish move relabel) (baseGraph move relabel) (bothSigns move relabel signed) ordinary
    (prescribedAnchor move relabel ordinary signed compatible) selected
    (prescribedAnchor_agrees move relabel ordinary signed compatible) selectedAgrees

end PrescribedChoices

end
end NatCubical.Glue.Sections.SignatureNativeMovingRelabelGraphChoice
