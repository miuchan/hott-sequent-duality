import CubicalSignatureNativeStationaryGraphReceipts
import CubicalSignatureNativeClockPrescriptionForPaths

namespace NatCubical.Glue.Sections.SignatureNativeDiscreteClockObstruction

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixDisplayPresentation (native)
open SignatureNativePrefixExpressions (indices projection)
open SignatureNativeDependentSortDisplays (sigmaIso)
open SignatureNativeSetTransportProfiles (discrete)
open SignatureNativeStationaryGraphReceipts (labelled labelArrow labelGraphLift)
open SignatureNativeMemberIdentityCartesian (ambient)
open SignatureNativePiClockComparison (clocked lowerDrop lowerDropLift clockLower evaluate argumentClock)
open SignatureNativeCompactPiPathAssembly (evaluate_constant)
open SignatureNativeCodeLinePullbacks (Cylinder endpointMap)
open SignatureNativePiAdjoinedGraph (original_allowed)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open DependentProduct (ArgumentSection matchingArgument)
open BrownMappingPaths (paths constant)
open SignatureNativeClockPrescriptionForPaths (cofibrations)
open SignatureNativeClockGraphPrescription (drawRequest)

universe u

noncomputable section

set_option maxHeartbeats 1600000

variable {B : Context.{u}} {I J : SignatureNativeUniverseRoofs.Model B} {L M : Type u}
  (move : SignatureNativeUniverseRoofs.Arrow I J) (relabel : L → M)

private abbrev P := Prefix.native B
private abbrev E := native (P (B := B)).paths
private abbrev S := indices (P (B := B)).paths
private abbrev f := labelArrow move relabel
private abbrev path := (P (B := B)).paths (f move relabel)
private abbrev X := labelled I L
private abbrev Y := labelled J M
private abbrev W := (E (B := B)).family (path move relabel).apex
abbrev clock := clockLower ((S (B := B)).motion (f move relabel)) ((E (B := B)).motions.value (f move relabel))
  ((E (B := B)).motions.projects (f move relabel))
private abbrev ClockPoint := (clocked (W move relabel)).family.total

private abbrev Name (K : SignatureNativeUniverseRoofs.Model B) (D : Type u) :=
  ((E (B := B)).family (labelled K D)).family.total

private def named (K : SignatureNativeUniverseRoofs.Model B) {D : Type u} {d : Nat}
    (index : K.family.total.At d) (label : D) : (Name K D).At d :=
  ((E (B := B)).read (labelled K D)).backward.apply ((sigmaIso K (discrete K.family.total D)).forward.apply ⟨index, label⟩)

def tag (K : SignatureNativeUniverseRoofs.Model B) {D : Type u} {d : Nat} (point : (Name K D).At d) : D :=
  ((sigmaIso K (discrete K.family.total D)).backward.apply (((E (B := B)).read (labelled K D)).forward.apply point)).2

private theorem tag_named (K : SignatureNativeUniverseRoofs.Model B) {D : Type u} {d : Nat}
    (index : K.family.total.At d) (label : D) : tag K (named K index label) = label :=
  congrArg (fun p => ((sigmaIso K (discrete K.family.total D)).backward.apply p).2)
    (((E (B := B)).read (labelled K D)).forward_backward _)

private theorem tag_restrict (K : SignatureNativeUniverseRoofs.Model B) {D : Type u} {d e : Nat}
    (point : (Name K D).At d) (sub : CubeSub d e) : tag K ((Name K D).restrict point sub) = tag K point := by
  let read := ((E (B := B)).read (labelled K D)).forward.thenMap (sigmaIso K (discrete K.family.total D)).backward
  exact congrArg (fun p : (discrete K.family.total D).family.total.At e => p.2) (read.natural point sub)

private theorem named_over (K : SignatureNativeUniverseRoofs.Model B) {D : Type u} {d : Nat}
    (index : K.family.total.At d) (label : D) :
    ((E (B := B)).family (labelled K D)).family.projection.apply (named K index label) = index :=
  congrArg (fun map => map.apply ((sigmaIso K (discrete K.family.total D)).forward.apply ⟨index, label⟩))
    ((E (B := B)).backward_over (labelled K D))

private abbrev ending := (E (B := B)).endpoint.change (f move relabel)
private abbrev draw := (E (B := B)).endpoint.change (path move relabel).graph
private abbrev left := (E (B := B)).endpoint.change (path move relabel).left

private theorem named_move {d : Nat} (point : I.family.total.At d) (label : L) :
    (ending move relabel).value.apply (named I point label) = named J (move.value.apply point) (relabel label) := by
  change ((E (B := B)).read (labelled J M)).backward.apply
    ((f move relabel).total.value.apply (((E (B := B)).read (labelled I L)).forward.apply (named I point label))) = _
  exact congrArg (fun value => ((E (B := B)).read (labelled J M)).backward.apply ((f move relabel).total.value.apply value))
    (((E (B := B)).read (labelled I L)).forward_backward _)

private theorem tag_move {d : Nat} (point : (Name I L).At d) :
    tag J ((ending move relabel).value.apply point) = relabel (tag I point) := by
  change ((sigmaIso J (discrete J.family.total M)).backward.apply
    (((E (B := B)).read (labelled J M)).forward.apply (((E (B := B)).read (labelled J M)).backward.apply _))).2 = _
  rw [((E (B := B)).read (labelled J M)).forward_backward]
  rfl

private def drawPlace {d : Nat} (point : (Name I L).At d) : (Cylinder ((S (B := B)).space (path move relabel).apex)).At d :=
  (endpointMap _ false).apply
    (((S (B := B)).change (path move relabel).graph).apply (((E (B := B)).family (X (I := I) (L := L))).family.projection.apply point))

private theorem drawFits {d : Nat} (point : (Name I L).At d) :
    (W move relabel).family.projection.apply ((draw move relabel).value.apply point) = (drawPlace move relabel point).1 :=
  (draw move relabel).over point

private def drawPoint {d : Nat} (point : (Name I L).At d) : (ClockPoint move relabel).At d :=
  (lowerDropLift (W move relabel)).lift (drawPlace move relabel point)
    ((draw move relabel).value.apply point) (drawFits move relabel point)

private theorem drawPoint_drop {d : Nat} (point : (Name I L).At d) :
    (lowerDrop (W move relabel)).value.apply (drawPoint move relabel point) = (draw move relabel).value.apply point :=
  (lowerDropLift (W move relabel)).lift_value _ _ (drawFits move relabel point)

private theorem drawPoint_parameter {d : Nat} (point : (Name I L).At d) :
    (clocked (W move relabel)).family.projection.apply (drawPoint move relabel point) = drawPlace move relabel point :=
  (lowerDropLift (W move relabel)).lift_parameter _ _ (drawFits move relabel point)

private theorem drawPoint_value {d : Nat} (point : (Name I L).At d) :
    (clock move relabel).value.apply (drawPoint move relabel point) = (ending move relabel).value.apply point := by
  let trajectory := (E (B := B)).motions.value (f move relabel)
  let drew := (draw move relabel).value.apply point
  let visible := (endpointMap (Name I L) false).apply point
  have givenClock : (argumentClock (W move relabel)).apply (drawPoint move relabel point) =
      (endpointMap (W move relabel).family.total false).apply drew :=
    Prod.ext (drawPoint_drop move relabel point)
      (congrArg (fun place : (Cylinder ((S (B := B)).space (path move relabel).apex)).At d => place.2)
        (drawPoint_parameter move relabel point))
  have atSign := congrArg (fun map => map.apply drew)
    (SignatureNativePiClockComparison.evaluate_signed trajectory false)
  have constantLine := congrArg (fun map => map.apply point) ((E (B := B)).motions.graph (f move relabel))
  have constantEnd := congrArg (fun map => map.apply ((ending move relabel).value.apply point))
    (SignatureNativePiClockComparison.evaluate_signed (constant (Name J M)) false)
  have constantValue := congrArg (fun map => map.apply visible) (evaluate_constant (ending move relabel).value)
  have constantAt := congrArg (fun map => map.apply visible)
    (SignatureNativePiClockComparison.evaluate_pre (ending move relabel).value (constant (Name J M)))
  exact (congrArg (evaluate trajectory).apply givenClock).trans (atSign.trans
    ((congrArg (fun value => (BrownMappingPaths.endpoint (Name J M) false).apply value) constantLine).trans
      (constantEnd.symm.trans (constantAt.symm.trans constantValue))))

private abbrev lowerRead := (lowerDrop (W move relabel)).value.thenMap (left move relabel).value

private theorem lowerRead_draw {d : Nat} (point : (Name I L).At d) :
    (lowerRead move relabel).apply (drawPoint move relabel point) = point := by
  change (left move relabel).value.apply ((lowerDrop (W move relabel)).value.apply (drawPoint move relabel point)) = _
  rw [drawPoint_drop]
  let endpoint := (E (B := B)).endpoint
  have round := (endpoint.map_comp (path move relabel).graph (path move relabel).left).symm.trans
    ((congrArg (fun arrow => (endpoint.change arrow).value) (path move relabel).graph_left).trans
      (endpoint.map_id (X (I := I) (L := L))))
  exact congrArg (fun map => map.apply point) round

def lowerLabel {d : Nat} (point : (ClockPoint move relabel).At d) : L :=
  tag I ((lowerRead move relabel).apply point)

private theorem lowerLabel_restrict {d e : Nat} (point : (ClockPoint move relabel).At d) (sub : CubeSub d e) :
    lowerLabel move relabel ((ClockPoint move relabel).restrict point sub) = lowerLabel move relabel point := by
  exact (congrArg (tag I) ((lowerRead move relabel).natural point sub).symm).trans (tag_restrict I _ sub)

private theorem lowerLabel_draw {d : Nat} (point : I.family.total.At d) (label : L) :
    lowerLabel move relabel (drawPoint move relabel (named I point label)) = label := by
  rw [lowerLabel, lowerRead_draw]
  exact tag_named I point label

private abbrev OriginalFill := UniformFillers (over := matchingArgument (clock move relabel)) Cofibrations.original

/-- Uniform fillers at the original clock force injectivity of the
    original discrete relabelling, even though the graph square itself
    is Cartesian for every relabelling. -/
theorem injective_of_uniform (point : I.family.total.At 0) (fill : OriginalFill move relabel) :
    Function.Injective relabel := by
  intro first next same
  let p := drawPoint move relabel (named I point first)
  let q := drawPoint move relabel (named I point next)
  have sameRequest : (matchingArgument (clock move relabel)).apply p = (matchingArgument (clock move relabel)).apply q := by
    apply Subtype.ext
    apply Prod.ext
    · change (clocked (W move relabel)).family.projection.apply (drawPoint move relabel (named I point first)) =
        (clocked (W move relabel)).family.projection.apply (drawPoint move relabel (named I point next))
      exact (drawPoint_parameter move relabel _).trans
        ((congrArg ((endpointMap _ false).apply ∘ ((S (B := B)).change (path move relabel).graph).apply)
          ((named_over I point first).trans (named_over I point next).symm)).trans
          (drawPoint_parameter move relabel _).symm)
    · change (clock move relabel).value.apply (drawPoint move relabel (named I point first)) =
        (clock move relabel).value.apply (drawPoint move relabel (named I point next))
      rw [drawPoint_value, drawPoint_value, named_move, named_move, same]
  let contract := fill.contractedFibres
  have read (value : (ClockPoint move relabel).At 0) :
      lowerLabel move relabel value = lowerLabel move relabel (contract.centre.apply ((matchingArgument (clock move relabel)).apply value)) :=
    (congrArg (lowerLabel move relabel) (contract.upper value)).symm.trans
      ((lowerLabel_restrict move relabel (contract.line value) (CubeSub.close true)).trans
        ((lowerLabel_restrict move relabel (contract.line value) (CubeSub.close false)).symm.trans
          (congrArg (lowerLabel move relabel) (contract.lower value))))
  exact (lowerLabel_draw move relabel point first).symm.trans
    ((read p).trans ((congrArg (fun request => lowerLabel move relabel (contract.centre.apply request)) sameRequest).trans
      ((read q).symm.trans (lowerLabel_draw move relabel point next))))

private theorem tag_evaluate {A : Context.{u}} {K : SignatureNativeUniverseRoofs.Model B} {D : Type u}
    {d : Nat} (whole : Map A (paths (Name K D))) (point : (Cylinder A).At d) :
    tag K ((evaluate whole).apply point) =
      tag K ((BrownMappingPaths.endpoint (Name K D) false).apply (whole.apply point.1)) := by
  obtain ⟨parameter, time⟩ := point
  induction time using Quot.ind with
  | mk name =>
    exact (tag_restrict K (whole.apply parameter) (substituteNewest (name 0))).trans
      (tag_restrict K (whole.apply parameter) (CubeSub.close false)).symm

theorem tag_clock {d : Nat} (point : (ClockPoint move relabel).At d) :
    tag J ((clock move relabel).value.apply point) = relabel (lowerLabel move relabel point) := by
  let motion := (E (B := B)).motions
  let parameter := (argumentClock (W move relabel)).apply point
  have lower := congrArg (fun map => map.apply parameter.1) (motion.lower (f move relabel))
  exact (tag_evaluate (motion.value (f move relabel)) parameter).trans
    ((congrArg (tag J) lower).trans (tag_move move relabel _))

/-- A natural clock section must reach every target label at an actual
    stationary request based at the supplied source index. -/
theorem surjective_of_section (point : I.family.total.At 0) (choose : ArgumentSection (clock move relabel)) :
    Function.Surjective relabel := by
  intro label
  let labelPoint := named J (move.value.apply point) label
  let ordinary : (SignatureNativeClockGraphPrescription.OldRequest
      (V := (E (B := B)).family (Y (J := J) (M := M))) ((S (B := B)).change (f move relabel))).At 0 :=
    ⟨(point, labelPoint), named_over J (move.value.apply point) label⟩
  let requested := (drawRequest ((S (B := B)).motion (f move relabel)) ((S (B := B)).motion_graph (f move relabel))).apply
    ((endpointMap _ false).apply ordinary)
  let lifted := choose.choose.apply requested
  have chosen : (clock move relabel).value.apply lifted = labelPoint := choose.argument requested
  exact ⟨lowerLabel move relabel lifted,
    (tag_clock move relabel lifted).symm.trans ((congrArg (tag J) chosen).trans (tag_named J _ _))⟩

theorem bijective_of_uniform (point : I.family.total.At 0) (fill : OriginalFill move relabel) :
    Function.Injective relabel ∧ Function.Surjective relabel :=
  ⟨injective_of_uniform move relabel point fill, surjective_of_section move relabel point (ArgumentSection.ofUniform fill)⟩

abbrev GraphFill := UniformFillers (over := matchingArgument (clock move relabel))
  (cofibrations (P (B := B)) (f move relabel))

def GraphFill.original (fill : GraphFill move relabel) : OriginalFill move relabel where
  lifts face allowed := fill.lifts face (original_allowed _ allowed)
  natural allowed := fill.natural (original_allowed _ allowed)

theorem injective_of_graphUniform (point : I.family.total.At 0) (fill : GraphFill move relabel) :
    Function.Injective relabel :=
  injective_of_uniform move relabel point (fill.original move relabel)

/-- A concrete split relabelling has the native graph lift, but it
    cannot supply the original clock's uniform matching operation. -/
theorem split_not_uniform {base : Context.{0}} {old last : SignatureNativeUniverseRoofs.Model base}
    (change : SignatureNativeUniverseRoofs.Arrow old last) (point : old.family.total.At 0) :
    ¬ Nonempty (GraphFill change (Prod.fst : Bool × Bool → Bool)) := by
  rintro ⟨fill⟩
  have same := injective_of_graphUniform change (Prod.fst : Bool × Bool → Bool) point fill
    (a₁ := (false, false)) (a₂ := (false, true)) rfl
  exact Bool.noConfusion (congrArg Prod.snd same)

/-- The same actual split native arrow has a Cartesian stationary graph
    but fails the ambient clock condition of the mixed history theorem. -/
theorem split_graph_without_uniform {base : Context.{0}} {old last : SignatureNativeUniverseRoofs.Model base}
    (change : SignatureNativeUniverseRoofs.Arrow old last) (point : old.family.total.At 0) :
    Nonempty ((ambient (projection (Prefix.native base).paths)
      ((Prefix.native base).paths (labelArrow change (Prod.fst : Bool × Bool → Bool))).graph).Lift) ∧
    ¬ Nonempty (GraphFill change (Prod.fst : Bool × Bool → Bool)) :=
  ⟨⟨labelGraphLift change (Prod.fst : Bool × Bool → Bool)⟩, split_not_uniform change point⟩

end
end NatCubical.Glue.Sections.SignatureNativeDiscreteClockObstruction
