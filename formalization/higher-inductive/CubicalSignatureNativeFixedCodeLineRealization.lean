import CubicalSignatureNativeFixedCodeLineTransport
import CubicalSignatureNativePrefixCodeLineKanRealignment
import CubicalSignatureNativeCodeLineClockSpan

namespace NatCubical.Glue.Sections.SignatureNativeFixedCodeLineRealization

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeCodeLinePullbacks (Cylinder endpointMap)
open SignatureNativeCodeLineClockSpan (intervalDrop)
open SignatureNativeCodeLineTransportSpans (clock clock_endpoint)
open SignatureNativeUniverseRoofs (Model Arrow Marked)
open SignatureNativeFixedCodeLineTransport (Line transportSpan transport include_trajectory fraction)
open SignatureNativeSignedDisplayRealignment (EndpointIso wholeIso prescribedInclude prescribedInclude_exact)
open SignatureNativePrefixCodeLineKanRealignment (fibrant atEnd)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths)
open CubicalMaps (Iso)
open RoofLocalization (Inverse)
open GuardedCarrierReflection (composeInverse)
open GuardedCarrierReflection.Localization (includeMaps inverts)

universe u

noncomputable section

variable {A : Context.{u}} (ends : Bool → Model A)

private abbrev Cat := SignatureNativeUniverseRoofs.category A
private abbrev original := (ends false).reindex (intervalDrop A)
private abbrev read (side : Bool) := (original ends).family.reindexFamilyMap (endpointMap A side)
private abbrev drop := (ends false).family.reindexFamilyMap (intervalDrop A)
private abbrev rawLift := (ends false).family.reindexLift (intervalDrop A)

private def readsBase (side : Bool) : Arrow ((original ends).reindex (endpointMap A side)) (ends false) :=
  (read ends side).thenFamily (drop ends)

private def readsLift (side : Bool) : (readsBase ends side).Lift :=
  ((original ends).family.reindexLift (endpointMap A side)).thenLift (rawLift ends)

private def backBase (side : Bool) : Arrow (ends false) ((original ends).reindex (endpointMap A side)) :=
  ⟨liftMap (readsLift ends side) (ends false).family.projection (Map.identityMap _) (fun _ => rfl),
    fun point => (readsLift ends side).lift_parameter point.1 point rfl⟩

private def readsInverse (side : Bool) : Inverse (E := Cat (A := A)) (readsBase ends side) where
  inv := backBase ends side
  forward_inv := FamilyMap.equal_of_value_eq fun point =>
    (readsLift ends side).ext
      (((backBase ends side).over ((readsBase ends side).value.apply point)).trans ((readsBase ends side).over point))
      ((readsLift ends side).lift_value ((readsBase ends side).value.apply point).1 ((readsBase ends side).value.apply point) rfl)
  inv_forward := FamilyMap.equal_of_value_eq fun point => (readsLift ends side).lift_value point.1 point rfl

variable (map : Arrow (ends false) (ends true)) (inverse : Inverse (E := Cat (A := A)) map)

private def choice : (side : Bool) → Arrow (ends false) (ends side)
  | false => (Cat (A := A)).id (ends false)
  | true => map

private def choiceInverse (side : Bool) : Inverse (E := Cat (A := A)) (choice ends map side) := by
  cases side with
  | false => exact ⟨_, (Cat (A := A)).id_then _, (Cat (A := A)).id_then _⟩
  | true => exact inverse

private def toEnd (side : Bool) : Arrow ((original ends).reindex (endpointMap A side)) (ends side) :=
  (readsBase ends side).thenFamily (choice ends map side)

private def toEndInverse (side : Bool) : Inverse (E := Cat (A := A)) (toEnd ends map side) :=
  composeInverse (readsInverse ends side) (choiceInverse ends map inverse side)

private def endpointIso (side : Bool) : EndpointIso (original ends).family (fun s => (ends s).family) side where
  iso := {
    forward := (toEnd ends map side).value
    backward := (toEndInverse ends map inverse side).inv.value
    backward_forward point := congrArg (fun f : Arrow ((original ends).reindex (endpointMap A side)) _ => f.value.apply point)
      (toEndInverse ends map inverse side).forward_inv
    forward_backward point := congrArg (fun f : Arrow (ends side) _ => f.value.apply point)
      (toEndInverse ends map inverse side).inv_forward }
  over := Map.equal_of_apply_eq (toEnd ends map side).over

/-- Realize an actual strict fibre isomorphism by the constant lower
    cylinder, realigned with the two original signed chosen Kan operations. -/
def realize : Line ends where
  whole := fibrant (original ends) ends (endpointIso ends map inverse)
  atEnd := atEnd (original ends) ends (endpointIso ends map inverse)

private abbrev chart := wholeIso (original ends).family (fun s => (ends s).family) (endpointIso ends map inverse)

private theorem realized_cast {F : Displayed.{u+1,u} (Cylinder A)} {E : Displayed.{u+1,u} A}
    (side : Bool) (same : F.reindex (endpointMap A side) = E) :
    F.realizedMap (endpointMap A side) same =
      cast (congrArg (fun display : Displayed.{u+1,u} A => FamilyMap display.projection F.projection (endpointMap A side)) same)
        (F.reindexFamilyMap (endpointMap A side)) := by
  cases same
  rfl

private theorem include_exact (side : Bool) : (realize ends map inverse).include side =
    prescribedInclude (original ends).family (fun s => (ends s).family) (endpointIso ends map inverse) side := by
  exact (realized_cast side (congrArg Fibrant.family ((realize ends map inverse).atEnd side))).trans
    (prescribedInclude_exact _ _ _ side).symm

/-- The actual realigned line still has the constant lower display
as its entire underlying presheaf. -/
def wholeChart : Iso (original ends).family.total (realize ends map inverse).whole.family.total :=
  chart ends map inverse

theorem wholeChart_over : (wholeChart ends map inverse).forward.thenMap
    (realize ends map inverse).whole.family.projection = (original ends).family.projection :=
  rfl

private def rawPoint {d : Nat} (point : (ends false).family.total.At d) : (original ends).family.total.At (d+1) :=
  (rawLift ends).lift ((clock A).line point.1) ((ends false).family.total.restrict point CubeSub.weaken) rfl

private def nameClock : Map (ends false).family.total (paths (original ends).family.total) where
  apply := rawPoint ends
  natural point sub := by
    apply (rawLift ends).ext
    · change (Cylinder A).restrict ((clock A).line point.1) sub.lift =
        (clock A).line (A.restrict point.1 sub)
      exact (clock A).natural point.1 sub
    · let p := rawPoint ends point
      let q := (ends false).family.total.restrict point sub
      have reads {n : Nat} (here : (ends false).family.total.At n) : (drop ends).value.apply (rawPoint ends here) =
          (ends false).family.total.restrict here CubeSub.weaken :=
        (rawLift ends).lift_value ((clock A).line here.1) ((ends false).family.total.restrict here CubeSub.weaken) rfl
      exact ((drop ends).value.natural p sub.lift).symm.trans
        ((congrArg (fun point => (ends false).family.total.restrict point sub.lift) (reads point)).trans
          ((restrict_weaken_lift (ends false).family.total point sub).trans (reads q).symm))

private theorem nameClock_base {d : Nat} (point : (ends false).family.total.At d) :
    ((nameClock ends).apply point).1 = (clock A).line point.1 :=
  (rawLift ends).lift_parameter ((clock A).line point.1) ((ends false).family.total.restrict point CubeSub.weaken) rfl

private theorem nameClock_reads {d : Nat} (point : (ends false).family.total.At d) :
    (drop ends).value.apply ((nameClock ends).apply point) = (ends false).family.total.restrict point CubeSub.weaken :=
  (rawLift ends).lift_value ((clock A).line point.1) ((ends false).family.total.restrict point CubeSub.weaken) rfl

private theorem nameClock_end (side : Bool) {d : Nat} (point : (ends false).family.total.At d) :
    (original ends).family.total.restrict ((nameClock ends).apply point) (CubeSub.close side) =
      (read ends side).value.apply ((backBase ends side).value.apply point) := by
  apply (rawLift ends).ext
  · exact (congrArg (fun cube => (Cylinder A).restrict cube (CubeSub.close side)) (nameClock_base ends point)).trans
      ((congrArg (fun map => map.apply point.1) (clock_endpoint A side)).trans
        ((congrArg (endpointMap A side).apply ((backBase ends side).over point)).trans
          ((read ends side).over _).symm))
  · exact ((drop ends).value.natural ((nameClock ends).apply point) (CubeSub.close side)).symm.trans
      ((congrArg (fun value => (ends false).family.total.restrict value (CubeSub.close side)) (nameClock_reads ends point)).trans
        ((restrict_weaken_close (ends false).family.total point side).trans
          (congrArg (fun f => f.value.apply point) (readsInverse ends side).inv_forward).symm))

private def liftWhole : Map (ends false).family.total (paths (realize ends map inverse).whole.family.total) :=
  (nameClock ends).thenMap (BrownMappingPaths.applyPaths (chart ends map inverse).forward)

private theorem liftWhole_over {d : Nat} (point : (ends false).family.total.At d) :
    ((liftWhole ends map inverse).apply point).1 = (clock A).line point.1 := nameClock_base ends point

/-- A whole lift of the original lower input names a section of the
    actual marked lower span leg. -/
def sectionArrow : Arrow (ends false) (transportSpan ends (realize ends map inverse)).apex :=
  ⟨(SignatureNativeLinePathSpans.nameMap (clock A) (realize ends map inverse).whole (ends false).family.projection
    (liftWhole ends map inverse) (liftWhole_over ends map inverse)).value, fun _ => rfl⟩

private theorem include_choice (side : Bool) {d : Nat} (point : (ends false).family.total.At d) :
    ((realize ends map inverse).include side).value.apply ((choice ends map side).value.apply point) =
      (chart ends map inverse).forward.apply ((read ends side).value.apply ((backBase ends side).value.apply point)) := by
  have cancelled : (choiceInverse ends map inverse side).inv.value.apply ((choice ends map side).value.apply point) = point :=
    congrArg (fun f : Arrow (ends false) _ => f.value.apply point) (choiceInverse ends map inverse side).forward_inv
  refine (congrArg (fun m => m.value.apply ((choice ends map side).value.apply point)) (include_exact ends map inverse side)).trans ?_
  change (chart ends map inverse).forward.apply ((read ends side).value.apply
    ((backBase ends side).value.apply ((choiceInverse ends map inverse side).inv.value.apply ((choice ends map side).value.apply point)))) = _
  rw [cancelled]

private theorem wholeChart_reads_choice (side : Bool) {d : Nat} (point : (ends false).family.total.At d) :
    (drop ends).value.apply ((wholeChart ends map inverse).backward.apply
      (((realize ends map inverse).include side).value.apply ((choice ends map side).value.apply point))) = point :=
  (congrArg (fun member => (drop ends).value.apply ((wholeChart ends map inverse).backward.apply member))
      (include_choice ends map inverse side point)).trans
    ((congrArg (drop ends).value.apply ((chart ends map inverse).backward_forward _)).trans
      (congrArg (fun arrow => arrow.value.apply point) (readsInverse ends side).inv_forward))

theorem wholeChart_reads_lower {d : Nat} (point : (ends false).family.total.At d) :
    (drop ends).value.apply ((wholeChart ends map inverse).backward.apply
      (((realize ends map inverse).include false).value.apply point)) = point :=
  wholeChart_reads_choice ends map inverse false point

theorem wholeChart_reads_upper {d : Nat} (point : (ends false).family.total.At d) :
    (drop ends).value.apply ((wholeChart ends map inverse).backward.apply
      (((realize ends map inverse).include true).value.apply (map.value.apply point))) = point :=
  wholeChart_reads_choice ends map inverse true point

theorem section_reads (side : Bool) :
    (sectionArrow ends map inverse).thenFamily ((transportSpan ends (realize ends map inverse)).leg side) = choice ends map side := by
  apply FamilyMap.equal_of_value_eq
  intro d point
  let X := realize ends map inverse
  let chosen := (sectionArrow ends map inverse).value.apply point
  have trajectory := SignatureNativeLinePathSpans.nameMap_trajectory (clock A) X.whole (ends false).family.projection
    (liftWhole ends map inverse) (liftWhole_over ends map inverse) point
  apply Line.include_injective X side
  refine (include_trajectory ends X side chosen).trans ?_
  refine (congrArg (fun value => X.whole.family.total.restrict value (CubeSub.close side)) trajectory).trans ?_
  exact ((chart ends map inverse).forward.natural ((nameClock ends).apply point) (CubeSub.close side)).trans
    ((congrArg (chart ends map inverse).forward.apply (nameClock_end ends side point)).trans
      (include_choice ends map inverse side point).symm)

/-- The original localization reads precisely the given strict endpoint
    isomorphism from this realized line. -/
theorem realized_transport :
    transport ends (realize ends map inverse) = (includeMaps (D := Cat (A := A)) Marked).map map := by
  let span := transportSpan ends (realize ends map inverse)
  let L := SignatureNativeFixedCodeLineTransport.Localized A
  let Q := includeMaps (D := Cat (A := A)) Marked
  let lower := inverts (D := Cat (A := A)) Marked (span.leg false) (span.cover false)
  have split : L.thenDo (Q.map (sectionArrow ends map inverse)) (Q.map (span.leg false)) = L.id (ends false) :=
    (Q.map_comp _ _).symm.trans ((congrArg Q.map (section_reads ends map inverse false)).trans (Q.map_id _))
  have chosen : lower.inv = Q.map (sectionArrow ends map inverse) :=
    Inverse.cancel_right lower (lower.inv_forward.trans split.symm)
  change L.thenDo lower.inv (Q.map (span.leg true)) = Q.map map
  exact (congrArg (fun arrow => L.thenDo arrow (Q.map (span.leg true))) chosen).trans
    ((Q.map_comp _ _).symm.trans (congrArg Q.map (section_reads ends map inverse true)))

include inverse in
/-- Distinct strict endpoint isomorphisms are an obstruction whenever
    their images in the native endpoint localization remain different. -/
theorem isomorphisms_no_weakly_initial (other : Arrow (ends false) (ends true))
    (otherInverse : Inverse (E := Cat (A := A)) other)
    (different : (includeMaps (D := Cat (A := A)) Marked).map map ≠ (includeMaps (D := Cat (A := A)) Marked).map other)
    (mark : ∀ {X Y : Line ends}, SignatureNativeFixedCodeLineTransport.Move ends X Y → Prop) :
    ¬ ∃ source : Line ends, ∀ target : Line ends,
      Nonempty ((GuardedCarrierReflection.Localization.category
        (D := SignatureNativeFixedCodeLineTransport.category ends) mark).Hom source target) :=
  SignatureNativeFixedCodeLineTransport.no_weakly_initial ends (realize ends map inverse) (realize ends other otherInverse)
    (fun same => different ((realized_transport ends map inverse).symm.trans
      (same.trans (realized_transport ends other otherInverse)))) mark

end
end NatCubical.Glue.Sections.SignatureNativeFixedCodeLineRealization
