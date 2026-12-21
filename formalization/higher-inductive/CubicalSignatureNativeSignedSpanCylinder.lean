import CubicalSignatureNativeAttachmentCylinder
import CubicalSignatureNativeCodeLinePullbacks
import CubicalSignatureNativeGuardedCellModelsPullbacks
import CubicalSignatureCubicalCylinderRealization
import CubicalSignatureCubicalElementProducts

namespace NatCubical.Glue.Sections.SignatureNativeSignedSpanCylinder

open SignatureIdentityCompiler (Context)
open RelativeMapHomotopy (endPosition)
open SignatureNativeClockEndpoints (readSign readSign_end)
open SignatureNativeAttachmentCylinder (atClock clockEnd)
open SignatureNativePrefixRelativeMapSpaces (Product tensor fst)
open SignatureNativePrefixCellAttachment (pushout seed cell glue seed_mono)
open SignatureNativeCodeLinePullbacks (Cylinder endpointMap)
open SignatureNativeGuardedCellModelsPullbacks (TotalPullback)
open NatCubical.Glue.Sections.SignatureCubicalElementPushout (elementMap Weak seedInverse)
open NatCubical.Glue.Sections.SignatureCubicalCylinderRealization (weakPushoutLaws)
open NatCubical.Glue.Sections.SignatureCubicalElementProducts (productWeak)
open NatCubical.Glue.Sections.SignatureSimplicialFibrantReduction (nativeRealization)
open NatCubical.Glue.Sections.SignatureCubicalElements (Substitution Arrow)
open NatCubical.Glue.Sections.SignatureCocycleNerveInitiality (constant)
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Functor Transformation Inverse)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves

universe u
noncomputable section

abbrev Clock := SignatureNativePathInputRule.Clock

variable {A : Context.{u}} {E : Bool → Context.{u}} (leg : ∀ side, Map A (E side))

private abbrev Lower := pushout (atClock A false) (leg false)
private abbrev lowerIn := seed (atClock A false) (leg false)
private abbrev lowerTrack := cell (atClock A false) (leg false)
private abbrev upperGuard := (atClock A true).thenMap (lowerTrack leg)

/-- The two actual pushouts of a span cylinder, first at the lower
    endpoint and then at the upper endpoint. Its carrier depends only
    on the original span and uses no sections of its two legs. -/
abbrev total := pushout (upperGuard leg) (leg true)

private abbrev throughLower := seed (upperGuard leg) (leg true)
private abbrev upperIn := cell (upperGuard leg) (leg true)

def signed (side : Bool) : Map (E side) (total leg) :=
  match side with
  | false => (lowerIn leg).thenMap (upperIn leg)
  | true => throughLower leg

abbrev track := (lowerTrack leg).thenMap (upperIn leg)

theorem track_signed (side : Bool) : (atClock A side).thenMap (track leg) = (leg side).thenMap (signed leg side) := by
  cases side
  · exact congrArg (fun m => m.thenMap (upperIn leg)) (glue (atClock A false) (leg false)).symm
  · exact (glue (upperGuard leg) (leg true)).symm

private theorem atClock_injective (side : Bool) (d : Nat) : Function.Injective ((atClock A side).apply (d := d)) :=
  fun _ _ same => congrArg Prod.fst same

private def observeUpper {d : Nat} (point : (Lower leg).At d) : Option (A.At d) :=
  Quot.lift (fun p : (E false).At d ⊕ (Product A Clock.{u}).At d =>
    match p with
    | .inl _ => none
    | .inr (probe, time) => if readSign time.down then some probe else none)
    (fun _ _ same => by
      cases same
      rfl) point

private theorem upperGuard_injective (d : Nat) : Function.Injective ((upperGuard leg).apply (d := d)) := by
  intro first next same
  exact Option.some.inj (congrArg (observeUpper leg) same)

private def retainedLower {d : Nat} (point : (Lower leg).At d) : Option ((E false).At d) :=
  Quot.lift (fun p : (E false).At d ⊕ (Product A Clock.{u}).At d =>
    match p with
    | .inl seed => some seed
    | .inr (probe, time) => if readSign time.down then none else some ((leg false).apply probe))
    (fun _ _ same => by cases same; rfl) point

private def readLower {d : Nat} (point : (total leg).At d) : Option ((E false).At d) :=
  Quot.lift (fun p : (E true).At d ⊕ (Lower leg).At d =>
    match p with
    | .inl _ => none
    | .inr lower => retainedLower leg lower)
    (fun _ _ same => by cases same; rfl) point

theorem signed_injective (side : Bool) (d : Nat) : Function.Injective ((signed leg side).apply (d := d)) := by
  cases side
  · intro first next same
    exact Option.some.inj (congrArg (readLower leg) same)
  · exact seed_mono (upperGuard leg) (leg true) (upperGuard_injective leg) d

theorem lower_attachment_injective (d : Nat) : Function.Injective ((atClock A false).apply (d := d)) :=
  atClock_injective false d

theorem upper_attachment_injective (d : Nat) : Function.Injective ((upperGuard leg).apply (d := d)) :=
  upperGuard_injective leg d

section Universal

variable {R : Context.{u}} (ends : ∀ side, Map (E side) R) (middle : Map (Product A Clock.{u}) R)
  (agrees : ∀ side, (leg side).thenMap (ends side) = (atClock A side).thenMap middle)

private abbrev intoLower := SignatureNativePrefixCellAttachment.descend (atClock A false) (leg false)
  (ends false) middle (agrees false)

/-- The strict pushout comparison is determined by both of the original
    endpoint maps and the entire original apex cylinder. -/
def descend : Map (total leg) R :=
  SignatureNativePrefixCellAttachment.descend (upperGuard leg) (leg true) (ends true) (intoLower leg ends middle agrees)
    (agrees true)

@[simp] theorem descend_signed (side : Bool) :
    (signed leg side).thenMap (descend leg ends middle agrees) = ends side := by
  cases side <;> rfl

@[simp] theorem descend_track : (track leg).thenMap (descend leg ends middle agrees) = middle := rfl

theorem ext {first next : Map (total leg) R}
    (endReads : ∀ side, (signed leg side).thenMap first = (signed leg side).thenMap next)
    (trackReads : (track leg).thenMap first = (track leg).thenMap next) : first = next :=
  SignatureNativePrefixCellAttachment.ext (upperGuard leg) (leg true) (endReads true)
    (SignatureNativePrefixCellAttachment.ext (atClock A false) (leg false) (endReads false) trackReads)

end Universal

section Maps

variable {A' : Context.{u}} {E' : Bool → Context.{u}} (leg' : ∀ side, Map A' (E' side))
  (middle : Map A A') (ends : ∀ side, Map (E side) (E' side))
  (commutes : ∀ side, (leg side).thenMap (ends side) = middle.thenMap (leg' side))

private abbrev middleWithClock := tensor middle (Map.identityMap Clock.{u})

include commutes in
private theorem map_fits (side : Bool) :
    (leg side).thenMap ((ends side).thenMap (signed leg' side)) =
      (atClock A side).thenMap ((middleWithClock middle).thenMap (track leg')) :=
  (congrArg (fun m => m.thenMap (signed leg' side)) (commutes side)).trans
    (congrArg middle.thenMap (track_signed leg' side).symm)

/-- Maps of the original spans induce maps of both pushouts, with no
    preservation condition on selected sections. -/
def map : Map (total leg) (total leg') :=
  descend leg (fun side => (ends side).thenMap (signed leg' side)) ((middleWithClock middle).thenMap (track leg'))
    (map_fits leg leg' middle ends commutes)

theorem map_signed (side : Bool) :
    (signed leg side).thenMap (map leg leg' middle ends commutes) = (ends side).thenMap (signed leg' side) :=
  descend_signed _ _ _ _ _

theorem map_track :
    (track leg).thenMap (map leg leg' middle ends commutes) = (middleWithClock middle).thenMap (track leg') :=
  descend_track _ _ _ _

end Maps

section Projection

variable {K : Context.{u}} (base : Map A K) (endBase : ∀ side, Map (E side) K)
  (fits : ∀ side, (leg side).thenMap (endBase side) = base)

private def baseTrack : Map (Product A Clock.{u}) (Cylinder K) where
  apply point := (base.apply point.1, point.2.down)
  natural point sub := Prod.ext (base.natural point.1 sub) rfl

include fits in
private theorem baseTrack_signed (side : Bool) :
    (leg side).thenMap ((endBase side).thenMap (endpointMap K side)) = (atClock A side).thenMap (baseTrack base) :=
  congrArg (fun m => m.thenMap (endpointMap K side)) (fits side)

/-- Project to the literal original arity and the unchanged line
    clock. The signed arrows use their original endpoint projections. -/
def project : Map (total leg) (Cylinder K) :=
  descend leg (fun side => (endBase side).thenMap (endpointMap K side)) (baseTrack base)
    (baseTrack_signed leg base endBase fits)

theorem project_signed (side : Bool) :
    (signed leg side).thenMap (project leg base endBase fits) = (endBase side).thenMap (endpointMap K side) :=
  descend_signed _ _ _ _ _

theorem project_track : (track leg).thenMap (project leg base endBase fits) = baseTrack base :=
  descend_track _ _ _ _

private theorem clock_ne {d : Nat} {s t : Bool} (distinct : s ≠ t) :
    (endPosition (e := d) s) ≠ endPosition t := fun same =>
  distinct ((readSign_end s).symm.trans ((congrArg readSign same).trans (readSign_end t)))

private theorem signed_from_track {d : Nat} (side : Bool) (x : A.At d) (time : Clock.{u}.At d)
    (onSide : time.down = endPosition side) :
    (signed leg side).apply ((leg side).apply x) = (track leg).apply (x, time) := by
  have actual : time = ⟨endPosition side⟩ := congrArg ULift.up onSide
  cases actual
  exact (congrArg (fun m => m.apply x) (track_signed leg side)).symm

private theorem signed_cover {d : Nat} (side : Bool) (x : (total leg).At d)
    (onSide : ((project leg base endBase fits).apply x).2 = endPosition side) :
    ∃ a : (E side).At d, (signed leg side).apply a = x := by
  induction x using Quot.ind with
  | mk point =>
    cases point with
    | inl upper =>
      have clock : endPosition true = endPosition side := onSide
      cases side with
      | false => exact (clock_ne (by decide : true ≠ false) clock).elim
      | true => exact ⟨upper, rfl⟩
    | inr lowered =>
      induction lowered using Quot.ind with
      | mk point =>
        cases point with
        | inl lower =>
          have clock : endPosition false = endPosition side := onSide
          cases side with
          | false => exact ⟨lower, rfl⟩
          | true => exact (clock_ne (by decide : false ≠ true) clock).elim
        | inr middle =>
          exact ⟨(leg side).apply middle.1, signed_from_track leg side middle.1 middle.2 onSide⟩

private abbrev signedFibre (side : Bool) := (endpointMap K side).pullback (project leg base endBase fits)

private theorem supplied {d : Nat} (side : Bool) (point : (signedFibre leg base endBase fits side).At d) :
    ∃ x : (E side).At d, (signed leg side).apply x = point.val.1 :=
  signed_cover leg base endBase fits side point.val.1 (congrArg Prod.snd point.property.symm)

private def readSigned (side : Bool) : Map (signedFibre leg base endBase fits side) (E side) where
  apply point := Classical.choose (supplied leg base endBase fits side point)
  natural point sub := signed_injective leg side _
    (((signed leg side).natural (Classical.choose (supplied leg base endBase fits side point)) sub).symm.trans
      ((congrArg ((total leg).restrict · sub) (Classical.choose_spec (supplied leg base endBase fits side point))).trans
        (Classical.choose_spec (supplied leg base endBase fits side
          ((signedFibre leg base endBase fits side).restrict point sub))).symm))

/-- Each signed restriction of the raw cylinder is the strict pullback
    giving the original endpoint display. This holds on arbitrary cube
    substitutions and before any fibrant replacement. -/
def signedPullback (side : Bool) :
    TotalPullback (project leg base endBase fits) (endpointMap K side) (signed leg side) (endBase side) where
  square := project_signed leg base endBase fits side
  unpack := readSigned leg base endBase fits side
  unpack_left := Map.equal_of_apply_eq fun point => Classical.choose_spec (supplied leg base endBase fits side point)
  unpack_right := Map.equal_of_apply_eq fun point => by
    let shown := readSigned leg base endBase fits side
    have H := congrArg
      (fun m => (m.apply (shown.apply point)).1) (project_signed leg base endBase fits side)
    exact H.symm.trans (congrArg Prod.fst ((congrArg (project leg base endBase fits).apply
      (Classical.choose_spec (supplied leg base endBase fits side point))).trans point.property.symm))
  unpack_pair point := signed_injective leg side _ (Classical.choose_spec (supplied leg base endBase fits side _))

section Move

variable {K' A' : Context.{u}} {E' : Bool → Context.{u}} (leg' : ∀ side, Map A' (E' side))
  (base' : Map A' K') (endBase' : ∀ side, Map (E' side) K')
  (fits' : ∀ side, (leg' side).thenMap (endBase' side) = base')
  (change : Map K K') (middle : Map A A') (ends : ∀ side, Map (E side) (E' side))
  (commutes : ∀ side, (leg side).thenMap (ends side) = middle.thenMap (leg' side))
  (middle_over : middle.thenMap base' = base.thenMap change)
  (ends_over : ∀ side, (ends side).thenMap (endBase' side) = (endBase side).thenMap change)

include middle_over ends_over in
/-- The map of cylinders uses the exact changed earlier base and the
    unchanged external clock, including at both prescribed ends. -/
theorem map_over :
    (map leg leg' middle ends commutes).thenMap (project leg' base' endBase' fits') =
      (project leg base endBase fits).thenMap (SignatureNativeCodeLineGeometry.cylinderMap change) := by
  apply ext leg
  · intro side
    let outer := SignatureNativeCodeLineGeometry.cylinderMap change
    have first := congrArg (fun m => m.thenMap (project leg' base' endBase' fits')) (map_signed leg leg' middle ends commutes side)
    have second := congrArg (ends side).thenMap (project_signed leg' base' endBase' fits' side)
    have third := congrArg (fun m => m.thenMap (endpointMap K' side)) (ends_over side)
    have fourth := congrArg (endBase side).thenMap (SignatureNativeCodeLineGeometry.cylinder_endpoint change side).symm
    exact first.trans (second.trans (third.trans
      (fourth.trans (congrArg (fun m => m.thenMap outer) (project_signed leg base endBase fits side).symm))))
  · let outer := SignatureNativeCodeLineGeometry.cylinderMap change
    have first := congrArg (fun m => m.thenMap (project leg' base' endBase' fits')) (map_track leg leg' middle ends commutes)
    have second := congrArg (middleWithClock middle).thenMap (project_track leg' base' endBase' fits')
    have third : (middleWithClock middle).thenMap (baseTrack base') = (baseTrack base).thenMap outer :=
      Map.equal_of_apply_eq fun point => Prod.ext (congrArg (fun m => m.apply point.1) middle_over) rfl
    exact first.trans (second.trans (third.trans (congrArg (fun m => m.thenMap outer) (project_track leg base endBase fits).symm)))

end Move
end Projection

section Weak

private abbrev eval := nativeRealization.functor
private abbrev point := SignatureNativeGuardedCellCorners.onePoint.{u+1}
private abbrev EClock := SignatureCubicalElements.category Clock.{u}

private def eraseClock : Map Clock.{u} point := ⟨fun _ => PUnit.unit, fun _ _ => rfl⟩
private abbrev genericClock : SignatureCubicalElements.Element Clock.{u} := ⟨1, ⟨genericCube 1⟩⟩

private theorem generic_reads {d : Nat} (sub : Substitution 1 d) :
    SignatureCubicalElements.restrict Clock.{u} genericClock.2 sub = ⟨sub⟩ :=
  Quot.inductionOn sub fun raw =>
    congrArg ULift.up (congrArg (Quot.mk _) (cube_left_identity raw))

private def fromGeneric (x : EClock.Obj) : EClock.Hom genericClock x :=
  ⟨x.2.down, generic_reads x.2.down⟩

private theorem fromGeneric_unique {x : EClock.Obj} (one two : EClock.Hom genericClock x) : one = two :=
  Arrow.ext (congrArg ULift.down (((generic_reads one.sub).symm.trans one.reads).trans
    (two.reads.symm.trans (generic_reads two.sub))))

private def contractClock (F : Functor EClock EClock) :
    Transformation (constant EClock EClock genericClock) F where
  component x := fromGeneric (F.obj x)
  natural _ := fromGeneric_unique _ _

private theorem identityWeak (X : Context.{u}) : Weak (Map.identityMap X) := by
  have read : elementMap (Map.identityMap X) = Simplicial.Map.identity _ :=
    congrArg Simplicial.nerveMap (SignatureCubicalElements.map_id X)
  exact ⟨read.symm ▸ nativeRealization.strictInverse (Simplicial.Map.identity _) (Simplicial.Map.identity _) rfl rfl⟩

/-- Each signed clock endpoint is inverted by the original cube-element
    realization. Its inverse forgets the clock, and the homotopy uses
    the initial generic clock among the actual elements. -/
theorem clockEnd_weak (side : Bool) : Weak (clockEnd.{u} side) := by
  let first := clockEnd.{u} side
  let back := eraseClock.{u}
  let around := SignatureCubicalElements.map (back.thenMap first)
  let before := nativeRealization.homotopy (Simplicial.nerveHomotopy
    (Nerve.transformationHomotopy (contractClock around)))
  let after := nativeRealization.homotopy (Simplicial.nerveHomotopy
    (Nerve.transformationHomotopy (contractClock (Nerve.identity EClock))))
  have smallRound : first.thenMap back = Map.identityMap point :=
    Map.equal_of_apply_eq fun x => by cases x; rfl
  exact ⟨⟨eval.map (elementMap back),
    (eval.map_comp (elementMap first) (elementMap back)).symm.trans
      ((congrArg (fun m => eval.map (elementMap m)) smallRound).trans
        ((congrArg eval.map (congrArg Simplicial.nerveMap (SignatureCubicalElements.map_id point))).trans
          (eval.map_id _))),
    (eval.map_comp (elementMap back) (elementMap first)).symm.trans
      ((before.symm.trans after).trans (eval.map_id _))⟩⟩

private theorem weak_comp {P Q R : Context.{u}} (first : Map P Q) (next : Map Q R)
    (a : Weak first) (b : Weak next) : Weak (first.thenMap next) := by
  have read : (elementMap first).thenMap (elementMap next) = elementMap (first.thenMap next) := rfl
  exact ⟨read ▸ nativeRealization.composed (f := elementMap first) (g := elementMap next)
    (Classical.choice a) (Classical.choice b)⟩

/-- In either sign the original map into the whole representable
    cylinder is an equivalence after realization. -/
theorem atClock_weak (X : Context.{u}) (side : Bool) : Weak (atClock X side) := by
  let into : Map X (Product X point) := ⟨fun x => (x, PUnit.unit), fun _ _ => rfl⟩
  let back := fst X point
  have backward : back.thenMap into = Map.identityMap (Product X point) := Map.equal_of_apply_eq fun (a, b) => by
    cases b
    rfl
  have intoId : (elementMap into).thenMap (elementMap back) = Simplicial.Map.identity _ :=
    congrArg Simplicial.nerveMap (SignatureCubicalElements.map_id X)
  have backId : (elementMap back).thenMap (elementMap into) = Simplicial.Map.identity _ :=
    (congrArg elementMap backward).trans (congrArg Simplicial.nerveMap (SignatureCubicalElements.map_id _))
  have intoWeak : Weak into := ⟨nativeRealization.strictInverse (elementMap into) (elementMap back) intoId backId⟩
  exact weak_comp into (tensor (Map.identityMap X) (clockEnd.{u} side)) intoWeak
    (productWeak (Map.identityMap X) (clockEnd.{u} side) (identityWeak X) (clockEnd_weak side))

variable (weakLeg : ∀ side, Weak (leg side))

private theorem lowerSeedWeak : Weak (lowerIn leg) :=
  ⟨seedInverse (atClock A false) (leg false) (lower_attachment_injective (A := A))
    (Classical.choice (atClock_weak A false))⟩

include weakLeg in
private theorem lowerTrackWeak : Weak (lowerTrack leg) :=
  weakPushoutLaws.cancelLeft (atClock A false) (lowerTrack leg) (atClock_weak A false)
    (glue (atClock A false) (leg false) ▸ weak_comp (leg false) (lowerIn leg) (weakLeg false) (lowerSeedWeak leg))

include weakLeg in
/-- Both original endpoint inclusions into the raw cubical cylinder
    are equivalences in native realization when both span legs are.
    The endpoint charts remain strict pullbacks independently of
    these weak-equivalence hypotheses. -/
theorem signed_weak (side : Bool) : Weak (signed leg side) := by
  have guard := weak_comp (atClock A true) (lowerTrack leg) (atClock_weak A true) (lowerTrackWeak leg weakLeg)
  have upperSeed : Weak (throughLower leg) :=
    ⟨seedInverse (upperGuard leg) (leg true) (upper_attachment_injective leg) (Classical.choice guard)⟩
  cases side with
  | true => exact upperSeed
  | false =>
    have next := weakPushoutLaws.cancelLeft (upperGuard leg) (upperIn leg) guard
      (glue (upperGuard leg) (leg true) ▸ weak_comp (leg true) (throughLower leg) (weakLeg true) upperSeed)
    exact weak_comp (lowerIn leg) (upperIn leg) (lowerSeedWeak leg) next

variable {A' : Context.{u}} {E' : Bool → Context.{u}} (leg' : ∀ side, Map A' (E' side))
  (weakLeg' : ∀ side, Weak (leg' side)) (middle : Map A A') (ends : ∀ side, Map (E side) (E' side))
  (commutes : ∀ side, (leg side).thenMap (ends side) = middle.thenMap (leg' side))

include weakLeg weakLeg' in
/-- If the legs of both spans are weak, a weak change at either signed
    endpoint induces a weak change of raw cylinders. No lift of a
    change of the original parameter is needed. -/
theorem map_weak (side : Bool) (weakEnd : Weak (ends side)) : Weak (map leg leg' middle ends commutes) :=
  weakPushoutLaws.cancelLeft (signed leg side) (map leg leg' middle ends commutes) (signed_weak leg weakLeg side)
    ((map_signed leg leg' middle ends commutes side).symm ▸
      weak_comp (ends side) (signed leg' side) weakEnd (signed_weak leg' weakLeg' side))

end Weak
end
end NatCubical.Glue.Sections.SignatureNativeSignedSpanCylinder
