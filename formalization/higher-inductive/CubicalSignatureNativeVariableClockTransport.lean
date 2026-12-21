import CubicalSignatureNativeCodeLineClockSpan
import CubicalSignatureNativePathInputRule
import CubicalSignatureGuardedCarrierReflection

namespace NatCubical.Glue.Sections.SignatureNativeVariableClockTransport

open BoundSides (CubeSub Dimension)
open CCHMGeometry (Formula)
open FibreAxes (specialize)
open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Model Arrow Marked)
open SignatureNativeCodeLinePullbacks (Cylinder endpointMap reindexArrow reindexMarked reindexArrow_apply_project)
open SignatureNativeCodeLineTransportSpans (clock clock_endpoint)
open SignatureNativeCodeLineClockSpan (intervalDrop clockContraction)
open SignatureNativePathInputRule (evaluateCube)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths)
open RoofLocalization (Inverse)
open GuardedCarrierReflection (composeInverse)
open GuardedCarrierReflection.Localization (includeMaps inverts)

universe u v

noncomputable section

private def narrow {d : Nat} (time : Dimension d) : CubeSub (d+1) (d+1) :=
  Fin.cases (.meet (time.subst CubeSub.weaken) (.literal 0 true)) (fun index => .literal index.succ true)

private theorem narrow_natural {d e : Nat} (time : Dimension d) (sub : CubeSub d e) :
    (narrow time).thenDo sub.lift = sub.lift.thenDo (narrow (time.subst sub)) := by
  funext name
  refine Fin.cases ?_ (fun index => ?_) name
  · change Dimension.meet ((time.subst CubeSub.weaken).subst sub.lift) (.literal 0 true) =
      Dimension.meet ((time.subst sub).subst CubeSub.weaken) (.literal 0 true)
    rw [Dimension.subst_compose, weaken_lift, Dimension.subst_compose]
  · change sub.lift index.succ = ((sub index).subst CubeSub.weaken).subst (narrow (time.subst sub))
    rw [Dimension.subst_compose]
    have fixed : (CubeSub.weaken : CubeSub e (e+1)).thenDo (narrow (time.subst sub)) = CubeSub.weaken := rfl
    rw [fixed]
    rfl

private theorem narrow_close {d : Nat} (time : Dimension d) (side : Bool) :
    CubeEquivalent ((narrow time).thenDo (CubeSub.close side))
      (if side then specialize time else CubeSub.close false) := by
  cases side <;> intro axis valuation
  · refine Fin.cases ?_ (fun _ => rfl) axis
    change (Dimension.meet ((time.subst CubeSub.weaken).subst (CubeSub.close false)) .bottom).erase.eval valuation =
      Dimension.bottom.erase.eval valuation
    simp [Dimension.erase, Formula.eval]
  · refine Fin.cases ?_ (fun _ => rfl) axis
    change (Dimension.meet ((time.subst CubeSub.weaken).subst (CubeSub.close true)) .top).erase.eval valuation = time.erase.eval valuation
    rw [Dimension.subst_compose, weaken_close, Dimension.subst_identity]
    simp [Dimension.erase, Formula.eval]

private theorem narrow_congruent {d : Nat} {first next : Dimension d}
    (same : ∀ values, first.erase.eval values = next.erase.eval values) : CubeEquivalent (narrow first) (narrow next) := by
  intro axis valuation
  refine Fin.cases ?_ (fun _ => rfl) axis
  change ((first.subst CubeSub.weaken).erase.eval valuation && _) = ((next.subst CubeSub.weaken).erase.eval valuation && _)
  rw [Dimension.erase_subst, Dimension.erase_subst, CCHMGeometry.eval_subst, CCHMGeometry.eval_subst]
  rw [same]

/-- Restrict a whole original lift to the moving subinterval `s ↦ t ∧ s`. -/
def narrowLine (F : Presheaf.{v}) {d : Nat} (line : F.At (d+1)) (time : (representable 1).At d) : F.At (d+1) :=
  Quot.lift (fun names : CubeSub 1 d => F.restrict line (narrow (names 0)))
    (fun _ _ same => F.congruent line (narrow_congruent (same 0))) time

theorem narrowLine_natural (F : Presheaf.{v}) {d e : Nat} (line : F.At (d+1)) (time : (representable 1).At d)
    (sub : CubeSub d e) : F.restrict (narrowLine F line time) sub.lift =
    narrowLine F (F.restrict line sub.lift) ((representable 1).restrict time sub) := by
  induction time using Quot.ind with
  | mk raw =>
    change F.restrict (F.restrict line (narrow (raw 0))) sub.lift =
      F.restrict (F.restrict line sub.lift) (narrow ((raw 0).subst sub))
    rw [F.compose, F.compose, narrow_natural]

theorem narrowLine_map {F G : Presheaf.{v}} (map : Map F G) {d : Nat} (line : F.At (d+1)) (time : (representable 1).At d) :
    map.apply (narrowLine F line time) = narrowLine G (map.apply line) time := by
  induction time using Quot.ind with
  | mk raw => exact (map.natural line (narrow (raw 0))).symm

theorem narrowLine_lower (F : Presheaf.{v}) {d : Nat} (line : F.At (d+1)) (time : (representable 1).At d) :
    F.restrict (narrowLine F line time) (CubeSub.close false) = F.restrict line (CubeSub.close false) := by
  induction time using Quot.ind with
  | mk raw => exact (F.compose _ _ _).trans (F.congruent line (narrow_close (raw 0) false))

theorem narrowLine_upper (F : Presheaf.{v}) {d : Nat} (line : F.At (d+1)) (time : (representable 1).At d) :
    F.restrict (narrowLine F line time) (CubeSub.close true) = evaluateCube F line time := by
  induction time using Quot.ind with
  | mk raw => exact (F.compose _ _ _).trans (F.congruent line (narrow_close (raw 0) true))

private theorem narrowClock (A : Context.{u}) {d : Nat} (point : (Cylinder A).At d) :
    narrowLine (Cylinder A) ((clock A).line point.1) point.2 = (clockContraction A).line point := by
  obtain ⟨base, time⟩ := point
  induction time using Quot.ind with
  | mk raw =>
    apply Prod.ext
    · change A.restrict (A.restrict base CubeSub.weaken) (narrow (raw 0)) = A.restrict base CubeSub.weaken
      exact A.compose _ _ _
    · apply Quot.sound
      intro name valuation
      exact Fin.cases rfl (fun axis => axis.elim0) name

variable {A : Context.{u}} (F : Model (Cylinder A))

abbrev wholeSpan := SignatureNativeLinePathSpans.model (clock A) F
abbrev current := (wholeSpan F).reindex (intervalDrop A)

def trajectory : Map (current F).family.total (paths F.family.total) :=
  ((wholeSpan F).family.reindexFamilyMap (intervalDrop A)).value.thenMap
    (SignatureNativeLinePathSpans.trajectory (clock A) F)

private def narrowed : Map (current F).family.total (paths F.family.total) where
  apply point := narrowLine F.family.total ((trajectory F).apply point) point.1.2
  natural point sub := (narrowLine_natural F.family.total ((trajectory F).apply point) point.1.2 sub).trans
    (congrArg (fun path => narrowLine F.family.total path ((representable 1).restrict point.1.2 sub)) ((trajectory F).natural point sub))

private theorem narrowed_base {d : Nat} (point : (current F).family.total.At d) :
    ((narrowed F).apply point).1 = (clockContraction A).line point.1 :=
  (narrowLine_map F.family.projection ((trajectory F).apply point) point.1.2).trans (narrowClock A point.1)

/-- Restriction to the moving interval is an actual natural family map
    retaining its full restricted lift, including generalized clocks. -/
def restrictClock : Arrow (current F) (SignatureNativeCodeLineClockSpan.model F) :=
  ⟨(SignatureNativeLinePathSpans.nameMap (clockContraction A) F (current F).family.projection (narrowed F) (narrowed_base F)).value,
    fun _ => rfl⟩

theorem restrictClock_trajectory {d : Nat} (point : (current F).family.total.At d) :
    (SignatureNativeLinePathSpans.trajectory (clockContraction A) F).apply ((restrictClock F).value.apply point) =
      narrowLine F.family.total ((trajectory F).apply point) point.1.2 :=
  SignatureNativeLinePathSpans.nameMap_trajectory (clockContraction A) F (current F).family.projection
    (narrowed F) (narrowed_base F) point

private def retag {P K : Context.{u}} {X : Model P} {Y : Model K} {p q : Map P K}
    (same : p = q) (chart : FamilyMap X.family.projection Y.family.projection p) :
    FamilyMap X.family.projection Y.family.projection q :=
  ⟨chart.value, fun point => (chart.over point).trans (congrArg (fun base => base.apply (X.family.projection.apply point)) same)⟩

private def retagLift {P K : Context.{u}} {X : Model P} {Y : Model K} {p q : Map P K}
    (same : p = q) (chart : FamilyMap X.family.projection Y.family.projection p) (lift : chart.Lift) :
    (retag (X := X) (Y := Y) same chart).Lift := by
  cases same
  exact lift

private abbrev upperChart : FamilyMap F.family.projection F.family.projection ((clockContraction A).endMap true) :=
  retag (X := F) (Y := F) (SignatureNativeCodeLineClockSpan.clock_end_true A).symm
    (FamilyMap.identityFamily F.family.projection)

private def upperLift : (upperChart F).Lift :=
  retagLift (X := F) (Y := F) (SignatureNativeCodeLineClockSpan.clock_end_true A).symm _ (FamilyMap.identityLift F.family.projection)

private theorem upperProjection_read {d : Nat} (point : (SignatureNativeCodeLineClockSpan.model F).family.total.At d) :
    (SignatureNativeCodeLineClockSpan.upperProjection F).value.apply point =
      ((clockContraction A).endInclude F true).value.apply
        ((SignatureNativeCodeLineClockSpan.projection F true).value.apply point) := by
  let endpoint := (SignatureNativeCodeLineClockSpan.projection F true).value.apply point
  exact (upperLift F).lift_value endpoint.1 (((clockContraction A).endInclude F true).value.apply endpoint)
    (((clockContraction A).endInclude F true).over endpoint)

private abbrev lowerType := SignatureNativeCodeLineClockSpan.lowerType F
private abbrev firstFamily := F.reindex (endpointMap A false)

private abbrev readLower :=
  ((firstFamily F).family.reindexFamilyMap (intervalDrop A)).thenFamily (F.family.reindexFamilyMap (endpointMap A false))

private abbrev lowerChart : FamilyMap (lowerType F).family.projection F.family.projection ((clockContraction A).endMap false) :=
  retag (X := lowerType F) (Y := F) (SignatureNativeCodeLineClockSpan.clock_end_false A).symm (readLower F)

private def lowerLift : (lowerChart F).Lift :=
  retagLift (X := lowerType F) (Y := F) (SignatureNativeCodeLineClockSpan.clock_end_false A).symm (readLower F)
    (((firstFamily F).family.reindexLift (intervalDrop A)).thenLift (F.family.reindexLift (endpointMap A false)))

private theorem lowerProjection_read {d : Nat} (point : (SignatureNativeCodeLineClockSpan.model F).family.total.At d) :
    (readLower F).value.apply ((SignatureNativeCodeLineClockSpan.lowerProjection F).value.apply point) =
      ((clockContraction A).endInclude F false).value.apply
        ((SignatureNativeCodeLineClockSpan.projection F false).value.apply point) := by
  let endpoint := (SignatureNativeCodeLineClockSpan.projection F false).value.apply point
  exact (lowerLift F).lift_value endpoint.1 (((clockContraction A).endInclude F false).value.apply endpoint)
    (((clockContraction A).endInclude F false).over endpoint)

/-- The upper endpoint of the restricted full lift is evaluation at the
    current clock, not at an externally fixed signed end. -/
theorem upper_reads {d : Nat} (point : (current F).family.total.At d) :
    (SignatureNativeCodeLineClockSpan.upperProjection F).value.apply ((restrictClock F).value.apply point) =
      evaluateCube F.family.total ((trajectory F).apply point) point.1.2 :=
  (upperProjection_read F _).trans
    ((SignatureNativeLinePathSpans.atEnd_value (clockContraction A) F true _).trans
      ((congrArg (fun line => F.family.total.restrict line (CubeSub.close true)) (restrictClock_trajectory F point)).trans
        (narrowLine_upper F.family.total ((trajectory F).apply point) point.1.2)))

private def castArrow {C : Context.{u}} {first next : Model C} (same : first = next) : Arrow first next := by
  cases same
  exact (SignatureNativeUniverseRoofs.category C).id _

private def castInverse {C : Context.{u}} {first next : Model C} (same : first = next) :
    Inverse (E := SignatureNativeUniverseRoofs.category C) (castArrow same) := by
  cases same
  exact ⟨_, (SignatureNativeUniverseRoofs.category C).id_then _, (SignatureNativeUniverseRoofs.category C).id_then _⟩

private theorem include_cast {C D : Context.{u}} {family : Model D} {first next : Map C D}
    (same : first = next) {d : Nat} (point : (family.reindex first).family.total.At d) :
    (family.family.reindexFamilyMap next).value.apply ((castArrow (congrArg family.reindex same)).value.apply point) =
      (family.family.reindexFamilyMap first).value.apply point := by
  cases same
  rfl

private abbrev lowerSigned : Arrow (wholeSpan F) (firstFamily F) :=
  (SignatureNativeLinePathSpans.projection (clock A) F false).thenFamily (castArrow (congrArg F.reindex (clock_endpoint A false)))

/-- The genuine marked lower endpoint evaluation pulled back to the
    variable parameter. -/
def lower : Arrow (current F) (lowerType F) := reindexArrow (intervalDrop A) (lowerSigned F)

theorem lower_marked : Marked (lower F) := reindexMarked (intervalDrop A) _
  (Marked.thenMap (SignatureNativeLinePathSpans.marked (clock A) F false)
    (Marked.ofInverse (castInverse (congrArg F.reindex (clock_endpoint A false)))))

private theorem lower_read {d : Nat} (point : (current F).family.total.At d) :
    (readLower F).value.apply ((lower F).value.apply point) =
      F.family.total.restrict ((trajectory F).apply point) (CubeSub.close false) :=
  (congrArg (F.family.reindexFamilyMap (endpointMap A false)).value.apply
    (reindexArrow_apply_project (intervalDrop A) (lowerSigned F) point)).trans
    ((include_cast (clock_endpoint A false) ((SignatureNativeLinePathSpans.projection (clock A) F false).value.apply
      (((wholeSpan F).family.reindexFamilyMap (intervalDrop A)).value.apply point))).trans
      (SignatureNativeLinePathSpans.atEnd_value (clock A) F false
        (((wholeSpan F).family.reindexFamilyMap (intervalDrop A)).value.apply point)))

private theorem lower_ext {d : Nat} {first next : (lowerType F).family.total.At d} (base : first.1 = next.1)
    (same : (readLower F).value.apply first = (readLower F).value.apply next) : first = next := by
  apply ((firstFamily F).family.reindexLift (intervalDrop A)).ext base
  apply (F.family.reindexLift (endpointMap A false)).ext _ same
  exact congrArg Prod.fst base

/-- Restricting a whole line to the moving interval still reads the
    exact original lower endpoint after reindexing. -/
theorem lower_reads : (restrictClock F).thenFamily (SignatureNativeCodeLineClockSpan.lowerProjection F) = lower F := by
  apply FamilyMap.equal_of_value_eq
  intro d point
  apply lower_ext F (((SignatureNativeCodeLineClockSpan.lowerProjection F).over ((restrictClock F).value.apply point)).trans
    (((restrictClock F).over point).trans ((lower F).over point).symm))
  exact (lowerProjection_read F _).trans
    ((SignatureNativeLinePathSpans.atEnd_value (clockContraction A) F false _).trans
      (((congrArg (fun line => F.family.total.restrict line (CubeSub.close false)) (restrictClock_trajectory F point)).trans
        (narrowLine_lower F.family.total ((trajectory F).apply point) point.1.2)).trans (lower_read F point).symm))

abbrev Localized (A : Context.{u}) :=
  GuardedCarrierReflection.Localization.category (D := SignatureNativeUniverseRoofs.category (Cylinder A)) Marked

private abbrev maps (A : Context.{u}) := includeMaps (D := SignatureNativeUniverseRoofs.category (Cylinder A)) Marked

private def invertMarked {X Y : Model (Cylinder A)} (f : Arrow X Y) (marked : Marked f) :
    Inverse (E := Localized A) ((maps A).map f) :=
  inverts (D := SignatureNativeUniverseRoofs.category (Cylinder A)) Marked f marked

/-- The lower projection of both line spans is originally marked. This
    proves that restriction to the moving clock is invertible in the
    localization at those original marks. -/
def restrictClockInverse : Inverse (E := Localized A) ((maps A).map (restrictClock F)) := by
  let L := Localized A
  let Q := maps A
  let q := SignatureNativeCodeLineClockSpan.lowerProjection F
  let qInv := invertMarked q (SignatureNativeCodeLineClockSpan.lowerProjection_marked F)
  let pInv := invertMarked (lower F) (lower_marked F)
  have triangle : L.thenDo (Q.map (restrictClock F)) (Q.map q) = Q.map (lower F) :=
    (Q.map_comp _ _).symm.trans (congrArg Q.map (lower_reads F))
  have cancel : L.thenDo (Q.map (lower F)) qInv.inv = Q.map (restrictClock F) := by
    apply Inverse.cancel_right qInv
    exact (L.assoc _ _ _).trans ((congrArg (L.thenDo (Q.map (lower F))) qInv.inv_forward).trans
      ((L.then_id _).trans triangle.symm))
  exact cancel ▸ composeInverse pInv ⟨Q.map q, qInv.inv_forward, qInv.forward_inv⟩

/-- Exact evaluation of a whole clock lift at the current clock, written
    via the moving upper endpoint of its restricted line. -/
def variableEvaluation : Arrow (current F) F :=
  (restrictClock F).thenFamily (SignatureNativeCodeLineClockSpan.upperProjection F)

theorem variableEvaluation_value {d : Nat} (point : (current F).family.total.At d) :
    (variableEvaluation F).value.apply point = evaluateCube F.family.total ((trajectory F).apply point) point.1.2 :=
  upper_reads F point

/-- Evaluation at the actual variable clock is an equivalence in the
    localization of native families at the original uniform marks. -/
def variableEvaluationInverse : Inverse (E := Localized A) ((maps A).map (variableEvaluation F)) := by
  let upper := SignatureNativeCodeLineClockSpan.upperProjection F
  have same := (maps A).map_comp (restrictClock F) upper
  exact same.symm ▸ composeInverse (restrictClockInverse F)
    (invertMarked upper (SignatureNativeCodeLineClockSpan.upperProjection_marked F))

end
end NatCubical.Glue.Sections.SignatureNativeVariableClockTransport
