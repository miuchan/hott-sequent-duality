import CubicalSignatureNativeTorusHornClockInvariant
import CubicalSignatureNativeTorusStructuralQuotient
import CubicalSignatureNativeTorusHornRequestImage

namespace NatCubical.Glue.Sections.SignatureNativeTorusStructuralNameObstruction

open BoundSides (CubeSub Dimension)
open CCHMGeometry (Formula holds_iff_clause eval_iff_clause eval_neg dual)
open SquareAxes (swapFresh)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeTorusCompositeSource (PrefixRead)
open SignatureNativeTorusCheckedFillers (data ambient loop)
open SignatureNativeTorusHornReads (ambientBox ambientAllowed ambientRead)
open SignatureNativeTorusHornClockInvariant (actual_guard guard off_cell squareProbe exterior filler_probe)
open SignatureNativeTorusStructuralClock (SquashedSquare squashSquare includeSquare squareClock chartClock
  quotientHorn quotient_horn_reads)
open SignatureNativeRawTorusProduct (ClockSquare geometricSquare boundaryInclusion liftedCubeMap)
open SignatureNativePrefixRelativeMapSpaces (Product tensor)
open SignatureNativeTorusHornAttachment (horn hornInclusion Names)
open SignatureNativePrefixCellAttachment (cell seed seed_mono)
open SignatureNativeCheckedTorusFifthStrict (CheckedBoundary)
open SignatureNativeCheckedTorusRecordedGuard (Recorded seedIn)
open SignatureNativeTorusStructuralQuotient (Fifth fifthQuotient fifthBoundary secondBoundary selected selected_reads_exact
  fifth_seed filled_horn)
open SignatureNativeTorusCheckedHornNames (fillerMap selected_reads)
open SignatureNativeClockEndpoints (clockGuard_iff)
open SignatureNativePrefixSignedClockSystems (single_holds)
open SignatureNativeUniformNameMotion (LiftsUniform)

universe u

noncomputable section

private def pathClock {d : Nat} (a b : Dimension d) : Dimension d := .join (.meet a a.neg) b
private def timeClock {d : Nat} (a b : Dimension d) : Dimension d := .join b (.meet (.join a a.neg) b.neg)

private abbrev a : Dimension 2 := .literal 0 true
private abbrev b : Dimension 2 := .literal 1 true

private def first : CubeSub 2 2 := Fin.cases (pathClock a b) (fun _ => .top)
private def next : CubeSub 2 2 := Fin.cases (pathClock a b) (fun _ => timeClock a b)

private theorem evaluate {formula : Formula} (top : formula.holds [] = true) (v : CCHMGeometry.Literal → Bool) :
    formula.eval v = true := by
  obtain ⟨clause, isClause, enters⟩ := (holds_iff_clause formula []).mp top
  exact (eval_iff_clause v formula).mpr ⟨clause, isClause, fun l hl => (List.not_mem_nil (enters l hl)).elim⟩

private theorem dual_sign : dual Prod.snd = Prod.snd := by
  funext l
  rcases l with ⟨_, side⟩
  cases side <;> rfl

private theorem complement_at_sign {d : Nat} (a : Dimension d) : a.neg.erase.eval Prod.snd = !(a.erase.eval Prod.snd) := by
  rw [Dimension.erase_neg, eval_neg, dual_sign]

private theorem mixed_above_bottom {d : Nat} (a b : Dimension d) : (timeClock a b).neg.erase.holds [] ≠ true := by
  intro zero
  have absurd := evaluate zero Prod.snd
  rw [complement_at_sign] at absurd
  change Bool.not (b.erase.eval Prod.snd || ((a.erase.eval Prod.snd || a.neg.erase.eval Prod.snd) &&
      b.neg.erase.eval Prod.snd)) = true at absurd
  rw [complement_at_sign, complement_at_sign] at absurd
  cases ea : a.erase.eval Prod.snd <;> cases eb : b.erase.eval Prod.snd <;> simp [ea, eb] at absurd

private theorem mixed_top {d : Nat} (a b : Dimension d) (side : Bool)
    (active : ((pathClock a b).signed side).erase.holds [] = true) : (timeClock a b).erase.holds [] = true := by
  cases side
  · have onWall : ((a.neg.erase.holds [] || a.erase.holds []) && b.neg.erase.holds []) = true := by
      simpa [pathClock, Dimension.signed, Dimension.neg, Dimension.neg_neg, Dimension.erase, Formula.holds, Formula.eval] using active
    change (b.erase.holds [] || ((a.erase.holds [] || a.neg.erase.holds []) && b.neg.erase.holds [])) = true
    rw [Bool.or_comm (a.erase.holds []) (a.neg.erase.holds []), onWall, Bool.or_true]
  · change ((a.erase.holds [] && a.neg.erase.holds []) || b.erase.holds []) = true at active
    have incompatible : (a.erase.holds [] && a.neg.erase.holds []) = false := by
      cases both : (a.erase.holds [] && a.neg.erase.holds []) with
      | false => rfl
      | true =>
        have left := evaluate (Bool.and_eq_true_iff.mp both).1 Prod.snd
        have right := evaluate (Bool.and_eq_true_iff.mp both).2 Prod.snd
        rw [complement_at_sign, left] at right
        contradiction
    rw [incompatible, Bool.false_or] at active
    change (b.erase.holds [] || ((a.erase.holds [] || a.neg.erase.holds []) && b.neg.erase.holds [])) = true
    rw [active, Bool.true_or]

private theorem no_first_cap {e : Nat} (probe : CubeSub 2 e) :
    ¬ (Extent.newest 0 false).holds (CubeSub.weaken.thenDo (first.thenDo probe)) := by
  rw [Extent.newest_holds]
  change ¬ false = true
  decide

private theorem no_next_cap {e : Nat} (probe : CubeSub 2 e) :
    ¬ (Extent.newest 0 false).holds (CubeSub.weaken.thenDo (next.thenDo probe)) := by
  rw [Extent.newest_holds]
  exact mixed_above_bottom (probe 0) (probe 1)

private theorem guard_agrees {e : Nat} (probe : CubeSub 2 e) :
    guard.holds (first.thenDo probe) ↔ guard.holds (next.thenDo probe) := by
  change _ ∨ (Extent.newest 0 false).holds (CubeSub.weaken.thenDo (first.thenDo probe)) ↔
    _ ∨ (Extent.newest 0 false).holds (CubeSub.weaken.thenDo (next.thenDo probe))
  rw [or_iff_left (no_first_cap probe), or_iff_left (no_next_cap probe)]
  exact or_congr Iff.rfl Iff.rfl

private theorem along_guard {e : Nat} (probe : CubeSub 2 e) (active : guard.holds (first.thenDo probe)) :
    CubeEquivalent (first.thenDo probe) (next.thenDo probe) := by
  intro coordinate valuation
  refine Fin.cases rfl (fun older => ?_) coordinate
  have chosen : older = 0 := Subsingleton.elim _ _
  subst older
  change true = (timeClock (probe 0) (probe 1)).erase.eval valuation
  rcases active with (j0 | j1) | cap
  · exact (evaluate (mixed_top (probe 0) (probe 1) false ((Extent.newest_holds false _).mp j0)) valuation).symm
  · exact (evaluate (mixed_top (probe 0) (probe 1) true ((Extent.newest_holds true _).mp j1)) valuation).symm
  · exact (no_first_cap probe cap).elim

variable {host : Host.{u}} {scope : Scope.{u}} (reader : PrefixRead host scope)

/-- Two distinct readings even after the basic squeeze can define
    exactly the same composition request. -/
theorem boxes_equal (order : Bool) (p : scope.total.At 0) :
    (ambientBox reader order p).pull first = (ambientBox reader order p).pull next := by
  let box := ambientBox reader order p
  apply Box.ext_components (left := box.pull first) (right := box.pull next)
  · let base := scope.total
    have param : box.parameter = base.restrict
        (base.restrict (base.restrict (base.restrict p CubeSub.weaken) (Connection.diagonal 0)) CubeSub.weaken)
        (swapFresh 1) := rfl
    change base.restrict box.parameter first.lift = base.restrict box.parameter next.lift
    rw [param]
    simp only [base.compose]
    exact congrArg (base.restrict p) (funext fun i => i.elim0)
  · change box.extent.pull first = box.extent.pull next
    rw [actual_guard]
    exact Extent.ext_holds fun probe => guard_agrees probe
  · change (data reader).total.restrict ((data reader).total.restrict ((loop reader order).line p) CubeSub.weaken.lift) first =
      (data reader).total.restrict ((data reader).total.restrict ((loop reader order).line p) CubeSub.weaken.lift) next
    rw [(data reader).total.compose, (data reader).total.compose]
    exact congrArg ((data reader).total.restrict ((loop reader order).line p)) (funext (Fin.cases rfl (fun i => i.elim0)))
  · intro e probe before after
    exact box.side.congruent (along_guard probe (actual_guard reader order p ▸ before)) before after

/-- The compound-clock overlap is already a literal identification in
    the common request image, before taking any chosen composition. -/
theorem named_requests_equal (order : Bool) (p : scope.total.At 0) :
    (SignatureNativeTorusHornRequestImage.request reader order).apply (squareProbe first, exterior p) =
      (SignatureNativeTorusHornRequestImage.request reader order).apply (squareProbe next, exterior p) := by
  apply Subtype.ext
  exact (SignatureNativeTorusHornRequestImage.request_probe reader order p first).trans
    ((boxes_equal reader order p).trans
      (SignatureNativeTorusHornRequestImage.request_probe reader order p next).symm)

private theorem chosen_equal (order : Bool) (p : scope.total.At 0) :
    (data reader).total.restrict (ambientRead reader order p) first =
      (data reader).total.restrict (ambientRead reader order p) next :=
  ((ambient reader).natural (ambientBox reader order p) (ambientAllowed reader order p) first).trans
    (((ambient reader).compose_equal (boxes_equal reader order p) _ _).trans
      ((ambient reader).natural (ambientBox reader order p) (ambientAllowed reader order p) next).symm)

private theorem clock_reads (sub : CubeSub 2 2) :
    squareClock.{u}.apply (squareProbe sub) = squareProbe (SignatureNativeTorusHornClockInvariant.squeeze.thenDo sub) := by
  let chart := geometricSquare.{u}
  let tick : SignatureNativeTorusSquareCubeChart.ClockSquare.{u+1}.At 2 :=
    ⟨Quot.mk _ ((swapFresh 0).thenDo sub)⟩
  change chart.backward.apply ((liftedCubeMap chartClock).apply (chart.forward.apply (chart.backward.apply tick))) = _
  refine (congrArg (fun p => chart.backward.apply ((liftedCubeMap chartClock).apply p)) (chart.forward_backward tick)).trans ?_
  apply congrArg chart.backward.apply
  apply congrArg ULift.up
  apply congrArg (Quot.mk _)
  funext coordinate
  exact Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)) coordinate

private theorem first_outside : ¬ horn.{u}.Holds (squareClock.apply (squareProbe first)) := by
  rw [clock_reads]
  rintro (side | cap)
  · change SignatureNativePathInputRule.clockGuard.{u}.Holds
      ⟨Quot.mk _ (fun _ : Fin 1 => pathClock a b)⟩ at side
    obtain ⟨sign, eq⟩ := (clockGuard_iff.{u} _).mp side
    let evaluateAt (v : CCHMGeometry.Literal → Bool) (name : (representable 1).At 2) :=
      Quot.lift (fun q => (q 0).erase.eval v) (fun _ _ same => same 0 v) name
    cases sign
    · have absurd := congrArg (evaluateAt (fun l => l.1 == 1)) eq
      change true = false at absurd
      contradiction
    · have absurd := congrArg (evaluateAt (fun _ => false)) eq
      change false = true at absurd
      contradiction
  · change (SignatureNativePrefixSignedClockSystems.single.{u} false).Holds
      ⟨Quot.mk _ (fun _ : Fin 1 => (.top : Dimension 2))⟩ at cap
    have eq := (single_holds false _).mp cap
    let evaluateAt (name : (representable 1).At 2) :=
      Quot.lift (fun q => (q 0).erase.eval Prod.snd) (fun _ _ same => same 0 _) name
    have absurd := congrArg evaluateAt eq
    change true = false at absurd
    contradiction

/-- The two equal checked reads still represent distinct cubes in the
    split geometric squeeze quotient. -/
theorem squeezed_probes_distinct :
    squashSquare.{u}.apply (squareProbe first) ≠ squashSquare.apply (squareProbe next) := by
  intro same
  let chart := geometricSquare.{u}
  let firstTick : SignatureNativeTorusSquareCubeChart.ClockSquare.{u+1}.At 2 :=
    ⟨Quot.mk _ ((swapFresh 0).thenDo first)⟩
  let nextTick : SignatureNativeTorusSquareCubeChart.ClockSquare.{u+1}.At 2 :=
    ⟨Quot.mk _ ((swapFresh 0).thenDo next)⟩
  have observes := congrArg (fun value => chart.forward.apply (includeSquare.apply value)) same
  change chart.forward.apply (chart.backward.apply ((liftedCubeMap chartClock).apply
      (chart.forward.apply (chart.backward.apply firstTick)))) =
    chart.forward.apply (chart.backward.apply ((liftedCubeMap chartClock).apply
      (chart.forward.apply (chart.backward.apply nextTick)))) at observes
  have crop (value : SignatureNativeTorusSquareCubeChart.ClockSquare.{u+1}.At 2) :=
    (chart.forward_backward ((liftedCubeMap chartClock).apply
      (chart.forward.apply (chart.backward.apply value)))).trans
      (congrArg (liftedCubeMap chartClock).apply (chart.forward_backward value))
  have names := (crop firstTick).symm.trans (observes.trans (crop nextTick))
  let evaluateAt (value : (representable 2).At 2) := Quot.lift
    (fun q => (q 0).erase.eval (fun l => l.1 == 0)) (fun _ _ same => same 0 _) value
  have absurd := congrArg (fun p => evaluateAt p.down) names
  change true = false at absurd
  contradiction

section Selected

variable (S : CheckedBoundary.{u}) (body : Recorded S)

private def selectedProbe (p : S.scope.total.At 0) (sub : CubeSub 2 2) : (Product Fifth.{u} S.scope.total).At 2 :=
  (fifthQuotient.apply (seedIn.apply ((SignatureNativeTorusHornAttachment.filler.{u} true).apply (squareProbe sub))), exterior p)

private theorem probe_read (p : S.scope.total.At 0) (sub : CubeSub 2 2) :
    (selected S body).apply (selectedProbe S p sub) = (data S.reader).total.restrict (ambientRead S.reader true p) sub := by
  have reads := congrArg (fun map => map.apply
    (seedIn.apply ((SignatureNativeTorusHornAttachment.filler.{u} true).apply (squareProbe sub)), exterior p)) (selected_reads_exact S body)
  have seedRead := congrArg (fun map => map.apply
    ((SignatureNativeTorusHornAttachment.filler.{u} true).apply (squareProbe sub), exterior p)) body.selected_seed
  have chosenRead := congrArg (fun names : Names S.scope.total S.E =>
    (names.onFiller true).apply (squareProbe sub, exterior p)) (selected_reads S.reader)
  exact reads.trans (seedRead.trans (chosenRead.trans (filler_probe S.reader true p sub)))

private theorem probes_distinct (p : S.scope.total.At 0) :
    selectedProbe S p first ≠ selectedProbe S p next := by
  intro same
  have into (sub : CubeSub 2 2) : (selectedProbe S p sub).1 =
      (seed boundaryInclusion fifthBoundary).apply ((cell quotientHorn secondBoundary).apply (squashSquare.apply (squareProbe sub))) :=
    (congrArg (fun f => f.apply ((SignatureNativeTorusHornAttachment.filler.{u} true).apply (squareProbe sub))) fifth_seed).trans
      (congrArg (seed boundaryInclusion fifthBoundary).apply (congrArg (fun f => f.apply (squareProbe sub)) (filled_horn true)))
  have below := seed_mono boundaryInclusion.{u} fifthBoundary.{u} (fun _ _ _ eq => Subtype.ext eq) 2
    ((into first).symm.trans ((congrArg Prod.fst same).trans (into next)))
  have outside : ¬ ∃ site, quotientHorn.{u}.apply site = squashSquare.apply (squareProbe first) := by
    rintro ⟨site, reads⟩
    have after := congrArg includeSquare.apply reads
    have initial := congrArg (fun map => map.apply site) quotient_horn_reads
    have exactPoint : hornInclusion.apply site = squareClock.apply (squareProbe first) := initial.symm.trans after
    exact first_outside (exactPoint ▸ site.property)
  exact squeezed_probes_distinct (off_cell _ _ outside below)

/-- A single uniform squeeze does not account for every forced
    identification of the actual chosen globular name. -/
theorem selected_not_injective (p : S.scope.total.At 0) : ¬ Function.Injective (@(selected S body).apply 2) := by
  intro injective
  exact probes_distinct S p (injective ((probe_read S body p first).trans
    ((chosen_equal S.reader true p).trans (probe_read S body p next).symm)))

theorem selected_not_uniform (p : S.scope.total.At 0) : ¬ LiftsUniform (selected S body) :=
  fun lifts => selected_not_injective S body p (SignatureNativeUniformNameMonic.injective lifts 2)

end Selected
end
end NatCubical.Glue.Sections.SignatureNativeTorusStructuralNameObstruction
