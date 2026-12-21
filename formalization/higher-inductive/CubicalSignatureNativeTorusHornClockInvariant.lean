import CubicalSignatureNativeTorusHornReads
import CubicalSignatureNativeUniformNameMonic

namespace NatCubical.Glue.Sections.SignatureNativeTorusHornClockInvariant

open BoundSides (CubeSub Dimension)
open CCHMGeometry (Formula eval_iff_clause holds_iff_clause eval_neg dual)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeTorusCompositeSource (PrefixRead)
open SignatureNativeTorusHornReads (ambientBox ambientAllowed ambientRead)
open SignatureNativeTorusCheckedFillers (data ambient loop)

universe u

noncomputable section

/-- Keep the path clock and rescale the time clock by the excluded
    middle expression of that path clock in the free De Morgan algebra. -/
def squeeze : CubeSub 2 2 := Fin.cases (.literal 0 true) (fun _ => .meet (.literal 1 true)
  (.join (.literal 0 true) (.literal 0 false)))

private theorem evaluates {formula : Formula} (top : formula.holds [] = true) (v : CCHMGeometry.Literal → Bool) :
    formula.eval v = true := by
  obtain ⟨clause, isClause, enters⟩ := (holds_iff_clause formula []).mp top
  exact (eval_iff_clause v formula).mpr ⟨clause, isClause, fun l hl => (List.not_mem_nil (enters l hl)).elim⟩

private theorem eval_id_dual : dual Prod.snd = Prod.snd := by
  funext l
  rcases l with ⟨_, side⟩
  cases side <;> rfl

private theorem joined_not_zero {e : Nat} (j : Dimension e) :
    ((Dimension.join j j.neg).neg.erase.holds []) = false := by
  cases onFace : (Dimension.join j j.neg).neg.erase.holds [] with
  | false => rfl
  | true =>
    have active := evaluates onFace Prod.snd
    rw [Dimension.erase_neg, eval_neg, eval_id_dual] at active
    change Bool.not (j.erase.eval Prod.snd || j.neg.erase.eval Prod.snd) = true at active
    rw [Dimension.erase_neg, eval_neg, eval_id_dual] at active
    cases selected : j.erase.eval Prod.snd <;> simp [selected] at active

abbrev guard := ((Extent.newest 1 false).union (Extent.newest 1 true)).union
  ((Extent.newest 0 false).pull (CubeSub.weaken : CubeSub 1 2))

private theorem cap_guard {e : Nat} (sub : CubeSub 2 e) :
    (Extent.newest 0 false).holds (CubeSub.weaken.thenDo (squeeze.thenDo sub)) ↔
      (Extent.newest 0 false).holds (CubeSub.weaken.thenDo sub) := by
  rw [Extent.newest_holds, Extent.newest_holds]
  change (((sub 1).neg.erase.holds [] || ((Dimension.join (sub 0) (sub 0).neg).neg.erase.holds [])) = true) ↔ _
  rw [joined_not_zero, Bool.or_false]
  rfl

private theorem guard_equiv {e : Nat} (sub : CubeSub 2 e) :
    guard.holds (squeeze.thenDo sub) ↔ guard.holds sub :=
  or_congr Iff.rfl (cap_guard sub)

private theorem off_cap_top {e : Nat} (j : Dimension e) (side : Bool)
    (active : (j.signed side).erase.holds [] = true) (v : CCHMGeometry.Literal → Bool) :
    (j.erase.eval v || j.neg.erase.eval v) = true := by
  cases side
  · have b : j.neg.erase.eval v = true := evaluates active v
    rw [b, Bool.or_true]
  · have b : j.erase.eval v = true := evaluates active v
    rw [b, Bool.true_or]

private theorem squeezed_on_faces {e : Nat} (sub : CubeSub 2 e) (active : guard.holds sub) :
    CubeEquivalent (squeeze.thenDo sub) sub := by
  intro coordinate v
  refine Fin.cases rfl (fun older => ?_) coordinate
  have chosen : older = 0 := Subsingleton.elim _ _
  subst older
  change Bool.and ((sub 1).erase.eval v) ((sub 0).erase.eval v || (sub 0).neg.erase.eval v) = (sub 1).erase.eval v
  rcases active with (j0 | j1) | t0
  · rw [off_cap_top _ false ((Extent.newest_holds false sub).mp j0) v, Bool.and_true]
  · rw [off_cap_top _ true ((Extent.newest_holds true sub).mp j1) v, Bool.and_true]
  · have restricted := evaluates ((Extent.newest_holds false (CubeSub.weaken.thenDo sub)).mp t0) (dual v)
    change (sub 1).neg.erase.eval (dual v) = true at restricted
    rw [Dimension.erase_neg, eval_neg] at restricted
    have twice : dual (dual v) = v := by
      funext lit
      obtain ⟨i, side⟩ := lit
      cases side <;> simp [dual, CCHMGeometry.opposite]
    rw [twice] at restricted
    have zero : (sub 1).erase.eval v = false := by cases on : (sub 1).erase.eval v <;> simp_all
    rw [zero, Bool.false_and]

variable {host : Host.{u}} {scope : Scope.{u}} (reader : PrefixRead host scope)

theorem actual_guard (order : Bool) (p : scope.total.At 0) : (ambientBox reader order p).extent = guard := by
  apply Extent.ext_holds
  intro e sub
  constructor
  · rintro (boundary | cap | empty)
    · exact Or.inl boundary
    · exact Or.inr cap
    · exact (Extent.empty_elim empty).elim
  · rintro (boundary | cap)
    · exact Or.inl boundary
    · exact Or.inr (Or.inl cap)

/-- The actual expanded J box is insensitive to squeezing its
    time direction behind the two endpoint walls. -/
theorem box_invariant (order : Bool) (p : scope.total.At 0) :
    (ambientBox reader order p).pull squeeze = ambientBox reader order p := by
  let box := ambientBox reader order p
  apply Box.ext_components (left := box.pull squeeze) (right := box)
  · let base := scope.total
    have param : box.parameter = base.restrict
        (base.restrict (base.restrict (base.restrict p CubeSub.weaken) (Connection.diagonal 0)) CubeSub.weaken)
        (SquareAxes.swapFresh 1) := by rfl
    change base.restrict box.parameter squeeze.lift = box.parameter
    rw [param]
    simp only [base.compose]
    exact congrArg (base.restrict p) (funext fun i => i.elim0)
  · change box.extent.pull squeeze = box.extent
    rw [actual_guard]
    exact Extent.ext_holds fun probe => guard_equiv probe
  · change (data reader).total.restrict ((data reader).total.restrict ((loop reader order).line p) CubeSub.weaken.lift) squeeze =
      (data reader).total.restrict ((loop reader order).line p) CubeSub.weaken.lift
    rw [(data reader).total.compose]
    exact congrArg ((data reader).total.restrict ((loop reader order).line p)) (funext (Fin.cases rfl (fun i => i.elim0)))
  · intro e probe before after
    exact box.side.congruent (squeezed_on_faces probe (actual_guard reader order p ▸ after)) before after

/-- Uniform composition identifies the actual full chosen J output
    along these two exterior probes. -/
theorem chosen_invariant (order : Bool) (p : scope.total.At 0) :
    (data reader).total.restrict (ambientRead reader order p) squeeze = ambientRead reader order p :=
  ((ambient reader).natural (ambientBox reader order p) (ambientAllowed reader order p) squeeze).trans
    ((ambient reader).compose_equal (box_invariant reader order p) _ _)


section Names

open SquareAxes (swapFresh)
open SignatureNativePrefixRelativeMapSpaces (Product)
open SignatureNativePrefixCellAttachment (pushout seed cell Identify seed_mono)
open SignatureNativeGuardedCellFilling (inclusion)
open SignatureNativeTorusHornAttachment (Names FilledWedge horn hornInclusion)
open SignatureNativeRawTorusProduct (ClockSquare geometricSquare boundaryInclusion)
open SignatureNativeClockEndpoints (clockGuard_iff)
open SignatureNativePrefixSignedClockSystems (single_holds)
open SignatureNativeCheckedTorusRecordedGuard (Recorded seedIn)
open SignatureNativeCheckedTorusFifthStrict (CheckedBoundary)
open SignatureNativeTorusCheckedHornNames (fillerMap selected_reads)
open SignatureNativeTorusHornReads (filler_generic filler_reads)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeTorusCommonAttachments (faceMap globular)
open SignatureNativeUniverseCotensors (clocks)
open SignatureNativeUniformNameMotion (LiftsUniform)

theorem off_cell {K D S : Presheaf.{u+1}} (guard : Map K D) (boundary : Map K S)
    {d : Nat} {p q : D.At d} (off : ¬ ∃ site : K.At d, guard.apply site = p)
    (same : (cell guard boundary).apply p = (cell guard boundary).apply q) : p = q := by
  classical
  let encode (value : S.At d ⊕ D.At d) : Option (D.At d) := value.elim (fun _ => none)
    (fun added => if ∃ site : K.At d, guard.apply site = added then none else some added)
  let observe : (pushout guard boundary).At d → Option (D.At d) := Quot.lift encode (by
    intro first next eq
    cases eq with
    | guard point =>
      have onGuard : ∃ site : K.At d, guard.apply site = guard.apply point := ⟨point, rfl⟩
      change none = (if ∃ site : K.At d, guard.apply site = guard.apply point then none else some (guard.apply point))
      rw [ite_eq_left onGuard])
  have observed := congrArg observe same
  change (if ∃ site : K.At d, guard.apply site = p then none else some p) =
    (if ∃ site : K.At d, guard.apply site = q then none else some q) at observed
  rw [ite_eq_right off] at observed
  by_cases onGuard : ∃ site : K.At d, guard.apply site = q
  · rw [ite_eq_left onGuard] at observed
    contradiction
  · rw [ite_eq_right onGuard] at observed
    exact Option.some.inj observed

def squareProbe {e : Nat} (sub : CubeSub 2 e) : ClockSquare.{u}.At e :=
  geometricSquare.{u}.backward.apply ⟨Quot.mk _ ((swapFresh 0).thenDo sub)⟩

private def evaluateName {d e : Nat} (axis : Fin d) (v : CCHMGeometry.Literal → Bool)
    (name : (representable d).At e) : Bool :=
  Quot.lift (fun sub => (sub axis).erase.eval v) (fun _ _ same => same axis v) name

private theorem squareProbe_positive : ¬ (horn.{u}).Holds (squareProbe CubeSub.identity) := by
  rintro (side | cap)
  · change SignatureNativePathInputRule.clockGuard.{u}.Holds
      ⟨Quot.mk _ (fun _ : Fin 1 => Dimension.literal (0 : Fin 2) true)⟩ at side
    obtain ⟨sign, eq⟩ := (clockGuard_iff.{u} _).mp side
    have absurd := congrArg (evaluateName 0 (fun _ => !sign)) eq
    cases sign <;> contradiction
  · change (SignatureNativePrefixSignedClockSystems.single.{u} false).Holds
      ⟨Quot.mk _ (fun _ : Fin 1 => Dimension.literal (1 : Fin 2) true)⟩ at cap
    have eq := (single_holds false _).mp cap
    have absurd := congrArg (evaluateName 0 (fun _ => true)) eq
    contradiction

private theorem squareProbe_distinct : squareProbe.{u} CubeSub.identity ≠ squareProbe squeeze := by
  intro same
  have exactly := congrArg (fun square => (geometricSquare.{u}.forward.apply square).down) same
  have first := congrArg ULift.down (geometricSquare.{u}.forward_backward ⟨Quot.mk _ ((swapFresh 0).thenDo CubeSub.identity)⟩)
  have next := congrArg ULift.down (geometricSquare.{u}.forward_backward ⟨Quot.mk _ ((swapFresh 0).thenDo squeeze)⟩)
  have witness := congrArg (evaluateName 0 (fun literal => literal.1 == 1)) (first.symm.trans (exactly.trans next))
  change true = false at witness
  contradiction

private theorem filled_distinct :
    (SignatureNativeTorusHornAttachment.filler.{u} true).apply (squareProbe CubeSub.identity) ≠
      (SignatureNativeTorusHornAttachment.filler.{u} true).apply (squareProbe squeeze) := by
  intro same
  have off : ¬ ∃ site : (SignatureNativeGuardedCellFilling.faceContext horn.{u}).At 2,
      hornInclusion.apply site = squareProbe CubeSub.identity :=
    fun ⟨site, exactSite⟩ => squareProbe_positive (exactSite ▸ site.property)
  exact squareProbe_distinct (off_cell _ _ off same)

def exterior (p : scope.total.At 0) : scope.total.At 2 := scope.total.restrict p (clocks 0 2)

private theorem exterior_fixed (p : scope.total.At 0) (sub : CubeSub 2 2) :
    scope.total.restrict (exterior p) sub = exterior p :=
  (scope.total.compose p (clocks 0 2) sub).trans (congrArg (scope.total.restrict p) (funext fun i => i.elim0))

private theorem probe_natural {e : Nat} (sub : CubeSub 2 e) :
    (geometricSquare.{u}.backward.apply ⟨genericCube 2⟩ |> fun tick => ClockSquare.restrict tick ((swapFresh 0).thenDo sub)) =
      squareProbe sub := by
  refine (geometricSquare.{u}.backward.natural ⟨genericCube 2⟩ _).trans ?_
  exact congrArg geometricSquare.{u}.backward.apply (congrArg ULift.up
    (congrArg (Quot.mk _) (cube_left_identity ((swapFresh 0).thenDo sub))))

private theorem swap_twice : (swapFresh 0).thenDo (swapFresh 0) = CubeSub.identity :=
  funext (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))

private theorem filler_probe_general (order : Bool) (p : scope.total.At 0) {e : Nat} (sub : CubeSub 2 e) :
    (fillerMap reader order).apply
      (squareProbe sub, scope.total.restrict (exterior p) ((swapFresh 0).thenDo sub)) =
      (data reader).total.restrict (ambientRead reader order p) sub := by
  let stem := (geometricSquare.{u}.backward.apply ⟨genericCube 2⟩, exterior p)
  let along := (swapFresh 0).thenDo sub
  have stemRead : (fillerMap reader order).apply stem = (SignatureNativeTorusCheckedFillers.filler reader order p).value :=
    filler_generic reader order p
  have shape : (Product ClockSquare.{u} scope.total).restrict stem along =
      (squareProbe sub, scope.total.restrict (exterior p) along) := Prod.ext (probe_natural sub) rfl
  have reading := (congrArg (fillerMap reader order).apply shape).symm.trans
    (((fillerMap reader order).natural stem along).symm.trans
      (congrArg (fun output => (data reader).total.restrict output along) stemRead))
  exact reading.trans ((congrArg (fun output => (data reader).total.restrict output along) (filler_reads reader order p)).trans
    (((data reader).total.compose _ _ _).trans
      (congrArg ((data reader).total.restrict (ambientRead reader order p)) (by
        rw [← cube_compose, swap_twice, cube_left_identity]))))

theorem filler_probe (order : Bool) (p : scope.total.At 0) (sub : CubeSub 2 2) :
    (fillerMap reader order).apply (squareProbe sub, exterior p) =
      (data reader).total.restrict (ambientRead reader order p) sub :=
  (congrArg (fun point => (fillerMap reader order).apply (squareProbe sub, point))
    (exterior_fixed p ((swapFresh 0).thenDo sub))).symm.trans (filler_probe_general reader order p sub)

section Recorded

variable (S : CheckedBoundary.{u}) (body : Recorded S)

private def recordedProbe (p : S.scope.total.At 0) (sub : CubeSub 2 2) :
    (Product Globular.{u} S.scope.total).At 2 :=
  (seedIn.apply ((SignatureNativeTorusHornAttachment.filler.{u} true).apply (squareProbe sub)), exterior p)

private theorem recordedProbe_distinct (p : S.scope.total.At 0) :
    recordedProbe S p CubeSub.identity ≠ recordedProbe S p squeeze := by
  intro same
  have old := seed_mono boundaryInclusion.{u} (faceMap globular.{u})
    (fun _ _ _ eq => Subtype.ext eq) 2 (congrArg Prod.fst same)
  exact filled_distinct old

private theorem record_probe (p : S.scope.total.At 0) (sub : CubeSub 2 2) :
    body.map.value.apply (recordedProbe S p sub) =
      (data S.reader).total.restrict (ambientRead S.reader true p) sub := by
  have seedRead := congrArg (fun map => map.apply
    ((SignatureNativeTorusHornAttachment.filler.{u} true).apply (squareProbe sub), exterior p)) body.selected_seed
  have chosenRead := congrArg (fun names : Names S.scope.total S.E =>
    (names.onFiller true).apply (squareProbe sub, exterior p)) (selected_reads S.reader)
  exact seedRead.trans (chosenRead.trans (filler_probe S.reader true p sub))

private def result : CubeSub 2 1 := Fin.cases (.literal 0 true) (fun _ => .top)

private theorem result_outside : ¬ (horn.{u}).Holds (squareProbe result) := by
  rintro (side | cap)
  · change SignatureNativePathInputRule.clockGuard.{u}.Holds
      ⟨Quot.mk _ (fun _ : Fin 1 => Dimension.literal (0 : Fin 1) true)⟩ at side
    obtain ⟨sign, eq⟩ := (clockGuard_iff.{u} _).mp side
    have absurd := congrArg (evaluateName 0 (fun _ => !sign)) eq
    cases sign <;> contradiction
  · change (SignatureNativePrefixSignedClockSystems.single.{u} false).Holds
      ⟨Quot.mk _ (fun _ : Fin 1 => (.top : Dimension 1))⟩ at cap
    have eq := (single_holds false _).mp cap
    have absurd := congrArg (evaluateName 0 (fun _ => false)) eq
    change true = false at absurd
    contradiction

private theorem result_distinct : squareProbe.{u} result ≠ squareProbe (squeeze.thenDo result) := by
  intro same
  have exactly := congrArg (fun square => (geometricSquare.{u}.forward.apply square).down) same
  have first := congrArg ULift.down (geometricSquare.{u}.forward_backward ⟨Quot.mk _ ((swapFresh 0).thenDo result)⟩)
  have next := congrArg ULift.down (geometricSquare.{u}.forward_backward
    ⟨Quot.mk _ ((swapFresh 0).thenDo (squeeze.thenDo result))⟩)
  have witness := congrArg (evaluateName 0 (fun _ => false)) (first.symm.trans (exactly.trans next))
  change true = false at witness
  contradiction

private def recordedEdge (p : S.scope.total.At 0) (sub : CubeSub 2 1) :
    (Product Globular.{u} S.scope.total).At 1 :=
  (seedIn.apply ((SignatureNativeTorusHornAttachment.filler.{u} true).apply (squareProbe sub)),
    S.scope.total.restrict p CubeSub.weaken)

private theorem record_edge (p : S.scope.total.At 0) (sub : CubeSub 2 1) :
    body.map.value.apply (recordedEdge S p sub) =
      (data S.reader).total.restrict (ambientRead S.reader true p) sub := by
  have seedRead := congrArg (fun map => map.apply
    ((SignatureNativeTorusHornAttachment.filler.{u} true).apply (squareProbe sub),
      S.scope.total.restrict p CubeSub.weaken)) body.selected_seed
  have chosenRead := congrArg (fun names : Names S.scope.total S.E =>
    (names.onFiller true).apply (squareProbe sub, S.scope.total.restrict p CubeSub.weaken)) (selected_reads S.reader)
  have stable : S.scope.total.restrict (exterior p) ((swapFresh 0).thenDo sub) =
      S.scope.total.restrict p CubeSub.weaken :=
    (S.scope.total.compose p (clocks 0 2) ((swapFresh 0).thenDo sub)).trans
      (congrArg (S.scope.total.restrict p) (funext fun i => i.elim0))
  exact seedRead.trans (chosenRead.trans
    ((congrArg (fun point => (fillerMap S.reader true).apply (squareProbe sub, point)) stable).symm.trans
      (filler_probe_general S.reader true p sub)))

/-- In degree one, the selected result edge with time equal to one is
    already identified with the interior curve with time j∨¬j. -/
theorem recorded_result_not_injective (p : S.scope.total.At 0) : ¬ Function.Injective (@body.map.value.apply 1) := by
  intro injective
  have outputs := (record_edge S body p result).trans
    ((congrArg (fun output => (data S.reader).total.restrict output result) (chosen_invariant S.reader true p).symm).trans
      (((data S.reader).total.compose _ _ _).trans (record_edge S body p (squeeze.thenDo result)).symm))
  have old := seed_mono boundaryInclusion.{u} (faceMap globular.{u})
    (fun _ _ _ eq => Subtype.ext eq) 1 (congrArg Prod.fst (injective outputs))
  apply result_distinct
  have off : ¬ ∃ site : (SignatureNativeGuardedCellFilling.faceContext horn.{u}).At 1,
      hornInclusion.apply site = squareProbe result := fun ⟨site, eq⟩ => result_outside (eq ▸ site.property)
  exact off_cell _ _ off old

/-- Any full selected globular name identifies two distinct probes of
    its chosen horn, whenever there is an exterior vertex. -/
theorem recorded_name_not_injective (p : S.scope.total.At 0) : ¬ Function.Injective (@body.map.value.apply 2) := by
  intro injective
  apply recordedProbe_distinct S p
  apply injective
  exact (record_probe S body p CubeSub.identity).trans
    (((data S.reader).total.identity _).trans
      ((chosen_invariant S.reader true p).symm.trans (record_probe S body p squeeze).symm))

/-- On a nonempty arity, the whole name of an actual selected model
    cannot have the uniform lifting property. -/
theorem recorded_name_not_uniform (p : S.scope.total.At 0) : ¬ LiftsUniform body.map.value :=
  fun lifting => recorded_name_not_injective S body p (SignatureNativeUniformNameMonic.injective lifting 2)

end Recorded
end Names

end
end NatCubical.Glue.Sections.SignatureNativeTorusHornClockInvariant
