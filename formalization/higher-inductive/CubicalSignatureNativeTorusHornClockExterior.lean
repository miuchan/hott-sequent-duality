import CubicalSignatureNativeTorusHornClockQuotient

namespace NatCubical.Glue.Sections.SignatureNativeTorusHornClockExterior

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
def squeeze (d : Nat) : CubeSub (d+2) (d+2) :=
  Fin.cases (.literal 0 true) (Fin.cases (.meet (.literal 1 true)
    (.join (.literal 0 true) (.literal 0 false))) (fun name => .literal name.succ.succ true))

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

private abbrev guard (d : Nat) := ((Extent.newest (d+1) false).union (Extent.newest (d+1) true)).union
  ((Extent.newest d false).pull (CubeSub.weaken : CubeSub (d+1) (d+2)))

private theorem cap_guard {d e : Nat} (sub : CubeSub (d+2) e) :
    (Extent.newest d false).holds (CubeSub.weaken.thenDo ((squeeze d).thenDo sub)) ↔
      (Extent.newest d false).holds (CubeSub.weaken.thenDo sub) := by
  rw [Extent.newest_holds, Extent.newest_holds]
  change (((sub 1).neg.erase.holds [] || ((Dimension.join (sub 0) (sub 0).neg).neg.erase.holds [])) = true) ↔ _
  rw [joined_not_zero, Bool.or_false]
  rfl

private theorem guard_equiv {d e : Nat} (sub : CubeSub (d+2) e) :
    (guard d).holds ((squeeze d).thenDo sub) ↔ (guard d).holds sub :=
  or_congr Iff.rfl (cap_guard sub)

private theorem off_cap_top {e : Nat} (j : Dimension e) (side : Bool)
    (active : (j.signed side).erase.holds [] = true) (v : CCHMGeometry.Literal → Bool) :
    (j.erase.eval v || j.neg.erase.eval v) = true := by
  cases side
  · have b : j.neg.erase.eval v = true := evaluates active v
    rw [b, Bool.or_true]
  · have b : j.erase.eval v = true := evaluates active v
    rw [b, Bool.true_or]

private theorem squeezed_on_faces {d e : Nat} (sub : CubeSub (d+2) e) (active : (guard d).holds sub) :
    CubeEquivalent ((squeeze d).thenDo sub) sub := by
  intro coordinate v
  refine Fin.cases rfl (Fin.cases ?_ (fun _ => rfl)) coordinate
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

private theorem actual_guard (order : Bool) {d : Nat} (p : scope.total.At d) : (ambientBox reader order p).extent = guard d := by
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
theorem box_invariant (order : Bool) {d : Nat} (p : scope.total.At d) :
    (ambientBox reader order p).pull (squeeze d) = ambientBox reader order p := by
  let box := ambientBox reader order p
  apply Box.ext_components (left := box.pull (squeeze d)) (right := box)
  · let base := scope.total
    have param : box.parameter = base.restrict
        (base.restrict (base.restrict (base.restrict p CubeSub.weaken) (Connection.diagonal d)) CubeSub.weaken)
        (SquareAxes.swapFresh (d+1)) := by rfl
    change base.restrict box.parameter (squeeze d).lift = box.parameter
    rw [param]
    simp only [base.compose]
    exact congrArg (base.restrict p) (funext fun _ => rfl)
  · change box.extent.pull (squeeze d) = box.extent
    rw [actual_guard]
    exact Extent.ext_holds fun probe => guard_equiv probe
  · change (data reader).total.restrict ((data reader).total.restrict ((loop reader order).line p) CubeSub.weaken.lift) (squeeze d) =
      (data reader).total.restrict ((loop reader order).line p) CubeSub.weaken.lift
    rw [(data reader).total.compose]
    exact congrArg ((data reader).total.restrict ((loop reader order).line p)) (funext (Fin.cases rfl (fun _ => rfl)))
  · intro e probe before after
    exact box.side.congruent (squeezed_on_faces probe (actual_guard reader order p ▸ after)) before after

/-- Uniform composition identifies the actual full chosen J output
    along these two exterior probes. -/
theorem chosen_invariant (order : Bool) {d : Nat} (p : scope.total.At d) :
    (data reader).total.restrict (ambientRead reader order p) (squeeze d) = ambientRead reader order p :=
  ((ambient reader).natural (ambientBox reader order p) (ambientAllowed reader order p) (squeeze d)).trans
    ((ambient reader).compose_equal (box_invariant reader order p) _ _)


end
end NatCubical.Glue.Sections.SignatureNativeTorusHornClockExterior
