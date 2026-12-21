import SyntacticCwFHoTTJudgmentalBackwardPathHammockBaseChange
import SyntacticCwFHammockTerminalGraphMotion

namespace SyntacticCwF.HoTTComprehension.Judgmental.Identities

open NatCubical.Glue.Sections
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialHomotopyCategory.Homotopy (precompose)
open FibrantSlice (Object terminal terminalComparisonInverse toTerminal)
open FibrantSlice.BaseChange (object reindexHammock)
open HammockRoofWords (sliceMarking sectionToHammock)
open SyntacticCwF.Hammock (mappingSpace degree prePoint postPoint forward forward_id forward_comp backward
  backwardForward prePointHomotopy composePoints unit)
open SyntacticCwF.Hammock.RoofWords (terminalGraphMotion_value)

noncomputable section

variable {Γ Δ : TelescopeContext} (u : Arrow Δ Γ)

local infixr:70 " ≫ₛ " => FibrantSlice.Arrow.thenMap

private abbrev marking := sliceMarking Δ
private abbrev oldTerminal := object u (terminal Γ)
private abbrev across : FibrantSlice.Arrow (oldTerminal u) (terminal Δ) := toTerminal _
private abbrev invert := terminalComparisonInverse u
private abbrev covered := (FibrantSlice.hypercovers Δ).isomorphisms ⟨invert u⟩
private abbrev cancelTerminal := backwardForward (marking (Δ := Δ)) (across u) (covered u).2

private abbrev maps {B : TelescopeContext} (X : Object B) :=
  mappingSpace (sliceMarking B) (terminal B) X

private abbrev forwardSection {X : Object Γ} {Y : Object Δ} (view : FibrantSlice.Arrow (object u X) Y) :
    Simplicial.Map (maps X) (maps Y) :=
  ((reindexHammock u (terminal Γ) X).thenMap
    (prePoint (marking (Δ := Δ)) (object u X) (forward (marking (Δ := Δ)) (invert u).inv))).thenMap
    (postPoint (marking (Δ := Δ)) (terminal Δ) (forward (marking (Δ := Δ)) view))

private theorem terminalCancels {n : Nat} :
    (degree (marking (Δ := Δ)) n).thenDo
      ((forward (marking (Δ := Δ)) (across u)).apply PUnit.unit)
      ((forward (marking (Δ := Δ)) (invert u).inv).apply PUnit.unit) =
    (degree (marking (Δ := Δ)) n).id (oldTerminal u) := by
  let m := marking (Δ := Δ)
  exact (forward_comp m (across u) (invert u).inv).trans
    ((congrArg (fun arrow => (forward m arrow).apply (n := n) PUnit.unit) (invert u).forward_inv).trans
      (congrArg (fun point => point.apply (n := n) PUnit.unit) (forward_id m (oldTerminal u))))

private theorem startReads {X : Object Γ} {Y : Object Δ} (view : FibrantSlice.Arrow (object u X) Y) :
    (forwardSection u view).thenMap (prePoint (marking (Δ := Δ)) Y
      (composePoints (marking (Δ := Δ)) (backward (marking (Δ := Δ)) (across u) (covered u).2)
        (forward (marking (Δ := Δ)) (across u)))) = reindexSectionHammockBackward u view := by
  apply Simplicial.Map.ext
  intro n w
  let m := marking (Δ := Δ)
  let K := degree m n
  let back := (backward m (across u) (covered u).2).apply (n := n) PUnit.unit
  let front := (forward m (across u)).apply (n := n) PUnit.unit
  let inv := (forward m (invert u).inv).apply (n := n) PUnit.unit
  let moved := (reindexHammock u (terminal Γ) X).apply w
  let tail := (forward m view).apply (n := n) PUnit.unit
  change K.thenDo (K.thenDo back front) (K.thenDo (K.thenDo inv moved) tail) =
    K.thenDo back (K.thenDo moved tail)
  calc
    _ = K.thenDo (K.thenDo back front) (K.thenDo inv (K.thenDo moved tail)) :=
      congrArg (K.thenDo (K.thenDo back front)) (K.assoc inv moved tail)
    _ = K.thenDo (K.thenDo (K.thenDo back front) inv) (K.thenDo moved tail) := (K.assoc _ _ _).symm
    _ = K.thenDo (K.thenDo back (K.thenDo front inv)) (K.thenDo moved tail) :=
      congrArg (· |> fun first => K.thenDo first (K.thenDo moved tail)) (K.assoc _ _ _)
    _ = _ := congrArg (· |> fun first => K.thenDo first (K.thenDo moved tail))
      ((congrArg (K.thenDo back) (terminalCancels u)).trans (K.then_id _))

private theorem finishReads {X : Object Γ} {Y : Object Δ} (view : FibrantSlice.Arrow (object u X) Y) :
    (forwardSection u view).thenMap (prePoint (marking (Δ := Δ)) Y (unit (marking (Δ := Δ)) (terminal Δ))) =
      forwardSection u view :=
  Simplicial.Map.ext fun w => (degree (marking (Δ := Δ)) _).id_then ((forwardSection u view).apply w)

private def retag {D E : Simplicial} {f g f' g' : Simplicial.Map D E} (left : f = f') (right : g = g')
    (H : Simplicial.Homotopy f g) : Simplicial.Homotopy f' g' := by
  cases left
  cases right
  exact H

/-- Pass from the backward terminal reading to its strict forward
    inverse by the same original terminal contraction for all section
    hammocks. It acts on the entire reduced mapping simplicial set. -/
def terminalSectionHammockMotion {X : Object Γ} {Y : Object Δ} (view : FibrantSlice.Arrow (object u X) Y) :
    Simplicial.Homotopy (reindexSectionHammockBackward u view) (forwardSection u view) :=
  retag (startReads u view) (finishReads u view)
    (precompose (prePointHomotopy (marking (Δ := Δ)) Y (cancelTerminal u)) (forwardSection u view))

private theorem cast_value {D E : Simplicial} {f g f' g' : Simplicial.Map D E} (left : f = f') (right : g = g')
    (H : Simplicial.Homotopy f g) {n : Nat} (x : D.grade n) (t : Nerve.OrdinalMap n 1) :
    (retag left right H).value x t = H.value x t := by
  cases left
  cases right
  rfl

private theorem terminalSectionHammockMotion_value {X : Object Γ} {Y : Object Δ}
    (view : FibrantSlice.Arrow (object u X) Y) {n : Nat} (w : (maps X).grade n) (time : Nerve.OrdinalMap n 1) :
    (terminalSectionHammockMotion u view).value w time =
      (degree (marking (Δ := Δ)) n).thenDo ((cancelTerminal u).value PUnit.unit time) ((forwardSection u view).apply w) :=
  cast_value (startReads u view) (finishReads u view) _ w time

variable (A : Family Γ)

/-- The whole-path homotopy through the actual terminal contraction. -/
def terminalWholePathHammockMotion :
    Simplicial.Homotopy (reindexWholePathHammockBackward u A) (reindexWholePathHammock u A) :=
  terminalSectionHammockMotion u (reindexWholePathDisplay A u)

/-- The endpoint homotopy through that same terminal contraction. -/
def terminalEndpointHammockMotion :
    Simplicial.Homotopy (reindexEndpointHammockBackward u A) (reindexEndpointHammock u A) :=
  terminalSectionHammockMotion u (reindexEndpointDisplay A u)

/-- At every time, evaluating the whole path agrees with changing
    terminal legs on the full paired-endpoint hammock. -/
theorem terminalHammockMotion_ends {n : Nat}
    (w : (maps (wholePathObject (familyRepresentative A))).grade n) (time : Nerve.OrdinalMap n 1) :
    (endpointHammock (familyRepresentative (pullFamily A u))).apply ((terminalWholePathHammockMotion u A).value w time) =
      (terminalEndpointHammockMotion u A).value ((endpointHammock (familyRepresentative A)).apply w) time := by
  let m := marking (Δ := Δ)
  let K := degree m n
  let whole := reindexWholePathHammock u A
  let ends := endpointHammock (familyRepresentative (pullFamily A u))
  let front := (cancelTerminal u).value PUnit.unit time
  have read := congrArg (fun h => h.apply w) (reindexWholePathHammock_ends u A)
  exact (congrArg ends.apply (terminalSectionHammockMotion_value u (reindexWholePathDisplay A u) w time)).trans
    ((K.assoc front (whole.apply w) _).trans
      ((congrArg (K.thenDo front) read).trans
        (terminalSectionHammockMotion_value u (reindexEndpointDisplay A u) _ time).symm))

private theorem cast_right_value {D E : Simplicial} {f g g' : Simplicial.Map D E} (same : g = g')
    (H : Simplicial.Homotopy f g) {n : Nat} (x : D.grade n) (t : Nerve.OrdinalMap n 1) :
    (show Simplicial.Homotopy f g' from same ▸ H).value x t = H.value x t := by
  cases same
  rfl

/-- The pointwise motion from terminal cancellation is exactly the
    original roof refinement of the moved boundary graph. -/
theorem terminalHammockMotion_boundary (a b : Member A) {n : Nat} (time : Nerve.OrdinalMap n 1) :
    (terminalEndpointHammockMotion u A).value ((boundaryHammock A a b).apply PUnit.unit) time =
      (endpointHammockBoundaryMotion u A a b).value PUnit.unit time := by
  let m := marking (Δ := Δ)
  let r := writtenBoundary (pullFamily A u) (pullMember u a) (pullMember u b)
  have read := congrArg (fun h => h.apply (n := n) PUnit.unit) (reindexEndpointHammock_point u A a b)
  refine (terminalSectionHammockMotion_value u (reindexEndpointDisplay A u) _ time).trans
    ((congrArg ((degree m n).thenDo ((cancelTerminal u).value PUnit.unit time)) read).trans ?_)
  unfold endpointHammockBoundaryMotion
  dsimp only
  erw [cast_right_value]
  exact (terminalGraphMotion_value m FibrantSlice.Marked (across u) (covered u) (D := Nerve.ordinal 0)
    (FibrantSlice.marked_identity _) (fun _ h => h.2) HammockRoofWords.sliceAcyclicRefinement_marked 0 r
    HammockRoofWords.sliceAcyclicRefinement_marked time).symm

end
end SyntacticCwF.HoTTComprehension.Judgmental.Identities
