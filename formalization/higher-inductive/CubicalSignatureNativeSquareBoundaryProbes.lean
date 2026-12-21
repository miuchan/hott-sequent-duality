import CubicalSignatureNativeTorusBoundaryMotions
import CubicalSignatureNativeUniverseCotensors

namespace NatCubical.Glue.Sections.SignatureNativeTorusCells

open BoundSides (CubeSub)
open SquareAxes

universe u v

variable {family : Presheaf.{u}} {context : Presheaf.{v}} {over : Map family context} {d : Nat}
  {parameter : context.At d}

abbrev squareBoundary (d : Nat) : Extent ((d+1)+1) := (kBoundary d).union (jBoundary d)

namespace Boundary

variable (boundary : Boundary over parameter)

private inductive Side where
  | k : Bool → Side
  | j : Bool → Side

private def active {e : Nat} (sub : CubeSub ((d+1)+1) e) : Side → Prop
  | .k sign => (onK d sign).holds sub
  | .j sign => (onJ d sign).holds sub

private def evaluate {e : Nat} (sub : CubeSub ((d+1)+1) e) : Side → family.At e
  | .k sign => family.restrict (boundary.k sign) ((dropK d).thenDo sub)
  | .j sign => family.restrict (boundary.j sign) ((dropJ d).thenDo sub)

private theorem catches {e : Nat} (sub : CubeSub ((d+1)+1) e) (visible : (squareBoundary d).holds sub) :
    ∃ side, active sub side := by
  rcases visible with (lower | upper) | (left | right)
  · exact ⟨.k false, lower⟩
  · exact ⟨.k true, upper⟩
  · exact ⟨.j false, left⟩
  · exact ⟨.j true, right⟩

private theorem factored {e : Nat} (line : family.At (d+1)) (sign : Bool) (sub : CubeSub (d+1) e)
    (seen : (Extent.newest d sign).holds sub) : family.restrict line sub =
      family.restrict (family.restrict line (CubeSub.close sign)) (exteriorMap sub) :=
  (family.congruent line (Extent.factor_newest sign sub seen).symm).trans (family.compose _ _ _).symm

private theorem across {e : Nat} (sub : CubeSub ((d+1)+1) e) (k j : Bool)
    (seenK : (onK d k).holds sub) (seenJ : (onJ d j).holds sub) :
    evaluate boundary sub (.k k) = evaluate boundary sub (.j j) := by
  have outside : exteriorMap ((dropK d).thenDo sub) = exteriorMap ((dropJ d).thenDo sub) := by
    change CubeSub.weaken.thenDo ((dropK d).thenDo sub) = CubeSub.weaken.thenDo ((dropJ d).thenDo sub)
    rw [← cube_compose, ← cube_compose, dropBoth_other]
  exact (factored (boundary.k k) j ((dropK d).thenDo sub) seenJ).trans
    ((congrArg (fun term => family.restrict term (exteriorMap ((dropK d).thenDo sub))) (boundary.corner k j)).trans
      ((congrArg (family.restrict (family.restrict (boundary.j j) (CubeSub.close k))) outside).trans
        (factored (boundary.j j) k ((dropJ d).thenDo sub) (k_to_newest k sub seenK)).symm))

private theorem agree {e : Nat} (sub : CubeSub ((d+1)+1) e) {first next : Side}
    (firstActive : active sub first) (nextActive : active sub next) :
    evaluate boundary sub first = evaluate boundary sub next := by
  rcases first with first | first <;> rcases next with next | next
  · cases first <;> cases next
    · rfl
    · exact (Extent.newest_disjoint sub firstActive nextActive).elim
    · exact (Extent.newest_disjoint sub nextActive firstActive).elim
    · rfl
  · exact across boundary sub first next firstActive nextActive
  · exact (across boundary sub next first nextActive firstActive).symm
  · cases first <;> cases next
    · rfl
    · exact (Extent.newest_disjoint ((dropK d).thenDo sub) firstActive nextActive).elim
    · exact (Extent.newest_disjoint ((dropK d).thenDo sub) nextActive firstActive).elim
    · rfl

private noncomputable def read {e : Nat} (sub : CubeSub ((d+1)+1) e) (visible : (squareBoundary d).holds sub) :=
  evaluate boundary sub (Classical.choose (catches sub visible))

private theorem read_eq {e : Nat} (sub : CubeSub ((d+1)+1) e) (visible : (squareBoundary d).holds sub) (side : Side)
    (seen : active sub side) : read boundary sub visible = evaluate boundary sub side :=
  agree boundary sub (Classical.choose_spec (catches sub visible)) seen

private theorem active_follow {e f : Nat} (sub : CubeSub ((d+1)+1) e) (more : CubeSub e f)
    (side : Side) (seen : active sub side) : active (sub.thenDo more) side := by
  cases side with
  | k sign => exact (onK d sign).stable seen more
  | j sign => exact (onJ d sign).stable seen more

private theorem active_congruent {e : Nat} {first next : CubeSub ((d+1)+1) e} (same : CubeEquivalent first next)
    (side : Side) (seen : active first side) : active next side := by
  cases side with
  | k sign => exact ((onK d sign).congruent same).mp seen
  | j sign => exact ((onJ d sign).congruent same).mp seen

private theorem evaluate_follow {e f : Nat} (sub : CubeSub ((d+1)+1) e) (more : CubeSub e f) (side : Side) :
    family.restrict (evaluate boundary sub side) more = evaluate boundary (sub.thenDo more) side := by
  cases side <;> unfold evaluate <;> rw [family.compose, cube_compose]

private theorem evaluate_congruent {e : Nat} {first next : CubeSub ((d+1)+1) e} (same : CubeEquivalent first next)
    (side : Side) : evaluate boundary first side = evaluate boundary next side := by
  cases side
  · exact family.congruent _ (same.before (dropK d))
  · exact family.congruent _ (same.before (dropJ d))

/-- The four sides give one actual partial cube, with overlap equations
    on every generalized probe, not just at closed vertices. -/
noncomputable def probes : Partial family (squareBoundary d) where
  value := read boundary
  natural sub more visible after := by
    let side := Classical.choose (catches sub visible)
    have seen := Classical.choose_spec (catches sub visible)
    exact (evaluate_follow boundary sub more side).trans (read_eq boundary _ after side (active_follow sub more side seen)).symm
  congruent {e first next} same visible after := by
    let side := Classical.choose (catches first visible)
    have seen := Classical.choose_spec (catches first visible)
    exact (evaluate_congruent boundary (e := e) same side).trans
      (read_eq boundary _ after side (active_congruent same side seen)).symm

theorem partial_k {e : Nat} (sub : CubeSub ((d+1)+1) e) (visible : (squareBoundary d).holds sub)
    (sign : Bool) (seen : (onK d sign).holds sub) :
    boundary.probes.value sub visible = family.restrict (boundary.k sign) ((dropK d).thenDo sub) :=
  read_eq boundary sub visible (.k sign) seen

theorem partial_j {e : Nat} (sub : CubeSub ((d+1)+1) e) (visible : (squareBoundary d).holds sub)
    (sign : Bool) (seen : (onJ d sign).holds sub) :
    boundary.probes.value sub visible = family.restrict (boundary.j sign) ((dropJ d).thenDo sub) :=
  read_eq boundary sub visible (.j sign) seen

theorem partial_over {e : Nat} (sub : CubeSub ((d+1)+1) e) (visible : (squareBoundary d).holds sub) :
    over.apply (boundary.probes.value sub visible) = context.restrict parameter ((dropBoth d).thenDo sub) := by
  obtain ⟨side, seen⟩ := catches sub visible
  change over.apply (read boundary sub visible) = _
  rw [read_eq boundary sub visible side seen]
  cases side with
  | k sign =>
    change over.apply (family.restrict (boundary.k sign) ((dropK d).thenDo sub)) = _
    rw [← over.natural, boundary.kAt, context.compose, ← cube_compose]
  | j sign =>
    change over.apply (family.restrict (boundary.j sign) ((dropJ d).thenDo sub)) = _
    rw [← over.natural, boundary.jAt, context.compose, ← cube_compose, dropBoth_other]

theorem probes_restrict {e : Nat} (value : family.At ((d+1)+1))
    (atK : ∀ sign, family.restrict value (CubeSub.close sign) = boundary.k sign)
    (atJ : ∀ sign, family.restrict value (closeJ d sign) = boundary.j sign)
    (sub : CubeSub ((d+1)+1) e) (seen : (squareBoundary d).holds sub) :
    family.restrict value sub = boundary.probes.value sub seen := by
  obtain ⟨side, activeSide⟩ := catches sub seen
  change family.restrict value sub = read boundary sub seen
  rw [read_eq boundary sub seen side activeSide]
  cases side with
  | k sign =>
    change family.restrict value sub = family.restrict (boundary.k sign) ((dropK d).thenDo sub)
    rw [← atK, family.compose]
    exact family.congruent value (Extent.factor_newest sign sub activeSide).symm
  | j sign =>
    change family.restrict value sub = family.restrict (boundary.j sign) ((dropJ d).thenDo sub)
    rw [← atJ, family.compose]
    exact family.congruent value (factorJ sign sub activeSide).symm

theorem probes_change {e r : Nat} (move : CubeSub d e) (other : Boundary over (context.restrict parameter move))
    (k : ∀ sign, family.restrict (boundary.k sign) move.lift = other.k sign)
    (j : ∀ sign, family.restrict (boundary.j sign) move.lift = other.j sign)
    (probe : CubeSub ((e+1)+1) r) (visible : (squareBoundary e).holds probe)
    (retained : (squareBoundary d).holds (move.lift.lift.thenDo probe)) :
    boundary.probes.value (move.lift.lift.thenDo probe) retained = other.probes.value probe visible := by
  obtain ⟨side, seen⟩ := catches probe visible
  change read boundary _ retained = read other probe visible
  rw [read_eq other probe visible side seen]
  cases side with
  | k sign =>
    rw [read_eq boundary _ retained (.k sign) ((onK_lift sign move probe).mpr seen)]
    change family.restrict (boundary.k sign) ((dropK d).thenDo (move.lift.lift.thenDo probe)) =
      family.restrict (other.k sign) ((dropK e).thenDo probe)
    rw [← cube_compose, show (dropK d).thenDo move.lift.lift = move.lift.thenDo (dropK e) from weaken_lift move.lift,
      cube_compose, ← family.compose, k]
  | j sign =>
    rw [read_eq boundary _ retained (.j sign) ((onJ_lift sign move probe).mpr seen)]
    change family.restrict (boundary.j sign) ((dropJ d).thenDo (move.lift.lift.thenDo probe)) =
      family.restrict (other.j sign) ((dropJ e).thenDo probe)
    rw [← cube_compose, dropJ_lift, cube_compose, ← family.compose, j]

end Boundary
end NatCubical.Glue.Sections.SignatureNativeTorusCells
