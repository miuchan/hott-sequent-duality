import CubicalSignatureSubdivisionBoundaryAnchor
import CubicalSignatureNativeRelativeKanSmallness

namespace NatCubical.Glue.Sections.SignatureSubdivisionFlagSmallSlots

open SignatureSubdivisionBoundaryAnchor (Flag inverseShape)
open SignatureNativeRelativeKanSmallness (SmallAt)

universe u v

noncomputable section

private def sublists {V : Type v} : List V → List (List V)
  | [] => [[]]
  | head :: tail => sublists tail ++ (sublists tail).map (List.cons head)

private theorem mem_sublists {V : Type v} {first next : List V} (small : first.Sublist next) : first ∈ sublists next := by
  induction small with
  | slnil => exact List.mem_cons_self
  | cons head sub ih => exact List.mem_append_left _ ih
  | cons_cons head sub ih => exact List.mem_append_right _ (List.mem_map_of_mem ih)

variable {V : Type v} (precedes : V → V → Prop) (root : Flag precedes)

private abbrev Slot := Σ child : Flag precedes, (inverseShape precedes).Edge root child

private def code (slot : Slot precedes root) : Fin (sublists root.vertices).length :=
  Classical.choose (List.get_of_mem (mem_sublists slot.2.down.down.1))

private theorem decode (slot : Slot precedes root) : (sublists root.vertices).get (code precedes root slot) = slot.1.vertices :=
  Classical.choose_spec (List.get_of_mem (mem_sublists slot.2.down.down.1))

private theorem flag_eq {a b : Flag precedes} (same : a.vertices = b.vertices) : a = b := by
  cases a
  cases b
  cases same
  rfl

/-- All proper subflag slots are small even if the ambient vertex type
    is large. They inject into the finite enumeration of sublists of
    the given original flag. -/
theorem outgoing : SmallAt.{u} (Slot precedes root) := by
  apply SmallAt.of_injective (code precedes root)
  · intro first next same
    have sameFlag := flag_eq precedes ((decode precedes root first).symm.trans
      ((congrArg (sublists root.vertices).get same).trans (decode precedes root next)))
    rcases first with ⟨a, left⟩
    rcases next with ⟨b, right⟩
    change a = b at sameFlag
    subst b
    have step : left = right := @Subsingleton.elim
      (ULift.{v,0} (PLift (a.vertices.Sublist root.vertices ∧ a.vertices.length < root.vertices.length))) inferInstance left right
    exact Sigma.ext rfl (heq_of_eq step)
  · exact ⟨⟨ULift.{u,0} (Fin (sublists root.vertices).length), ULift.down, fun i => ⟨ULift.up i, rfl⟩⟩⟩

end
end NatCubical.Glue.Sections.SignatureSubdivisionFlagSmallSlots
