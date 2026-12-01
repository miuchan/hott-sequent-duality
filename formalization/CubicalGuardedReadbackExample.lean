import CubicalGuardedEliminators
import CubicalGuardedPathReadback
import CubicalNeutralSpines

namespace NatCubical.Glue.Sections.GuardedReadback.Example

open BoundSides (CubeSub Dimension)
open PresheafNat

private def ends (side : Bool) : Map terminal naturals :=
  ⟨fun _ => if side then 3 else 2, fun _ _ => rfl⟩

private def line : PathLine terminal projection :=
  PathLine.homogeneous ends (fun _ _ => rfl)

private def variablePath : Neutral NeutralSpines.presheaf line.displayed.projection (d := 1) () where
  spine := ⟨0, []⟩
  guard := .face .bottom
  onGuard :=
    { value := fun _ active => (Extent.empty_elim active).elim
      natural := fun _ _ active _ => (Extent.empty_elim active).elim
      congruent := fun _ active _ => (Extent.empty_elim active).elim
      atParameter := fun _ active => (Extent.empty_elim active).elim }

private def coordinate : Dimension 1 := .literal 0 true

private def marks : Methods (discreteMotive (fun numeral => Fin (numeral+1))) where
  zero _ := ⟨0, Nat.zero_lt_succ _⟩
  step _ value := value.succ
  zero_natural _ := rfl
  step_natural _ _ _ := rfl

private def framedPath {d : Nat} (path : Neutral NeutralSpines.presheaf line.displayed.projection (d := d) ())
    (position : Dimension d) : Neutral NeutralSpines.presheaf projection (pathIndex line () position) :=
  pathApply line path position (path.spine.applyPath position)

private def program {d : Nat} (path : Neutral NeutralSpines.presheaf line.displayed.projection (d := d) ())
    (position : Dimension d) :=
  eliminateNat marks (framedPath path position) (NeutralSpines.append .natElimination [0, 1])

/-- Rebuild both frames after a signed reindexing. The dormant path
dimension is canonicalized, with the Nat frame retained above it. -/
theorem rebuild_read (sub : CubeSub 1 e) (next : CubeSub e f) :
    (program (variablePath.pull sub) (coordinate.subst sub)).read next =
      (program variablePath coordinate).read (sub.thenDo next) := by
  let target := (discreteMotive (fun n => Fin (n+1))).family.projection.thenMap projection
  let mapped : FamilyMap projection target (Map.identityMap terminal) := ⟨marks.section, fun _ => rfl⟩
  let frame := NeutralSpines.append .natElimination [0, 1]
  have rebuilt : (variablePath.pull sub).spine.applyPath (coordinate.subst sub) =
      NeutralSpines.presheaf.restrict (variablePath.spine.applyPath coordinate) sub :=
    (variablePath.spine.applyPath_pull coordinate sub).symm
  have pathsEqual : (framedPath (variablePath.pull sub) (coordinate.subst sub)).read next =
      (framedPath variablePath coordinate).read (sub.thenDo next) :=
    (congrArg (fun spine : NeutralSpines.presheaf.At e =>
      (pathApply (resultShell := NeutralSpines.presheaf) line (variablePath.pull sub)
        (coordinate.subst sub) spine).read next) rebuilt).trans
      (pathApply_read_pull (resultShell := NeutralSpines.presheaf) line variablePath coordinate
        (variablePath.spine.applyPath coordinate) sub next)
  exact (Neutral.read_map (framedPath (variablePath.pull sub) (coordinate.subst sub)) frame mapped next).trans
    ((congrArg (fun read => read.map frame.apply mapped.value.apply) pathsEqual).trans
      (Neutral.read_map (framedPath variablePath coordinate) frame mapped (sub.thenDo next)).symm)

def observe (sub : CubeSub 1 e) : Sum Nat (Nat × Nat) :=
  match (program variablePath coordinate).read sub with
  | .inl blocked => .inl blocked.frames.length
  | .inr ready => .inr (ready.1, ready.2.val)

private def reverseName : CubeSub 1 1 := fun name => .literal name false

#guard match observe CubeSub.identity with
  | .inl depth => depth == 2
  | .inr _ => false

#guard match observe (CubeSub.close false) with
  | .inl _ => false
  | .inr pair => pair == (2, 2)

#guard match observe (reverseName.thenDo (CubeSub.close false)) with
  | .inl _ => false
  | .inr pair => pair == (3, 3)

end NatCubical.Glue.Sections.GuardedReadback.Example
