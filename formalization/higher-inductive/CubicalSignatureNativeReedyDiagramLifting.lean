import CubicalSignatureBrownDiagramMatching
import CubicalSignatureNativeKanLeftLifting

namespace NatCubical.Glue.Sections.SignatureNativeReedyDiagramLifting

open PrincipalMatching (SortCategory Diagram DiagramMap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDiagramMatching (Shape matchingMap matchingCone relativeMatching)
open SignatureNativeKanLeftLifting (Lifts)

universe u

noncomputable section

variable {J : SortCategory.{u+1,u+1}} (shape : Shape J)
  {A B C D : Diagram.{u+1,u+1,u+1} J}
  (insert : DiagramMap A B) (project : DiagramMap C D) (initial : DiagramMap A C) (target : DiagramMap B D)

private abbrev spaceB (i : shape.Node) := B.carrier (shape.sort i)
private abbrev spaceC (i : shape.Node) := C.carrier (shape.sort i)

/-- One solution at an original vertex reads the whole seed and the
    whole prescribed projection. -/
structure Vertex (i : shape.Node) where
  value : Map (spaceB (B := B) shape i) (spaceC (C := C) shape i)
  seed : (insert.component (shape.sort i)).thenMap value = initial.component (shape.sort i)
  base : value.thenMap (project.component (shape.sort i)) = target.component (shape.sort i)

variable (fixed : shape.Node → Prop)
  (closed : ∀ {i j}, shape.Edge i j → fixed i → fixed j)
  (boundary : ∀ i, fixed i → Vertex shape insert project initial target i)

private abbrev Commutes {i j : shape.Node} (edge : shape.Edge i j)
    (earlier : Vertex shape insert project initial target i) (into : Vertex shape insert project initial target j) :=
  earlier.value.thenMap (C.arrow (shape.arrow edge)) = (B.arrow (shape.arrow edge)).thenMap into.value

variable (boundaryNatural : ∀ {i j} (edge : shape.Edge i j) (hit : fixed i),
  Commutes shape insert project initial target edge (boundary i hit) (boundary j (closed edge hit)))

structure Below (rank : Nat) where
  vertex : ∀ i, shape.rank i < rank → Vertex shape insert project initial target i
  natural : ∀ {i j} (edge : shape.Edge i j) (p : shape.rank i < rank) (q : shape.rank j < rank),
    Commutes shape insert project initial target edge (vertex i p) (vertex j q)
  readsBoundary : ∀ i (p : shape.rank i < rank) (hit : fixed i), vertex i p = boundary i hit

private def empty : Below shape insert project initial target fixed boundary 0 where
  vertex i missing := (Nat.not_lt_zero (shape.rank i) missing).elim
  natural {i _} _ missing _ := (Nat.not_lt_zero (shape.rank i) missing).elim
  readsBoundary i missing _ := (Nat.not_lt_zero (shape.rank i) missing).elim

variable (fits : ∀ i, (initial.component (shape.sort i)).thenMap (project.component (shape.sort i)) =
    (insert.component (shape.sort i)).thenMap (target.component (shape.sort i)))
  (lifts : ∀ i, Lifts (insert.component (shape.sort i)))
  (kan : ∀ i, ¬ fixed i → Kan Cofibrations.original (relativeMatching shape project i))

section AtVertex

variable {rank : Nat} (prior : Below shape insert project initial target fixed boundary rank)
  {i : shape.Node} (ready : shape.rank i ≤ rank)

include ready in
private theorem reached {j : shape.Node} (edge : shape.Edge i j) : shape.rank j < rank :=
  Nat.lt_of_lt_of_le (shape.descends edge) ready

private abbrev previous {j : shape.Node} (edge : shape.Edge i j) :=
  prior.vertex j (reached shape ready edge)

private abbrev requestSpace := (matchingMap shape project i).pullback (matchingCone shape D i)

private def request : Map (spaceB (B := B) shape i) (requestSpace shape project (i := i)) where
  apply point :=
    ⟨((target.component (shape.sort i)).apply point,
      ⟨fun edge => (previous shape insert project initial target fixed boundary prior ready edge).value.apply
        ((B.arrow (shape.arrow edge)).apply point), fun edge next => by
      have strict := congrArg (fun move => move.apply ((B.arrow (shape.arrow edge)).apply point))
        (prior.natural next (reached shape ready edge) (reached shape ready (shape.compose edge next)))
      exact strict.trans
        (congrArg (previous shape insert project initial target fixed boundary prior ready (shape.compose edge next)).value.apply
          ((B.compose (shape.arrow edge) (shape.arrow next) point).trans
            (congrArg (fun arrow => (B.arrow arrow).apply point) (shape.arrow_compose edge next).symm)))⟩),
      Subtype.ext (funext fun _ => funext fun edge =>
        (congrArg (fun move => move.apply ((B.arrow (shape.arrow edge)).apply point))
          (previous shape insert project initial target fixed boundary prior ready edge).base).trans
            (target.commutes (shape.arrow edge) point).symm)⟩
  natural point sub := Subtype.ext (Prod.ext ((target.component (shape.sort i)).natural point sub)
    (Subtype.ext (funext fun _ => funext fun edge =>
      ((B.arrow (shape.arrow edge)).thenMap (previous shape insert project initial target fixed boundary prior ready edge).value).natural
        point sub)))

include fits in
private theorem request_fit :
    (initial.component (shape.sort i)).thenMap (relativeMatching shape project i) =
    (insert.component (shape.sort i)).thenMap (request shape insert project initial target fixed boundary prior ready) := by
  apply Map.equal_of_apply_eq
  intro d point
  apply Subtype.ext
  refine Prod.ext (congrArg (fun map => map.apply point) (fits i)) ?_
  apply Subtype.ext
  funext j edge
  have old := initial.commutes (shape.arrow edge) point
  have previousReads := congrArg (fun map => map.apply ((A.arrow (shape.arrow edge)).apply point))
    (previous shape insert project initial target fixed boundary prior ready edge).seed
  exact old.trans (previousReads.symm.trans
    (congrArg (previous shape insert project initial target fixed boundary prior ready edge).value.apply
      (insert.commutes (shape.arrow edge) point).symm))

variable (absent : ¬ fixed i)

private abbrev picked :=
  lifts i (relativeMatching shape project i) (kan i absent) (initial.component (shape.sort i))
    (request shape insert project initial target fixed boundary prior ready)
    (request_fit shape insert project initial target fixed boundary fits prior ready)

private def new : Vertex shape insert project initial target i where
  value := Classical.choose (picked shape insert project initial target fixed boundary fits lifts kan prior ready absent)
  seed := (Classical.choose_spec (picked shape insert project initial target fixed boundary fits lifts kan prior ready absent)).1
  base := congrArg (fun map => map.thenMap
      ((matchingMap shape project i).pullbackProjection (matchingCone shape D i)))
    (Classical.choose_spec (picked shape insert project initial target fixed boundary fits lifts kan prior ready absent)).2

private theorem new_reads {j : shape.Node} (edge : shape.Edge i j) :
    Commutes shape insert project initial target edge
      (new shape insert project initial target fixed boundary fits lifts kan prior ready absent)
      (previous shape insert project initial target fixed boundary prior ready edge) :=
  Map.equal_of_apply_eq fun {d} point =>
    congrArg (fun (map : Map (spaceB (B := B) shape i) (requestSpace shape project (i := i))) =>
      (map.apply (d := d) point).val.2.val edge)
      (Classical.choose_spec (picked shape insert project initial target fixed boundary fits lifts kan prior ready absent)).2

end AtVertex

variable [DecidablePred fixed] {rank : Nat} (prior : Below shape insert project initial target fixed boundary rank)

private def nextVertex (i : shape.Node) (now : shape.rank i < rank+1) :
    Vertex shape insert project initial target i :=
  if was : shape.rank i < rank then prior.vertex i was
  else if hit : fixed i then boundary i hit
  else new shape insert project initial target fixed boundary fits lifts kan prior (Nat.lt_succ_iff.mp now) hit

private theorem next_old (i : shape.Node) (now : shape.rank i < rank+1) (was : shape.rank i < rank) :
    nextVertex shape insert project initial target fixed boundary fits lifts kan prior i now = prior.vertex i was :=
  dite_eq_left was

private theorem next_boundary (i : shape.Node) (now : shape.rank i < rank+1) (hit : fixed i) :
    nextVertex shape insert project initial target fixed boundary fits lifts kan prior i now = boundary i hit := by
  by_cases was : shape.rank i < rank
  · exact (next_old shape insert project initial target fixed boundary fits lifts kan prior i now was).trans
      (prior.readsBoundary i was hit)
  · unfold nextVertex
    rw [dite_eq_right was, dite_eq_left hit]

private def extend : Below shape insert project initial target fixed boundary (rank+1) where
  vertex := nextVertex shape insert project initial target fixed boundary fits lifts kan prior
  natural {i j} edge atI atJ := by
    have lower := reached shape (Nat.lt_succ_iff.mp atI) edge
    rw [next_old shape insert project initial target fixed boundary fits lifts kan prior j atJ lower]
    by_cases earlier : shape.rank i < rank
    · rw [next_old shape insert project initial target fixed boundary fits lifts kan prior i atI earlier]
      exact prior.natural edge earlier lower
    · by_cases hit : fixed i
      · rw [next_boundary shape insert project initial target fixed boundary fits lifts kan prior i atI hit,
          prior.readsBoundary j lower (closed edge hit)]
        exact boundaryNatural edge hit
      · unfold nextVertex
        rw [dite_eq_right earlier, dite_eq_right hit]
        exact new_reads shape insert project initial target fixed boundary fits lifts kan prior
          (Nat.lt_succ_iff.mp atI) hit edge
  readsBoundary := next_boundary shape insert project initial target fixed boundary fits lifts kan prior

private def build : (rank : Nat) → Below shape insert project initial target fixed boundary rank
  | 0 => empty shape insert project initial target fixed boundary
  | n+1 => extend shape insert project initial target fixed closed boundary boundaryNatural fits lifts kan (build n)

/-- Solve a prescribed diagram lifting problem on every vertex of a
    bounded inverse shape, with strict edge equations and the exact
    already prescribed forward-closed boundary. -/
def lift (rank : Nat) : Below shape insert project initial target fixed boundary rank :=
  build shape insert project initial target fixed closed boundary boundaryNatural fits lifts kan rank

end
end NatCubical.Glue.Sections.SignatureNativeReedyDiagramLifting
