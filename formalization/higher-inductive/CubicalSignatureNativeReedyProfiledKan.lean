import CubicalSignatureNativeReedyProfiledStep

namespace NatCubical.Glue.Sections.SignatureNativeReedyProfiledKan

open BoundSides (CubeSub)
open PrincipalMatching (SortCategory Diagram DiagramMap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open SignatureNativeRelativeReedyReplacement (Prefix actualMatching truncate)
open SignatureNativeCoherentReedyKan (edgeFamily)
open SignatureNativeReedyProfiledFilling
  (inputDiagram inputOver profileOver over forget profileEdge fromKan)
open SignatureNativeReedyProfiledStep (Table extendAt extendAt_branch)

universe u

noncomputable section

variable {J : SortCategory.{u+1,u+1}} {shape : BrownDiagramMatching.Shape J}
  {original profiles inputs : Diagram.{u+1,u+1,u+1} J} {base : DiagramMap original profiles}
  (index : DiagramMap profiles inputs) {limit : Nat} (diagram : Prefix shape original profiles base limit)
  (profileKan : ∀ i, Kan Cofibrations.original (profileOver index i))

variable {cut : Nat}

/-- A table over the strict truncation gives the same whole boundary
    fillers inside the full diagram. -/
def embedBoundary (below : cut ≤ limit)
    (table : Table index (truncate below diagram) profileKan cut) : Table index diagram profileKan cut where
  row i hit _ :=
    let given := table.row i hit hit
    { filling := {
        fill := given.filling.fill
        parameter := given.filling.parameter
        cap := given.filling.cap
        wall := given.filling.wall
        natural := given.filling.natural }
      profile := given.profile }
  natural {_ _} edge atI atJ _ _ {_} box ok := table.natural edge atI atJ atI atJ box ok

theorem embedBoundary_compose (below : cut ≤ limit)
    {start : Prefix shape original profiles base cut} (same : truncate below diagram = start)
    (table : Table index start profileKan cut) (i : shape.Node) (hit : shape.rank i < cut)
    (here : shape.rank i < limit) :
    HEq ((embedBoundary index diagram profileKan below (same.symm ▸ table)).row i hit here).filling.toKan
      ((table.row i hit hit).filling.toKan) := by
  cases same
  rfl

variable
  (initialKan : ∀ i, shape.rank i < cut → ∀ here : shape.rank i < limit, Kan Cofibrations.original (inputOver index diagram here))
  (initialProfile : ∀ i (fixed : shape.rank i < cut) (here : shape.rank i < limit),
    (forget index diagram here).Preserves (initialKan i fixed here) (profileKan i))
  (initialArrows : ∀ {i j : shape.Node} (edge : shape.Edge i j)
    (fixedI : shape.rank i < cut) (fixedJ : shape.rank j < cut) (here : shape.rank i < limit) (next : shape.rank j < limit),
    (edgeFamily (inputDiagram index diagram) edge here next).Preserves (initialKan i fixedI here) (initialKan j fixedJ next))

/-- Use the literally prescribed input operations on the boundary. -/
def boundary : Table index diagram profileKan cut where
  row i hit here := fromKan index diagram profileKan here (initialKan i hit here) (initialProfile i hit here)
  natural {_ _} edge hit next here there {_} box ok := FamilyMap.Preserves.filling
    (edgeFamily (inputDiagram index diagram) edge here there) (initialArrows edge hit next here there)
    (fun _ => ⟨.literal 0 false, rfl⟩) box ok

variable (profileArrows : ∀ {i j : shape.Node} (edge : shape.Edge i j),
  (profileEdge index edge).Preserves (profileKan i) (profileKan j))
  (interiorKan : ∀ i (here : shape.rank i < limit), cut ≤ shape.rank i →
    Kan Cofibrations.original (actualMatching diagram i here))

section Extension

variable {extra : Nat} (prior : Table index diagram profileKan (cut+extra))

private def nextRow (i : shape.Node) (here : shape.rank i < limit) (hit : shape.rank i < cut+extra+1) :=
  if old : shape.rank i < cut+extra then prior.row i old here
  else extendAt index diagram profileKan prior (@profileArrows) (Nat.lt_succ_iff.mp hit) here
    (interiorKan i here (Nat.le_trans (Nat.le_add_right cut extra) (Nat.le_of_not_gt old)))

private theorem next_old (i : shape.Node) (here : shape.rank i < limit) (hit : shape.rank i < cut+extra+1)
    (old : shape.rank i < cut+extra) :
    nextRow index diagram profileKan (@profileArrows) interiorKan prior i here hit = prior.row i old here :=
  dite_eq_left old

private theorem next_new (i : shape.Node) (here : shape.rank i < limit) (hit : shape.rank i < cut+extra+1)
    (fresh : ¬ shape.rank i < cut+extra) :
    nextRow index diagram profileKan (@profileArrows) interiorKan prior i here hit =
      extendAt index diagram profileKan prior (@profileArrows) (Nat.lt_succ_iff.mp hit) here
        (interiorKan i here (Nat.le_trans (Nat.le_add_right cut extra) (Nat.le_of_not_gt fresh))) :=
  dite_eq_right fresh

def extend : Table index diagram profileKan (cut+extra+1) where
  row i hit here := nextRow index diagram profileKan (@profileArrows) interiorKan prior i here hit
  natural {i j} edge hit next here there {_} box ok := by
    have lower := Nat.lt_of_lt_of_le (shape.descends edge) (Nat.lt_succ_iff.mp hit)
    change (diagram.move edge here there).apply
        ((nextRow index diagram profileKan (@profileArrows) interiorKan prior i here hit).filling.fill box ok) =
      (nextRow index diagram profileKan (@profileArrows) interiorKan prior j there next).filling.fill
        ((edgeFamily (inputDiagram index diagram) edge here there).mapBox box) ok
    rw [next_old index diagram profileKan (@profileArrows) interiorKan prior j there next lower]
    by_cases earlier : shape.rank i < cut+extra
    · rw [next_old index diagram profileKan (@profileArrows) interiorKan prior i here hit earlier]
      exact prior.natural edge earlier lower here there box ok
    · rw [next_new index diagram profileKan (@profileArrows) interiorKan prior i here hit earlier]
      exact extendAt_branch index diagram profileKan prior (@profileArrows) (Nat.lt_succ_iff.mp hit) here box ok _ edge

end Extension

/-- Keep the entire boundary operations while adding chosen Kan fillers
    through every interior rank, with their original profile. -/
def build (start : Table index diagram profileKan cut) :
    (extra : Nat) → Table index diagram profileKan (cut+extra)
  | 0 => start
  | n+1 => extend index diagram profileKan (@profileArrows) interiorKan (build start n)

theorem boundary_fixed (start : Table index diagram profileKan cut) (extra : Nat)
    (i : shape.Node) (hit : shape.rank i < cut) (here : shape.rank i < limit) :
    (build index diagram profileKan (@profileArrows) interiorKan start extra).row i
      (Nat.lt_of_lt_of_le hit (Nat.le_add_right cut extra)) here = start.row i hit here := by
  induction extra with
  | zero => rfl
  | succ n previous =>
    exact (next_old index diagram profileKan (@profileArrows) interiorKan
      (build index diagram profileKan (@profileArrows) interiorKan start n) i here
      (Nat.lt_of_lt_of_le hit (Nat.le_add_right cut (n+1)))
      (Nat.lt_of_lt_of_le hit (Nat.le_add_right cut n))).trans previous

variable {rank : Nat} (table : Table index diagram profileKan rank)

abbrev chosen (i : shape.Node) (present : shape.rank i < rank) (here : shape.rank i < limit) :=
  (table.row i present here).filling.toKan

theorem preserves {i j : shape.Node} (edge : shape.Edge i j)
    (atI : shape.rank i < rank) (atJ : shape.rank j < rank) (here : shape.rank i < limit) (next : shape.rank j < limit) :
    (edgeFamily (inputDiagram index diagram) edge here next).Preserves
      (chosen index diagram profileKan table i atI here) (chosen index diagram profileKan table j atJ next) := by
  intro d box ok
  let fill := (table.row i atI here).filling.fill box ok
  exact ((diagram.move edge here next).natural fill (CubeSub.close true)).symm.trans
    (congrArg (fun value => (diagram.entry j next).total.restrict value (CubeSub.close true))
      (table.natural edge atI atJ here next box ok))

theorem projects (i : shape.Node) (atI : shape.rank i < rank) (here : shape.rank i < limit) :
    (forget index diagram here).Preserves (chosen index diagram profileKan table i atI here) (profileKan i) := by
  intro d box ok
  let fill := (table.row i atI here).filling.fill box ok
  exact ((over diagram here).natural fill (CubeSub.close true)).symm.trans
    ((congrArg (fun value => (profiles.carrier (shape.sort i)).restrict value (CubeSub.close true))
      ((table.row i atI here).profile box ok)).trans ((profileKan i).cchmFilling.upper _ ok))

end
end NatCubical.Glue.Sections.SignatureNativeReedyProfiledKan
