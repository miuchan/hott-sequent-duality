import CubicalSignatureNativeRelativeReedyReplacement

namespace NatCubical.Glue.Sections.SignatureNativeReedyBoundaryCompletion

open PrincipalMatching (SortCategory Diagram DiagramMap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open SignatureNativeRelativeReedyReplacement
  (Prefix Factorizer extend extends_entry extends_move truncate actualMatching extensionMatchingKan
    extension_lifts extension_small freeRelative)
open SignatureNativeKanLeftLifting (Lifts)
open SignatureNativeRelativeKanSmallness (Small SmallAt)
open BrownDiagramMatching (Shape)

universe u

noncomputable section

variable {J : SortCategory.{u+1,u+1}} {shape : Shape J}
  {original arities : Diagram.{u+1,u+1,u+1} J} {base : DiagramMap original arities}

/-- A prescribed boundary is the original diagram with identity units. -/
def originalPrefix (rank : Nat) : Prefix shape original arities base rank where
  entry i _ := ⟨original.carrier (shape.sort i), base.component (shape.sort i), Map.identityMap _, rfl⟩
  move edge _ _ := original.arrow (shape.arrow edge)
  over edge _ _ := Map.equal_of_apply_eq fun point => (base.commutes (shape.arrow edge) point).symm
  natural _ _ _ := rfl
  comp first next _ _ _ := Map.equal_of_apply_eq fun point =>
    (original.compose (shape.arrow first) (shape.arrow next) point).trans
      (congrArg (fun arrow => (original.arrow arrow).apply point) (shape.arrow_compose first next).symm)

/-- Place a forward-closed boundary in the initial ranks. Every original
    vertex, edge and composite remains available with the same labels. -/
def boundaryFirst (shape : Shape J) (fixed : shape.Node → Prop) [DecidablePred fixed]
    (closed : ∀ {i j} (_edge : shape.Edge i j), fixed i → fixed j)
    (cut : Nat) (bound : ∀ i, fixed i → shape.rank i < cut) : Shape J where
  Node := shape.Node
  sort := shape.sort
  rank i := if fixed i then shape.rank i else cut + shape.rank i
  Edge := shape.Edge
  arrow := shape.arrow
  compose := shape.compose
  arrow_compose := shape.arrow_compose
  descends := by
    intro i j edge
    by_cases atI : fixed i
    · simp only [ite_eq_left atI, ite_eq_left (closed edge atI)]
      exact shape.descends edge
    · by_cases atJ : fixed j
      · simp only [ite_eq_right atI, ite_eq_left atJ]
        exact Nat.lt_of_lt_of_le (bound j atJ) (Nat.le_add_right cut (shape.rank i))
      · simp only [ite_eq_right atI, ite_eq_right atJ]
        exact Nat.add_lt_add_left (shape.descends edge) cut

theorem before_boundary (shape : Shape J) (fixed : shape.Node → Prop) [DecidablePred fixed]
    (closed : ∀ {i j} (_edge : shape.Edge i j), fixed i → fixed j)
    (cut : Nat) (bound : ∀ i, fixed i → shape.rank i < cut) (i : shape.Node) :
    (boundaryFirst shape fixed (@closed) cut bound).rank i < cut ↔ fixed i := by
  change (if fixed i then shape.rank i else cut + shape.rank i) < cut ↔ fixed i
  by_cases here : fixed i
  · simp [here, bound i here]
  · simp [here, Nat.not_lt_of_ge (Nat.le_add_right cut (shape.rank i))]

variable (factor : Factorizer.{u}) {cut : Nat} (start : Prefix shape original arities base cut)

/-- Extend only above the boundary cutoff. The part below the cutoff is
    the prescribed diagram, with its actual carrier and strict maps. -/
def build : (extra : Nat) → Prefix shape original arities base (cut + extra)
  | 0 => start
  | n+1 => extend factor (build n)

private theorem entry_kept {first next : Nat} (before : first ≤ next)
    (i : shape.Node) (here : shape.rank i < cut + first) :
    (build factor start next).entry i (Nat.lt_of_lt_of_le here (Nat.add_le_add_left before cut)) =
      (build factor start first).entry i here := by
  induction before with
  | refl => rfl
  | @step n prior ih =>
    exact (extends_entry factor (build factor start n) i
      (Nat.lt_of_lt_of_le here (Nat.add_le_add_left prior cut)) _).trans ih

private theorem move_kept {first next : Nat} (before : first ≤ next)
    {i j : shape.Node} (edge : shape.Edge i j) (atI : shape.rank i < cut + first)
    (atJ : shape.rank j < cut + first) :
    HEq ((build factor start next).move edge (Nat.lt_of_lt_of_le atI (Nat.add_le_add_left before cut))
      (Nat.lt_of_lt_of_le atJ (Nat.add_le_add_left before cut))) ((build factor start first).move edge atI atJ) := by
  induction before with
  | refl => rfl
  | @step n prior ih =>
    exact (extends_move factor (build factor start n) edge
      (Nat.lt_of_lt_of_le atI (Nat.add_le_add_left prior cut))
      (Nat.lt_of_lt_of_le atJ (Nat.add_le_add_left prior cut)) _ _).trans ih

private theorem prefix_ext {rank : Nat} {first next : Prefix shape original arities base rank}
    (entries : first.entry = next.entry)
    (moves : ∀ {i j : shape.Node} (edge : shape.Edge i j) (atI : shape.rank i < rank)
      (atJ : shape.rank j < rank), HEq (first.move edge atI atJ) (next.move edge atI atJ)) : first = next := by
  cases first with
  | mk old oldMap oldOver oldNatural oldComp =>
    cases next with
    | mk new newMap newOver newNatural newComp =>
      cases entries
      have same : @oldMap = @newMap := by
        funext i j edge atI atJ
        exact eq_of_heq (moves edge atI atJ)
      cases same
      rfl

theorem truncate_build {first next : Nat} (before : first ≤ next) :
    truncate (Nat.add_le_add_left before cut) (build factor start next) = build factor start first := by
  apply prefix_ext
  · funext i here
    exact entry_kept factor start before i here
  · exact fun edge atI atJ => move_kept factor start before edge atI atJ

theorem keeps_boundary (extra : Nat) :
    truncate (Nat.le_add_right cut extra) (build factor start extra) = start :=
  truncate_build factor start (Nat.zero_le extra)

theorem boundary_entry (extra : Nat) (i : shape.Node) (hit : shape.rank i < cut) :
    (build factor start extra).entry i (Nat.lt_of_lt_of_le hit (Nat.le_add_right cut extra)) = start.entry i hit :=
  entry_kept factor start (Nat.zero_le extra) i hit

theorem boundary_arrow (extra : Nat) {i j : shape.Node} (edge : shape.Edge i j)
    (hit : shape.rank i < cut) (next : shape.rank j < cut) :
    HEq ((build factor start extra).move edge (Nat.lt_of_lt_of_le hit (Nat.le_add_right cut extra))
      (Nat.lt_of_lt_of_le next (Nat.le_add_right cut extra))) (start.move edge hit next) :=
  move_kept factor start (Nat.zero_le extra) edge hit next

/-- Every interior vertex has a Kan operation on its actual relative
    matching map. No such operation is required at a kept boundary. -/
def interiorKan (extra : Nat) (i : shape.Node) (atI : shape.rank i < cut + extra)
    (interior : cut ≤ shape.rank i) : Kan Cofibrations.original (actualMatching (build factor start extra) i atI) := by
  let n := shape.rank i - cut
  have atRank : cut + n = shape.rank i := Nat.add_sub_of_le interior
  have ready : shape.rank i < cut + (n+1) := by rw [Nat.add_succ, atRank]; exact Nat.lt_succ_self _
  have enough : n+1 ≤ extra := by omega
  change Kan Cofibrations.original (actualMatching
    (truncate (Nat.add_le_add_left enough cut) (build factor start extra)) i ready)
  rw [truncate_build factor start enough]
  exact extensionMatchingKan factor (build factor start n) ready (Nat.not_lt_of_ge (Nat.le_of_eq atRank))

/-- The relative completion keeps the same lifting property for all
    its units, including the identity units at an original boundary. -/
theorem unitsLift (initial : ∀ i here, Lifts (start.entry i here).unit) :
    ∀ extra i here, Lifts ((build factor start extra).entry i here).unit
  | 0, i, here => initial i here
  | n+1, i, here => extension_lifts factor (build factor start n) (unitsLift initial n) i here

theorem original_unitsLift (extra : Nat) (i : shape.Node) (here : shape.rank i < cut + extra) :
    Lifts ((build factor (originalPrefix (base := base) cut) extra).entry i here).unit := by
  refine unitsLift factor (originalPrefix (base := base) cut) ?_ extra i here
  intro j within
  intro V W over kan seed goal same
  exact ⟨seed, rfl, same⟩

theorem small (smallSource : ∀ i, Small.{u} (original.carrier (shape.sort i)))
    (smallBase : ∀ i, Small.{u} (arities.carrier (shape.sort i)))
    (smallSlots : ∀ i, SmallAt.{u} (Σ j, shape.Edge i j))
    (initial : ∀ i here, Small.{u} (start.entry i here).total) :
    ∀ extra i here, Small.{u} ((build freeRelative start extra).entry i here).total
  | 0, i, here => initial i here
  | n+1, i, here => extension_small (build freeRelative start n) smallSource smallBase smallSlots
      (small smallSource smallBase smallSlots initial n) i here

end
end NatCubical.Glue.Sections.SignatureNativeReedyBoundaryCompletion
