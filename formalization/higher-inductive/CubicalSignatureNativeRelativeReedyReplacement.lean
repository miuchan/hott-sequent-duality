import CubicalSignatureBrownDiagramMatching
import CubicalSignatureNativeKanLeftLifting
import CubicalSignatureNativeRelativeKanSmallness
import CubicalSignatureBrownOutgoingMatchingKan
import CubicalSignatureNativeSmallKanDisplay

namespace NatCubical.Glue.Sections.SignatureNativeRelativeReedyReplacement

open PrincipalMatching (SortCategory Diagram DiagramMap)
open SignatureIdentityCompiler (Context)
open SignatureNativeKanLeftLifting (Lifts)
open SignatureNativePrefixRecursiveCellTower (Object)
open SignatureNativeRelativeKanCompletion (free chosenKan seedUnit)
open SignatureNativeRelativeKanSmallness (Small SmallAt completed_small)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDiagramMatching (Shape)
open BrownMultiMatching (product)
open BrownMappingPathFibration (pullbackKan)
open CubicalMaps (Iso)

universe u

noncomputable section

variable {J : SortCategory.{u+1,u+1}} (shape : Shape J)
  (original arities : Diagram.{u+1,u+1,u+1} J) (base : DiagramMap original arities)

private abbrev source (i : shape.Node) := original.carrier (shape.sort i)
private abbrev arity (i : shape.Node) := arities.carrier (shape.sort i)
private abbrev originalMap {i j : shape.Node} (edge : shape.Edge i j) := original.arrow (shape.arrow edge)
private abbrev arityMap {i j : shape.Node} (edge : shape.Edge i j) := arities.arrow (shape.arrow edge)
private abbrev originalOver (i : shape.Node) := base.component (shape.sort i)

/-- A carrier in the original arity with its exact comparison
    from the unchanged source. -/
structure Entry (i : shape.Node) where
  total : Context.{u}
  over : Map total (arity shape arities i)
  unit : Map (source shape original i) total
  index : unit.thenMap over = originalOver shape original arities base i

/-- All proper arrows whose source is below the rank cutoff. -/
structure Prefix (rank : Nat) where
  entry : ∀ i, shape.rank i < rank → Entry shape original arities base i
  move : ∀ {i j} (_edge : shape.Edge i j) (atI : shape.rank i < rank) (atJ : shape.rank j < rank),
    Map (entry i atI).total (entry j atJ).total
  over : ∀ {i j} (edge : shape.Edge i j) (atI : shape.rank i < rank) (atJ : shape.rank j < rank),
    (move edge atI atJ).thenMap (entry j atJ).over =
      (entry i atI).over.thenMap (arityMap shape arities edge)
  natural : ∀ {i j} (edge : shape.Edge i j) (atI : shape.rank i < rank) (atJ : shape.rank j < rank),
    (entry i atI).unit.thenMap (move edge atI atJ) =
      (originalMap shape original edge).thenMap (entry j atJ).unit
  comp : ∀ {i j k} (first : shape.Edge i j) (next : shape.Edge j k)
      (atI : shape.rank i < rank) (atJ : shape.rank j < rank) (atK : shape.rank k < rank),
    (move first atI atJ).thenMap (move next atJ atK) = move (shape.compose first next) atI atK

private def empty : Prefix shape original arities base 0 where
  entry i h := (Nat.not_lt_zero (shape.rank i) h).elim
  move {_ _} _ h _ := (Nat.not_lt_zero _ h).elim
  over {_ _} _ h _ := (Nat.not_lt_zero _ h).elim
  natural {_ _} _ h _ := (Nat.not_lt_zero _ h).elim
  comp {_ _ _} _ _ h _ _ := (Nat.not_lt_zero _ h).elim

variable {shape original arities base}

private abbrev Slots (i : shape.Node) := Σ j, shape.Edge i j

section Matching

variable {rank : Nat} (prior : Prefix shape original arities base rank)
  {i : shape.Node} (ready : shape.rank i ≤ rank)

include ready in
private theorem reached {j : shape.Node} (edge : shape.Edge i j) : shape.rank j < rank :=
  Nat.lt_of_lt_of_le (shape.descends edge) ready

private abbrev earlier {j : shape.Node} (edge : shape.Edge i j) := prior.entry j (reached ready edge)

private def Values (d : Nat) :=
  {points : ∀ {j : shape.Node} (edge : shape.Edge i j), (earlier prior ready edge).total.At d //
    ∀ {j k : shape.Node} (edge : shape.Edge i j) (next : shape.Edge j k),
      (prior.move next (reached ready edge) (reached ready (shape.compose edge next))).apply (points edge) =
        points (shape.compose edge next)}

/-- The literal limit of the earlier replacement values indexed by
    proper arrows, with equations for every composite. -/
def matching : Context.{u} where
  At := Values prior ready
  restrict points sub := ⟨fun edge => (earlier prior ready edge).total.restrict (points.val edge) sub,
    fun edge next =>
      ((prior.move next (reached ready edge) (reached ready (shape.compose edge next))).natural _ sub).symm.trans
        (congrArg (fun point => (earlier prior ready (shape.compose edge next)).total.restrict point sub)
          (points.property edge next))⟩
  identity points := Subtype.ext (funext fun _ => funext fun edge => (earlier prior ready edge).total.identity (points.val edge))
  compose points first next := Subtype.ext (funext fun _ => funext fun edge =>
    (earlier prior ready edge).total.compose (points.val edge) first next)
  congruent := by
    intro d e points first next same
    exact Subtype.ext (funext fun _ => funext fun edge =>
      (earlier prior ready edge).total.congruent (points.val edge) same)

private abbrev indices := product (fun slot : Slots (shape := shape) i => arity shape arities slot.1)

private def matchingIndices : Map (matching prior ready) (indices (arities := arities) (i := i)) where
  apply values slot := (earlier prior ready slot.2).over.apply (values.val slot.2)
  natural values sub := funext fun slot => (earlier prior ready slot.2).over.natural (values.val slot.2) sub

private def sourceIndices : Map (arity shape arities i) (indices (arities := arities) (i := i)) where
  apply value slot := (arityMap shape arities slot.2).apply value
  natural value sub := funext fun slot => (arityMap shape arities slot.2).natural value sub

/-- The relative matching context retains the actual source arity
    even when there are no proper outgoing arrows. -/
abbrev relativeMatching := (matchingIndices prior ready).pullback (sourceIndices (arities := arities) (i := i))

abbrev matchingArity : Map (relativeMatching prior ready) (arity shape arities i) :=
  (matchingIndices prior ready).pullbackProjection (sourceIndices (arities := arities) (i := i))

private def branch {j : shape.Node} (edge : shape.Edge i j) :
    Map (relativeMatching prior ready) (earlier prior ready edge).total where
  apply point := point.val.2.val edge
  natural _ _ := rfl

private theorem branch_over {j : shape.Node} (edge : shape.Edge i j) :
    (branch prior ready edge).thenMap (earlier prior ready edge).over =
      (matchingArity prior ready).thenMap (arityMap shape arities edge) :=
  Map.equal_of_apply_eq fun point => congrFun point.property ⟨j, edge⟩

private theorem branch_comp {j k : shape.Node} (edge : shape.Edge i j) (next : shape.Edge j k) :
    (branch prior ready edge).thenMap
      (prior.move next (reached ready edge) (reached ready (shape.compose edge next))) =
      branch prior ready (shape.compose edge next) :=
  Map.equal_of_apply_eq fun point => point.val.2.property edge next

/-- The original name's carrier has a strictly compatible cone into
    the earlier replacements. -/
def originalCone : Map (source shape original i) (relativeMatching prior ready) where
  apply point :=
    ⟨((originalOver shape original arities base i).apply point,
      ⟨fun edge => (earlier prior ready edge).unit.apply ((originalMap shape original edge).apply point), fun edge next => by
        have natural := congrArg (fun map => map.apply ((originalMap shape original edge).apply point))
          (prior.natural next (reached ready edge) (reached ready (shape.compose edge next)))
        exact natural.trans (congrArg (earlier prior ready (shape.compose edge next)).unit.apply
          ((original.compose (shape.arrow edge) (shape.arrow next) point).trans
            (congrArg (fun arrow => (original.arrow arrow).apply point) (shape.arrow_compose edge next).symm)))⟩),
      funext fun slot =>
        (congrArg (fun map => map.apply ((originalMap shape original slot.2).apply point))
          (earlier prior ready slot.2).index).trans (base.commutes (shape.arrow slot.2) point).symm⟩
  natural point sub := Subtype.ext (Prod.ext ((originalOver shape original arities base i).natural point sub)
    (Subtype.ext (funext fun _ => funext fun edge =>
      (((originalMap shape original edge).thenMap (earlier prior ready edge).unit).natural point sub))))

end Matching

/-- Factorization of one prescribed relative matching request. -/
structure Factorization {A B : Context.{u}} (request : Map A B) where
  total : Context.{u}
  insert : Map A total
  project : Map total B
  triangle : insert.thenMap project = request
  leftLifting : Lifts insert
  kan : Kan Cofibrations.original project

abbrev Factorizer := ∀ {A B : Context.{u}} (request : Map A B), Factorization request

section Extension

variable (factor : Factorizer) {rank : Nat} (prior : Prefix shape original arities base rank)

private abbrev prepared {i : shape.Node} (ready : shape.rank i ≤ rank) :=
  factor (originalCone prior ready)

private def inserted {i : shape.Node} (ready : shape.rank i ≤ rank) : Entry shape original arities base i where
  total := (prepared factor prior ready).total
  over := (prepared factor prior ready).project.thenMap (matchingArity prior ready)
  unit := (prepared factor prior ready).insert
  index := congrArg (fun move => move.thenMap (matchingArity prior ready)) (prepared factor prior ready).triangle

private def nextEntry (i : shape.Node) (now : shape.rank i < rank+1) : Entry shape original arities base i :=
  if before : shape.rank i < rank then prior.entry i before else inserted factor prior (Nat.lt_succ_iff.mp now)

private theorem entry_old (i : shape.Node) (before : shape.rank i < rank) (now : shape.rank i < rank+1) :
    nextEntry factor prior i now = prior.entry i before := dite_eq_left before

private theorem entry_new (i : shape.Node) (before : ¬ shape.rank i < rank) (now : shape.rank i < rank+1) :
    nextEntry factor prior i now = inserted factor prior (Nat.lt_succ_iff.mp now) := dite_eq_right before

private structure Leg {i j : shape.Node} (edge : shape.Edge i j) (first : Entry shape original arities base i)
    (next : Entry shape original arities base j) where
  value : Map first.total next.total
  over : value.thenMap next.over = first.over.thenMap (arityMap shape arities edge)
  natural : first.unit.thenMap value = (originalMap shape original edge).thenMap next.unit

private def Leg.retag {i j : shape.Node} {edge : shape.Edge i j}
    {L L' : Entry shape original arities base i} {R R' : Entry shape original arities base j}
    (first : L = L') (next : R = R') (leg : Leg edge L R) : Leg edge L' R' := by
  cases first
  cases next
  exact leg

private theorem Leg.retag_value {i j : shape.Node} {edge : shape.Edge i j}
    {L L' : Entry shape original arities base i} {R R' : Entry shape original arities base j}
    (first : L = L') (next : R = R') (leg : Leg edge L R) :
    HEq (leg.retag first next).value leg.value := by
  cases first
  cases next
  rfl

private theorem Leg.retag_comp {i j k : shape.Node} {first : shape.Edge i j} {next : shape.Edge j k}
    {L L' : Entry shape original arities base i} {M M' : Entry shape original arities base j}
    {R R' : Entry shape original arities base k} (eqL : L = L') (eqM : M = M') (eqR : R = R')
    (f : Leg first L M) (g : Leg next M R) (fg : Leg (shape.compose first next) L R)
    (exactComp : f.value.thenMap g.value = fg.value) :
    (f.retag eqL eqM).value.thenMap (g.retag eqM eqR).value = (fg.retag eqL eqR).value := by
  cases eqL
  cases eqM
  cases eqR
  exact exactComp

private def oldLeg {i j : shape.Node} (edge : shape.Edge i j) (atI : shape.rank i < rank) (atJ : shape.rank j < rank) :
    Leg edge (prior.entry i atI) (prior.entry j atJ) :=
  ⟨prior.move edge atI atJ, prior.over edge atI atJ, prior.natural edge atI atJ⟩

private def newLeg {i j : shape.Node} (edge : shape.Edge i j) (ready : shape.rank i ≤ rank) :
    Leg edge (inserted factor prior ready) (earlier prior ready edge) where
  value := (prepared factor prior ready).project.thenMap (branch prior ready edge)
  over := congrArg (prepared factor prior ready).project.thenMap (branch_over prior ready edge)
  natural := congrArg (fun move => move.thenMap (branch prior ready edge)) (prepared factor prior ready).triangle

private def nextLeg {i j : shape.Node} (edge : shape.Edge i j) (atI : shape.rank i < rank+1) (atJ : shape.rank j < rank+1) :
    Leg edge (nextEntry factor prior i atI) (nextEntry factor prior j atJ) :=
  let ready := Nat.lt_succ_iff.mp atI
  let lower := reached ready edge
  if before : shape.rank i < rank then
    (oldLeg prior edge before lower).retag (entry_old factor prior i before atI).symm
      (entry_old factor prior j lower atJ).symm
  else
    (newLeg factor prior edge ready).retag (entry_new factor prior i before atI).symm
      (entry_old factor prior j lower atJ).symm

private theorem next_old {i j : shape.Node} (edge : shape.Edge i j)
    (atI : shape.rank i < rank+1) (atJ : shape.rank j < rank+1) (before : shape.rank i < rank) :
    nextLeg factor prior edge atI atJ =
      (oldLeg prior edge before (Nat.lt_trans (shape.descends edge) before)).retag
        (entry_old factor prior i before atI).symm
        (entry_old factor prior j (Nat.lt_trans (shape.descends edge) before) atJ).symm := by
  unfold nextLeg
  exact dite_eq_left before

private theorem next_new {i j : shape.Node} (edge : shape.Edge i j)
    (atI : shape.rank i < rank+1) (atJ : shape.rank j < rank+1) (before : ¬ shape.rank i < rank) :
    nextLeg factor prior edge atI atJ =
      (newLeg factor prior edge (Nat.lt_succ_iff.mp atI)).retag (entry_new factor prior i before atI).symm
        (entry_old factor prior j (reached (Nat.lt_succ_iff.mp atI) edge) atJ).symm := by
  unfold nextLeg
  exact dite_eq_right before

/-- Extend the simultaneous diagram by one rank using its actual
    relative matching presheaves. Every edge and triangle stays strict. -/
def extend : Prefix shape original arities base (rank+1) where
  entry := nextEntry factor prior
  move edge atI atJ := (nextLeg factor prior edge atI atJ).value
  over edge atI atJ := (nextLeg factor prior edge atI atJ).over
  natural edge atI atJ := (nextLeg factor prior edge atI atJ).natural
  comp {i j k} first next atI atJ atK := by
    let ready := Nat.lt_succ_iff.mp atI
    have lowerJ := reached ready first
    have lowerK := reached ready (shape.compose first next)
    rw [next_old factor prior next atJ atK lowerJ]
    by_cases old : shape.rank i < rank
    · rw [next_old factor prior first atI atJ old, next_old factor prior (shape.compose first next) atI atK old]
      exact Leg.retag_comp _ _ _ _ _ _ (prior.comp first next old lowerJ lowerK)
    · rw [next_new factor prior first atI atJ old, next_new factor prior (shape.compose first next) atI atK old]
      exact Leg.retag_comp _ _ _ _ _ _ (congrArg (prepared factor prior ready).project.thenMap
        (branch_comp prior ready first next))

theorem extends_entry (i : shape.Node) (before : shape.rank i < rank) (now : shape.rank i < rank+1) :
    (extend factor prior).entry i now = prior.entry i before :=
  entry_old factor prior i before now

theorem extends_move {i j : shape.Node} (edge : shape.Edge i j)
    (beforeI : shape.rank i < rank) (beforeJ : shape.rank j < rank)
    (nowI : shape.rank i < rank+1) (nowJ : shape.rank j < rank+1) :
    HEq ((extend factor prior).move edge nowI nowJ) (prior.move edge beforeI beforeJ) := by
  rw [show (extend factor prior).move edge nowI nowJ = (nextLeg factor prior edge nowI nowJ).value from rfl,
    next_old factor prior edge nowI nowJ beforeI]
  exact Leg.retag_value (entry_old factor prior i beforeI nowI).symm
    (entry_old factor prior j beforeJ nowJ).symm (oldLeg prior edge beforeI beforeJ)

theorem extension_lifts (previous : ∀ i here, Lifts (prior.entry i here).unit)
    (i : shape.Node) (here : shape.rank i < rank+1) : Lifts ((extend factor prior).entry i here).unit := by
  by_cases old : shape.rank i < rank
  · rw [extends_entry factor prior i old here]
    exact previous i old
  · have atNew : (extend factor prior).entry i here = inserted factor prior (Nat.lt_succ_iff.mp here) :=
      entry_new factor prior i old here
    rw [atNew]
    exact (prepared factor prior (Nat.lt_succ_iff.mp here)).leftLifting

end Extension

section Build

variable (factor : Factorizer)

/-- Build the synchronized replacement through the indicated rank,
    using a factorization over the relative matching context at each
    new vertex. -/
def build : (rank : Nat) → Prefix shape original arities base rank
  | 0 => empty shape original arities base
  | rank+1 => extend factor (build rank)

theorem keeps_entry {first next : Nat} (before : first ≤ next)
    (i : shape.Node) (present : shape.rank i < first) :
    (build (shape := shape) (base := base) factor next).entry i (Nat.lt_of_lt_of_le present before) =
      (build factor first).entry i present := by
  induction before with
  | refl => rfl
  | @step rank prev ih =>
    exact (extends_entry factor (build factor rank) i (Nat.lt_of_lt_of_le present prev) _).trans ih

theorem keeps_move {first next : Nat} (before : first ≤ next)
    {i j : shape.Node} (edge : shape.Edge i j) (presentI : shape.rank i < first) (presentJ : shape.rank j < first) :
    HEq ((build (shape := shape) (base := base) factor next).move edge (Nat.lt_of_lt_of_le presentI before)
      (Nat.lt_of_lt_of_le presentJ before)) ((build (base := base) factor first).move edge presentI presentJ) := by
  induction before with
  | refl => rfl
  | @step rank prev ih =>
    exact (extends_move factor (build factor rank) edge (Nat.lt_of_lt_of_le presentI prev)
      (Nat.lt_of_lt_of_le presentJ prev) _ _).trans ih

/-- Restrict an already constructed diagram along its original rank
    cutoff. The restriction keeps the exact displayed maps. -/
def truncate {first next : Nat} (before : first ≤ next) (current : Prefix shape original arities base next) :
    Prefix shape original arities base first where
  entry i p := current.entry i (Nat.lt_of_lt_of_le p before)
  move edge p q := current.move edge (Nat.lt_of_lt_of_le p before) (Nat.lt_of_lt_of_le q before)
  over edge p q := current.over edge (Nat.lt_of_lt_of_le p before) (Nat.lt_of_lt_of_le q before)
  natural edge p q := current.natural edge (Nat.lt_of_lt_of_le p before) (Nat.lt_of_lt_of_le q before)
  comp one two p q r := current.comp one two (Nat.lt_of_lt_of_le p before) (Nat.lt_of_lt_of_le q before)
    (Nat.lt_of_lt_of_le r before)

private theorem Prefix.ext {n : Nat} {L R : Prefix shape original arities base n}
    (model : L.entry = R.entry)
    (moves : ∀ {i j : shape.Node} (arrow : shape.Edge i j) (p : shape.rank i < n) (q : shape.rank j < n),
      HEq (L.move arrow p q) (R.move arrow p q)) : L = R := by
  cases L with
  | mk left leftMove leftOver leftNat leftComp =>
    cases R with
    | mk right rightMove rightOver rightNat rightComp =>
      cases model
      have same : @leftMove = @rightMove := by
        funext i j arrow p q
        exact eq_of_heq (moves arrow p q)
      cases same
      rfl

theorem build_truncate {first next : Nat} (before : first ≤ next) :
    truncate before (build (shape := shape) (base := base) factor next) = build factor first :=
  Prefix.ext (funext fun i => funext fun p => keeps_entry factor before i p)
    (fun edge p q => keeps_move factor before edge p q)

theorem truncateMatching {first next : Nat} (before : first ≤ next) (current : Prefix shape original arities base next)
    {i : shape.Node} (ready : shape.rank i ≤ first) :
    relativeMatching (truncate before current) ready = relativeMatching current (Nat.le_trans ready before) := rfl

private abbrev earlierRanks (i : shape.Node) := build (shape := shape) (base := base) factor (shape.rank i)

abbrev request (i : shape.Node) :=
  originalCone (earlierRanks (shape := shape) (base := base) factor i) (Nat.le_refl (shape.rank i))

abbrev entry (i : shape.Node) :=
  (build (shape := shape) (base := base) factor (shape.rank i+1)).entry i (Nat.lt_succ_self _)

theorem entry_reads (i : shape.Node) :
    entry (shape := shape) (base := base) factor i =
      inserted factor (earlierRanks factor i) (Nat.le_refl (shape.rank i)) :=
  entry_new factor (earlierRanks factor i) i (Nat.lt_irrefl _) (Nat.lt_succ_self _)

private abbrev MatchingAt (i : shape.Node) :=
  relativeMatching (earlierRanks (shape := shape) (base := base) factor i) (Nat.le_refl (shape.rank i))

private abbrev initialEntry (i : shape.Node) :=
  inserted factor (earlierRanks (shape := shape) (base := base) factor i) (Nat.le_refl (shape.rank i))

private def transportProject {i : shape.Node} {X : Entry shape original arities base i}
    (same : initialEntry factor i = X) : Map X.total (MatchingAt (base := base) factor i) :=
  cast (congrArg (fun node => Map (Entry.total node) (MatchingAt (base := base) factor i)) same)
    (factor (request (base := base) factor i)).project

/-- The relative matching projection at the actual newly installed
    carrier. Later ranks retain this same carrier and its old maps. -/
def matchingProjection (i : shape.Node) :
    Map (entry (shape := shape) (base := base) factor i).total (MatchingAt (base := base) factor i) :=
  transportProject factor (entry_reads (base := base) factor i).symm

theorem matchingProjection_over (i : shape.Node) :
    (entry (shape := shape) (base := base) factor i).unit.thenMap (matchingProjection factor i) = request factor i := by
  have remembers {X : Entry shape original arities base i} (same : initialEntry factor i = X) :
      X.unit.thenMap (transportProject factor same) = request (base := base) factor i := by
    cases same
    exact (factor (request factor i)).triangle
  exact remembers (entry_reads (base := base) factor i).symm

def matchingKan (i : shape.Node) : Kan Cofibrations.original (matchingProjection (shape := shape) (base := base) factor i) := by
  have transport {X : Entry shape original arities base i} (same : initialEntry factor i = X) :
      Kan Cofibrations.original (transportProject factor same) := by
    cases same
    exact (factor (request factor i)).kan
  exact transport (entry_reads (base := base) factor i).symm

theorem entry_lifts (i : shape.Node) : Lifts (entry (shape := shape) (base := base) factor i).unit := by
  rw [entry_reads]
  exact (factor (request factor i)).leftLifting

theorem build_lifts (rank : Nat) (i : shape.Node) (present : shape.rank i < rank) :
    Lifts ((build (shape := shape) (base := base) factor rank).entry i present).unit := by
  have enough : shape.rank i + 1 ≤ rank := present
  rw [keeps_entry (base := base) factor enough i (Nat.lt_succ_self _)]
  exact @entry_lifts J shape original arities base factor i

private theorem branch_retag {i j : shape.Node} (edge : shape.Edge i j)
    {X : Entry shape original arities base i} (same : initialEntry (base := base) factor i = X) :
    HEq ((transportProject factor same).thenMap (branch (earlierRanks (base := base) factor i) (Nat.le_refl _) edge))
      (newLeg factor (earlierRanks (base := base) factor i) edge (Nat.le_refl _)).value := by
  cases same
  rfl

/-- The projection to an actual predecessor is exactly the edge of
    the assembled diagram, under its retained carrier identification. -/
theorem matchingProjection_branch {i j : shape.Node} (edge : shape.Edge i j) :
    HEq ((matchingProjection (base := base) factor i).thenMap
      (branch (earlierRanks (base := base) factor i) (Nat.le_refl _) edge))
      ((build (base := base) factor (shape.rank i+1)).move edge (Nat.lt_succ_self _)
        (Nat.lt_trans (shape.descends edge) (Nat.lt_succ_self _))) := by
  refine (branch_retag factor edge (entry_reads (base := base) factor i).symm).trans ?_
  let prior := earlierRanks (base := base) factor i
  have presentJ : shape.rank j < shape.rank i + 1 := Nat.lt_trans (shape.descends edge) (Nat.lt_succ_self _)
  have native := next_new factor prior edge (Nat.lt_succ_self (shape.rank i)) presentJ (Nat.lt_irrefl _)
  change HEq (newLeg factor prior edge (Nat.le_refl _)).value (nextLeg factor prior edge (Nat.lt_succ_self _) presentJ).value
  rw [native]
  exact (Leg.retag_value (entry_new factor prior i (Nat.lt_irrefl _) (Nat.lt_succ_self _)).symm
    (entry_old factor prior j (reached (Nat.le_refl _) edge) presentJ).symm
    (newLeg factor prior edge (Nat.le_refl _))).symm

end Build

/-- Use the actual free relative box completion at every request. -/
def freeRelative : Factorizer := fun {A B} request =>
  let seed : Object B := ⟨A, request⟩
  { total := (free seed).carrier.total
    insert := (seedUnit seed).val
    project := (free seed).carrier.project
    triangle := (seedUnit seed).property
    leftLifting := SignatureNativeKanLeftLifting.completion seed
    kan := chosenKan seed }

section Smallness

open SignatureNativeRelativeKanSmallness (Presentation)

private theorem smallProducts {I : Type (u+1)} {T : I → Type (u+1)}
    (smallIndex : SmallAt.{u} I) (smallValues : ∀ i, SmallAt.{u} (T i)) :
    SmallAt.{u} (∀ i, T i) := by
  obtain ⟨index⟩ := smallIndex
  let values (k : index.names) : Presentation.{u,u+1} (T (index.read k)) :=
    Classical.choice (smallValues (index.read k))
  have smallNamed : SmallAt.{u} (∀ k : index.names, T (index.read k)) := by
    refine ⟨⟨∀ k, (values k).names, fun pair k => (values k).read (pair k), ?_⟩⟩
    intro members
    refine ⟨fun k => (values k).name (members k), funext fun k => (values k).reads_name (members k)⟩
  apply SmallAt.of_injective (fun (members : ∀ i, T i) k => members (index.read k)) _ smallNamed
  intro first next equal
  funext i
  obtain ⟨k, rfl⟩ := index.covers i
  exact congrFun equal k

variable {rank : Nat} (prior : Prefix shape original arities base rank)
  (smaller : ∀ i (present : shape.rank i < rank), Small.{u} (prior.entry i present).total)
  {i : shape.Node} (ready : shape.rank i ≤ rank)
  (branchesSmall : SmallAt.{u} (Slots (shape := shape) i))

include smaller branchesSmall in
theorem matching_small : Small.{u} (matching prior ready) := by
  intro d
  have smallValues := smallProducts (T := fun (slot : Slots (shape := shape) i) =>
    (earlier prior ready slot.2).total.At d) branchesSmall
    (fun slot => smaller slot.1 (reached ready slot.2) d)
  apply SmallAt.of_injective (fun (point : (matching prior ready).At d)
    (slot : Slots (shape := shape) i) => point.val slot.2) _ smallValues
  intro first next equal
  exact Subtype.ext (funext fun j => funext fun edge => congrFun equal ⟨j, edge⟩)

include smaller branchesSmall in
theorem relativeMatching_small (smallBase : Small.{u} (arity shape arities i)) : Small.{u} (relativeMatching prior ready) :=
  fun d => SmallAt.of_injective Subtype.val (fun _ _ same => Subtype.ext same)
    (SmallAt.product (smallBase d) (matching_small prior smaller ready branchesSmall d))

omit smaller branchesSmall in
theorem extension_small (smallSource : ∀ i, Small.{u} (source shape original i))
    (smallBase : ∀ i, Small.{u} (arity shape arities i)) (smallSlots : ∀ i, SmallAt.{u} (Slots (shape := shape) i))
    (previous : ∀ j here, Small.{u} (prior.entry j here).total)
    (j : shape.Node) (here : shape.rank j < rank+1) : Small.{u} ((extend freeRelative prior).entry j here).total := by
  by_cases old : shape.rank j < rank
  · rw [extends_entry freeRelative prior j old here]
    exact previous j old
  · have reached := Nat.lt_succ_iff.mp here
    have atNew : (extend freeRelative prior).entry j here = inserted freeRelative prior reached :=
      entry_new freeRelative prior j old here
    rw [atNew]
    exact completed_small ⟨source shape original j, originalCone prior reached⟩
      (relativeMatching_small prior previous reached (smallSlots j) (smallBase j)) (smallSource j)

theorem build_small (smallSource : ∀ i, Small.{u} (source shape original i))
    (smallBase : ∀ i, Small.{u} (arity shape arities i)) (smallSlots : ∀ i, SmallAt.{u} (Slots (shape := shape) i)) :
    ∀ rank i (present : shape.rank i < rank),
      Small.{u} ((build (shape := shape) (base := base) freeRelative rank).entry i present).total := by
  intro rank
  induction rank with
  | zero =>
    intro i present
    exact (Nat.not_lt_zero _ present).elim
  | succ rank earlier => exact extension_small (build (base := base) freeRelative rank) smallSource smallBase smallSlots earlier

variable (smallSource : ∀ i, Small.{u} (source shape original i))
  (smallBase : ∀ i, Small.{u} (arity shape arities i)) (smallSlots : ∀ i, SmallAt.{u} (Slots (shape := shape) i))

private abbrev nativeSeed (i : shape.Node) : Object (MatchingAt (shape := shape) (base := base) freeRelative i) :=
  ⟨source shape original i, request (base := base) freeRelative i⟩

include smallSource smallBase smallSlots in
private theorem nativeTargetSmall (i : shape.Node) : Small.{u} (MatchingAt (shape := shape) (base := base) freeRelative i) :=
  relativeMatching_small (earlierRanks (base := base) freeRelative i)
    (build_small (base := base) smallSource smallBase smallSlots (shape.rank i)) (Nat.le_refl _)
    (smallSlots i) (smallBase i)

/-- The actual relative Kan completion has a lower-universe chart at
    each vertex whose original carrier, arity and outgoing slots are small. -/
def nativeAt (i : shape.Node) : Fibrant.{u+1,u} (MatchingAt (shape := shape) (base := base) freeRelative i) :=
  SignatureNativeRelativeKanSmallness.nativeModel (nativeSeed (base := base) i)
    (nativeTargetSmall (base := base) smallSource smallBase smallSlots i) (smallSource i)

private def retagIso {A B C : Context.{u}} (same : B = C) (chart : Iso A B) : Iso A C := same ▸ chart

def nativeAt_chart (i : shape.Node) :
    Iso (nativeAt (base := base) smallSource smallBase smallSlots i).family.total
      (entry (shape := shape) (base := base) freeRelative i).total :=
  retagIso (congrArg Entry.total (entry_reads (base := base) freeRelative i).symm)
    (SignatureNativeRelativeKanSmallness.nativeChart (nativeSeed (base := base) i)
      (nativeTargetSmall (base := base) smallSource smallBase smallSlots i) (smallSource i))

variable {test : SignatureNativePrefixTestArities.Tests.{u}}
  (clock : SignatureNativePrefixSliceTestHomotopies.Laws test)

include clock in
theorem entry_weak (laws : SignatureNativePrefixRecursiveCellTower.Directed.WeakLaws (fun {_ _} map => test.weak map))
    (i : shape.Node) : test.weak (entry (shape := shape) (base := base) freeRelative i).unit := by
  rw [entry_reads]
  exact SignatureNativeRelativeKanCompletion.seedUnit_weak clock laws (nativeSeed (base := base) i)

end Smallness

section ArityKan

open BrownOutgoingMatchingKan (Assoc Factor)

variable {rank : Nat} (prior : Prefix shape original arities base rank)

private abbrev Residents := {i : shape.Node // shape.rank i < rank}

private abbrev here (i : Residents (shape := shape) (rank := rank)) := prior.entry i.val i.property

private structure Square (i j : Residents (shape := shape) (rank := rank)) where
  total : Map (here prior i).total (here prior j).total
  base : Map (arity shape arities i.val) (arity shape arities j.val)
  reads : total.thenMap (here prior j).over = (here prior i).over.thenMap base

private theorem Square.ext {i j : Residents (shape := shape) (rank := rank)}
    {f g : Square prior i j} (total : f.total = g.total) (base : f.base = g.base) : f = g := by
  cases f
  cases g
  cases total
  cases base
  rfl

private def squareCategory : SortCategory.{u+1,u+1} where
  Obj := Residents (shape := shape) (rank := rank)
  Hom := Square prior
  id _ := ⟨Map.identityMap _, Map.identityMap _, rfl⟩
  thenDo first next := ⟨first.total.thenMap next.total, first.base.thenMap next.base,
    (congrArg first.total.thenMap next.reads).trans (congrArg (fun map => map.thenMap next.base) first.reads)⟩
  id_then _ := Square.ext prior rfl rfl
  then_id _ := Square.ext prior rfl rfl
  assoc _ _ _ := Square.ext prior rfl rfl

private def totals : Diagram.{u+1,u+1,u+1} (squareCategory prior) where
  carrier i := (here prior i).total
  arrow square := square.total
  identity _ := rfl
  compose _ _ _ := rfl

private def spaces : Diagram.{u+1,u+1,u+1} (squareCategory prior) where
  carrier i := arity shape arities i.val
  arrow square := square.base
  identity _ := rfl
  compose _ _ _ := rfl

private def projections : DiagramMap (totals prior) (spaces prior) where
  component i := (here prior i).over
  commutes edge point := (congrArg (fun map => map.apply point) edge.reads).symm

variable (assoc : Assoc shape) {i : shape.Node} (ready : shape.rank i ≤ rank)

private def predecessors : BrownDiagramMatching.Shape (squareCategory prior) where
  Node := Slots (shape := shape) i
  sort slot := ⟨slot.1, reached ready slot.2⟩
  rank slot := shape.rank slot.1
  Edge := Factor shape i
  arrow {a b} factor := ⟨prior.move factor.edge (reached ready a.2) (reached ready b.2),
    arityMap shape arities factor.edge, prior.over factor.edge _ _⟩
  compose first next :=
    ⟨shape.compose first.edge next.edge, (assoc _ _ _).symm.trans
      ((congrArg (fun move => shape.compose move next.edge) first.triangle).trans next.triangle)⟩
  arrow_compose {a b c} first next := Square.ext prior
    (prior.comp first.edge next.edge (reached ready a.2) (reached ready b.2) (reached ready c.2)).symm
    (Map.equal_of_apply_eq fun point =>
      (congrArg (fun move => (arities.arrow move).apply point) (shape.arrow_compose first.edge next.edge)).trans
        ((arities.compose (shape.arrow first.edge) (shape.arrow next.edge) point).symm))
  descends factor := shape.descends factor.edge

private abbrev beforeTotals := BrownDiagramMatching.limit (predecessors prior assoc ready) (totals prior)
private abbrev beforeSpaces := BrownDiagramMatching.limit (predecessors prior assoc ready) (spaces prior)

private def sourceCone : Map (arity shape arities i) (beforeSpaces prior assoc ready) where
  apply point := ⟨fun slot => (arityMap shape arities slot.2).apply point, fun {a _b} factor =>
    (arities.compose (shape.arrow a.2) (shape.arrow factor.edge) point).trans
      (congrArg (fun move => (arities.arrow move).apply point)
        ((shape.arrow_compose a.2 factor.edge).symm.trans (congrArg (fun move => shape.arrow move) factor.triangle)))⟩
  natural point sub := Subtype.ext (funext fun slot => (arityMap shape arities slot.2).natural point sub)

private abbrev coneMap := BrownDiagramMatching.limitMap (predecessors prior assoc ready) (projections prior)
private abbrev relativeLimit := (coneMap prior assoc ready).pullback (sourceCone prior assoc ready)

private def relativeForward : Map (relativeMatching prior ready) (relativeLimit prior assoc ready) where
  apply {d} point := ⟨(point.val.1, ⟨fun slot => point.val.2.val slot.2, fun {a b} factor =>
    (point.val.2.property a.2 factor.edge).trans (by
      rcases b with ⟨j, named⟩
      exact congrArg (fun move : shape.Edge i j =>
        (show (prior.entry j (reached ready named)).total.At d from point.val.2.val move)) factor.triangle)⟩),
    Subtype.ext point.property⟩
  natural _ _ := Subtype.ext (Prod.ext rfl (Subtype.ext rfl))

private def relativeBackward : Map (relativeLimit prior assoc ready) (relativeMatching prior ready) where
  apply point := ⟨(point.val.1, ⟨fun {j} edge => point.val.2.val ⟨j, edge⟩, fun {j k} first next =>
    point.val.2.property (a := ⟨j, first⟩) (b := ⟨k, shape.compose first next⟩) ⟨next, rfl⟩⟩),
    congrArg Subtype.val point.property⟩
  natural _ _ := Subtype.ext (Prod.ext rfl (Subtype.ext rfl))

private def relativeChart : Iso (relativeMatching prior ready) (relativeLimit prior assoc ready) where
  forward := relativeForward prior assoc ready
  backward := relativeBackward prior assoc ready
  backward_forward _ := Subtype.ext (Prod.ext rfl (Subtype.ext (funext fun _ => funext fun _ => rfl)))
  forward_backward _ := Subtype.ext (Prod.ext rfl (Subtype.ext (funext fun ⟨_, _⟩ => rfl)))

/-- Relative matching data on the actual predecessor diagram supply
    chosen Kan operations over the retained source arity. -/
def matchingArityKan (operations : ∀ slot : Slots (shape := shape) i,
    Kan Cofibrations.original (BrownDiagramMatching.relativeMatching (predecessors prior assoc ready)
      (projections prior) slot)) : Kan Cofibrations.original (matchingArity prior ready) :=
  (relativeChart prior assoc ready).readKan (matchingArity prior ready)
    (pullbackKan (coneMap prior assoc ready) (sourceCone prior assoc ready)
      (BrownRelativeLimitKan.limitKan (projections prior) (predecessors prior assoc ready) operations))

private abbrev boundAt (j : shape.Node) (arrived : shape.rank j < rank) := Nat.le_of_lt arrived

/-- The actual matching map at a present node, with all its strict
    outgoing arrows and its original arity in the codomain. -/
def actualMatching (j : shape.Node) (arrived : shape.rank j < rank) :
    Map (prior.entry j arrived).total (relativeMatching prior (boundAt j arrived)) where
  apply point := ⟨((prior.entry j arrived).over.apply point,
    ⟨fun edge => (prior.move edge arrived (reached (boundAt j arrived) edge)).apply point,
      fun {_b c} first next =>
        congrArg (fun move : Map (prior.entry j arrived).total
          (prior.entry c (reached (boundAt j arrived) (shape.compose first next))).total => move.apply point)
          (prior.comp first next arrived (reached (boundAt j arrived) first)
            (reached (boundAt j arrived) (shape.compose first next)))⟩),
    funext fun slot => congrArg (fun move => move.apply point) (prior.over slot.2 _ _)⟩
  natural point sub := Subtype.ext (Prod.ext ((prior.entry j arrived).over.natural point sub)
    (Subtype.ext (funext fun _ => funext fun edge => (prior.move edge arrived
      (reached (boundAt j arrived) edge)).natural point sub)))

private abbrev nodeReady (slot : Slots (shape := shape) i) := boundAt slot.1 (reached ready slot.2)

private abbrev FactorAt (slot : Slots (shape := shape) i) {j : shape.Node} (edge : shape.Edge slot.1 j) :
    Factor shape i slot ⟨j, shape.compose slot.2 edge⟩ :=
  ⟨edge, rfl⟩

private abbrev previousMatch (slot : Slots (shape := shape) i) :=
  BrownDiagramMatching.matching (predecessors prior assoc ready) (totals prior) slot

private theorem atFactor {slot lower : Slots (shape := shape) i} (edge : Factor shape i slot lower)
    {d : Nat} (values : (previousMatch prior assoc ready slot).At d) :
    values.val edge = values.val (FactorAt slot edge.edge) := by
  rcases lower with ⟨j, named⟩
  rcases edge with ⟨move, same⟩
  change shape.Edge slot.1 j at move
  change shape.compose slot.2 move = named at same
  subst named
  rfl

private def readPrevious (slot : Slots (shape := shape) i) :
    Map (previousMatch prior assoc ready slot) (matching prior (nodeReady ready slot)) where
  apply values := ⟨fun edge => values.val (FactorAt slot edge), fun {j k} first next => by
    let mid : Slots (shape := shape) i := ⟨j, shape.compose slot.2 first⟩
    let into : Factor shape i slot mid := FactorAt slot first
    let onward := @FactorAt J shape i mid k next
    exact (values.property into onward).trans
      (atFactor prior assoc ready ((predecessors prior assoc ready).compose into onward) values)⟩
  natural _ _ := Subtype.ext rfl

private def packPrevious (slot : Slots (shape := shape) i) :
    Map (matching prior (nodeReady ready slot)) (previousMatch prior assoc ready slot) where
  apply values := ⟨fun edge => values.val edge.edge, fun first next => values.property first.edge next.edge⟩
  natural _ _ := Subtype.ext rfl

private abbrev slotTarget (slot : Slots (shape := shape) i) :=
  (BrownDiagramMatching.matchingMap (predecessors prior assoc ready) (projections prior) slot).pullback
    (BrownDiagramMatching.matchingCone (predecessors prior assoc ready) (spaces prior) slot)

private def readSlot (slot : Slots (shape := shape) i) :
    Map (slotTarget prior assoc ready slot) (relativeMatching prior (nodeReady ready slot)) where
  apply point := ⟨(point.val.1, (readPrevious prior assoc ready slot).apply point.val.2),
    funext fun item => congrArg (fun values => values.val (FactorAt slot item.2)) point.property⟩
  natural _ _ := Subtype.ext rfl

private def packSlot (slot : Slots (shape := shape) i) :
    Map (relativeMatching prior (nodeReady ready slot)) (slotTarget prior assoc ready slot) where
  apply point := ⟨(point.val.1, (packPrevious prior assoc ready slot).apply point.val.2),
    Subtype.ext (funext fun j => funext fun edge => congrFun point.property ⟨j.1, edge.edge⟩)⟩
  natural _ _ := Subtype.ext rfl

private theorem packedSlot (slot : Slots (shape := shape) i) {d : Nat}
    (point : (slotTarget prior assoc ready slot).At d) :
    (packSlot prior assoc ready slot).apply ((readSlot prior assoc ready slot).apply point) = point :=
  Subtype.ext (Prod.ext rfl (Subtype.ext (funext fun _ => funext fun edge =>
    (atFactor prior assoc ready edge point.val.2).symm)))

private theorem readSlot_correct (slot : Slots (shape := shape) i) {d : Nat}
    (value : (prior.entry slot.1 (reached ready slot.2)).total.At d) :
    (readSlot prior assoc ready slot).apply
      ((BrownDiagramMatching.relativeMatching (predecessors prior assoc ready) (projections prior) slot).apply value) =
    (actualMatching prior slot.1 (reached ready slot.2)).apply value :=
  Subtype.ext (Prod.ext rfl (Subtype.ext (funext fun _ => funext fun _ => rfl)))

private def matchingChartFamily (slot : Slots (shape := shape) i) : FamilyMap
    (BrownDiagramMatching.relativeMatching (predecessors prior assoc ready) (projections prior) slot)
    (actualMatching prior slot.1 (reached ready slot.2)) (readSlot prior assoc ready slot) where
  value := Map.identityMap _
  over value := (readSlot_correct prior assoc ready slot value).symm

private def matchingChartLift (slot : Slots (shape := shape) i) :
    (matchingChartFamily prior assoc ready slot).Lift where
  lift _ value _ := value
  lift_parameter parameter value named :=
    (packedSlot prior assoc ready slot _).symm.trans
      ((congrArg (packSlot prior assoc ready slot).apply ((readSlot_correct prior assoc ready slot value).trans named)).trans
        (packedSlot prior assoc ready slot parameter))
  lift_value _ _ _ := rfl
  ext _ same := same

/-- The full relative matching context is a Kan family over the
    original arity when every actual predecessor has relative Kan
    composition. All factorization triangles contribute to the limit. -/
def matchingArityOfPredecessors (operations : ∀ j (arrived : shape.rank j < rank),
    Kan Cofibrations.original (actualMatching prior j arrived)) : Kan Cofibrations.original (matchingArity prior ready) :=
  matchingArityKan prior assoc ready fun slot => (matchingChartLift prior assoc ready slot).liftKan
    (operations slot.1 (reached ready slot.2))

section MatchingBoundary

open BrownDiagramMatching (boundaryLimit boundaryMap boundaryRestrict relativeLimitMap relativeLimitTarget)
open BrownDenominators (UniformFillers)

variable (cut : Nat)

abbrev predecessorShape := predecessors prior assoc ready
abbrev predecessorValues := totals prior
abbrev predecessorProfiles := spaces prior
abbrev predecessorMap := projections prior
abbrev predecessorCone := sourceCone prior assoc ready

/-- The original source profile with the compatible completed values of
    all its outgoing boundary slots. The nonboundary slots are omitted. -/
abbrev boundaryTarget :=
  (boundaryMap (predecessors prior assoc ready) (projections prior) cut).pullback
    ((sourceCone prior assoc ready).thenMap (boundaryRestrict (predecessors prior assoc ready) (spaces prior) cut))

private abbrev globalBoundary := relativeLimitTarget (predecessors prior assoc ready) (projections prior) cut
private abbrev globalProject := relativeLimitMap (predecessors prior assoc ready) (projections prior) cut

private def intoGlobalBoundary : Map (boundaryTarget prior assoc ready cut) (globalBoundary prior assoc ready cut) where
  apply point := ⟨((sourceCone prior assoc ready).apply point.val.1, point.val.2), point.property⟩
  natural point sub := Subtype.ext (Prod.ext ((sourceCone prior assoc ready).natural point.val.1 sub) rfl)

private def readLimitBoundary : Map (relativeLimit prior assoc ready) (boundaryTarget prior assoc ready cut) where
  apply point := ⟨(point.val.1, (boundaryRestrict (predecessors prior assoc ready) (totals prior) cut).apply point.val.2),
    congrArg (boundaryRestrict (predecessors prior assoc ready) (spaces prior) cut).apply point.property⟩
  natural _ _ := rfl

/-- Restrict the actual matching cube to the prescribed boundary. -/
def boundaryProjection : Map (relativeMatching prior ready) (boundaryTarget prior assoc ready cut) :=
  (relativeForward prior assoc ready).thenMap (readLimitBoundary prior assoc ready cut)

private def boundaryFamily : FamilyMap (readLimitBoundary prior assoc ready cut)
    (globalProject prior assoc ready cut) (intoGlobalBoundary prior assoc ready cut) where
  value := (coneMap prior assoc ready).pullbackForget (sourceCone prior assoc ready)
  over point := Subtype.ext (Prod.ext point.property rfl)

private def boundaryLift : (boundaryFamily prior assoc ready cut).Lift where
  lift point total agrees := ⟨(point.val.1, total), congrArg (fun value => value.val.1) agrees⟩
  lift_parameter _ _ agrees := Subtype.ext (Prod.ext rfl (congrArg (fun value => value.val.2) agrees))
  lift_value _ _ _ := rfl
  ext same value := Subtype.ext (Prod.ext (congrArg (fun point => point.val.1) same) value)

/-- Actual relative matching Kan operations at the nonboundary
    predecessors suffice to fill the full matching context over this
    prescribed boundary. -/
def boundaryProjectionKan (extra : Nat) (bounded : ∀ slot : Slots (shape := shape) i, shape.rank slot.1 < cut+extra)
    (operations : ∀ j (arrived : shape.rank j < rank), cut ≤ shape.rank j →
      Kan Cofibrations.original (actualMatching prior j arrived)) :
    Kan Cofibrations.original (boundaryProjection prior assoc ready cut) :=
  (relativeChart prior assoc ready).readKan (boundaryProjection prior assoc ready cut) (by
    have kan := BrownRelativeLimitKan.relativeLimitKan (projections prior) (predecessors prior assoc ready) cut extra bounded
      (fun slot interior => (matchingChartLift prior assoc ready slot).liftKan (operations slot.1 (reached ready slot.2) interior))
    have exactProjection : (relativeChart prior assoc ready).over (boundaryProjection prior assoc ready cut) =
        readLimitBoundary prior assoc ready cut :=
      Map.equal_of_apply_eq fun point => congrArg (readLimitBoundary prior assoc ready cut).apply
        ((relativeChart prior assoc ready).forward_backward point)
    exact exactProjection.symm ▸ (boundaryLift prior assoc ready cut).liftKan kan)

section MissingBoundary

variable (absent : ∀ slot : Slots (shape := shape) i, ¬ shape.rank slot.1 < cut)

private abbrev onlyProfile : Map (boundaryTarget prior assoc ready cut) (arity shape arities i) :=
  (boundaryMap (predecessors prior assoc ready) (projections prior) cut).pullbackProjection
    ((sourceCone prior assoc ready).thenMap (boundaryRestrict (predecessors prior assoc ready) (spaces prior) cut))

private def emptyValues {d : Nat} : (boundaryLimit (predecessors prior assoc ready) (totals prior) cut).At d :=
  ⟨fun slot hit => False.elim (absent slot hit), fun {_ _} _ head _ => False.elim (absent _ head)⟩

private def insertProfile : Map (arity shape arities i) (boundaryTarget prior assoc ready cut) where
  apply point := ⟨(point, emptyValues prior assoc ready cut absent),
    Subtype.ext (funext fun slot => funext fun hit => False.elim (absent slot hit))⟩
  natural _ _ := Subtype.ext (Prod.ext rfl (Subtype.ext (funext fun slot => funext fun hit => False.elim (absent slot hit))))

private def profileUniform : UniformFillers (over := onlyProfile prior assoc ready cut) Cofibrations.original :=
  UniformFillers.retract (larger := Map.identityMap (arity shape arities i))
    { intoDomain := onlyProfile prior assoc ready cut
      backDomain := insertProfile prior assoc ready cut absent
      intoBase := Map.identityMap _
      backBase := Map.identityMap _
      intoSquare _ := rfl
      backSquare _ := rfl
      domainCancel _ := Subtype.ext (Prod.ext rfl (Subtype.ext (funext fun slot => funext fun hit => False.elim (absent slot hit))))
      baseCancel _ := rfl }
    (UniformFillers.identity (arity shape arities i) Cofibrations.original)

/-- With no reachable boundary there is no extra constraint on the
    prescribed original profile. Interior matching data give its Kan map. -/
def matchingArityKanWithoutBoundary (extra : Nat) (bounded : ∀ slot : Slots (shape := shape) i, shape.rank slot.1 < cut+extra)
    (operations : ∀ j (arrived : shape.rank j < rank), cut ≤ shape.rank j →
      Kan Cofibrations.original (actualMatching prior j arrived)) :
    Kan Cofibrations.original (matchingArity prior ready) :=
  DependentSum.composedKan (profileUniform prior assoc ready cut absent).kan
    (boundaryProjectionKan prior assoc ready cut extra bounded operations)

end MissingBoundary

end MatchingBoundary

section WholeShape

variable (bounded : ∀ i, shape.rank i < rank)

/-- Regard the whole raw replacement as a strict presheaf diagram.
    This chart is available independently of any chosen operations on
    the retained boundary or any small named reification. -/
def builtShape : BrownDiagramMatching.Shape (squareCategory prior) where
  Node := shape.Node
  sort i := ⟨i, bounded i⟩
  rank := shape.rank
  Edge := shape.Edge
  arrow edge := ⟨prior.move edge (bounded _) (bounded _), arityMap shape arities edge, prior.over edge _ _⟩
  compose := shape.compose
  arrow_compose first next := Square.ext prior
    (prior.comp first next (bounded _) (bounded _) (bounded _)).symm
    (Map.equal_of_apply_eq fun point =>
      (congrArg (fun move => (arities.arrow move).apply point) (shape.arrow_compose first next)).trans
        ((arities.compose (shape.arrow first) (shape.arrow next) point).symm))
  descends := shape.descends

abbrev builtTotals := totals prior
abbrev builtProfiles := spaces prior
abbrev builtProjection := projections prior

variable (a : shape.Node)

abbrev builtRelative := BrownDiagramMatching.relativeMatching (builtShape prior bounded) (builtProjection prior) a
abbrev literalRelative := actualMatching prior a (bounded a)

private abbrev standardTarget := (BrownDiagramMatching.matchingMap (builtShape prior bounded) (builtProjection prior) a).pullback
  (BrownDiagramMatching.matchingCone (builtShape prior bounded) (builtProfiles prior) a)

private abbrev literalTarget := relativeMatching prior (Nat.le_of_lt (bounded a))

private def builtChart : Iso (standardTarget prior bounded a) (literalTarget prior bounded a) where
  forward := ⟨fun point => ⟨(point.val.1, ⟨point.val.2.val, point.val.2.property⟩), funext fun slot =>
    congrArg (fun values => values.val slot.2) point.property⟩, fun _ _ => Subtype.ext (Prod.ext rfl (Subtype.ext rfl))⟩
  backward := ⟨fun point => ⟨(point.val.1, ⟨point.val.2.val, point.val.2.property⟩), Subtype.ext
    (funext fun j => funext fun edge => congrFun point.property ⟨j, edge⟩)⟩, fun _ _ => Subtype.ext (Prod.ext rfl (Subtype.ext rfl))⟩
  backward_forward _ := rfl
  forward_backward _ := rfl

private def matchingChart : FamilyMap (builtRelative prior bounded a) (literalRelative prior bounded a)
    (builtChart prior bounded a).forward :=
  ⟨Map.identityMap _, fun _ => rfl⟩

private def matchingLift : (matchingChart prior bounded a).Lift where
  lift _ value _ := value
  lift_parameter parameter value reads :=
    ((builtChart prior bounded a).backward_forward _).symm.trans
      ((congrArg (builtChart prior bounded a).backward.apply ((matchingChart prior bounded a).over value).symm).trans
        ((congrArg (builtChart prior bounded a).backward.apply reads).trans ((builtChart prior bounded a).backward_forward parameter)))
  lift_value _ _ _ := rfl
  ext _ eq := eq

/-- A raw relative matching Kan operation is the ordinary Reedy
    relative operation of the whole realized presheaf diagram. -/
def builtRelativeKan (kan : Kan Cofibrations.original (literalRelative prior bounded a)) :
    Kan Cofibrations.original (builtRelative prior bounded a) :=
  (matchingLift prior bounded a).liftKan kan

end WholeShape

/-- Each vertex of a relative Kan diagram is Kan over its own original
    arity. The operation is computed from the smaller matching contexts. -/
def entryKan (operations : ∀ j (arrived : shape.rank j < rank),
    Kan Cofibrations.original (actualMatching prior j arrived))
    (j : shape.Node) (arrived : shape.rank j < rank) : Kan Cofibrations.original (prior.entry j arrived).over := by
  have index : (actualMatching prior j arrived).thenMap (matchingArity prior (Nat.le_of_lt arrived)) =
      (prior.entry j arrived).over := Map.equal_of_apply_eq fun _ => rfl
  exact index ▸ DependentSum.composedKan (matchingArityOfPredecessors prior assoc (Nat.le_of_lt arrived) operations)
    (operations j arrived)

end ArityKan

section CompletedOperations

variable (factor : Factorizer) {rank : Nat} (prior : Prefix shape original arities base rank)
  {i : shape.Node} (arrived : shape.rank i < rank+1) (fresh : ¬ shape.rank i < rank)

private theorem extend_truncate :
    truncate (Nat.le_succ rank) (extend factor prior) = prior :=
  Prefix.ext (funext fun i => funext fun h => extends_entry factor prior i h (Nat.lt_succ_of_lt h))
    (fun first atI atJ => extends_move factor prior first atI atJ _ _)

private abbrev earlierRank := Nat.lt_succ_iff.mp arrived

private abbrev newEntryEq :=
  entry_new factor prior i fresh arrived

private theorem originalTargetEq :
    relativeMatching (extend factor prior) (Nat.le_of_lt arrived) = relativeMatching prior (earlierRank arrived) :=
  congrArg (fun (part : Prefix shape original arities base rank) =>
    relativeMatching part (earlierRank arrived)) (extend_truncate factor prior)

private def identification {A B : Context.{u}} (same : A = B) : Iso A B := by
  cases same
  exact ⟨Map.identityMap _, Map.identityMap _, fun _ => rfl, fun _ => rfl⟩

private abbrev oldSource :=
  identification (congrArg Entry.total (newEntryEq factor prior arrived fresh))
private abbrev oldTarget :=
  identification (originalTargetEq factor prior arrived)

private theorem identification_apply {A B : Context.{u}} {d : Nat} (same : A = B) (value : A.At d) :
    (identification same).forward.apply value = cast (congrArg (fun ctx => ctx.At d) same) value := by
  cases same
  rfl

private theorem target_arity {d : Nat} (point : (relativeMatching (extend factor prior) (Nat.le_of_lt arrived)).At d) :
    ((oldTarget factor prior arrived).forward.apply point).val.1 = point.val.1 := by
  rw [identification_apply]
  have fixed {P Q : Prefix shape original arities base rank} (same : P = Q)
      (point : (relativeMatching P (earlierRank arrived)).At d) :
      (cast (congrArg (fun part => (relativeMatching part (earlierRank arrived)).At d) same) point).val.1 =
        point.val.1 := by
    cases same
    rfl
  exact fixed (extend_truncate factor prior) point

private theorem target_branch {j : shape.Node} (edge : shape.Edge i j) {d : Nat}
    (point : (relativeMatching (extend factor prior) (Nat.le_of_lt arrived)).At d) :
    HEq (((oldTarget factor prior arrived).forward.apply point).val.2.val edge) (point.val.2.val edge) := by
  rw [identification_apply]
  have fixed {P Q : Prefix shape original arities base rank} (same : P = Q)
      (point : (relativeMatching P (earlierRank arrived)).At d) :
      HEq ((cast (congrArg (fun part => (relativeMatching part (earlierRank arrived)).At d) same)
        point).val.2.val edge) (point.val.2.val edge) := by
    cases same
    rfl
  exact fixed (extend_truncate factor prior) point

private theorem source_arity {d : Nat} (point : ((extend factor prior).entry i arrived).total.At d) :
    (inserted factor prior (earlierRank arrived)).over.apply ((oldSource factor prior arrived fresh).forward.apply point) =
      ((extend factor prior).entry i arrived).over.apply point := by
  have fixed {P Q : Entry shape original arities base i} (same : P = Q) (point : P.total.At d) :
      Q.over.apply (cast (congrArg (fun entry => entry.total.At d) same) point) = P.over.apply point := by
    cases same
    rfl
  exact (congrArg (inserted factor prior (earlierRank arrived)).over.apply
    (identification_apply (congrArg Entry.total (newEntryEq factor prior arrived fresh)) point)).trans
    (fixed (newEntryEq factor prior arrived fresh) point)

private theorem source_branch {j : shape.Node} (edge : shape.Edge i j) {d : Nat}
    (point : ((extend factor prior).entry i arrived).total.At d) :
    HEq ((newLeg factor prior edge (earlierRank arrived)).value.apply
      ((oldSource factor prior arrived fresh).forward.apply point))
      (((extend factor prior).move edge arrived (Nat.lt_trans (shape.descends edge) arrived)).apply point) := by
  have fixed {L L' : Entry shape original arities base i} {R R' : Entry shape original arities base j}
      (first : L = L') (next : R = R') (leg : Leg edge L R) (value : L'.total.At d) :
      HEq (leg.value.apply (cast (congrArg (fun entry => entry.total.At d) first.symm) value))
        ((leg.retag first next).value.apply value) := by
    cases first
    cases next
    rfl
  have jPresent := Nat.lt_trans (shape.descends edge) arrived
  refine (heq_of_eq (congrArg (newLeg factor prior edge (earlierRank arrived)).value.apply
    (identification_apply (congrArg Entry.total (newEntryEq factor prior arrived fresh)) point))).trans ?_
  change HEq _ ((nextLeg factor prior edge arrived jPresent).value.apply point)
  rw [next_new factor prior edge arrived jPresent fresh]
  exact fixed (newEntryEq factor prior arrived fresh).symm
    (entry_old factor prior j (reached (earlierRank arrived) edge) jPresent).symm
    (newLeg factor prior edge (earlierRank arrived)) point

private theorem completion_chart {d : Nat} (point : ((extend factor prior).entry i arrived).total.At d) :
    (prepared factor prior (earlierRank arrived)).project.apply ((oldSource factor prior arrived fresh).forward.apply point) =
      (oldTarget factor prior arrived).forward.apply ((actualMatching (extend factor prior) i arrived).apply point) := by
  apply Subtype.ext
  apply Prod.ext
  · exact (source_arity factor prior arrived fresh point).trans
      (target_arity factor prior arrived ((actualMatching (extend factor prior) i arrived).apply point)).symm
  · apply Subtype.ext
    funext j edge
    exact eq_of_heq ((source_branch factor prior arrived fresh edge point).trans
      (target_branch factor prior arrived edge ((actualMatching (extend factor prior) i arrived).apply point)).symm)

/-- The freely installed Kan operation is on the actual relative
    matching map of the extended strict diagram. -/
def extensionMatchingKan :
    Kan Cofibrations.original (actualMatching (extend factor prior) i arrived) := by
  let source := oldSource factor prior arrived fresh
  let target := oldTarget factor prior arrived
  let projected := (prepared factor prior (earlierRank arrived)).project
  let comparison : FamilyMap (actualMatching (extend factor prior) i arrived) projected target.forward :=
    ⟨source.forward, completion_chart factor prior arrived fresh⟩
  let lifts : comparison.Lift := {
    lift _ value _ := source.backward.apply value
    lift_parameter parameter value reads := by
      have projectedReads := completion_chart factor prior arrived fresh (source.backward.apply value)
      have agrees := projectedReads.symm.trans ((congrArg projected.apply (source.forward_backward value)).trans reads)
      exact (target.backward_forward _).symm.trans
        ((congrArg target.backward.apply agrees).trans (target.backward_forward parameter))
    lift_value _ value _ := source.forward_backward value
    ext _ equal := (source.backward_forward _).symm.trans
      ((congrArg source.backward.apply equal).trans (source.backward_forward _)) }
  exact lifts.liftKan (prepared factor prior (earlierRank arrived)).kan

end CompletedOperations

section FullDiagram

open BrownOutgoingMatchingKan (Assoc)

variable (factor : Factorizer) (assoc : Assoc shape) (rank : Nat)

/-- Each vertex of the recursively built diagram carries a Kan
    operation for its actual relative matching map at any later rank. -/
def buildMatchingKan (i : shape.Node) (arrived : shape.rank i < rank) :
    Kan Cofibrations.original (actualMatching (build (base := base) factor rank) i arrived) := by
  let before : shape.rank i + 1 ≤ rank := arrived
  change Kan Cofibrations.original
    (actualMatching (truncate before (build (base := base) factor rank)) i (Nat.lt_succ_self _))
  rw [build_truncate (base := base) factor before]
  exact extensionMatchingKan factor (build (base := base) factor (shape.rank i)) (Nat.lt_succ_self _)
    (Nat.lt_irrefl _)

/-- The assembled vertex is also Kan over the unchanged original
    arity, using the Kan data of its predecessor matching context. -/
def buildArityKan (i : shape.Node) (arrived : shape.rank i < rank) :
    Kan Cofibrations.original ((build (base := base) factor rank).entry i arrived).over :=
  entryKan (build (base := base) factor rank) assoc (buildMatchingKan (base := base) factor rank) i arrived

variable (smallSource : ∀ i, Small.{u} (source shape original i))
  (smallBase : ∀ i, Small.{u} (arity shape arities i)) (smallSlots : ∀ i, SmallAt.{u} (Slots (shape := shape) i))

/-- Reify the actual completed carrier as a native lower-universe
    Kan display over its original arity. -/
def nativeDisplay (i : shape.Node) (arrived : shape.rank i < rank) :
    Fibrant.{u+1,u} (arity shape arities i) :=
  SignatureNativeSmallKanDisplay.model ((build (base := base) freeRelative rank).entry i arrived).over
    (build_small (base := base) smallSource smallBase smallSlots rank i arrived)
    (buildArityKan (base := base) freeRelative assoc rank i arrived)

end FullDiagram

end
end NatCubical.Glue.Sections.SignatureNativeRelativeReedyReplacement
