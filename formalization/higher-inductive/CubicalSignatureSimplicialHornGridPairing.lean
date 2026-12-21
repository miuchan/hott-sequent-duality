import CubicalSignatureSimplicialHorn

namespace NatCubical.Glue.Sections.SignatureSimplicialHornGridPairing

open SignatureSimplicialHorn (Shape inHorn)
open SignatureSimplicialBoundaryProduct (box total)
open SignatureSimplicialNondegenerate (Nondegenerate)
open SignatureSimplicialOrdinals (length_le repeated_adjacent collapse collapse_onto collapse_factor skip)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves.Nerve (OrdinalMap)

noncomputable section

abbrev Vertex (m : Nat) (horn : Shape) := Fin (m+1) × Fin (horn.dim+1)

def precedes {m : Nat} {horn : Shape} (a b : Vertex m horn) : Prop := a.1 ≤ b.1 ∧ a.2 ≤ b.2

/-- The actual vertex support of a grid simplex outside the boundary
    by horn. The order on its vertices is the grid's product order. -/
structure GridChain (m : Nat) (horn : Shape) where
  has : Vertex m horn → Prop
  comparable : ∀ {a b}, has a → has b → precedes a b ∨ precedes b a
  firstFilled : ∀ x, ∃ y, has (x, y)
  secondFilled : ∀ y, y ≠ horn.missing → ∃ x, has (x, y)

private theorem maximal : ∀ {n : Nat} (P : Fin (n+1) → Prop), (∃ x, P x) → ∃ x, P x ∧ ∀ i, P i → i ≤ x := by
  intro n
  induction n with
  | zero =>
    intro P nonempty
    obtain ⟨x, found⟩ := nonempty
    exact ⟨x, found, fun i _ => by have := i.isLt; omega⟩
  | succ n ih =>
    intro P nonempty
    classical
    by_cases last : P (Fin.last (n+1))
    · exact ⟨Fin.last (n+1), last, fun i _ => Nat.le_of_lt_succ i.isLt⟩
    · have supported : ∃ i : Fin (n+1), P i.castSucc := by
        obtain ⟨i, found⟩ := nonempty
        refine Fin.lastCases (motive := fun i => P i → _) ?_ ?_ i found
        · exact fun impossible => (last impossible).elim
        · exact fun earlier reads => ⟨earlier, reads⟩
      obtain ⟨greatest, found, bounds⟩ := ih (fun i => P i.castSucc) supported
      refine ⟨greatest.castSucc, found, fun i => ?_⟩
      refine Fin.lastCases (motive := fun i => P i → i ≤ greatest.castSucc) ?_ ?_ i
      · exact fun impossible => (last impossible).elim
      · exact fun earlier reads => bounds earlier reads

private def reflected {n : Nat} (i : Fin (n+1)) : Fin (n+1) := ⟨n - i.val, by omega⟩

private theorem reflected_twice {n : Nat} (i : Fin (n+1)) : reflected (reflected i) = i := by
  apply Fin.ext
  change n - (n-i.val) = i.val
  omega

private theorem minimal {n : Nat} (P : Fin (n+1) → Prop) (nonempty : ∃ i, P i) : ∃ x, P x ∧ ∀ i, P i → x ≤ i := by
  have supported : ∃ i, P (reflected i) := by
    obtain ⟨i, found⟩ := nonempty
    exact ⟨reflected i, (congrArg P (reflected_twice i)).mpr found⟩
  obtain ⟨greatest, found, bounds⟩ := maximal (fun i => P (reflected i)) supported
  refine ⟨reflected greatest, found, fun i present => ?_⟩
  have comparison := bounds (reflected i) ((congrArg P (reflected_twice i)).mpr present)
  change n - i.val ≤ greatest.val at comparison
  change n - greatest.val ≤ i.val
  omega

/-- Choose the preceding row unless the omitted face is the first
    row, in which case choose the following row. -/
def adjacent (horn : Shape) : Fin (horn.dim+1) :=
  if horn.missing.val = 0 then ⟨1, by have := Shape.positive horn; omega⟩
  else ⟨horn.missing.val - 1, by have bound : horn.missing.val < horn.dim+1 := horn.missing.isLt; omega⟩

theorem adjacent_val {horn : Shape} (zero : horn.missing.val = 0) : (adjacent horn).val = 1 := by
  unfold adjacent
  rw [ite_eq_left zero]

theorem adjacent_prev {horn : Shape} (positive : horn.missing.val ≠ 0) : (adjacent horn).val + 1 = horn.missing.val := by
  unfold adjacent
  rw [ite_eq_right positive]
  change horn.missing.val - 1 + 1 = horn.missing.val
  omega

theorem adjacent_available (horn : Shape) : adjacent horn ≠ horn.missing := by
  intro same
  have values := congrArg Fin.val same
  by_cases zero : horn.missing.val = 0
  · have := adjacent_val zero
    omega
  · have := adjacent_prev zero
    omega

variable {m : Nat} {horn : Shape} (C : GridChain m horn)

/-- The preferred neighboring vertex, at the extremum next to the
    omitted row. This vertex remains available when the pivot toggles. -/
structure Neighbor where
  first : Fin (m+1)
  occurs : C.has (first, adjacent horn)
  extreme : ∀ x, C.has (x, adjacent horn) →
    if horn.missing.val = 0 then first ≤ x else x ≤ first

def neighbor : Neighbor C := by
  classical
  have supported := C.secondFilled (adjacent horn) (adjacent_available horn)
  by_cases zero : horn.missing.val = 0
  · let selected := Classical.choose (minimal (fun x => C.has (x, adjacent horn)) supported)
    have chosen := Classical.choose_spec (minimal (fun x => C.has (x, adjacent horn)) supported)
    exact ⟨selected, chosen.1, fun x present => (ite_eq_left zero).symm ▸ chosen.2 x present⟩
  · let selected := Classical.choose (maximal (fun x => C.has (x, adjacent horn)) supported)
    have chosen := Classical.choose_spec (maximal (fun x => C.has (x, adjacent horn)) supported)
    exact ⟨selected, chosen.1, fun x present => (ite_eq_right zero).symm ▸ chosen.2 x present⟩

def pivot : Vertex m horn := ((neighbor C).first, horn.missing)

private theorem compare_first {a b : Vertex m horn} (before : a.2.val < b.2.val)
    (first : C.has a) (next : C.has b) : a.1 ≤ b.1 :=
  (C.comparable first next).elim And.left (fun impossible => (Nat.not_le_of_gt before impossible.2).elim)

private theorem pivot_precedes_zero (zero : horn.missing.val = 0) {point : Vertex m horn} (here : C.has point) :
    precedes (pivot C) point ∨ precedes point (pivot C) := by
  let selected := neighbor C
  have neighborRow := adjacent_val zero
  by_cases onRow : point.2.val = 0
  · have onMissing : point.2 = horn.missing := Fin.ext (onRow.trans zero.symm)
    rcases Nat.le_total selected.first.val point.1.val with choice | choice
    · exact .inl ⟨choice, Nat.le_of_eq (congrArg Fin.val onMissing.symm)⟩
    · exact .inr ⟨choice, Nat.le_of_eq (congrArg Fin.val onMissing)⟩
  · have rowLater : horn.missing ≤ point.2 := by change horn.missing.val ≤ point.2.val; omega
    by_cases adjacentHere : point.2 = adjacent horn
    · have present : C.has (point.1, adjacent horn) := (congrArg (fun row => C.has (point.1, row)) adjacentHere).mp here
      have prefer := (ite_eq_left zero).mp (selected.extreme point.1 present)
      exact .inl ⟨prefer, rowLater⟩
    · have distinct : point.2.val ≠ (adjacent horn).val := fun result => adjacentHere (Fin.ext result)
      have earlier : ((selected.first, adjacent horn) : Vertex m horn).2.val < point.2.val := by
        change (adjacent horn).val < point.2.val
        omega
      exact .inl ⟨compare_first C (a := (selected.first, adjacent horn)) (b := point) earlier selected.occurs here, rowLater⟩

private theorem pivot_precedes_succ (positive : horn.missing.val ≠ 0) {point : Vertex m horn} (here : C.has point) :
    precedes (pivot C) point ∨ precedes point (pivot C) := by
  let selected := neighbor C
  have neighborRow := adjacent_prev positive
  by_cases below : point.2.val < horn.missing.val
  · have rowEarlier : point.2 ≤ horn.missing := Nat.le_of_lt below
    by_cases adjacentHere : point.2 = adjacent horn
    · have present : C.has (point.1, adjacent horn) := (congrArg (fun row => C.has (point.1, row)) adjacentHere).mp here
      have prefer := (ite_eq_right positive).mp (selected.extreme point.1 present)
      exact .inr ⟨prefer, rowEarlier⟩
    · have distinct : point.2.val ≠ (adjacent horn).val := fun result => adjacentHere (Fin.ext result)
      have earlier : point.2.val < ((selected.first, adjacent horn) : Vertex m horn).2.val := by
        change point.2.val < (adjacent horn).val
        omega
      exact .inr ⟨compare_first C (a := point) (b := (selected.first, adjacent horn)) earlier here selected.occurs, rowEarlier⟩
  · have rowLater : horn.missing ≤ point.2 := Nat.le_of_not_gt below
    have earlier : ((selected.first, adjacent horn) : Vertex m horn).2.val < point.2.val := by
      change (adjacent horn).val < point.2.val
      omega
    exact .inl ⟨compare_first C (a := (selected.first, adjacent horn)) (b := point) earlier selected.occurs here, rowLater⟩

theorem pivot_precedes {point : Vertex m horn} (here : C.has point) :
    precedes (pivot C) point ∨ precedes point (pivot C) := by
  by_cases zero : horn.missing.val = 0
  · exact pivot_precedes_zero C zero here
  · exact pivot_precedes_succ C zero here

private theorem adjacent_ne_pivot (x : Fin (m+1)) : (x, adjacent horn) ≠ pivot C :=
  fun same => adjacent_available horn (congrArg Prod.snd same)

/-- Toggle occupancy of the single preferred vertex. Both required
    projections are preserved since its neighboring vertex stays. -/
def toggle : GridChain m horn where
  has point := (point = pivot C ∧ ¬ C.has point) ∨ (point ≠ pivot C ∧ C.has point)
  comparable {a b} first next := by
    rcases first with ⟨atA, _⟩ | ⟨_, fromA⟩
    · rcases next with ⟨atB, _⟩ | ⟨_, fromB⟩
      · rw [atA, atB]
        exact .inl ⟨Nat.le_refl _, Nat.le_refl _⟩
      · rw [atA]
        exact pivot_precedes C fromB
    · rcases next with ⟨atB, _⟩ | ⟨_, fromB⟩
      · rw [atB]
        exact (pivot_precedes C fromA).symm
      · exact C.comparable fromA fromB
  firstFilled x := by
    by_cases preferred : x = (neighbor C).first
    · subst x
      exact ⟨adjacent horn, .inr ⟨adjacent_ne_pivot C _, (neighbor C).occurs⟩⟩
    · obtain ⟨y, found⟩ := C.firstFilled x
      exact ⟨y, .inr ⟨fun same => preferred (congrArg Prod.fst same), found⟩⟩
  secondFilled y available := by
    obtain ⟨x, found⟩ := C.secondFilled y available
    exact ⟨x, .inr ⟨fun same => available (congrArg Prod.snd same), found⟩⟩

theorem toggle_at_pivot : (toggle C).has (pivot C) ↔ ¬ C.has (pivot C) := by
  constructor
  · rintro (⟨_, missing⟩ | ⟨different, _⟩)
    · exact missing
    · exact (different rfl).elim
  · exact fun missing => .inl ⟨rfl, missing⟩

theorem toggle_away {point : Vertex m horn} (different : point ≠ pivot C) : (toggle C).has point ↔ C.has point := by
  constructor
  · rintro (⟨same, _⟩ | ⟨_, before⟩)
    · exact (different same).elim
    · exact before
  · exact fun found => .inr ⟨different, found⟩

theorem toggle_is_insertion (missing : ¬ C.has (pivot C)) (point : Vertex m horn) :
    (toggle C).has point ↔ point = pivot C ∨ C.has point := by
  by_cases same : point = pivot C
  · subst point
    exact ⟨fun _ => .inl rfl, fun _ => (toggle_at_pivot C).mpr missing⟩
  · exact (toggle_away C same).trans (Iff.symm (or_iff_right same))

theorem toggle_is_deletion (present : C.has (pivot C)) (point : Vertex m horn) :
    (toggle C).has point ↔ C.has point ∧ point ≠ pivot C := by
  by_cases same : point = pivot C
  · subst point
    exact ⟨fun found => (((toggle_at_pivot C).mp found) present).elim, fun impossible => (impossible.2 rfl).elim⟩
  · exact (toggle_away C same).trans ⟨fun found => ⟨found, same⟩, And.left⟩

theorem pivot_eq_of_neighbor_row {next : GridChain m horn}
    (same : ∀ x, C.has (x, adjacent horn) ↔ next.has (x, adjacent horn)) : pivot C = pivot next := by
  let small := neighbor C
  let large := neighbor next
  have here := small.extreme large.first ((same large.first).mpr large.occurs)
  have there := large.extreme small.first ((same small.first).mp small.occurs)
  refine Prod.ext ?_ rfl
  apply Fin.ext
  by_cases zero : horn.missing.val = 0
  · exact Nat.le_antisymm ((ite_eq_left zero).mp here) ((ite_eq_left zero).mp there)
  · exact Nat.le_antisymm ((ite_eq_right zero).mp there) ((ite_eq_right zero).mp here)

theorem pivot_toggle : pivot (toggle C) = pivot C :=
  (pivot_eq_of_neighbor_row C (fun x => (toggle_away C (adjacent_ne_pivot C x)).symm)).symm

theorem GridChain.ext {first next : GridChain m horn} (same : ∀ point, first.has point ↔ next.has point) : first = next := by
  cases first with
  | mk first _ _ _ =>
    cases next with
    | mk next _ _ _ =>
      have read : first = next := funext fun point => propext (same point)
      cases read
      rfl

/-- Toggling is a strict involution; its neighbor and pivot themselves
    do not change. -/
theorem toggle_twice : toggle (toggle C) = C := by
  apply GridChain.ext
  intro point
  classical
  by_cases same : point = pivot C
  · subst point
    have again : (toggle (toggle C)).has (pivot C) ↔ ¬ (toggle C).has (pivot C) :=
      (pivot_toggle C) ▸ toggle_at_pivot (toggle C)
    exact again.trans ((not_congr (toggle_at_pivot C)).trans Classical.not_not)
  · have still : point ≠ pivot (toggle C) := (pivot_toggle C).symm ▸ same
    exact (toggle_away (toggle C) still).trans (toggle_away C same)

/-- When a face still hits all required rows, a changed extremum
    strictly moves in the direction prescribed by the flag order. -/
theorem pivot_order {next : GridChain m horn} (inside : ∀ point, next.has point → C.has point) :
    if horn.missing.val = 0 then (pivot C).1 ≤ (pivot next).1 else (pivot next).1 ≤ (pivot C).1 :=
  (neighbor C).extreme (neighbor next).first (inside _ (neighbor next).occurs)

theorem pivot_strict {next : GridChain m horn} (inside : ∀ point, next.has point → C.has point)
    (different : pivot next ≠ pivot C) :
    if horn.missing.val = 0 then (pivot C).1 < (pivot next).1 else (pivot next).1 < (pivot C).1 := by
  have ordered := pivot_order C inside
  have unequal : (pivot next).1.val ≠ (pivot C).1.val := fun same => different (Prod.ext (Fin.ext same) rfl)
  by_cases zero : horn.missing.val = 0
  · rw [ite_eq_left zero] at ordered ⊢
    change (pivot C).1.val ≤ (pivot next).1.val at ordered
    exact Nat.lt_of_le_of_ne ordered (Ne.symm unequal)
  · rw [ite_eq_right zero] at ordered ⊢
    change (pivot next).1.val ≤ (pivot C).1.val at ordered
    exact Nat.lt_of_le_of_ne ordered unequal

theorem pivot_eq_of_kept_neighbor {next : GridChain m horn} (inside : ∀ point, next.has point → C.has point)
    (kept : next.has ((neighbor C).first, adjacent horn)) : pivot next = pivot C := by
  let selected := (neighbor C).first
  let smaller := (neighbor next).first
  have first := pivot_order C inside
  have second := (neighbor next).extreme selected kept
  refine Prod.ext ?_ rfl
  apply Fin.ext
  by_cases zero : horn.missing.val = 0
  · exact Nat.le_antisymm ((ite_eq_left zero).mp second) ((ite_eq_left zero).mp first)
  · exact Nat.le_antisymm ((ite_eq_right zero).mp first) ((ite_eq_right zero).mp second)

/-- Deleting a vertex can change the chosen pivot only by deleting
    the actual neighboring extremal vertex. -/
theorem pivot_change_only_neighbor {next : GridChain m horn} {removed : Vertex m horn}
    (deletion : ∀ point, next.has point ↔ C.has point ∧ point ≠ removed)
    (different : pivot next ≠ pivot C) : removed = ((neighbor C).first, adjacent horn) := by
  classical
  by_cases same : removed = ((neighbor C).first, adjacent horn)
  · exact same
  · exact (different (pivot_eq_of_kept_neighbor C (fun point has => ((deletion point).mp has).1)
      ((deletion _).mpr ⟨(neighbor C).occurs, Ne.symm same⟩))).elim

end

section Simplex

universe u

variable {m d : Nat} {horn : Shape}

abbrev GridSimplex (m : Nat) (horn : Shape) (d : Nat) :=
  (total (X := SignatureSimplicialHorn.simplex.{u} horn) m).grade d

def vertex (simplex : GridSimplex.{u} m horn d) (i : Fin (d+1)) : Vertex m horn :=
  (simplex.1.down.value i, simplex.2.down.value i)

def support (simplex : GridSimplex.{u} m horn d) (point : Vertex m horn) : Prop :=
  ∃ i, vertex simplex i = point

abbrev outside (simplex : GridSimplex.{u} m horn d) : Prop :=
  ¬ (box m (SignatureSimplicialHorn.subobject.{u} horn)).holds simplex

/-- The support of a simplex in the actual product charts the cells
    excluded from the initial union of the two faces. -/
def fromOutside (simplex : GridSimplex.{u} m horn d) (missing : outside simplex) : GridChain m horn where
  has := support simplex
  comparable := by
    rintro a b ⟨i, rfl⟩ ⟨j, rfl⟩
    rcases Nat.le_total i.val j.val with le | ge
    · exact Or.inl ⟨simplex.1.down.mono le, simplex.2.down.mono le⟩
    · exact Or.inr ⟨simplex.1.down.mono ge, simplex.2.down.mono ge⟩
  firstFilled x := by
    have onto : Function.Surjective simplex.1.down.value :=
      Classical.byContradiction fun image => missing (.inl image)
    obtain ⟨i, reads⟩ := onto x
    exact ⟨simplex.2.down.value i, i, Prod.ext reads rfl⟩
  secondFilled y available := by
    apply Classical.byContradiction
    intro noVertex
    apply missing
    refine Or.inr ⟨y, available, fun i reads => ?_⟩
    exact noVertex ⟨simplex.1.down.value i, i, Prod.ext rfl reads⟩

theorem outside_of_support (simplex : GridSimplex.{u} m horn d) (chain : GridChain m horn)
    (reads : ∀ point, support simplex point ↔ chain.has point) : outside simplex := by
  intro inside
  rcases inside with fails | ⟨y, available, avoids⟩
  · apply fails
    intro x
    obtain ⟨y, hit⟩ := chain.firstFilled x
    obtain ⟨i, value⟩ := (reads (x, y)).mpr hit
    exact ⟨i, congrArg Prod.fst value⟩
  · obtain ⟨x, hit⟩ := chain.secondFilled y available
    obtain ⟨i, value⟩ := (reads (x, y)).mpr hit
    exact avoids i (congrArg Prod.snd value)

def weight (point : Vertex m horn) : Fin (m+horn.dim+1) :=
  ⟨point.1.val + point.2.val, by have := point.1.isLt; have := point.2.isLt; omega⟩

theorem weight_mono {a b : Vertex m horn} (ordered : precedes a b) : weight a ≤ weight b :=
  Nat.add_le_add ordered.1 ordered.2

theorem eq_of_weight {a b : Vertex m horn} (ordered : precedes a b)
    (same : weight a = weight b) : a = b := by
  have first : a.1.val ≤ b.1.val := ordered.1
  have second : a.2.val ≤ b.2.val := ordered.2
  have sum : a.1.val + a.2.val = b.1.val + b.2.val := congrArg Fin.val same
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

def weighted (simplex : GridSimplex.{u} m horn d) : OrdinalMap d (m+horn.dim) where
  value i := weight (vertex simplex i)
  mono ordered := weight_mono ⟨simplex.1.down.mono ordered, simplex.2.down.mono ordered⟩

/-- A simplex in the product is nondegenerate exactly when every
    listed grid vertex is distinct. -/
theorem nondegenerate_iff (simplex : GridSimplex.{u} m horn d) :
    Nondegenerate (total (X := SignatureSimplicialHorn.simplex.{u} horn) m) simplex ↔
      Function.Injective (vertex simplex) := by
  refine ⟨?_, ?_⟩
  · intro nondegenerate
    cases d with
    | zero =>
      intro i j _
      exact Fin.ext (by have := i.isLt; have := j.isLt; omega)
    | succ d =>
      apply Classical.byContradiction
      intro repeats
      have weightedRepeats : ¬ Function.Injective (weighted simplex).value :=
        fun injective => repeats fun i j same => injective (congrArg weight same)
      obtain ⟨k, same⟩ := repeated_adjacent (weighted simplex) weightedRepeats
      have next : k.castSucc ≤ k.succ := by change k.val ≤ k.val + 1; omega
      have repeatsVertex := eq_of_weight
        ⟨simplex.1.down.mono next, simplex.2.down.mono next⟩ same
      have first := collapse_factor simplex.1.down k (congrArg Prod.fst repeatsVertex)
      have second := collapse_factor simplex.2.down k (congrArg Prod.snd repeatsVertex)
      let shortened : GridSimplex.{u} m horn d :=
        (⟨(skip k).comp simplex.1.down⟩, ⟨(skip k).comp simplex.2.down⟩)
      exact nondegenerate ⟨d, Nat.lt_succ_self _, collapse k, collapse_onto k, shortened,
        Prod.ext (congrArg ULift.up first) (congrArg ULift.up second)⟩
  · rintro injective ⟨k, smaller, shape, _, previous, rfl⟩
    exact (Nat.not_le_of_gt smaller) (length_le shape fun _ _ same =>
      injective (congrArg (vertex previous) same))

private def weightOccupies (chain : GridChain m horn) (k : Fin (m+horn.dim+1)) : Prop :=
  ∃ point, chain.has point ∧ weight point = k

private theorem some_weight (chain : GridChain m horn) : ∃ k, weightOccupies chain k := by
  obtain ⟨y, present⟩ := chain.firstFilled 0
  exact ⟨weight (0, y), (0, y), present, rfl⟩

private noncomputable def firstWeight (chain : GridChain m horn) :
    {k // weightOccupies chain k ∧ ∀ j, weightOccupies chain j → k ≤ j} :=
  ⟨Classical.choose (minimal _ (some_weight chain)), Classical.choose_spec (minimal _ (some_weight chain))⟩

private def withinWeight (chain : GridChain m horn) (atMost k : Fin (m+horn.dim+1)) : Prop :=
  weightOccupies chain k ∧ k.val ≤ max atMost.val (firstWeight chain).val.val

private theorem some_withinWeight (chain : GridChain m horn) (atMost : Fin (m+horn.dim+1)) :
    ∃ k, withinWeight chain atMost k :=
  ⟨(firstWeight chain).val, (firstWeight chain).property.1, Nat.le_max_right _ _⟩

private noncomputable def closestWeight (chain : GridChain m horn) (atMost : Fin (m+horn.dim+1)) :
    {k // withinWeight chain atMost k ∧ ∀ j, withinWeight chain atMost j → j ≤ k} :=
  ⟨Classical.choose (maximal _ (some_withinWeight chain atMost)),
    Classical.choose_spec (maximal _ (some_withinWeight chain atMost))⟩

private theorem closestWeight_mono (chain : GridChain m horn) {a b : Fin (m+horn.dim+1)} (ordered : a ≤ b) :
    (closestWeight chain a).val ≤ (closestWeight chain b).val := by
  obtain ⟨present, bounded⟩ := (closestWeight chain a).property.1
  apply (closestWeight chain b).property.2 _ ⟨present, ?_⟩
  exact Nat.le_trans bounded (Nat.max_le.mpr ⟨Nat.le_trans ordered (Nat.le_max_left _ _), Nat.le_max_right _ _⟩)

private theorem closestWeight_exact (chain : GridChain m horn) {k : Fin (m+horn.dim+1)}
    (present : weightOccupies chain k) : (closestWeight chain k).val = k := by
  have lower := (closestWeight chain k).property.2 k ⟨present, Nat.le_max_left _ _⟩
  have smallest := (firstWeight chain).property.2 k present
  have upper : (closestWeight chain k).val ≤ k :=
    Nat.le_trans (closestWeight chain k).property.1.2 (Nat.max_le.mpr ⟨Nat.le_refl _, smallest⟩)
  exact Fin.ext (Nat.le_antisymm upper lower)

private noncomputable def entry (chain : GridChain m horn) (i : Fin (m+horn.dim+1)) :
    {point // chain.has point ∧ weight point = (closestWeight chain i).val} :=
  ⟨Classical.choose (closestWeight chain i).property.1.1, Classical.choose_spec (closestWeight chain i).property.1.1⟩

private theorem entry_mono (chain : GridChain m horn) {a b : Fin (m+horn.dim+1)} (ordered : a ≤ b) :
    precedes (entry chain a).val (entry chain b).val := by
  let first := entry chain a
  let second := entry chain b
  have weightLe : weight first.val ≤ weight second.val := by
    rw [first.property.2, second.property.2]
    exact closestWeight_mono chain ordered
  rcases chain.comparable first.property.1 second.property.1 with forward | backward
  · exact forward
  · have same := eq_of_weight backward (Fin.ext (Nat.le_antisymm (weight_mono backward) weightLe))
    exact ⟨same ▸ Fin.le_refl _, same ▸ Fin.le_refl _⟩

private noncomputable def enumeration (chain : GridChain m horn) : GridSimplex.{u} m horn (m+horn.dim) :=
  (⟨⟨fun i => (entry chain i).val.1, fun ordered => (entry_mono chain ordered).1⟩⟩,
   ⟨⟨fun i => (entry chain i).val.2, fun ordered => (entry_mono chain ordered).2⟩⟩)

private theorem enumeration_support (chain : GridChain m horn) (point : Vertex m horn) :
    support (enumeration.{u} chain) point ↔ chain.has point := by
  refine ⟨?_, ?_⟩
  · rintro ⟨i, rfl⟩
    exact (entry chain i).property.1
  · intro present
    let i := weight point
    have chosen := (entry chain i).property
    have same := chosen.2.trans (closestWeight_exact chain ⟨point, present, rfl⟩)
    refine ⟨i, ?_⟩
    rcases chain.comparable chosen.1 present with forward | backward
    · exact eq_of_weight forward same
    · exact (eq_of_weight backward same.symm).symm

private theorem support_restrict {k : Nat} (shape : OrdinalMap d k)
    (onto : Function.Surjective shape.value) (simplex : GridSimplex.{u} m horn k) (point : Vertex m horn) :
    support ((total (X := SignatureSimplicialHorn.simplex.{u} horn) m).restrict shape simplex) point ↔
      support simplex point := by
  refine ⟨fun ⟨j, reads⟩ => ⟨shape.value j, reads⟩, ?_⟩
  rintro ⟨i, reads⟩
  obtain ⟨j, rfl⟩ := onto i
  exact ⟨j, reads⟩

/-- Each covered vertex chain is canonically the support of an
    injective ordinal simplex outside the box. -/
structure Representative (chain : GridChain m horn) where
  degree : Nat
  simplex : GridSimplex.{u} m horn degree
  injective : Function.Injective (vertex simplex)
  reads : ∀ point, support simplex point ↔ chain.has point

noncomputable def represent (chain : GridChain m horn) : Representative.{u} chain := by
  let concrete := enumeration.{u} chain
  let normalized := SignatureSimplicialNondegenerate.Form.normalize concrete
  refine ⟨normalized.degree, normalized.simplex, (nondegenerate_iff _).mp normalized.nondegenerate, fun point => ?_⟩
  have supported := support_restrict normalized.projection normalized.onto normalized.simplex point
  rw [normalized.reads] at supported
  exact supported.symm.trans (enumeration_support chain point)

theorem Representative.excluded {chain : GridChain m horn} (representation : Representative.{u} chain) :
    outside representation.simplex :=
  outside_of_support _ chain representation.reads

theorem Representative.degree_le {chain : GridChain m horn} (representation : Representative.{u} chain) :
    representation.degree ≤ m+horn.dim := by
  apply length_le (weighted representation.simplex)
  intro i j equal
  have ni : i.val ≤ j.val ∨ j.val ≤ i.val := Nat.le_total _ _
  rcases ni with ordered | ordered
  · exact representation.injective (eq_of_weight
      ⟨representation.simplex.1.down.mono ordered, representation.simplex.2.down.mono ordered⟩ equal)
  · exact representation.injective (eq_of_weight
      ⟨representation.simplex.1.down.mono ordered, representation.simplex.2.down.mono ordered⟩ equal.symm).symm

theorem vertex_mono (simplex : GridSimplex.{u} m horn d) {i j : Fin (d+1)} (ordered : i ≤ j) :
    precedes (vertex simplex i) (vertex simplex j) :=
  ⟨simplex.1.down.mono ordered, simplex.2.down.mono ordered⟩

theorem vertex_reflects (simplex : GridSimplex.{u} m horn d)
    (injective : Function.Injective (vertex simplex)) {i j : Fin (d+1)}
    (ordered : precedes (vertex simplex i) (vertex simplex j)) : i ≤ j := by
  rcases Nat.le_total i.val j.val with forward | backward
  · exact forward
  · have sameWeight := Fin.ext (Nat.le_antisymm (weight_mono ordered) (weight_mono (vertex_mono simplex backward)))
    exact Nat.le_of_eq (congrArg Fin.val (injective (eq_of_weight ordered sameWeight)))

/-- Inclusion of vertex chains gives the unique actual ordinal
    face of their present simplices. -/
noncomputable def inclusion {C N : GridChain m horn} (first : Representative.{u} C) (next : Representative.{u} N)
    (inside : ∀ point, C.has point → N.has point) : OrdinalMap first.degree next.degree := by
  have present (i : Fin (first.degree+1)) : support next.simplex (vertex first.simplex i) :=
    (next.reads _).mpr (inside _ ((first.reads _).mp ⟨i, rfl⟩))
  refine ⟨fun i => Classical.choose (present i), fun {i j} ordered => ?_⟩
  apply vertex_reflects next.simplex next.injective
  rw [Classical.choose_spec (present i), Classical.choose_spec (present j)]
  exact vertex_mono first.simplex ordered

theorem inclusion_vertex {C N : GridChain m horn} (first : Representative.{u} C) (next : Representative.{u} N)
    (inside : ∀ point, C.has point → N.has point) (i : Fin (first.degree+1)) :
    vertex next.simplex ((inclusion first next inside).value i) = vertex first.simplex i := by
  unfold inclusion
  exact Classical.choose_spec ((next.reads _).mpr (inside _ ((first.reads _).mp ⟨i, rfl⟩)))

theorem inclusion_injective {C N : GridChain m horn} (first : Representative.{u} C) (next : Representative.{u} N)
    (inside : ∀ point, C.has point → N.has point) : Function.Injective (inclusion first next inside).value := by
  intro i j same
  apply first.injective
  rw [← inclusion_vertex first next inside i, ← inclusion_vertex first next inside j, same]

theorem inclusion_reads {C N : GridChain m horn} (first : Representative.{u} C) (next : Representative.{u} N)
    (inside : ∀ point, C.has point → N.has point) :
    (total (X := SignatureSimplicialHorn.simplex.{u} horn) m).restrict (inclusion first next inside) next.simplex =
      first.simplex := by
  refine Prod.ext (congrArg ULift.up ?_) (congrArg ULift.up ?_)
  · exact SignatureSimplicialOrdinals.ext (fun i => congrArg Prod.fst (inclusion_vertex first next inside i))
  · exact SignatureSimplicialOrdinals.ext (fun i => congrArg Prod.snd (inclusion_vertex first next inside i))

theorem Representative.degree_eq {chain : GridChain m horn} (first next : Representative.{u} chain) :
    first.degree = next.degree :=
  Nat.le_antisymm (length_le (inclusion first next (fun _ read => read)) (inclusion_injective _ _ _))
    (length_le (inclusion next first (fun _ read => read)) (inclusion_injective _ _ _))

private theorem omit_injective {n : Nat} (x : Fin (n+2)) :
    Function.Injective (SignatureSimplicialHorn.omitVertex x).value := by
  intro i j same
  have values := congrArg Fin.val same
  change (if i.val < x.val then i.val else i.val+1) = (if j.val < x.val then j.val else j.val+1) at values
  exact Fin.ext (by split at values <;> split at values <;> omega)

def face {n : Nat} (simplex : GridSimplex.{u} m horn (n+1)) (i : Fin (n+2)) :
    GridSimplex.{u} m horn n :=
  (total (X := SignatureSimplicialHorn.simplex.{u} horn) m).restrict (SignatureSimplicialHorn.omitVertex i) simplex

theorem face_support {n : Nat} (simplex : GridSimplex.{u} m horn (n+1))
    (injective : Function.Injective (vertex simplex)) (i : Fin (n+2)) (point : Vertex m horn) :
    support (face simplex i) point ↔ support simplex point ∧ point ≠ vertex simplex i := by
  refine ⟨?_, ?_⟩
  · rintro ⟨j, rfl⟩
    exact ⟨⟨_, rfl⟩, fun same => SignatureSimplicialHorn.omit_avoids i j (injective same)⟩
  · rintro ⟨⟨j, rfl⟩, available⟩
    obtain ⟨k, reads⟩ := SignatureSimplicialHorn.omit_hits (fun t => available (congrArg (vertex simplex) t))
    exact ⟨k, congrArg (vertex simplex) reads⟩

theorem upper_positive {C : GridChain m horn} (upper : Representative.{u} C)
    (upperContains : C.has (pivot C)) : 0 < upper.degree := by
  obtain ⟨selected, readsSelected⟩ := (upper.reads _).mpr upperContains
  obtain ⟨previous, readsPrevious⟩ := (upper.reads _).mpr (neighbor C).occurs
  have different : previous ≠ selected := fun same =>
    adjacent_ne_pivot C (neighbor C).first (readsPrevious.symm.trans ((congrArg (vertex upper.simplex) same).trans readsSelected))
  have unequal : previous.val ≠ selected.val := fun same => different (Fin.ext same)
  have := selected.isLt
  have := previous.isLt
  omega

/-- Dropping the pivot of the upper simplex gives its literal matched
    face. The resulting degree falls by exactly one. -/
def matchedFace {C : GridChain m horn} {n : Nat} (upper : GridSimplex.{u} m horn (n+1))
    (injective : Function.Injective (vertex upper)) (reads : ∀ point, support upper point ↔ C.has point)
    (i : Fin (n+2)) (selected : vertex upper i = pivot C) : Representative.{u} (toggle C) := by
  refine ⟨n, face upper i, fun _ _ same => omit_injective i (injective same), fun point => ?_⟩
  rw [face_support upper injective, reads, selected]
  exact (toggle_is_deletion C ((reads _).mp ⟨i, selected⟩) point).symm

theorem toggle_degree_succ {C : GridChain m horn} (lower : Representative.{u} C)
    (upper : Representative.{u} (toggle C)) (absent : ¬ C.has (pivot C)) :
    upper.degree = lower.degree + 1 := by
  have present : (toggle C).has (pivot (toggle C)) := by
    rw [pivot_toggle]
    exact (toggle_at_pivot C).mpr absent
  have positive := upper_positive upper present
  cases upper with
  | mk n simplex injective reads =>
    cases n with
    | zero => exact (Nat.not_lt_zero 0 positive).elim
    | succ n =>
      obtain ⟨i, selected⟩ := (reads _).mpr present
      let recovered := matchedFace simplex injective reads i selected
      let original : Representative.{u} C :=
        ⟨recovered.degree, recovered.simplex, recovered.injective,
          fun point => (recovered.reads point).trans (by rw [toggle_twice])⟩
      have degree := lower.degree_eq original
      change n+1 = lower.degree+1
      rw [degree]
      rfl

/-- The upper member of a matched pair, independent of which member
    is used to name that pair. -/
noncomputable def upperChain (chain : GridChain m horn) : GridChain m horn :=
  open Classical in
  if chain.has (pivot chain) then chain else toggle chain

theorem upperChain_pivot (chain : GridChain m horn) : pivot (upperChain chain) = pivot chain := by
  classical
  unfold upperChain
  split
  · rfl
  · exact pivot_toggle chain

def EarlierPair (next original : GridChain m horn) (nextDegree originalDegree : Nat) : Prop :=
  nextDegree < originalDegree ∨ nextDegree = originalDegree ∧
    if horn.missing.val = 0 then (pivot original).1 < (pivot next).1 else (pivot next).1 < (pivot original).1

/-- Every facet of the upper simplex other than its matched lower
    facet either belongs to the initial box or comes from an earlier
    pair in the lexicographic degree and pivot ordering. -/
theorem otherFace_earlier {C : GridChain m horn} {n : Nat} (upper : GridSimplex.{u} m horn (n+1))
    (injective : Function.Injective (vertex upper)) (reads : ∀ point, support upper point ↔ C.has point)
    (present : C.has (pivot C)) (i : Fin (n+2)) (different : vertex upper i ≠ pivot C)
    (excluded : outside (face upper i)) :
    let F := fromOutside (face upper i) excluded
    EarlierPair (upperChain F) C (represent.{u} (upperChain F)).degree (n+1) := by
  classical
  intro F
  let lower : Representative.{u} F := ⟨n, face upper i, fun _ _ same => omit_injective i (injective same), fun _ => Iff.rfl⟩
  by_cases own : F.has (pivot F)
  · have stays : upperChain F = F := by unfold upperChain; exact ite_eq_left own
    rw [stays]
    exact Or.inl (by rw [(represent.{u} F).degree_eq lower]; exact Nat.lt_succ_self n)
  · have changes : upperChain F = toggle F := by unfold upperChain; exact ite_eq_right own
    rw [changes]
    right
    refine ⟨toggle_degree_succ lower (represent.{u} (toggle F)) own, ?_⟩
    rw [pivot_toggle]
    have subset (point) (kept : F.has point) : C.has point :=
      (reads _).mp ((face_support upper injective i point).mp kept).1
    have keptPivot : F.has (pivot C) :=
      (face_support upper injective i _).mpr ⟨(reads _).mpr present, Ne.symm different⟩
    exact pivot_strict C subset (fun same => own (same ▸ keptPivot))

end Simplex
end NatCubical.Glue.Sections.SignatureSimplicialHornGridPairing
