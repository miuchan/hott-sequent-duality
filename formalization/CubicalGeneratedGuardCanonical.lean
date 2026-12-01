import CubicalGeneratedGuardComparison

namespace NatCubical.Glue.Sections.GeneratedGuard

open BoundSides (CubeSub Dimension)

deriving instance DecidableEq for Dimension
deriving instance DecidableEq for GeneratedGuard

private def dimensionSize : Dimension d → Nat
  | .bottom | .top | .literal _ _ => 1
  | .meet left right | .join left right => dimensionSize left + dimensionSize right + 1

/-- Count all syntax nodes, including the written dimension annotations. -/
def syntaxSize : GeneratedGuard d → Nat
  | .face formula => dimensionSize formula + 1
  | .equal left right => dimensionSize left + dimensionSize right + 1
  | .meet left right | .join left right => left.syntaxSize + right.syntaxSize + 1
  | .implies antecedent body => dimensionSize antecedent + body.syntaxSize + 1
  | .all body => body.syntaxSize + 1

private def partner (n : Nat) (i : Fin (n+1)) : Fin (n+1) :=
  ⟨n - i.val, by have := i.isLt; omega⟩

private def pairsAt (n : Nat) (left : Fin (n+1) → List α) (right : Fin (n+1) → List β)
    (construct : α → β → γ) : List γ :=
  (List.finRange (n+1)).flatMap fun i =>
    (left i).flatMap fun a => (right (partner n i)).map (construct a)

private theorem mem_pairsAt {left : Fin (n+1) → List α} {right : Fin (n+1) → List β}
    {construct : α → β → γ} {value : γ} :
    value ∈ pairsAt n left right construct ↔
      ∃ i a b, a ∈ left i ∧ b ∈ right (partner n i) ∧ construct a b = value := by
  simp only [pairsAt, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
  constructor
  · rintro ⟨i, a, memLeft, b, memRight, rfl⟩
    exact ⟨i, a, b, memLeft, memRight, rfl⟩
  · rintro ⟨i, a, b, memLeft, memRight, rfl⟩
    exact ⟨i, a, memLeft, b, memRight, rfl⟩

private theorem split_pair (aSize bSize : Nat) :
    (partner (aSize + bSize) ⟨aSize, by omega⟩).val = bSize := by
  simp [partner]

private theorem partner_sum (n : Nat) (i : Fin (n+1)) : i.val + (partner n i).val = n := by
  have bounded := i.isLt
  simp only [partner]
  omega

private def dimensionAt (d : Nat) : (n : Nat) → List (Dimension d)
  | 0 => []
  | n+1 =>
    (if n = 0 then [.bottom, .top] ++
      (FiniteCubeEnumeration.atoms d).map (fun name => .literal name.1 name.2) else []) ++
    pairsAt n (fun i => dimensionAt d i.val) (fun i => dimensionAt d i.val) Dimension.meet ++
    pairsAt n (fun i => dimensionAt d i.val) (fun i => dimensionAt d i.val) Dimension.join
termination_by n => n
decreasing_by all_goals exact Fin.isLt _

private theorem dimensionAt_contains (term : Dimension d) : term ∈ dimensionAt d (dimensionSize term) := by
  induction term with
  | bottom => simp [dimensionSize, dimensionAt]
  | top => simp [dimensionSize, dimensionAt]
  | literal name side =>
    simp only [dimensionSize, dimensionAt, ↓reduceIte, List.mem_append]
    exact Or.inl (Or.inl (Or.inr (List.mem_map.mpr
      ⟨(name, side), FiniteCubeEnumeration.mem_atoms _, rfl⟩)))
  | meet left right ihLeft ihRight =>
    rw [dimensionSize, dimensionAt, List.mem_append, List.mem_append]
    refine Or.inl (Or.inr (mem_pairsAt.mpr ⟨⟨dimensionSize left, by omega⟩, left, right, ihLeft, ?_, rfl⟩))
    exact (split_pair (dimensionSize left) (dimensionSize right)).symm ▸ ihRight
  | join left right ihLeft ihRight =>
    rw [dimensionSize, dimensionAt, List.mem_append]
    refine Or.inr (mem_pairsAt.mpr ⟨⟨dimensionSize left, by omega⟩, left, right, ihLeft, ?_, rfl⟩)
    exact (split_pair (dimensionSize left) (dimensionSize right)).symm ▸ ihRight

private theorem dimensionAt_size {term : Dimension d} {n : Nat} (member : term ∈ dimensionAt d n) :
    dimensionSize term = n := by
  induction n using Nat.strongRecOn generalizing term with
  | ind n ih =>
    cases n with
    | zero => rw [dimensionAt] at member; cases member
    | succ n =>
      rw [dimensionAt, List.mem_append, List.mem_append] at member
      rcases member with (leaf | meets) | joins
      · split at leaf
        · rename_i zero
          subst n
          rw [List.mem_append] at leaf
          rcases leaf with named | written
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at named
            rcases named with rfl | rfl <;> rfl
          · obtain ⟨_, _, rfl⟩ := List.mem_map.mp written
            rfl
        · cases leaf
      · obtain ⟨i, left, right, inLeft, inRight, rfl⟩ := mem_pairsAt.mp meets
        rw [dimensionSize, ih _ i.isLt inLeft, ih _ (partner n i).isLt inRight, partner_sum]
      · obtain ⟨i, left, right, inLeft, inRight, rfl⟩ := mem_pairsAt.mp joins
        rw [dimensionSize, ih _ i.isLt inLeft, ih _ (partner n i).isLt inRight, partner_sum]

/-- Enumerate a fixed size block in constructor and child enumeration order.
Subexpressions of a quantifier use the next finite name context. -/
private def atSize (d : Nat) : (n : Nat) → List (GeneratedGuard d)
  | 0 => []
  | n+1 =>
    (dimensionAt d n).map .face ++
    pairsAt n (fun i => dimensionAt d i.val) (fun i => dimensionAt d i.val) GeneratedGuard.equal ++
    pairsAt n (fun i => atSize d i.val) (fun i => atSize d i.val) GeneratedGuard.meet ++
    pairsAt n (fun i => atSize d i.val) (fun i => atSize d i.val) GeneratedGuard.join ++
    pairsAt n (fun i => dimensionAt d i.val) (fun i => atSize d i.val) GeneratedGuard.implies ++
    (atSize (d+1) n).map .all
termination_by n => n
decreasing_by all_goals first | exact Fin.isLt _ | omega

private theorem atSize_contains (guard : GeneratedGuard d) : guard ∈ atSize d guard.syntaxSize := by
  induction guard with
  | face formula =>
    rw [syntaxSize, atSize]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (List.mem_map.mpr ⟨formula, dimensionAt_contains formula, rfl⟩)))))
  | equal left right =>
    rw [syntaxSize, atSize]
    simp only [List.mem_append]
    refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_pairsAt.mpr
      ⟨⟨dimensionSize left, by omega⟩, left, right, dimensionAt_contains left, ?_, rfl⟩)))))
    exact (split_pair (dimensionSize left) (dimensionSize right)).symm ▸ dimensionAt_contains right
  | meet left right ihLeft ihRight =>
    rw [syntaxSize, atSize]
    simp only [List.mem_append]
    refine Or.inl (Or.inl (Or.inl (Or.inr (mem_pairsAt.mpr
      ⟨⟨left.syntaxSize, by omega⟩, left, right, ihLeft, ?_, rfl⟩))))
    exact (split_pair left.syntaxSize right.syntaxSize).symm ▸ ihRight
  | join left right ihLeft ihRight =>
    rw [syntaxSize, atSize]
    simp only [List.mem_append]
    refine Or.inl (Or.inl (Or.inr (mem_pairsAt.mpr
      ⟨⟨left.syntaxSize, by omega⟩, left, right, ihLeft, ?_, rfl⟩)))
    exact (split_pair left.syntaxSize right.syntaxSize).symm ▸ ihRight
  | implies antecedent body ih =>
    rw [syntaxSize, atSize]
    simp only [List.mem_append]
    refine Or.inl (Or.inr (mem_pairsAt.mpr
      ⟨⟨dimensionSize antecedent, by omega⟩, antecedent, body, dimensionAt_contains antecedent, ?_, rfl⟩))
    exact (split_pair (dimensionSize antecedent) body.syntaxSize).symm ▸ ih
  | all body ih =>
    rw [syntaxSize, atSize, List.mem_append]
    exact Or.inr (List.mem_map.mpr ⟨body, ih, rfl⟩)

private theorem atSize_size {guard : GeneratedGuard d} {n : Nat} (member : guard ∈ atSize d n) :
    guard.syntaxSize = n := by
  induction n using Nat.strongRecOn generalizing d with
  | ind n ih =>
    cases n with
    | zero => rw [atSize] at member; cases member
    | succ n =>
      rw [atSize] at member
      simp only [List.mem_append] at member
      rcases member with (((((faces | equalities) | meets) | joins) | implications) | binders)
      · obtain ⟨formula, inFormula, rfl⟩ := List.mem_map.mp faces
        rw [syntaxSize, dimensionAt_size inFormula]
      · obtain ⟨i, left, right, inLeft, inRight, rfl⟩ := mem_pairsAt.mp equalities
        rw [syntaxSize, dimensionAt_size inLeft, dimensionAt_size inRight, partner_sum]
      · obtain ⟨i, left, right, inLeft, inRight, rfl⟩ := mem_pairsAt.mp meets
        rw [syntaxSize, ih _ i.isLt inLeft, ih _ (partner n i).isLt inRight, partner_sum]
      · obtain ⟨i, left, right, inLeft, inRight, rfl⟩ := mem_pairsAt.mp joins
        rw [syntaxSize, ih _ i.isLt inLeft, ih _ (partner n i).isLt inRight, partner_sum]
      · obtain ⟨i, antecedent, body, inAntecedent, inBody, rfl⟩ := mem_pairsAt.mp implications
        rw [syntaxSize, dimensionAt_size inAntecedent, ih _ (partner n i).isLt inBody, partner_sum]
      · obtain ⟨body, inBody, rfl⟩ := List.mem_map.mp binders
        rw [syntaxSize, ih _ (Nat.lt_succ_self n) inBody]

private def throughSize (d : Nat) (limit : Nat) : List (GeneratedGuard d) :=
  (List.range (limit+1)).flatMap (atSize d)

private theorem throughSize_prefix (d : Nat) {small large : Nat} (bound : small ≤ large) :
    throughSize d small <+: throughSize d large := by
  induction bound with
  | refl => exact List.prefix_rfl
  | @step middle _ ih =>
    apply ih.trans
    unfold throughSize
    rw [List.range_succ (n := middle + 1), List.flatMap_append]
    exact List.prefix_append _ _

private theorem throughSize_contains (guard : GeneratedGuard d) :
    guard ∈ throughSize d guard.syntaxSize :=
  List.mem_flatMap.mpr ⟨guard.syntaxSize, List.mem_range.mpr (Nat.lt_succ_self _), atSize_contains guard⟩

/-- The extent compared at a chart mask. -/
def maskedExtent (mask : Dimension d) (guard : GeneratedGuard d) : Extent d :=
  (.meet (.face mask) guard : GeneratedGuard d).extent

private def passes (mask : Dimension d) (guard candidate : GeneratedGuard d) : Bool :=
  decide (guard = candidate) || equalUnder mask candidate guard

private theorem passes_iff (mask : Dimension d) (guard candidate : GeneratedGuard d) :
    passes mask guard candidate = true ↔ maskedExtent mask candidate = maskedExtent mask guard := by
  unfold passes
  rw [Bool.or_eq_true]
  change (decide (guard = candidate) = true ∨
    checkEquality (.meet (.face mask) candidate) (.meet (.face mask) guard) = true) ↔ _
  rw [decide_eq_true_eq, checkEquality_iff]
  exact ⟨fun ok => ok.elim (fun same => by subst guard; rfl) id, Or.inr⟩

private def findCanonical (mask : Dimension d) (guard : GeneratedGuard d) :
    Nat → Option (GeneratedGuard d)
  | 0 => none
  | smaller+1 =>
    match findCanonical mask guard smaller with
    | some found => some found
    | none => (atSize d (smaller+1)).find? (passes mask guard)

private theorem findCanonical_spec (mask : Dimension d) (guard : GeneratedGuard d) (limit : Nat) :
    findCanonical mask guard limit = (throughSize d limit).find? (passes mask guard) := by
  induction limit with
  | zero => simp [findCanonical, throughSize, atSize]
  | succ smaller ih =>
    rw [findCanonical, throughSize, List.range_succ (n := smaller + 1), List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.find?_append]
    change (match findCanonical mask guard smaller with
      | some found => some found
      | none => (atSize d (smaller+1)).find? (passes mask guard)) =
        ((throughSize d smaller).find? (passes mask guard)).or
          ((atSize d (smaller+1)).find? (passes mask guard))
    rw [← ih]
    cases findCanonical mask guard smaller <;> rfl

/-- The first guard with the given masked extent, ordered by size and the
fixed order within a size block. The written guard is always a candidate. -/
def canonical (mask : Dimension d) (guard : GeneratedGuard d) : GeneratedGuard d :=
  (findCanonical mask guard guard.syntaxSize).getD guard

private theorem findCanonical_exists (mask : Dimension d) (guard : GeneratedGuard d) :
    ∃ found, findCanonical mask guard guard.syntaxSize = some found := by
  cases tested : findCanonical mask guard guard.syntaxSize with
  | some found => exact ⟨found, rfl⟩
  | none =>
    rw [findCanonical_spec] at tested
    exact ((List.find?_eq_none.mp tested) guard (throughSize_contains guard)
      ((passes_iff mask guard guard).mpr rfl)).elim

theorem canonical_sound (mask : Dimension d) (guard : GeneratedGuard d) :
    maskedExtent mask (canonical mask guard) = maskedExtent mask guard := by
  obtain ⟨found, tested⟩ := findCanonical_exists mask guard
  have accepted := List.find?_some ((findCanonical_spec _ _ _).symm ▸ tested)
  unfold canonical
  rw [tested]
  exact (passes_iff mask guard found).mp accepted

private theorem maskedExtent_mask_eq {first next : Dimension d}
    (same : Extent.formula first = Extent.formula next) (guard : GeneratedGuard d) :
    maskedExtent first guard = maskedExtent next guard := by
  apply Extent.ext_holds
  intro e sub
  change ((Extent.formula first).holds sub ∧ guard.extent.holds sub) ↔
    ((Extent.formula next).holds sub ∧ guard.extent.holds sub)
  rw [same]

private theorem findCanonical_shared {first next : GeneratedGuard d} {firstMask nextMask : Dimension d}
    (masks : Extent.formula firstMask = Extent.formula nextMask)
    (same : maskedExtent firstMask first = maskedExtent nextMask next) (limit : Nat) :
    findCanonical firstMask first limit = findCanonical nextMask next limit := by
  have sameTest : passes firstMask first = passes nextMask next := by
    funext candidate
    apply Bool.eq_iff_iff.mpr
    rw [passes_iff, passes_iff, same, maskedExtent_mask_eq masks candidate]
  rw [findCanonical_spec, findCanonical_spec, sameTest]

theorem canonical_eq_iff_of_masks {firstMask nextMask : Dimension d}
    (masks : Extent.formula firstMask = Extent.formula nextMask) (first next : GeneratedGuard d) :
    canonical firstMask first = canonical nextMask next ↔
      maskedExtent firstMask first = maskedExtent nextMask next := by
  constructor
  · intro same
    rw [← canonical_sound firstMask first, ← canonical_sound nextMask next, same, maskedExtent_mask_eq masks]
  · intro same
    obtain ⟨foundFirst, testedFirst⟩ := findCanonical_exists firstMask first
    obtain ⟨foundNext, testedNext⟩ := findCanonical_exists nextMask next
    unfold canonical
    rw [testedFirst, testedNext]
    rcases Nat.le_total first.syntaxSize next.syntaxSize with left | right
    · have survives := (throughSize_prefix d left).find?_eq_some
        ((findCanonical_spec _ _ _).symm ▸ testedFirst)
      rw [← findCanonical_spec, findCanonical_shared masks same, testedNext] at survives
      exact (Option.some.inj survives).symm
    · have survives := (throughSize_prefix d right).find?_eq_some
        ((findCanonical_spec _ _ _).symm ▸ testedNext)
      rw [← findCanonical_spec, findCanonical_shared masks.symm same.symm, testedFirst] at survives
      exact Option.some.inj survives

theorem canonical_eq_iff (mask : Dimension d) (first next : GeneratedGuard d) :
    canonical mask first = canonical mask next ↔
      maskedExtent mask first = maskedExtent mask next :=
  canonical_eq_iff_of_masks rfl first next

theorem canonical_minimal (mask : Dimension d) {guard candidate : GeneratedGuard d}
    (equivalent : maskedExtent mask guard = maskedExtent mask candidate) :
    (canonical mask guard).syntaxSize ≤ candidate.syntaxSize := by
  have same := (canonical_eq_iff mask guard candidate).mpr equivalent
  rw [same]
  obtain ⟨found, tested⟩ := findCanonical_exists mask candidate
  have mem := List.mem_of_find?_eq_some ((findCanonical_spec _ _ _).symm ▸ tested)
  obtain ⟨m, inRange, exactMember⟩ := List.mem_flatMap.mp mem
  unfold canonical
  rw [tested]
  change found.syntaxSize ≤ candidate.syntaxSize
  rw [atSize_size exactMember]
  exact Nat.le_of_lt_succ (List.mem_range.mp inRange)

theorem canonical_idempotent (mask : Dimension d) (guard : GeneratedGuard d) :
    canonical mask (canonical mask guard) = canonical mask guard :=
  (canonical_eq_iff _ _ _).mpr (canonical_sound _ _)

theorem maskedExtent_reindex (mask : Dimension d) (guard : GeneratedGuard d) (sub : CubeSub d e) :
    maskedExtent (mask.subst sub) (guard.reindex sub) = (maskedExtent mask guard).pull sub :=
  (.meet (.face mask) guard : GeneratedGuard d).extent_reindex sub

def canonicalReindex (mask : Dimension d) (guard : GeneratedGuard d) (sub : CubeSub d e) :
    GeneratedGuard e :=
  canonical (mask.subst sub) (guard.reindex sub)

theorem canonicalReindex_identity (mask : Dimension d) (guard : GeneratedGuard d) :
    canonicalReindex mask guard CubeSub.identity = canonical mask guard := by
  unfold canonicalReindex
  rw [mask.subst_identity]
  apply (canonical_eq_iff _ _ _).mpr
  have pulled := maskedExtent_reindex mask guard CubeSub.identity
  rw [mask.subst_identity] at pulled
  rw [pulled]
  apply Extent.ext_holds
  intro e sub
  rfl

theorem canonicalReindex_compose (mask : Dimension d) (guard : GeneratedGuard d)
    (first : CubeSub d e) (next : CubeSub e f) :
    canonicalReindex (mask.subst first) (canonicalReindex mask guard first) next =
      canonicalReindex mask guard (first.thenDo next) := by
  unfold canonicalReindex
  rw [mask.subst_compose]
  apply (canonical_eq_iff _ _ _).mpr
  have direct := maskedExtent_reindex mask guard (first.thenDo next)
  have staged := maskedExtent_reindex (mask.subst first)
    (canonical (mask.subst first) (guard.reindex first)) next
  rw [mask.subst_compose, canonical_sound, maskedExtent_reindex] at staged
  rw [direct, staged]
  apply Extent.ext_holds
  intro g last
  change (maskedExtent mask guard).holds (first.thenDo (next.thenDo last)) ↔
    (maskedExtent mask guard).holds ((first.thenDo next).thenDo last)
  rw [cube_compose]

theorem canonicalReindex_congruent (mask : Dimension d) (guard : GeneratedGuard d)
    {first next : CubeSub d e} (same : CubeEquivalent first next) :
    canonicalReindex mask guard first = canonicalReindex mask guard next := by
  have pulled (face : Extent d) : face.pull first = face.pull next := by
    apply Extent.ext_holds
    intro f sub
    exact face.congruent (same.after sub)
  have masks : Extent.formula (mask.subst first) = Extent.formula (mask.subst next) := by
    rw [← Extent.formula_pull, ← Extent.formula_pull]
    exact pulled (Extent.formula mask)
  apply (canonical_eq_iff_of_masks masks _ _).mpr
  rw [maskedExtent_reindex, maskedExtent_reindex]
  exact pulled (maskedExtent mask guard)

section Examples

private def positiveName : Dimension 1 := .literal 0 true
private def negativeName : Dimension 1 := .literal 0 false

#guard canonical positiveName (.face positiveName) = canonical positiveName (.face .top)
#guard canonical (.top : Dimension 1) (.equal positiveName positiveName) = .face .top
#guard canonical (.bottom : Dimension 1) (.implies negativeName (.all (.face .top))) = .face .bottom

end Examples

end NatCubical.Glue.Sections.GeneratedGuard
