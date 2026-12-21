import CubicalSignatureSimplicialHornGridPairing
import CubicalSignatureSimplicialCellAttachment

namespace NatCubical.Glue.Sections.SignatureSimplicialHornGridFiltration

open SignatureSimplicialHorn (Shape)
open SignatureSimplicialHornGridPairing
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialBoundaryProduct (Subobject box total)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves.Nerve
  (OrdinalMap)

universe u
noncomputable section

variable {m d : Nat} {horn : Shape}

theorem upper_present (C : GridChain m horn) : (upperChain C).has (pivot (upperChain C)) := by
  classical
  unfold upperChain
  split
  · assumption
  · rw [pivot_toggle]
    apply (toggle_at_pivot C).mpr
    assumption

theorem upper_has (C : GridChain m horn) {point : Vertex m horn} (present : C.has point) :
    (upperChain C).has point := by
  classical
  unfold upperChain
  split
  · exact present
  · apply (toggle_is_insertion C ‹_› point).mpr
    exact Or.inr present

theorem upper_fixed (C : GridChain m horn) (present : C.has (pivot C)) : upperChain C = C := by
  classical
  unfold upperChain
  exact ite_eq_left present

theorem upper_twice (C : GridChain m horn) : upperChain (upperChain C) = upperChain C :=
  upper_fixed _ (upper_present C)

theorem upper_toggle (C : GridChain m horn) : upperChain (toggle C) = upperChain C := by
  classical
  unfold upperChain
  rw [pivot_toggle]
  by_cases present : C.has (pivot C)
  · rw [ite_eq_left present, ite_eq_right (fun after => (toggle_at_pivot C).mp after present)]
    exact toggle_twice C
  · rw [ite_eq_right present, ite_eq_left ((toggle_at_pivot C).mpr present)]

def pivotRank (C : GridChain m horn) : Nat :=
  if horn.missing.val = 0 then m-(pivot C).1.val else (pivot C).1.val

theorem pivotRank_lt (C : GridChain m horn) : pivotRank C < m+1 := by
  have limit := (pivot C).1.isLt
  unfold pivotRank
  split <;> omega

def pairRank (C : GridChain m horn) : Nat :=
  (represent.{u} (upperChain C)).degree * (m+1) + pivotRank (upperChain C)

theorem pairRank_sameUpper {C D : GridChain m horn} (same : upperChain C = upperChain D) :
    pairRank.{u} C = pairRank.{u} D := by
  unfold pairRank
  rw [same]

theorem pairRank_lt_of_earlier {C D : GridChain m horn} (next : Representative.{u} (upperChain D))
    (original : Representative.{u} (upperChain C)) (earlier : EarlierPair (upperChain D) (upperChain C) next.degree original.degree) :
    pairRank.{u} D < pairRank.{u} C := by
  unfold pairRank
  rw [(represent.{u} (upperChain D)).degree_eq next, (represent.{u} (upperChain C)).degree_eq original]
  rcases earlier with lower | ⟨same, smaller⟩
  · have before := pivotRank_lt (upperChain D)
    have boundary : (next.degree+1)*(m+1) ≤ original.degree*(m+1) :=
      Nat.mul_le_mul_right _ lower
    rw [Nat.add_mul, Nat.one_mul] at boundary
    omega
  · rw [same]
    apply Nat.add_lt_add_left
    by_cases zero : horn.missing.val = 0
    · rw [ite_eq_left zero] at smaller
      simp only [pivotRank, zero, ite_true]
      change (pivot (upperChain C)).1.val < (pivot (upperChain D)).1.val at smaller
      have limit := (pivot (upperChain D)).1.isLt
      omega
    · rw [ite_eq_right zero] at smaller
      change (pivot (upperChain D)).1.val < (pivot (upperChain C)).1.val at smaller
      simpa only [pivotRank, zero, ite_false] using smaller

theorem pairRank_bounded (C : GridChain m horn) :
    pairRank.{u} C < (m+horn.dim+1)*(m+1) := by
  unfold pairRank
  let R := represent.{u} (upperChain C)
  have boundary : (R.degree+1)*(m+1) ≤ (m+horn.dim+1)*(m+1) :=
    Nat.mul_le_mul_right _ (Nat.succ_le_succ R.degree_le)
  rw [Nat.add_mul, Nat.one_mul] at boundary
  have before := pivotRank_lt (upperChain C)
  change R.degree*(m+1) + pivotRank (upperChain C) < _
  omega

theorem outside_of_contains (simplex : GridSimplex.{u} m horn d) (chain : GridChain m horn)
    (covers : ∀ point, chain.has point → support simplex point) : outside simplex := by
  intro inside
  rcases inside with fails | ⟨y, available, avoids⟩
  · apply fails
    intro x
    obtain ⟨y, hit⟩ := chain.firstFilled x
    obtain ⟨i, value⟩ := covers (x, y) hit
    exact ⟨i, congrArg Prod.fst value⟩
  · obtain ⟨x, hit⟩ := chain.secondFilled y available
    obtain ⟨i, value⟩ := covers (x, y) hit
    exact avoids i (congrArg Prod.snd value)

private theorem pair_or_missingVertex {C D : GridChain m horn} (contains : ∀ point, D.has point → C.has point)
    (pivotPresent : C.has (pivot C)) :
    D = C ∨ D = toggle C ∨ ∃ point, C.has point ∧ ¬ D.has point ∧ point ≠ pivot C := by
  classical
  by_cases missing : ∃ point, C.has point ∧ ¬ D.has point ∧ point ≠ pivot C
  · exact Or.inr (Or.inr missing)
  have retained (point) (present : C.has point) (other : point ≠ pivot C) : D.has point :=
    Classical.byContradiction fun absent => missing ⟨point, present, absent, other⟩
  by_cases pivotKept : D.has (pivot C)
  · left
    apply GridChain.ext
    intro point
    refine ⟨contains point, fun present => ?_⟩
    by_cases same : point = pivot C
    · exact same.symm ▸ pivotKept
    · exact retained point present same
  · right; left
    apply GridChain.ext
    intro point
    rw [toggle_is_deletion C pivotPresent]
    exact ⟨fun present => ⟨contains point present, fun same => pivotKept (same ▸ present)⟩,
      fun ⟨present, other⟩ => retained point present other⟩

/-- Restriction to a smaller covered support either stays within the
    same matched pair or strictly decreases the stage. -/
theorem pairRank_restrict {C D : GridChain m horn} (contains : ∀ point, D.has point → C.has point) :
    upperChain D = upperChain C ∨ pairRank.{u} D < pairRank.{u} C := by
  suffices claim : ∀ rank, ∀ small large : GridChain m horn, pairRank.{u} large = rank →
      (∀ point, small.has point → large.has point) →
      upperChain small = upperChain large ∨ pairRank.{u} small < pairRank.{u} large from
    claim _ D C rfl contains
  intro rank
  induction rank using Nat.strongRecOn with
  | ind rank previous =>
    intro small large reads subset
    let U := upperChain large
    have Ufixed : upperChain U = U := upper_twice large
    have Upresent : U.has (pivot U) := upper_present large
    have covers (point) (present : small.has point) : U.has point := upper_has large (subset point present)
    rcases pair_or_missingVertex covers Upresent with equal | equal | ⟨point, present, missing, different⟩
    · left
      exact (congrArg upperChain equal).trans Ufixed
    · left
      exact (congrArg upperChain equal).trans ((upper_toggle U).trans Ufixed)
    · right
      let R := represent.{u} U
      have pos := upper_positive R Upresent
      have Rrank : pairRank.{u} U = pairRank.{u} large := pairRank_sameUpper Ufixed
      cases hR : R with
      | mk n simplex injective supports =>
        rw [hR] at pos
        cases n with
        | zero => exact (Nat.not_lt_zero 0 pos).elim
        | succ n =>
          obtain ⟨i, value⟩ := (supports point).mpr present
          let facet := face simplex i
          have toFacet (x) (inSmall : small.has x) : support facet x :=
            (face_support simplex injective i x).mpr
              ⟨(supports x).mpr (covers x inSmall), fun same => missing ((same.trans value) ▸ inSmall)⟩
          let excluded := outside_of_contains facet small toFacet
          let F := fromOutside facet excluded
          have dif : vertex simplex i ≠ pivot U := fun same => different (value.symm.trans same)
          have previousFace := otherFace_earlier simplex injective supports Upresent i dif excluded
          let RR : Representative.{u} (upperChain U) :=
            ⟨n+1, simplex, injective, fun x => (supports x).trans (by rw [Ufixed])⟩
          have earlierFace : pairRank.{u} F < pairRank.{u} large := by
            rw [← Rrank]
            apply pairRank_lt_of_earlier (represent.{u} (upperChain F)) RR
            change EarlierPair (upperChain F) (upperChain U) (represent.{u} (upperChain F)).degree (n+1)
            rw [Ufixed]
            exact previousFace
          have inductionBound : pairRank.{u} F < rank := Nat.lt_of_lt_of_le earlierFace (Nat.le_of_eq reads)
          rcases previous _ inductionBound small F rfl toFacet with same | smaller
          · rw [pairRank_sameUpper same]
            exact earlierFace
          · exact Nat.lt_trans smaller earlierFace

theorem rank_le_of_contains {C D : GridChain m horn} (contains : ∀ point, D.has point → C.has point) :
    pairRank.{u} D ≤ pairRank.{u} C := by
  rcases pairRank_restrict.{u} contains with same | lower
  · exact Nat.le_of_eq (pairRank_sameUpper same)
  · exact Nat.le_of_lt lower

theorem support_restrict_subset {e : Nat} (simplex : GridSimplex.{u} m horn d) (shape : OrdinalMap e d)
    (point : Vertex m horn) :
    support ((total (X := SignatureSimplicialHorn.simplex.{u} horn) m).restrict shape simplex) point →
      support simplex point :=
  fun ⟨i, reads⟩ => ⟨shape.value i, reads⟩

variable (m : Nat) (horn : Shape)

abbrev Grid := total (X := SignatureSimplicialHorn.simplex.{u} horn) m

abbrev Box := box m (SignatureSimplicialHorn.subobject.{u} horn)

/-- The stage consists of the original box and all paired simplices
    whose upper member has rank below the given index. -/
def stage (rank : Nat) : Subobject (Grid.{u} m horn) where
  holds simplex := (Box.{u} m horn).holds simplex ∨
    ∃ excluded : outside simplex, pairRank.{u} (fromOutside simplex excluded) < rank
  restrict shape simplex present := by
    rcases present with inside | ⟨excluded, below⟩
    · exact Or.inl ((Box.{u} m horn).restrict shape simplex inside)
    · classical
      let small := (Grid.{u} m horn).restrict shape simplex
      by_cases inside : (Box.{u} m horn).holds small
      · exact Or.inl inside
      · exact Or.inr ⟨inside, Nat.lt_of_le_of_lt
          (rank_le_of_contains.{u} (C := fromOutside simplex excluded) (D := fromOutside small inside)
            (support_restrict_subset simplex shape)) below⟩

def stageInclusion {first next : Nat} (le : first ≤ next) :
    Simplicial.Map (stage.{u} m horn first).domain (stage.{u} m horn next).domain where
  apply simplex := ⟨simplex.val, simplex.property.imp id (fun ⟨excluded, below⟩ => ⟨excluded, Nat.lt_of_lt_of_le below le⟩)⟩
  natural _ _ := rfl

def boxToZero : Simplicial.Map (Box.{u} m horn).domain (stage.{u} m horn 0).domain :=
  ⟨fun simplex => ⟨simplex.val, Or.inl simplex.property⟩, fun _ _ => rfl⟩

def zeroToBox : Simplicial.Map (stage.{u} m horn 0).domain (Box.{u} m horn).domain where
  apply x := ⟨x.val, x.property.elim id (fun ⟨_, below⟩ => (Nat.not_lt_zero _ below).elim)⟩
  natural _ _ := rfl

abbrev last := (m+horn.dim+1)*(m+1)

def intoLast : Simplicial.Map (Grid.{u} m horn) (stage.{u} m horn (last m horn)).domain where
  apply simplex := open Classical in
    ⟨simplex, if inside : (Box.{u} m horn).holds simplex then Or.inl inside else Or.inr ⟨inside, pairRank_bounded.{u} _⟩⟩
  natural _ _ := rfl

section Cells

variable {m horn}

structure CellIndex (rank : Nat) where
  chain : GridChain m horn
  high : chain.has (pivot chain)
  stage_eq : pairRank.{u} chain = rank

theorem CellIndex.ext {rank : Nat} {a b : CellIndex.{u} (m := m) (horn := horn) rank}
    (same : a.chain = b.chain) : a = b := by
  cases a
  cases b
  cases same
  rfl

structure CellChart {rank : Nat} (tag : CellIndex.{u} (m := m) (horn := horn) rank) where
  shape : Shape
  simplex : GridSimplex.{u} m horn shape.dim
  injective : Function.Injective (vertex simplex)
  supports : ∀ point, support simplex point ↔ tag.chain.has point
  pivot_reads : vertex simplex shape.missing = pivot tag.chain

def chart {rank : Nat} (tag : CellIndex.{u} (m := m) (horn := horn) rank) : CellChart tag := by
  let R := represent.{u} tag.chain
  have positive := upper_positive R tag.high
  cases hR : R with
  | mk n simplex injective supports =>
    rw [hR] at positive
    cases n with
    | zero => exact (Nat.not_lt_zero 0 positive).elim
    | succ n =>
      have pivotFound := (supports (pivot tag.chain)).mpr tag.high
      exact ⟨⟨n, Classical.choose pivotFound⟩, simplex, injective, supports, Classical.choose_spec pivotFound⟩

variable {rank : Nat} {tag : CellIndex.{u} (m := m) (horn := horn) rank} (cell : CellChart tag)

namespace CellChart

def cellValue (value : (SignatureSimplicialHorn.simplex.{u} cell.shape).grade d) : GridSimplex.{u} m horn d :=
  (Grid.{u} m horn).restrict value.down cell.simplex

theorem cellValue_natural {e : Nat} (a : OrdinalMap e d)
    (value : (SignatureSimplicialHorn.simplex.{u} cell.shape).grade d) :
    cell.cellValue ((SignatureSimplicialHorn.simplex.{u} cell.shape).restrict a value) =
      (Grid.{u} m horn).restrict a (cell.cellValue value) := ((Grid.{u} m horn).comp a value.down cell.simplex).symm

theorem cellValue_injective : Function.Injective (cell.cellValue (d := d)) := by
  intro first next equal
  apply ULift.ext
  apply SignatureSimplicialOrdinals.ext
  intro i
  apply cell.injective
  exact congrArg (fun simplex : GridSimplex.{u} m horn d => vertex simplex i) equal

theorem excluded : outside cell.simplex :=
  outside_of_support _ tag.chain cell.supports

theorem reads_chain : fromOutside cell.simplex cell.excluded = tag.chain :=
  GridChain.ext cell.supports

theorem top_in_stage : (stage.{u} m horn (rank+1)).holds cell.simplex := by
  refine Or.inr ⟨cell.excluded, ?_⟩
  rw [cell.reads_chain, tag.stage_eq]
  exact Nat.lt_succ_self rank

theorem other_facet (i : Fin (cell.shape.size+2)) (other : i ≠ cell.shape.missing) :
    (stage.{u} m horn rank).holds (face cell.simplex i) := by
  classical
  let F := face cell.simplex i
  by_cases inside : (Box.{u} m horn).holds F
  · exact Or.inl inside
  · right
    refine ⟨inside, ?_⟩
    have different : vertex cell.simplex i ≠ pivot tag.chain :=
      fun equal => other (cell.injective (equal.trans cell.pivot_reads.symm))
    have earlier := otherFace_earlier cell.simplex cell.injective cell.supports tag.high i different inside
    let R : Representative.{u} (upperChain tag.chain) :=
      ⟨cell.shape.dim, cell.simplex, cell.injective,
        fun point => (cell.supports point).trans (by rw [upper_fixed _ tag.high])⟩
    apply Nat.lt_of_lt_of_le _ (Nat.le_of_eq tag.stage_eq)
    apply pairRank_lt_of_earlier (represent.{u} (upperChain (fromOutside F inside))) R
    change EarlierPair (upperChain (fromOutside F inside)) (upperChain tag.chain)
      (represent.{u} (upperChain (fromOutside F inside))).degree cell.shape.dim
    rw [upper_fixed _ tag.high]
    exact earlier

theorem cellValue_boundary {value : (SignatureSimplicialHorn.simplex.{u} cell.shape).grade d}
    (within : (SignatureSimplicialHorn.subobject.{u} cell.shape).holds value) :
    (stage.{u} m horn rank).holds (cell.cellValue value) := by
  let boundaryValue : (SignatureSimplicialHorn.domain.{u} cell.shape).grade d := ⟨value, within⟩
  obtain ⟨i, other, a, generates⟩ := SignatureSimplicialHorn.generated_by_faces cell.shape boundaryValue
  have reads := congrArg (fun q : (SignatureSimplicialHorn.domain.{u} cell.shape).grade d => q.val) generates
  change (SignatureSimplicialHorn.simplex.{u} cell.shape).restrict a ⟨SignatureSimplicialHorn.omitVertex i⟩ = value at reads
  have computes := (congrArg (cell.cellValue (d := d)) reads).symm.trans
    (cell.cellValue_natural a ⟨SignatureSimplicialHorn.omitVertex i⟩)
  exact computes.symm ▸ (stage.{u} m horn rank).restrict a _ (cell.other_facet i other)

theorem supports_cell_post (value : (SignatureSimplicialHorn.simplex.{u} cell.shape).grade d) (point : Vertex m horn) :
    support (cell.cellValue value) point ↔ ∃ i, (∃ j, value.down.value j = i) ∧ vertex cell.simplex i = point := by
  refine ⟨?_, ?_⟩
  · exact fun ⟨j, reads⟩ => ⟨value.down.value j, ⟨j, rfl⟩, reads⟩
  · rintro ⟨_, ⟨j, rfl⟩, reads⟩
    exact ⟨j, reads⟩

theorem cellValue_fresh {value : (SignatureSimplicialHorn.simplex.{u} cell.shape).grade d}
    (fresh : ¬ (SignatureSimplicialHorn.subobject.{u} cell.shape).holds value) :
    ∃ excluded : outside (cell.cellValue value),
      upperChain (fromOutside (cell.cellValue value) excluded) = tag.chain := by
  have includes (i) (other : i ≠ cell.shape.missing) : ∃ j, value.down.value j = i :=
    Classical.byContradiction fun missing => fresh ⟨i, other, fun j same => missing ⟨j, same⟩⟩
  by_cases pivotCovered : ∃ j, value.down.value j = cell.shape.missing
  · have exactSupport (point) : support (cell.cellValue value) point ↔ tag.chain.has point := by
      refine ⟨fun present => (cell.supports point).mp (support_restrict_subset cell.simplex value.down point present), ?_⟩
      rintro present
      obtain ⟨i, vertexReads⟩ := (cell.supports point).mpr present
      apply (cell.supports_cell_post value point).mpr
      refine ⟨i, ?_, vertexReads⟩
      by_cases same : i = cell.shape.missing
      · exact same.symm ▸ pivotCovered
      · exact includes i same
    let excluded := outside_of_support _ tag.chain exactSupport
    exact ⟨excluded, (congrArg upperChain (GridChain.ext exactSupport)).trans (upper_fixed _ tag.high)⟩
  · have exactSupport (point) : support (cell.cellValue value) point ↔ (toggle tag.chain).has point := by
      rw [toggle_is_deletion _ tag.high]
      refine ⟨?_, ?_⟩
      · rintro ⟨j, rfl⟩
        refine ⟨(cell.supports _).mp ⟨value.down.value j, rfl⟩, fun equal => ?_⟩
        exact pivotCovered ⟨j, cell.injective (equal.trans cell.pivot_reads.symm)⟩
      · rintro ⟨present, other⟩
        obtain ⟨i, vertexReads⟩ := (cell.supports point).mpr present
        apply (cell.supports_cell_post value point).mpr
        exact ⟨i, includes i (fun same => other (vertexReads.symm.trans ((congrArg (vertex cell.simplex) same).trans cell.pivot_reads))),
          vertexReads⟩
    let excluded := outside_of_support _ (toggle tag.chain) exactSupport
    exact ⟨excluded, (congrArg upperChain (GridChain.ext exactSupport)).trans
      ((upper_toggle _).trans (upper_fixed _ tag.high))⟩

end CellChart
end Cells

end
end NatCubical.Glue.Sections.SignatureSimplicialHornGridFiltration
