import CubicalRecursiveKanJudgements

namespace NatCubical.Glue.Sections.AnnotatedJudgementCheck.RawBox

open BoundSides (CubeSub)

variable {source target : Language} {d : Nat}

abbrev Covered (raw : RawBox source target d) (sub : CubeSub d e) : Prop :=
  ∃ row ∈ raw.rows, (Extent.formula row.guard).holds sub

abbrev rowAt (row : Row source d) (sub : CubeSub d e) : source.family.At (e+1) :=
  source.family.restrict (source.denote row.line) sub.lift

/-- The two written presentations need no matching list structure.
Their extents agree on every generalized cube, and their whole
composition lines agree wherever a row from each is available. -/
structure CoverReplacement (first next : RawBox source target d) : Prop where
  base : target.denote first.parameter = target.denote next.parameter
  cap : source.denote first.cap = source.denote next.cap
  coverage : ∀ {e} (sub : CubeSub d e), first.Covered sub ↔ next.Covered sub
  agrees : ∀ {e} (sub : CubeSub d e) (oldRow : Row source d) (_ : oldRow ∈ first.rows)
    (newRow : Row source d) (_ : newRow ∈ next.rows),
    (Extent.formula oldRow.guard).holds sub → (Extent.formula newRow.guard).holds sub →
    rowAt oldRow sub = rowAt newRow sub

namespace CoverReplacement

variable {first next : RawBox source target d} {over : CodedMap source target}

theorem symm (comparison : CoverReplacement first next) : CoverReplacement next first :=
  ⟨comparison.base.symm, comparison.cap.symm, fun sub => (comparison.coverage sub).symm,
    fun sub left inLeft right inRight onLeft onRight =>
      (comparison.agrees sub right inRight left inLeft onRight onLeft).symm⟩

private theorem read_row (comparison : CoverReplacement first next) (old : Checked over first)
    (sub : CubeSub d e) (active : old.box.extent.holds sub) (row : Row source d)
    (listed : row ∈ next.rows) (onRow : (Extent.formula row.guard).holds sub) :
    old.box.side.value sub active = rowAt row sub := by
  obtain ⟨oldRow, oldListed, onOldRow⟩ := (old.extent_exact sub).mp active
  exact (old.row_exact sub active oldRow oldListed onOldRow).trans
    (comparison.agrees sub oldRow oldListed row listed onOldRow onRow)

private theorem active_old (comparison : CoverReplacement first next) (old : Checked over first)
    (sub : CubeSub d e) (row : Row source d) (listed : row ∈ next.rows)
    (onRow : (Extent.formula row.guard).holds sub) : old.box.extent.holds sub :=
  (old.extent_exact sub).mpr ((comparison.coverage sub).mpr ⟨row, listed, onRow⟩)

/-- Only local matches are needed to construct the comparison from a
checked source. Existing source overlap equations compare every other
old row to the chosen local match. -/
theorem of_matches (old : Checked over first)
    (base : target.denote first.parameter = target.denote next.parameter)
    (cap : source.denote first.cap = source.denote next.cap)
    (coverage : ∀ {e} (sub : CubeSub d e), first.Covered sub → next.Covered sub)
    (readMatch : ∀ {e} (sub : CubeSub d e) (row : Row source d) (_ : row ∈ next.rows),
      (Extent.formula row.guard).holds sub →
      ∃ other ∈ first.rows, (Extent.formula other.guard).holds sub ∧ rowAt other sub = rowAt row sub) :
    CoverReplacement first next := by
  refine ⟨base, cap, ?_, ?_⟩
  · intro e sub
    refine ⟨coverage sub, ?_⟩
    rintro ⟨row, listed, onRow⟩
    obtain ⟨other, present, exposed, _⟩ := readMatch sub row listed onRow
    exact ⟨other, present, exposed⟩
  · intro e sub left leftListed right rightListed onLeft onRight
    obtain ⟨matched, listed, active, equal⟩ := readMatch sub right rightListed onRight
    have full := (old.extent_exact sub).mpr ⟨left, leftListed, onLeft⟩
    exact (old.row_exact sub full left leftListed onLeft).symm.trans
      ((old.row_exact sub full matched listed active).trans equal)

/-- Rechecking needs only the old certified box; each new boundary
equation is pulled back from that box by the whole-line comparison. -/
theorem valid (comparison : CoverReplacement first next) (old : Checked over first) :
    Valid over next := by
  have base := old.parameter_exact.trans comparison.base
  have cap := old.cap_exact.trans comparison.cap
  constructor
  · rw [← base, ← cap]
    exact old.box.capAt
  · intro row listed e sub onRow
    have exposed := comparison.active_old old sub row listed onRow
    have reads := comparison.read_row old sub exposed row listed onRow
    change source.family.restrict (rowAt row sub) (CubeSub.close false) =
      source.family.restrict (source.denote next.cap) sub
    rw [← reads, ← cap]
    exact old.box.lower sub exposed
  · intro row listed e sub onRow
    have exposed := comparison.active_old old sub row listed onRow
    have reads := comparison.read_row old sub exposed row listed onRow
    change over.map.apply (rowAt row sub) = target.family.restrict (target.denote next.parameter) sub.lift
    rw [← reads, ← base]
    exact old.box.sideAt sub exposed
  · apply List.pairwise_iff_getElem.mpr
    intro i j hi hj _ e sub onLeft onRight
    have leftListed := List.getElem_mem hi
    have rightListed := List.getElem_mem hj
    have exposed := comparison.active_old old sub _ leftListed onLeft
    exact (comparison.read_row old sub exposed _ leftListed onLeft).symm.trans
      (comparison.read_row old sub exposed _ rightListed onRight)

theorem check_eq (comparison : CoverReplacement first next) (over : CodedMap source target) :
    first.check over = next.check over := by
  apply Bool.eq_iff_iff.mpr
  exact ⟨fun accepted => (next.check_iff over).mpr (comparison.valid (first.certify over accepted)),
    fun accepted => (first.check_iff over).mpr (comparison.symm.valid (next.certify over accepted))⟩

theorem box_eq (comparison : CoverReplacement first next)
    (old : Checked over first) (new : Checked over next) : old.box = new.box := by
  refine Box.ext_components (old.parameter_exact.trans (comparison.base.trans new.parameter_exact.symm))
    ?_ (old.cap_exact.trans (comparison.cap.trans new.cap_exact.symm)) ?_
  · apply Extent.ext_holds
    intro e sub
    exact (old.extent_exact sub).trans ((comparison.coverage sub).trans (new.extent_exact sub).symm)
  · intro e sub oldActive newActive
    obtain ⟨row, listed, onRow⟩ := (new.extent_exact sub).mp newActive
    exact (comparison.read_row old sub oldActive row listed onRow).trans
      (new.row_exact sub newActive row listed onRow).symm

end CoverReplacement
end NatCubical.Glue.Sections.AnnotatedJudgementCheck.RawBox

namespace NatCubical.Glue.Sections.RecursiveKanJudgements

open AnnotatedJudgementCheck (Language RawBox)
open ScheduledRussellProducts (Small)

variable {target : Language} {type : Small target.family} {codes : Codes target type}

theorem Kernel.result_cover (kernel : Kernel codes) {first next : RawBox codes.language target d}
    (accepted : first.Valid codes.projection) (comparison : first.CoverReplacement next) :
    ∃ checked : next.Valid codes.projection,
      codes.denote (kernel.result next checked) = codes.denote (kernel.result first accepted) := by
  let old := first.certify codes.projection ((first.check_iff codes.projection).mpr accepted)
  have checked := comparison.valid old
  refine ⟨checked, ?_⟩
  let new := next.certify codes.projection ((next.check_iff codes.projection).mpr checked)
  have equal := comparison.box_eq old new
  exact (kernel.result_exact _ _).trans
    ((type.kan.compose_equal equal.symm _ _).trans (kernel.result_exact _ _).symm)

theorem Kernel.finish_cover (kernel : Kernel codes) {base newBase : target.Code (d+1)}
    {cap newCap : codes.Field d} {rows newRows : codes.RowFields d}
    (accepted : RawBox.Valid codes.projection ⟨base, cap.code, rows.rows⟩)
    (comparison : RawBox.CoverReplacement
      (⟨base, cap.code, rows.rows⟩ : RawBox codes.language target d)
      ⟨newBase, newCap.code, newRows.rows⟩) :
    ∃ checked : RawBox.Valid codes.projection ⟨newBase, newCap.code, newRows.rows⟩,
      codes.denote (kernel.finish newBase newCap newRows checked).code =
        codes.denote (kernel.finish base cap rows accepted).code :=
  kernel.result_cover accepted comparison

end NatCubical.Glue.Sections.RecursiveKanJudgements

namespace NatCubical.Glue.Sections.AnnotatedJudgementCheck.RawBox.CoverReplacementExample

open BoundSides (CubeSub)

private def positive : Row natLanguage 1 := ⟨.literal 0 true, .next (.numeral 6)⟩
private def negative : Row natLanguage 1 := ⟨.literal 0 false, .numeral 7⟩
private def joined : Row natLanguage 1 := ⟨.join positive.guard negative.guard, .numeral 7⟩

private def original : RawBox natLanguage terminalLanguage 1 :=
  ⟨(), .numeral 7, [joined]⟩

private def refined : RawBox natLanguage terminalLanguage 1 :=
  ⟨(), .next (.numeral 6), [negative, positive, negative]⟩

private theorem joined_holds (sub : CubeSub 1 e) :
    (Extent.formula joined.guard).holds sub ↔
      (Extent.formula positive.guard).holds sub ∨ (Extent.formula negative.guard).holds sub := by
  change (Extent.formula (.join positive.guard negative.guard)).holds sub ↔ _
  rw [← Extent.formula_union]

/-- Splitting a face, reordering the sides, and duplicating a side
preserves the actual box even with different equal-valued codes. -/
theorem split_duplicate : original.CoverReplacement refined := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro e sub
    constructor
    · rintro ⟨row, listed, active⟩
      have equal : row = joined := List.mem_singleton.mp listed
      subst row
      rcases (joined_holds sub).mp active with left | right
      · exact ⟨positive, by simp [refined], left⟩
      · exact ⟨negative, by simp [refined], right⟩
    · rintro ⟨row, listed, active⟩
      refine ⟨joined, List.mem_singleton_self _, (joined_holds sub).mpr ?_⟩
      simp only [refined, List.mem_cons, List.not_mem_nil, or_false] at listed
      rcases listed with rfl | rfl | rfl
      · exact Or.inr active
      · exact Or.inl active
      · exact Or.inr active
  · intro e sub old listed row present _ _
    have equal : old = joined := List.mem_singleton.mp listed
    subst old
    simp only [refined, List.mem_cons, List.not_mem_nil, or_false] at present
    rcases present with rfl | rfl | rfl <;> rfl

#guard original.check natOver
#guard refined.check natOver
#guard original.rows.length == 1 && refined.rows.length == 3

theorem split_duplicate_box :
    (original.certify natOver (by rfl)).box = (refined.certify natOver (by rfl)).box :=
  split_duplicate.box_eq _ _

end NatCubical.Glue.Sections.AnnotatedJudgementCheck.RawBox.CoverReplacementExample
