import CubicalAnnotatedJudgementCheck
import CubicalGeneratedGuardComparison

namespace NatCubical.Glue.Sections.CheckedBoxComparison

open BoundSides (CubeSub Dimension)
open AnnotatedJudgementCheck (Language CodedMap RawBox Row)

variable {source target : Language} {coded : CodedMap source target}

def cover : List (Row source d) → Dimension d
  | [] => .bottom
  | row :: rest => .join row.guard (cover rest)

theorem cover_iff (rows : List (Row source d)) (sub : CubeSub d e) :
    (Extent.formula (cover rows)).holds sub ↔
      ∃ row ∈ rows, (Extent.formula row.guard).holds sub := by
  induction rows with
  | nil =>
    exact ⟨fun impossible => False.elim (Bool.noConfusion impossible), fun ⟨_, mem, _⟩ => False.elim (by cases mem)⟩
  | cons row rest ih =>
    rw [cover, ← Extent.formula_union]
    change (Extent.formula row.guard).holds sub ∨ (Extent.formula (cover rest)).holds sub ↔ _
    rw [ih]
    constructor
    · rintro (here | ⟨other, member, elsewhere⟩)
      · exact ⟨row, List.mem_cons_self, here⟩
      · exact ⟨other, List.mem_cons_of_mem _ member, elsewhere⟩
    · rintro ⟨other, member, exposed⟩
      rcases List.mem_cons.mp member with rfl | later
      · exact .inl exposed
      · exact .inr ⟨other, later, exposed⟩

private def inclusion (first next : List (Row source d)) : Bool :=
  GeneratedGuard.checkInclusion (.face (cover first)) (.face (cover next))

private theorem inclusion_iff (first next : List (Row source d)) : inclusion first next = true ↔
    ∀ {e} (sub : CubeSub d e),
      (∃ row ∈ first, (Extent.formula row.guard).holds sub) →
      (∃ row ∈ next, (Extent.formula row.guard).holds sub) := by
  rw [inclusion, GeneratedGuard.checkInclusion_iff]
  constructor
  · intro h e sub active
    exact (cover_iff next sub).mp (h sub ((cover_iff first sub).mpr active))
  · intro h e sub active
    exact (cover_iff next sub).mpr (h sub ((cover_iff first sub).mp active))

private def cross (first next : List (Row source d)) : Bool :=
  first.all fun left => next.all fun right =>
    source.linesEqualOn left.line right.line (.meet left.guard right.guard)

private theorem cross_iff (first next : List (Row source d)) : cross first next = true ↔
    ∀ left ∈ first, ∀ right ∈ next, ∀ {e} (sub : CubeSub d e),
      (Extent.formula left.guard).holds sub → (Extent.formula right.guard).holds sub →
      source.family.restrict (source.denote left.line) sub.lift =
        source.family.restrict (source.denote right.line) sub.lift := by
  simp only [cross, List.all_eq_true]
  constructor
  · intro ready left inLeft right inRight e sub here there
    apply (source.linesEqualOn_iff left.line right.line _).mp (ready left inLeft right inRight) sub
    rw [← Extent.formula_intersection]
    exact ⟨here, there⟩
  · intro agrees left inLeft right inRight
    apply (source.linesEqualOn_iff left.line right.line _).mpr
    intro e sub active
    rw [← Extent.formula_intersection] at active
    exact agrees left inLeft right inRight sub active.1 active.2

/-- Compare finite presentations by their cap, base line, union of
written faces, and whole side lines on every intersection. -/
def compare (first next : RawBox source target d) : Bool :=
  target.equal first.parameter next.parameter &&
    (source.equal first.cap next.cap &&
      (inclusion first.rows next.rows && (inclusion next.rows first.rows && cross first.rows next.rows)))

private theorem same_side {family context : Presheaf.{0}} {over : Map family context} {first next : Box over d} (equal : first = next) (sub : CubeSub d e)
    (here : first.extent.holds sub) (there : next.extent.holds sub) :
    first.side.value sub here = next.side.value sub there := by
  subst next
  rfl

/-- Accepted finite presentations compare equal exactly when they
compile to the same actual open box, without choosing a cover order. -/
theorem compare_iff_box {first next : RawBox source target d} (left : RawBox.Checked coded first)
    (right : RawBox.Checked coded next) : compare first next = true ↔ left.box = right.box := by
  simp only [compare, Bool.and_eq_true, target.equal_iff, source.equal_iff, inclusion_iff, cross_iff]
  constructor
  · rintro ⟨parameter, cap, forward, backward, crossRows⟩
    refine Box.ext_components ?_ ?_ ?_ ?_
    · exact left.parameter_exact.trans (parameter.trans right.parameter_exact.symm)
    · apply Extent.ext_holds
      intro e sub
      exact ⟨fun active => (right.extent_exact sub).mpr (forward sub ((left.extent_exact sub).mp active)),
        fun active => (left.extent_exact sub).mpr (backward sub ((right.extent_exact sub).mp active))⟩
    · exact left.cap_exact.trans (cap.trans right.cap_exact.symm)
    · intro e sub here there
      obtain ⟨l, inLeft, activeLeft⟩ := (left.extent_exact sub).mp here
      obtain ⟨r, inRight, activeRight⟩ := (right.extent_exact sub).mp there
      rw [left.row_exact sub here l inLeft activeLeft, right.row_exact sub there r inRight activeRight]
      exact crossRows l inLeft r inRight sub activeLeft activeRight
  · intro same
    refine ⟨left.parameter_exact.symm.trans ((congrArg Box.parameter same).trans right.parameter_exact),
      left.cap_exact.symm.trans ((congrArg Box.cap same).trans right.cap_exact), ?_, ?_, ?_⟩
    · intro e sub active
      exact (right.extent_exact sub).mp (same ▸ (left.extent_exact sub).mpr active)
    · intro e sub active
      exact (left.extent_exact sub).mp (same.symm ▸ (right.extent_exact sub).mpr active)
    · intro l inLeft r inRight e sub activeLeft activeRight
      have here := (left.extent_exact sub).mpr ⟨l, inLeft, activeLeft⟩
      have there := (right.extent_exact sub).mpr ⟨r, inRight, activeRight⟩
      exact ((left.row_exact sub here l inLeft activeLeft).symm.trans
        (same_side same sub here there)).trans (right.row_exact sub there r inRight activeRight)

theorem compare_reindex {first next : RawBox source target d} (left : RawBox.Checked coded first)
    (right : RawBox.Checked coded next) (same : compare first next = true) (sub : CubeSub d e)
    (leftPull : RawBox.Checked coded (first.reindex sub)) (rightPull : RawBox.Checked coded (next.reindex sub)) :
    compare (first.reindex sub) (next.reindex sub) = true := by
  apply (compare_iff_box leftPull rightPull).mpr
  rw [left.reindex_box sub leftPull, right.reindex_box sub rightPull, (compare_iff_box left right).mp same]

theorem compare_iff_interpretedBox {first next : RawBox source target d} (left : RawBox.Checked coded first)
    (right : RawBox.Checked coded next)
    {family context : Presheaf.{0}} {over : Map family context} {parameter : Map target.family context}
    (model : FamilyMap coded.map over parameter)
    (reflectParameter : ∀ {size} {x y : target.family.At size}, parameter.apply x = parameter.apply y → x = y)
    (reflectValue : ∀ {size} {x y : source.family.At size}, model.value.apply x = model.value.apply y → x = y) :
    compare first next = true ↔ model.mapBox left.box = model.mapBox right.box := by
  rw [compare_iff_box left right]
  constructor
  · exact congrArg model.mapBox
  · intro same
    refine Box.ext_components ?_ ?_ ?_ ?_
    · exact reflectParameter (congrArg Box.parameter same)
    · exact congrArg (fun box : Box over d => box.extent) same
    · exact reflectValue (congrArg Box.cap same)
    · intro e sub here there
      exact reflectValue (same_side same sub here there)

/-- In any actual Kan family, equality of accepted presentations
implies equality of the chosen result. The interpretation need not
reflect equality for this direction. -/
theorem compare_compose {first next : RawBox source target d} (left : RawBox.Checked coded first)
    (right : RawBox.Checked coded next) (same : compare first next = true)
    {family context : Presheaf.{0}} {over : Map family context} {parameter : Map target.family context}
    (interpretation : FamilyMap coded.map over parameter) (kan : Kan Cofibrations.original over) :
    kan.compose (interpretation.mapBox left.box) left.allowed =
      kan.compose (interpretation.mapBox right.box) right.allowed :=
  kan.compose_equal (congrArg interpretation.mapBox ((compare_iff_box left right).mp same)) _ _

namespace Example

open AnnotatedJudgementCheck (natLanguage terminalLanguage natOver NatCode)

private def low : Dimension 1 := .literal 0 false
private def high : Dimension 1 := .literal 0 true

private def splitRows : RawBox natLanguage terminalLanguage 1 :=
  ⟨(), .numeral 3, [⟨low, .numeral 3⟩, ⟨high, .numeral 3⟩]⟩

private def merged : RawBox natLanguage terminalLanguage 1 :=
  ⟨(), .numeral 3, [⟨.join high low, .next (.numeral 2)⟩]⟩

#guard splitRows.check natOver
#guard merged.check natOver
#guard compare splitRows merged
#guard !compare splitRows { merged with rows := [⟨low, .numeral 3⟩] }

end Example
end NatCubical.Glue.Sections.CheckedBoxComparison
