import CubicalCheckedRussellComposition

namespace NatCubical.Glue.Sections.CheckedRussellComposition

open BoundSides (CubeSub)
open AnnotatedJudgementCheck (Language CodedMap RawBox terminalLanguage)
open Russell (universeProjection universeKan)

universe u

variable {leftSource rightSource : Language}
variable {leftOver : CodedMap leftSource terminalLanguage} {rightOver : CodedMap rightSource terminalLanguage}
variable {leftRaw : RawBox leftSource terminalLanguage d} {rightRaw : RawBox rightSource terminalLanguage d}

/-- Compare written presentations after interpretation, even when their source languages
or row decompositions differ. A cross-overlap compares the whole side with the
composition dimension still free. -/
structure PresentationAgreement (leftInterpret : Interpretation.{u} leftSource)
    (rightInterpret : Interpretation.{u} rightSource) (leftRaw : RawBox leftSource terminalLanguage d)
    (rightRaw : RawBox rightSource terminalLanguage d) : Prop where
  cap : leftInterpret.apply (leftSource.denote leftRaw.cap) = rightInterpret.apply (rightSource.denote rightRaw.cap)
  extent : ∀ {e} (sub : CubeSub d e),
    (∃ row ∈ leftRaw.rows, (Extent.formula row.guard).holds sub) ↔
      (∃ row ∈ rightRaw.rows, (Extent.formula row.guard).holds sub)
  side : ∀ leftRow ∈ leftRaw.rows, ∀ rightRow ∈ rightRaw.rows, ∀ {e} (sub : CubeSub d e),
    (Extent.formula leftRow.guard).holds sub → (Extent.formula rightRow.guard).holds sub →
      interpretedLine leftInterpret leftRow sub = interpretedLine rightInterpret rightRow sub

private theorem interpretedBox_cap {source : Language} {over : CodedMap source terminalLanguage}
    {raw : RawBox source terminalLanguage d} (interpret : Interpretation.{u} source)
    (checked : RawBox.Checked over raw) :
    (interpretedBox interpret checked).cap = interpret.apply (source.denote raw.cap) :=
  congrArg (fun cap => interpret.apply cap) checked.cap_exact

private theorem interpretedBox_row {source : Language} {over : CodedMap source terminalLanguage}
    {raw : RawBox source terminalLanguage d} (interpret : Interpretation.{u} source)
    (checked : RawBox.Checked over raw) (sub : CubeSub d e)
    (active : (interpretedBox interpret checked).extent.holds sub)
    (row : AnnotatedJudgementCheck.Row source d) (listed : row ∈ raw.rows)
    (onRow : (Extent.formula row.guard).holds sub) :
    (interpretedBox interpret checked).side.value sub active = interpretedLine interpret row sub := by
  change interpret.apply (checked.box.side.value sub active) = _
  rw [checked.row_exact sub active row listed onRow]
  exact (interpret.natural (source.denote row.line) sub.lift).symm

private theorem box_side_of_eq {first next : Box universeProjection.{u} d} (same : first = next)
    (sub : CubeSub d e) (firstActive : first.extent.holds sub) (nextActive : next.extent.holds sub) :
    first.side.value sub firstActive = next.side.value sub nextActive := by
  subst next
  rfl

/-- Agreement of the interpreted cap, coverage, and whole lines is precisely equality
of the actual boxes. The individual checks can use different presentations of the extent. -/
theorem interpretedBox_eq_iff {leftInterpret : Interpretation.{u} leftSource}
    {rightInterpret : Interpretation.{u} rightSource}
    (left : RawBox.Checked leftOver leftRaw) (right : RawBox.Checked rightOver rightRaw) :
    interpretedBox leftInterpret left = interpretedBox rightInterpret right ↔
      PresentationAgreement leftInterpret rightInterpret leftRaw rightRaw := by
  constructor
  · intro same
    constructor
    · exact (interpretedBox_cap leftInterpret left).symm.trans
        ((congrArg Box.cap same).trans (interpretedBox_cap rightInterpret right))
    · intro e sub
      exact (left.extent_exact sub).symm.trans
        ((Iff.of_eq (congrArg (fun box : Box universeProjection.{u} d => box.extent.holds sub) same)).trans
          (right.extent_exact sub))
    · intro leftRow leftListed rightRow rightListed e sub onLeft onRight
      have leftActive := (left.extent_exact sub).mpr ⟨leftRow, leftListed, onLeft⟩
      have rightActive := (right.extent_exact sub).mpr ⟨rightRow, rightListed, onRight⟩
      exact (interpretedBox_row leftInterpret left sub leftActive leftRow leftListed onLeft).symm.trans
        ((box_side_of_eq same sub leftActive rightActive).trans
          (interpretedBox_row rightInterpret right sub rightActive rightRow rightListed onRight))
  · intro agrees
    refine Box.ext_components (Unit.ext _ _) (Extent.ext_holds fun sub => ?_) ?_ ?_
    · exact (left.extent_exact sub).trans ((agrees.extent sub).trans (right.extent_exact sub).symm)
    · exact (interpretedBox_cap leftInterpret left).trans (agrees.cap.trans (interpretedBox_cap rightInterpret right).symm)
    · intro e sub leftActive rightActive
      obtain ⟨leftRow, leftListed, onLeft⟩ := (left.extent_exact sub).mp leftActive
      obtain ⟨rightRow, rightListed, onRight⟩ := (right.extent_exact sub).mp rightActive
      exact (interpretedBox_row leftInterpret left sub leftActive leftRow leftListed onLeft).trans
        ((agrees.side leftRow leftListed rightRow rightListed sub onLeft onRight).trans
          (interpretedBox_row rightInterpret right sub rightActive rightRow rightListed onRight).symm)

namespace PresentationAgreement

variable {leftInterpret : Interpretation.{u} leftSource} {rightInterpret : Interpretation.{u} rightSource}
variable (agrees : PresentationAgreement leftInterpret rightInterpret leftRaw rightRaw)
variable (left : RawBox.Checked leftOver leftRaw) (right : RawBox.Checked rightOver rightRaw)

include agrees left right

theorem code_eq : (compile leftInterpret left).canonical.code = (compile rightInterpret right).canonical.code := by
  rw [(compile leftInterpret left).canonical.selected, (compile rightInterpret right).canonical.selected]
  exact universeKan.compose_equal ((interpretedBox_eq_iff left right).mpr agrees) _ _

/-- Equality of the entire decoded family includes its chosen Kan operation. -/
theorem decoded_eq : (compile leftInterpret left).canonical.decoded = (compile rightInterpret right).canonical.decoded := by
  rw [(compile leftInterpret left).canonical.decodedCode, (compile rightInterpret right).canonical.decodedCode]
  exact agrees.code_eq left right

/-- Both checked presentations may be rechecked independently after any cube substitution.
The resulting agreement supplies the same code and decoded-family equalities there. -/
theorem reindex (sub : CubeSub d e) (leftPulled : RawBox.Checked leftOver (leftRaw.reindex sub))
    (rightPulled : RawBox.Checked rightOver (rightRaw.reindex sub)) :
    PresentationAgreement leftInterpret rightInterpret (leftRaw.reindex sub) (rightRaw.reindex sub) := by
  apply (interpretedBox_eq_iff leftPulled rightPulled).mp
  rw [interpretedBox_reindex leftInterpret left sub leftPulled,
    interpretedBox_reindex rightInterpret right sub rightPulled, (interpretedBox_eq_iff left right).mpr agrees]

end PresentationAgreement

namespace Example

open BoundSides (Dimension)
open AnnotatedJudgementCheck (natLanguage natOver)
open PresheafNat (fibrantNat terminal)

private def low : Dimension 1 := .literal 0 false
private def high : Dimension 1 := .literal 0 true

private def splitBox : RawBox natLanguage terminalLanguage 1 :=
  ⟨(), .numeral 3, [⟨low, .numeral 3⟩, ⟨high, .numeral 3⟩]⟩

private def mergedBox : RawBox terminalLanguage terminalLanguage 1 :=
  ⟨(), (), [⟨.join low high, ()⟩]⟩

private def terminalOver : CodedMap terminalLanguage terminalLanguage :=
  ⟨Map.identityMap terminal, fun _ => (), fun _ => rfl⟩

private def splitChecked : RawBox.Checked natOver splitBox :=
  splitBox.certify natOver (by decide +kernel)

private def mergedChecked : RawBox.Checked terminalOver mergedBox :=
  mergedBox.certify terminalOver (by decide +kernel)

private def terminalInterpret : Interpretation.{0} terminalLanguage := fibrantNat.classify
private def splitInterpret : Interpretation.{0} natLanguage := natOver.map.thenMap terminalInterpret

private theorem agreement : PresentationAgreement splitInterpret terminalInterpret splitBox mergedBox := by
  constructor
  · rfl
  · intro e sub
    simp [splitBox, mergedBox, ← Extent.formula_union, Extent.union]
  · intros
    rfl

/-- A two-row numeral presentation and a one-row terminal presentation
compute the same decoded fibrant family under their respective interpretations. -/
theorem split_and_merged_decoded :
    (compile splitInterpret splitChecked).canonical.decoded =
      (compile terminalInterpret mergedChecked).canonical.decoded :=
  agreement.decoded_eq splitChecked mergedChecked

end Example

end NatCubical.Glue.Sections.CheckedRussellComposition
