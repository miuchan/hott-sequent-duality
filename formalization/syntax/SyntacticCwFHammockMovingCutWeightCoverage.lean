import SyntacticCwFHammockMovingCutWeight
import SyntacticCwFHammockMovingCutRawNames

namespace SyntacticCwF.Hammock.MovingCutWeightCoverage

open NatCubical.Glue.Sections
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open MovingCutWeight (weight retained length_bound)

universe u
noncomputable section

variable {C : SortCategory.{u,u}} (M : Marking C) (X : C.Obj)

private abbrev columns (n : Nat) := Column.marking M n
private abbrev start (n : Nat) := Column.constant M n X

private abbrev twoWord {n : Nat} {A B : Column M n}
    (f : Edge (columns M n) .forward (start M X n) A)
    (b : Edge (columns M n) .backward A B) : Word (columns M n) (start M X n) B :=
  .cons .forward f (.cons .backward b (Word.nil (M := columns M n) B))

private theorem keepsRawHead {n : Nat} (chain : RoofNerves.Nerve.Simplex (MovingCutDiagram.cospans M X) n)
    (raw : ForwardPrefixedRoofs.Shape (columns M n) (start M X n) (Column.constant M n (MovingCutWeight.home M X chain)))
    (same : MovingCutWeight.head M X chain = raw)
    (normal : (twoWord M X raw.initial raw.roof.back).IsReduced)
    (guard : Word.FinalForward.lastSign (twoWord M X raw.initial raw.roof.back) ≠ some .forward) :
    retained M X ⟨raw.roof.apex, ⟨⟨twoWord M X raw.initial raw.roof.back, normal⟩, guard⟩⟩ := by
  cases same
  let r := MovingCutWeight.head M X chain
  obtain ⟨first, _, rest⟩ := (Word.cons_reduced (d := .forward) r.initial
    (.cons .backward r.roof.back (.nil r.roof.apex))).mp normal
  have second := ((Word.cons_reduced (d := .backward) r.roof.back (.nil r.roof.apex)).mp rest).1
  exact .inr ⟨chain, first, second, rfl⟩

private theorem keepsTwoColumns {n : Nat} {A B : Column M n}
    (f : Edge (columns M n) .forward (start M X n) A)
    (b : Edge (columns M n) .backward A B)
    (normal : (twoWord M X f b).IsReduced)
    (guard : Word.FinalForward.lastSign (twoWord M X f b) ≠ some .forward) :
    retained M X ⟨B, ⟨⟨twoWord M X f b, normal⟩, guard⟩⟩ := by
  let Y := B.diagram.obj (Fin.last n)
  let raw : ForwardPrefixedRoofs.Shape (columns M n) (start M X n) (Column.constant M n Y) :=
    ⟨A, f, ⟨B, b, RepresentableDegrees.nameLast M (C.id Y)⟩⟩
  let s := MovingCutCollisions.readChart M X raw
  have arrow : s.2 = C.id Y := RepresentableDegrees.nameLast_reads M (A := B) (C.id Y)
  have same : MovingCutWeight.head M X s.1 = raw :=
    (congrArg (fun g => MovingCutCollisions.chart M X ⟨s.1, g⟩) arrow.symm).trans
      (MovingCutRawNames.chart_read M X raw)
  exact keepsRawHead M X s.1 raw same normal guard

private theorem backwardPair {D : SortCategory.{u,u}} {marks : Marking D} {A B : D.Obj}
    (word : Word marks A B) (normal : word.IsReduced)
    (guard : Word.FinalForward.lastSign word ≠ some .forward)
    (bound : word.length ≤ 2) (short : ¬ word.length ≤ 1) :
    ∃ (V : D.Obj) (f : Edge marks .forward A V) (b : Edge marks .backward V B),
      (¬ Edge.IsUnit (M := marks) (d := .forward) f) ∧ (¬ b.IsUnit) ∧
        word = .cons .forward f (.cons .backward b (.nil B)) := by
  cases word with
  | nil => exact (short (Nat.zero_le 1)).elim
  | cons d f tail =>
    cases tail with
    | nil => exact (short (Nat.le_refl 1)).elim
    | cons e b rest =>
      cases rest with
      | cons s h rest =>
        change rest.length + 1 + 1 + 1 ≤ 2 at bound
        omega
      | nil =>
        cases e with
        | forward => exact (guard rfl).elim
        | backward =>
          obtain ⟨first, distinct, suffix⟩ := (Word.cons_reduced f (.cons .backward b (.nil _))).mp normal
          cases d with
          | backward => exact (distinct rfl).elim
          | forward =>
            have second := ((Word.cons_reduced b (.nil _)).mp suffix).1
            exact ⟨_, f, b, first, second, rfl⟩

/-- Exactly the original reduced prefixes of length at most two are
    covered, in every degree. The last represented arrow is arbitrary. -/
theorem retained_iff_length {n : Nat} (q : (weight M X).shapes.grade n) :
    retained M X q ↔ (Word.FinalForward.before q).length ≤ 2 := by
  refine ⟨length_bound M X, ?_⟩
  intro bound
  by_cases short : (Word.FinalForward.before q).length ≤ 1
  · exact .inl ((MarkedRoofDiagram.shortShapes_iff_length M X q).mpr short)
  obtain ⟨tip, ⟨⟨word, normal⟩, guard⟩⟩ := q
  obtain ⟨_, f, b, _, _, rfl⟩ := backwardPair word normal guard bound short
  exact keepsTwoColumns M X f b normal guard

theorem outside_iff {n : Nat} (q : (weight M X).shapes.grade n) :
    ¬ (MovingCutWeight.shapes M X).holds q ↔ 3 ≤ (Word.FinalForward.before q).length := by
  change ¬ retained M X q ↔ _
  rw [retained_iff_length]
  omega

end
end SyntacticCwF.Hammock.MovingCutWeightCoverage
