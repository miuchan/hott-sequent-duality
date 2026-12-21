import SyntacticCwFHammockIdentitySubsets
import SyntacticCwFHammockReductionUniversal
import SyntacticCwFHoTTJudgmentalHammockComparison

namespace SyntacticCwF.Hammock.RoofWords

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers
  (Cocycle)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves

open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Inverse)
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)

universe u
variable {C : SortCategory.{u,u}} (M : Marking C) (X Y : C.Obj)
variable (refinementMarked : ∀ {first next : Cocycle (D := C) M.weak X Y},
  (move : Cocycle.Refinement M.weak first next) → M.weak move.value)

abbrev twoSigns : List Direction := [.backward, .forward]

private structure TwoColumns {D : SortCategory.{u,u}} (mark : Marking D) {P Q : D.Obj}
    (word : Word mark P Q) where
  middle : D.Obj
  left : Edge mark .backward P middle
  right : Edge mark .forward middle Q
  exactWord : word = .cons .backward left (.cons .forward right (.nil Q))

private def split {D : SortCategory.{u,u}} {mark : Marking D} {P Q : D.Obj} (word : Word mark P Q) :
    FixedShapes.wordSigns word = twoSigns → TwoColumns mark word := by
  cases word with
  | nil =>
    intro signs
    simp [FixedShapes.wordSigns, twoSigns] at signs
  | cons first left tail =>
    cases first with
    | forward =>
      intro signs
      simp [FixedShapes.wordSigns, twoSigns] at signs
    | backward =>
      cases tail with
      | nil =>
        intro signs
        simp [FixedShapes.wordSigns, twoSigns] at signs
      | cons next right rest =>
        cases next with
        | backward =>
          intro signs
          simp [FixedShapes.wordSigns, twoSigns] at signs
        | forward =>
          cases rest with
          | nil => exact fun _ => ⟨_, left, right, rfl⟩
          | cons =>
            intro signs
            simp [FixedShapes.wordSigns, twoSigns] at signs

private def readChart {n : Nat} (point : (IdentitySubsets.chart M X Y twoSigns).grade n) :
    Nerve.Simplex (Cocycle.category M.weak X Y) n :=
  let parts := split point.val point.property
  read M M.weak parts.middle parts.left.val parts.right parts.left.property

/-- Route the unmodified roofs to the fixed two-column chart before any
    columns are removed or fused. -/
def twoColumnMap :
    Simplicial.Map (Simplicial.nerve (Cocycle.category M.weak X Y)) (IdentitySubsets.chart M X Y twoSigns) where
  apply simplex := ⟨word M M.weak refinementMarked (fun _ marked => marked) simplex, rfl⟩
  natural shape simplex := Subtype.ext (word_restrict M M.weak refinementMarked (fun _ marked => marked) simplex shape).symm

private theorem twoColumn_reads {n : Nat} (point : (IdentitySubsets.chart M X Y twoSigns).grade n) :
    (twoColumnMap M X Y refinementMarked).apply (readChart M X Y point) = point := by
  let parts := split point.val point.property
  exact Subtype.ext parts.exactWord.symm

private theorem readChart_reads {n : Nat} (simplex : Nerve.Simplex (Cocycle.category M.weak X Y) n) :
    readChart M X Y ((twoColumnMap M X Y refinementMarked).apply simplex) = simplex :=
  read_word M M.weak refinementMarked simplex

/-- The strict nerve of original weak roofs is exactly the unnormalized
    backward–forward chart, including every marked vertical refinement. -/
def twoColumnInverse : Inverse (E := Simplicial.category) (twoColumnMap M X Y refinementMarked) := by
  let route := twoColumnMap M X Y refinementMarked
  have injective {n} : Function.Injective (route.apply (n := n)) := fun {_ _} same =>
    (readChart_reads M X Y refinementMarked _).symm.trans
      ((congrArg (readChart M X Y) same).trans (readChart_reads M X Y refinementMarked _))
  let back : Simplicial.Map (IdentitySubsets.chart M X Y twoSigns) (Simplicial.nerve (Cocycle.category M.weak X Y)) :=
    ⟨readChart M X Y, fun shape point => injective
      ((twoColumn_reads M X Y refinementMarked _).trans
        (((route.natural shape (readChart M X Y point)).trans
          (congrArg _ (twoColumn_reads M X Y refinementMarked point))).symm))⟩
  exact ⟨back, Simplicial.Map.ext (readChart_reads M X Y refinementMarked),
    Simplicial.Map.ext (twoColumn_reads M X Y refinementMarked)⟩

def forgetChart : Simplicial.Map (IdentitySubsets.chart M X Y twoSigns) (rawMappingSpace M X Y) :=
  ⟨Subtype.val, fun _ _ => rfl⟩

/-- After normalization, the two-column chart inclusion is the original
    roof-to-hammock map in every simplicial degree. -/
theorem throughTwoColumn :
    (twoColumnMap M X Y refinementMarked).thenMap ((forgetChart M X Y).thenMap (normalization M X Y)) =
      toHammock M M.weak refinementMarked (fun _ marked => marked) := rfl

end SyntacticCwF.Hammock.RoofWords
