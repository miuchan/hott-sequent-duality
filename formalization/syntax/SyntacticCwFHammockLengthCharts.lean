import SyntacticCwFHammockLengthFiltration
import SyntacticCwFHammockFixedShapeWordInjection

namespace SyntacticCwF.Hammock.LengthFiltration

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Inverse)
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)
open FixedShapes (nerveWord wordSigns wordDirection)

universe u v

variable {C : SortCategory.{u,u}} (M : Marking C) (X Y : C.Obj) (length : Nat)

/-- All sign charts of one length, each the nerve of its original
    strict ladder category. -/
def charts : Simplicial.{u} :=
  Simplicial.sum (fun sign : ULift.{u} (Fin length → Direction) =>
    Simplicial.nerve (FixedShapes.category M sign.down X Y))

theorem nerveWord_length {n : Nat} {sign : Fin length → Direction}
    (simplex : (Simplicial.nerve (FixedShapes.category M sign X Y)).grade n) : (nerveWord simplex).length = length := by
  have reads := congrArg List.length (FixedShapes.nerveWord_signs simplex)
  exact (FixedShapes.wordSigns_length _).symm.trans (reads.trans List.length_ofFn)

/-- Regard the original numbered ladders as the word cells in the
    length filtration, respecting all operators before reduction. -/
def chartWords : Simplicial.Map (charts M X Y length) (wordsOfLength M X Y length) where
  apply simplex := ⟨nerveWord simplex.2, nerveWord_length M X Y length simplex.2⟩
  natural shape simplex := Subtype.ext (FixedShapes.nerveWord_restrict simplex.2 shape).symm

private theorem recoverChart {n : Nat} (word : Raw M X Y n) :
    ∃ sign : Fin word.length → Direction, ∃ simplex : (Simplicial.nerve (FixedShapes.category M sign X Y)).grade n,
      nerveWord simplex = word := by
  let diagram := FixedShapes.ofWord word
  refine ⟨wordDirection word, FixedShapes.read diagram, ?_⟩
  exact (congrArg FixedShapes.toWord (FixedShapes.transpose_read diagram)).trans
    (FixedShapes.toWord_ofWord word)

/-- The numbered sign charts cover every actual word of this length,
    with all of its original columns. -/
theorem chartWords_surjective (n : Nat) :
    Function.Surjective ((chartWords M X Y length).apply (n := n)) := by
  intro w
  obtain ⟨word, size⟩ := w
  cases size
  obtain ⟨sign, simplex, reads⟩ := recoverChart M X Y word
  exact ⟨⟨⟨sign⟩, simplex⟩, Subtype.ext reads⟩

/-- Serialization recovers the original sign chart and every ladder. -/
theorem chartWords_injective (n : Nat) :
    Function.Injective ((chartWords M X Y length).apply (n := n)) := by
  rintro ⟨⟨first⟩, source⟩ ⟨⟨next⟩, target⟩ equality
  have words : FixedShapes.toWord (FixedShapes.transpose source) =
      FixedShapes.toWord (FixedShapes.transpose target) :=
    congrArg Subtype.val equality
  have signs : first = next := FixedShapes.signs_eq_of_toWord_eq words
  subst next
  have diagrams := FixedShapes.toWord_injective words
  have simplices := (FixedShapes.read_transpose source).symm.trans
    ((congrArg FixedShapes.read diagrams).trans (FixedShapes.read_transpose target))
  cases simplices
  rfl

private noncomputable def chartInverse {A B : Simplicial.{u}} (compare : Simplicial.Map A B)
    (injective : ∀ n, Function.Injective (compare.apply (n := n)))
    (surjective : ∀ n, Function.Surjective (compare.apply (n := n))) : Inverse (E := Simplicial.category) compare := by
  let recover {n} (word : B.grade n) := Classical.choose (surjective n word)
  have reads {n} (word : B.grade n) : compare.apply (recover word) = word :=
    Classical.choose_spec (surjective n word)
  let inverse : Simplicial.Map B A :=
    { apply := recover
      natural := fun shape word => injective _
        ((reads _).trans ((compare.natural shape (recover word)).trans (congrArg _ (reads word))).symm) }
  exact ⟨inverse,
    Simplicial.Map.ext (fun source => injective _ (reads (compare.apply source))),
    Simplicial.Map.ext reads⟩

/-- At every length the original ladder nerves give exactly the word presheaf. -/
noncomputable def chartWordsInverse :
    Inverse (E := Simplicial.category) (chartWords M X Y length) :=
  chartInverse (chartWords M X Y length) (chartWords_injective M X Y length) (chartWords_surjective M X Y length)

def AlternatingSigns : List Direction → Prop
  | [] => True
  | [_] => True
  | first :: next :: rest => first ≠ next ∧ AlternatingSigns (next :: rest)

theorem alternatingSigns_read {D : SortCategory.{u,u}} {K : Marking D} {A B : D.Obj} (word : Word K A B) :
    AlternatingSigns (wordSigns word) ↔ word.Alternating := by
  induction word with
  | nil endpoint => rfl
  | cons first arrow rest earlier =>
    cases rest with
    | nil endpoint => exact ⟨fun _ => ⟨True.intro, True.intro⟩, fun _ => True.intro⟩
    | cons next edge rest =>
      change (first ≠ next ∧ AlternatingSigns (wordSigns (.cons next edge rest))) ↔
        (first ≠ next ∧ (Word.cons next edge rest).Alternating)
      exact and_congr Iff.rfl earlier

def AlternatingIndex (length : Nat) :=
  {sign : Fin length → Direction // AlternatingSigns (List.ofFn sign)}

/-- Actual fixed-shape ladder nerves for exactly the alternating charts. -/
def alternatingCharts : Simplicial.{u} :=
  Simplicial.sum (fun sign : ULift.{u} (AlternatingIndex length) =>
    Simplicial.nerve (FixedShapes.category M sign.down.val X Y))

private def forgetSigns : Simplicial.Map (alternatingCharts M X Y length) (charts M X Y length) :=
  ⟨fun value => ⟨⟨value.1.down.val⟩, value.2⟩, fun _ _ => rfl⟩

private theorem forgetSigns_injective (n : Nat) :
    Function.Injective ((forgetSigns M X Y length).apply (n := n)) := by
  rintro ⟨⟨⟨first, _⟩⟩, source⟩ ⟨⟨⟨next, _⟩⟩, target⟩ equality
  have same : first = next := congrArg (fun point : (charts M X Y length).grade n => point.1.down) equality
  subst next
  have simplices : source = target := eq_of_heq (Sigma.mk.inj equality).2
  cases simplices
  rfl

def alternatingChartWords :
    Simplicial.Map (alternatingCharts M X Y length) (alternatingChart M X Y length).domain where
  apply value := ⟨(chartWords M X Y length).apply ((forgetSigns M X Y length).apply value),
    (alternatingSigns_read (nerveWord value.2)).mp
      ((FixedShapes.nerveWord_signs value.2).symm ▸ value.1.down.property)⟩
  natural shape value := Subtype.ext (((forgetSigns M X Y length).thenMap (chartWords M X Y length)).natural shape value)

/-- The charts in the actual successor pushout are the exact original
    alternating ladder nerves, with their signs and arrows recoverable. -/
noncomputable def alternatingChartWordsInverse :
    Inverse (E := Simplicial.category) (alternatingChartWords M X Y length) := by
  apply chartInverse
  · intro n source target equal
    apply forgetSigns_injective M X Y length n
    exact chartWords_injective M X Y length n (congrArg Subtype.val equal)
  · intro n target
    obtain ⟨⟨⟨sign⟩, simplex⟩, reads⟩ := chartWords_surjective M X Y length n target.val
    have raw : nerveWord simplex = target.val.val := congrArg Subtype.val reads
    have alternate : (nerveWord simplex).Alternating := raw.symm ▸ target.property
    have signs : AlternatingSigns (List.ofFn sign) :=
      (FixedShapes.nerveWord_signs simplex) ▸ (alternatingSigns_read _).mpr alternate
    exact ⟨⟨⟨⟨sign, signs⟩⟩, simplex⟩, Subtype.ext reads⟩

end LengthFiltration
end SyntacticCwF.Hammock
