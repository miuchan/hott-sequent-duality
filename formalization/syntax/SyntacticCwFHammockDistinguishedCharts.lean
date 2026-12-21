import SyntacticCwFHammockDistinguishedColumn
import SyntacticCwFHammockIdentitySubsets

namespace SyntacticCwF.Hammock.IdentitySubsets

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)

universe u

/-- Erase the backward positions when reading the retained sign word. -/
def Layout.backwardSlots (signs : List Direction) : Layout :=
  signs.map fun direction => (direction, match direction with | .forward => false | .backward => true)

/-- Retain the mask on precisely the forward positions of the word. -/
def Layout.forwardPart (mask : Layout) : Layout :=
  mask.filter fun entry => match entry.1 with | .forward => true | .backward => false

theorem Layout.backwardSlots_signs (signs : List Direction) : (backwardSlots signs).signs = signs := by
  induction signs with
  | nil => rfl
  | cons sign _ ih => exact congrArg (List.cons sign) ih

theorem Layout.forwardPart_signs (mask : Layout) :
    mask.forwardPart.signs = (backwardSlots mask.signs).retained := by
  induction mask with
  | nil => rfl
  | cons entry _ ih =>
    rcases entry with ⟨kind, removed⟩
    cases kind with
    | forward => exact congrArg (List.cons .forward) ih
    | backward => exact ih

theorem Layout.forwardPart_retained (mask : Layout) :
    mask.forwardPart.retained = (backwardSlots mask.retained).retained := by
  induction mask with
  | nil => rfl
  | cons entry _ ih =>
    rcases entry with ⟨kind, removed⟩
    cases kind <;> cases removed
    · exact congrArg (List.cons .forward) ih
    · exact ih
    · exact ih
    · exact ih

namespace Padding

variable {C : SortCategory.{u,u}} {M : Marking C}

/-- The backward identities inserted by the chart comparison commute
    with every face insertion, including when the face removes some of
    those same backward positions. -/
theorem backwardSlots_square (mask : Layout) :
    ∀ {X Y : C.Obj} {retainedForward retained wholeForward whole : Word M X Y},
      Padding (Layout.backwardSlots mask.retained) retainedForward retained →
      Padding mask retained whole →
      Padding mask.forwardPart retainedForward wholeForward →
      Padding (Layout.backwardSlots mask.signs) wholeForward whole := by
  induction mask with
  | nil =>
    intro _ _ _ _ _ _ a b c
    cases a
    cases b
    cases c
    exact .nil _
  | cons entry mask ih =>
    rcases entry with ⟨kind, removed⟩
    intro X Y retainedForward retained wholeForward whole a b c
    cases kind <;> cases removed
    · change Padding ((.forward, false) :: Layout.backwardSlots (Layout.retained mask)) retainedForward retained at a
      change Padding ((.forward, false) :: (Layout.forwardPart mask)) retainedForward wholeForward at c
      cases b with
      | keep _ arrow b =>
        cases a with
        | keep _ _ a =>
          cases c with
          | keep _ _ c => exact .keep .forward arrow (ih a b c)
    · change Padding (Layout.backwardSlots (Layout.retained mask)) retainedForward retained at a
      change Padding ((.forward, true) :: (Layout.forwardPart mask)) retainedForward wholeForward at c
      cases b with
      | unit _ b =>
        cases c with
        | unit _ c => exact .keep .forward (Edge.identity M .forward _) (ih a b c)
    · change Padding ((.backward, true) :: Layout.backwardSlots (Layout.retained mask)) retainedForward retained at a
      change Padding (Layout.forwardPart mask) retainedForward wholeForward at c
      cases b with
      | keep _ _ b =>
        cases a with
        | unit _ a => exact .unit .backward (ih a b c)
    · change Padding (Layout.backwardSlots (Layout.retained mask)) retainedForward retained at a
      change Padding (Layout.forwardPart mask) retainedForward wholeForward at c
      cases b with
      | unit _ b => exact .unit .backward (ih a b c)

/-- Conversely, if a chart with backward identities lies on a padded
    face, the retained diagram and its forward projection come from
    the same smaller chart. -/
theorem backwardSlots_pullFace (mask : Layout) :
    ∀ {X Y : C.Obj} {wholeForward retained whole : Word M X Y},
      Padding (Layout.backwardSlots mask.signs) wholeForward whole →
      Padding mask retained whole →
      ∃ retainedForward,
        Padding (Layout.backwardSlots mask.retained) retainedForward retained ∧
        Padding mask.forwardPart retainedForward wholeForward := by
  induction mask with
  | nil =>
    intro _ _ _ _ _ a b
    cases a
    cases b
    exact ⟨_, .nil _, .nil _⟩
  | cons entry mask ih =>
    rcases entry with ⟨kind, removed⟩
    intro X Y wholeForward retained whole a b
    cases kind <;> cases removed
    · change Padding ((.forward, false) :: Layout.backwardSlots (Layout.signs mask)) wholeForward whole at a
      cases b with
      | keep _ arrow b =>
        cases a with
        | keep _ _ a =>
          obtain ⟨prior, left, right⟩ := ih a b
          exact ⟨.cons .forward arrow prior, .keep .forward arrow left, .keep .forward arrow right⟩
    · change Padding ((.forward, false) :: Layout.backwardSlots (Layout.signs mask)) wholeForward whole at a
      cases b with
      | unit _ b =>
        cases a with
        | keep _ _ a =>
          obtain ⟨prior, left, right⟩ := ih a b
          exact ⟨prior, left, .unit .forward right⟩
    · change Padding ((.backward, true) :: Layout.backwardSlots (Layout.signs mask)) wholeForward whole at a
      cases b with
      | keep _ _ b =>
        cases a with
        | unit _ a =>
          obtain ⟨prior, left, right⟩ := ih a b
          exact ⟨prior, .unit .backward left, right⟩
    · change Padding ((.backward, true) :: Layout.backwardSlots (Layout.signs mask)) wholeForward whole at a
      cases b with
      | unit _ b =>
        cases a with
        | unit _ a => exact ih a b

end Padding
end SyntacticCwF.Hammock.IdentitySubsets

namespace SyntacticCwF.Hammock.DistinguishedColumn

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Inverse)
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)
open IdentitySubsets (Layout Padding signs_map)
open FixedShapes (wordSigns)

universe u

variable {C : SortCategory.{u,u}} (M : Marking C) (X Y : C.Obj)

/-- In the transformed diagram the extra first column is held outside
    the list of signs. Every prescribed tail sign is still literal. -/
def chart (signs : List Direction) : Simplicial.{u} where
  grade n := {point : Raw M X Y n // wordSigns point.2 = signs}
  restrict shape point := ⟨rawRestriction M X Y shape point.val, (signs_map _ _ _ _).trans point.property⟩
  ident point := Subtype.ext ((rawSpace M X Y).ident point.val)
  comp first next point := Subtype.ext ((rawSpace M X Y).comp first next point.val)

def renameChart {first next : List Direction} (reads : first = next) :
    Simplicial.Map (chart M X Y first) (chart M X Y next) :=
  ⟨fun point => ⟨point.val, point.property.trans reads⟩, fun _ _ => rfl⟩

private noncomputable def padWord {mask : Layout} {n : Nat}
    (point : (chart M X Y mask.retained).grade n) :
    Word (Column.marking M n) point.val.1.apex (Column.constant M n Y) :=
  Classical.choose (Padding.exists_whole mask point.property)

theorem padWord_reads {mask : Layout} {n : Nat}
    (point : (chart M X Y mask.retained).grade n) :
    Padding mask point.val.2 (padWord M X Y point) :=
  Classical.choose_spec (Padding.exists_whole mask point.property)

/-- The actual injections of the transformed diagrams preserve the
    distinguished column, padding only the designated tail positions. -/
noncomputable def pad (mask : Layout) :
    Simplicial.Map (chart M X Y mask.retained) (chart M X Y mask.signs) where
  apply point := ⟨⟨point.val.1, padWord M X Y point⟩, (padWord_reads M X Y point).original_signs⟩
  natural shape point := Subtype.ext (congrArg (Sigma.mk (point.val.1.restrict M X shape))
    ((padWord_reads M X Y ((chart M X Y mask.retained).restrict shape point)).unique_whole
      ((padWord_reads M X Y point).map _ _ _)))

/-- The pointwise comparison from the diagram with every backward tail
    position erased. Each erased position becomes a literal identity
    and the protected first column remains unchanged. -/
noncomputable def fillBackward (signs : List Direction) :
    Simplicial.Map (chart M X Y (Layout.backwardSlots signs).retained) (chart M X Y signs) :=
  (pad M X Y (Layout.backwardSlots signs)).thenMap (renameChart M X Y (Layout.backwardSlots_signs signs))

theorem fillBackward_reads (signs : List Direction) {n : Nat}
    (point : (chart M X Y (Layout.backwardSlots signs).retained).grade n) :
    Padding (Layout.backwardSlots signs) point.val.2 ((fillBackward M X Y signs).apply point).val.2 :=
  padWord_reads M X Y point

/-- The genuine comparison squares commute for all injective shape
    changes, with no normalization on either path. -/
theorem fillBackward_natural_on_faces (mask : Layout) :
    ((renameChart M X Y (Layout.forwardPart_retained mask)).thenMap
      (fillBackward M X Y mask.retained)).thenMap (pad M X Y mask) =
    ((pad M X Y mask.forwardPart).thenMap (renameChart M X Y (Layout.forwardPart_signs mask))).thenMap
      (fillBackward M X Y mask.signs) := by
  apply Simplicial.Map.ext
  intro n point
  let named := (renameChart M X Y (Layout.forwardPart_retained mask)).apply point
  let retained := (fillBackward M X Y mask.retained).apply named
  let forward := (pad M X Y mask.forwardPart).apply point
  let forwardNamed := (renameChart M X Y (Layout.forwardPart_signs mask)).apply forward
  have left := Padding.backwardSlots_square mask (padWord_reads M X Y named)
    (padWord_reads M X Y retained) (padWord_reads M X Y point)
  exact Subtype.ext (congrArg (Sigma.mk point.val.1) (left.unique_whole (padWord_reads M X Y forwardNamed)))

/-- Before normalization, marking the first backward column is just
    naming the original first slot of a fixed-sign chart. -/
def numberedChart (signs : List Direction) :
    Simplicial.Map (chart M X Y signs) (IdentitySubsets.chart M X Y (.backward :: signs)) :=
  ⟨fun raw => ⟨(rawForget M X Y).apply raw.val, congrArg (List.cons Direction.backward) raw.property⟩,
    fun _ _ => rfl⟩

private theorem numberedChart_injective (signs : List Direction) (n : Nat) :
    Function.Injective ((numberedChart M X Y signs).apply (n := n)) := by
  rintro ⟨⟨⟨a, first⟩, tail⟩, _⟩ ⟨⟨⟨b, next⟩, rest⟩, _⟩ same
  have raw : Word.cons .backward first tail = Word.cons .backward next rest := congrArg Subtype.val same
  obtain ⟨apex, _, head, word⟩ := Word.cons.inj raw
  cases apex
  cases eq_of_heq head
  cases eq_of_heq word
  rfl

private theorem splitBackward {D : SortCategory.{u,u}} {mark : Marking D} {A B : D.Obj}
    (word : Word mark A B) (signs : List Direction)
    (reads : wordSigns word = .backward :: signs) :
    ∃ (middle : D.Obj) (head : Edge mark .backward A middle) (tail : Word mark middle B),
      word = .cons .backward head tail ∧ wordSigns tail = signs := by
  cases word with
  | nil => simp [wordSigns] at reads
  | cons direction edge tail =>
    cases direction with
    | forward => simp [wordSigns] at reads
    | backward => exact ⟨_, edge, tail, rfl, (List.cons.inj reads).2⟩

private theorem numberedChart_surjective (signs : List Direction) (n : Nat) :
    Function.Surjective ((numberedChart M X Y signs).apply (n := n)) := by
  intro raw
  obtain ⟨middle, head, tail, word, reads⟩ := splitBackward raw.val signs raw.property
  exact ⟨⟨⟨⟨middle, head⟩, tail⟩, reads⟩, Subtype.ext word.symm⟩

/-- The protected chart is strictly the actual word chart with a first
    backward edge, retaining the entire original ladder in every degree. -/
noncomputable def numberedChartInverse (signs : List Direction) :
    Inverse (E := Simplicial.category) (numberedChart M X Y signs) := by
  let compare := numberedChart M X Y signs
  let recover {n} (word : (IdentitySubsets.chart M X Y (.backward :: signs)).grade n) :=
    Classical.choose (numberedChart_surjective M X Y signs n word)
  have reads {n} (word : (IdentitySubsets.chart M X Y (.backward :: signs)).grade n) :
      compare.apply (recover word) = word := Classical.choose_spec (numberedChart_surjective M X Y signs n word)
  let back : Simplicial.Map (IdentitySubsets.chart M X Y (.backward :: signs)) (chart M X Y signs) :=
    ⟨recover, fun shape word => numberedChart_injective M X Y signs _
      ((reads _).trans (((compare.natural shape (recover word)).trans (congrArg _ (reads word))).symm))⟩
  exact ⟨back, Simplicial.Map.ext (fun point => numberedChart_injective M X Y signs _ (reads (compare.apply point))),
    Simplicial.Map.ext reads⟩

theorem numberedChart_pad (mask : Layout) :
    (pad M X Y mask).thenMap (numberedChart M X Y mask.signs) =
      (numberedChart M X Y mask.retained).thenMap (IdentitySubsets.insertion M X Y ((.backward, false) :: mask)) := by
  apply Simplicial.Map.ext
  intro n point
  exact Subtype.ext ((Padding.keep .backward point.val.1.leg (padWord_reads M X Y point)).unique_whole
    (IdentitySubsets.insertion_reads M X Y ((.backward, false) :: mask)
      ((numberedChart M X Y mask.retained).apply point)))

end SyntacticCwF.Hammock.DistinguishedColumn
