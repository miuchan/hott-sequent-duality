import SyntacticCwFHammockReductionUniversal

namespace SyntacticCwF.Hammock.DistinguishedColumn

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)
open NatCubical.SimpleFunctions (ReductionPath)

universe u

variable {C : SortCategory.{u,u}} (M : Marking C) (X Y : C.Obj)

/-- The extra first backward column in the Dwyer–Kan comparison. It is
    retained during normalization of all the subsequent columns. -/
structure Head (n : Nat) where
  apex : Column M n
  leg : Edge (Column.marking M n) .backward (Column.constant M n X) apex

def Head.restrict {m n : Nat} (shape : Nerve.OrdinalMap m n) (head : Head M X n) : Head M X m :=
  ⟨head.apex.restrict shape, Edge.map _ _ (Column.restrictFunctor M shape)
    (fun _ good => Column.restrict_marked shape good) head.leg⟩

def Head.identity (n : Nat) : Head M X n :=
  ⟨Column.constant M n X, Edge.identity (Column.marking M n) .backward (Column.constant M n X)⟩

abbrev Raw (n : Nat) := Σ head : Head M X n,
  Word (Column.marking M n) head.apex (Column.constant M n Y)

abbrev Normal (n : Nat) := Σ head : Head M X n,
  Word.Reduced (M := Column.marking M n) head.apex (Column.constant M n Y)

def keepHead {m n : Nat} (shape : Nerve.OrdinalMap m n) {A B : Column M n} (tail : Word (Column.marking M n) A B) :
    Word (Column.marking M m) (A.restrict shape) (B.restrict shape) :=
  tail.map (Column.marking M m) (Column.restrictFunctor M shape) (fun _ good => Column.restrict_marked shape good)

def rawRestriction {m n : Nat} (shape : Nerve.OrdinalMap m n) (word : Raw M X Y n) : Raw M X Y m :=
  ⟨word.1.restrict M X shape, keepHead M shape word.2⟩

def rawSpace : Simplicial.{u} where
  grade := Raw M X Y
  restrict := rawRestriction M X Y
  ident word := congrArg (Sigma.mk word.1) (Word.map_identity word.2)
  comp first next word := congrArg (Sigma.mk ((word.1.restrict M X next).restrict M X first))
    (Word.map_comp (Column.marking M _) (Column.marking M _)
      (Column.restrictFunctor M next) (Column.restrictFunctor M first)
      (fun _ good => Column.restrict_marked next good) (fun _ good => Column.restrict_marked first good) word.2)

noncomputable def normalForm {n : Nat} (word : Raw M X Y n) : Normal M X Y n :=
  ⟨word.1, Word.reduce word.2⟩

def toRaw {n : Nat} (word : Normal M X Y n) : Raw M X Y n :=
  ⟨word.1, word.2.val⟩

/-- Restrict the width, keeping the new column and reducing only the
    tail. Unlike the raw representatives this is the actual colimit
    candidate with the distinguished column retained. -/
noncomputable def space : Simplicial.{u} where
  grade := Normal M X Y
  restrict shape word := normalForm M X Y (rawRestriction M X Y shape (toRaw M X Y word))
  ident word := by
    change (⟨word.1, Word.reduce (keepHead M (Nerve.OrdinalMap.identity _) word.2.val)⟩ : Normal M X Y _) = word
    exact congrArg (Sigma.mk word.1)
      ((congrArg Word.reduce (Word.map_identity word.2.val)).trans (Word.reduce_reduced word.2))
  comp first next word := by
    apply congrArg (Sigma.mk ((word.1.restrict M X next).restrict M X first))
    exact (Word.reduce_map _ _ _ (keepHead M next word.2.val)).trans (congrArg Word.reduce
      (Word.map_comp (Column.marking M _) (Column.marking M _)
        (Column.restrictFunctor M next) (Column.restrictFunctor M first)
        (fun _ good => Column.restrict_marked next good)
        (fun _ good => Column.restrict_marked first good) word.2.val))

noncomputable def normalize : Simplicial.Map (rawSpace M X Y) (space M X Y) where
  apply := normalForm M X Y
  natural shape word := congrArg (Sigma.mk (word.1.restrict M X shape)) (Word.reduce_map _ _ _ word.2).symm

def rawForget : Simplicial.Map (rawSpace M X Y) (rawMappingSpace M X Y) :=
  ⟨fun word => .cons .backward word.1.leg word.2, fun _ _ => rfl⟩

theorem reduce_tail {n : Nat} (head : Head M X n)
    (tail : Word (Column.marking M n) head.apex (Column.constant M n Y)) :
    Word.reduce (.cons .backward head.leg (Word.reduce tail).val) = Word.reduce (.cons .backward head.leg tail) :=
  (Word.reduce_eq_of_steps ((Word.toReduced tail).lift (Word.cons .backward head.leg)
    (fun step => .single (.inside head.leg step)))).symm

/-- Forget that the leading arrow was distinguished by normalizing the
    entire word, including that original arrow. -/
noncomputable def forget : Simplicial.Map (space M X Y) (mappingSpace M X Y) where
  apply word := Word.reduce (.cons .backward word.1.leg word.2.val)
  natural shape word := (reduce_tail M X Y (word.1.restrict M X shape) (keepHead M shape word.2.val)).trans
    (Word.reduce_map _ _ _ (.cons .backward word.1.leg word.2.val)).symm

theorem forget_normalize :
    (normalize M X Y).thenMap (forget M X Y) = (rawForget M X Y).thenMap (normalization M X Y) :=
  Simplicial.Map.ext fun word => reduce_tail M X Y word.1 word.2

/-- The map of simplicial sets induced by prepending the distinguished
    identity. The original reduced word remains the tail. -/
noncomputable def prependIdentity : Simplicial.Map (mappingSpace M X Y) (space M X Y) :=
  ⟨fun {n} word => ⟨Head.identity M X n, word⟩, fun _ _ => rfl⟩

theorem prepend_forget :
    (prependIdentity M X Y).thenMap (forget M X Y) = Simplicial.Map.identity (mappingSpace M X Y) :=
  Simplicial.Map.ext fun word =>
    (Word.reduce_eq_of_steps (.single (.drop .backward word.val))).trans (Word.reduce_reduced word)

variable {Z : Simplicial.{u}}

/-- The defining relations preserve the entire distinguished column
    and reduce one column or composition in the tail. -/
def RespectsTail (f : Simplicial.Map (rawSpace M X Y) Z) : Prop :=
  ∀ {n} {head : Head M X n} {first next : Word (Column.marking M n) head.apex (Column.constant M n Y)},
    Word.Step first next → f.apply ⟨head, first⟩ = f.apply ⟨head, next⟩

namespace RespectsTail

variable {M X Y} {f : Simplicial.Map (rawSpace M X Y) Z}

private theorem steps (respects : RespectsTail M X Y f) {n} {head : Head M X n}
    {first next : Word (Column.marking M n) head.apex (Column.constant M n Y)}
    (path : Word.Steps first next) : f.apply ⟨head, first⟩ = f.apply ⟨head, next⟩ := by
  induction path with
  | refl => rfl
  | more step _ later => exact (respects step).trans later

/-- The quotient leaves the distinguished arrow in the original
    degree and commutes with every simplicial restriction. -/
noncomputable def descend (respects : RespectsTail M X Y f) : Simplicial.Map (space M X Y) Z where
  apply point := f.apply (toRaw M X Y point)
  natural shape point :=
    (respects.steps (Word.toReduced (keepHead M shape point.2.val))).symm.trans
      (f.natural shape (toRaw M X Y point))

theorem reads (respects : RespectsTail M X Y f) :
    (normalize M X Y).thenMap respects.descend = f :=
  Simplicial.Map.ext fun point => (respects.steps (Word.toReduced point.2)).symm

theorem unique (respects : RespectsTail M X Y f) (other : Simplicial.Map (space M X Y) Z)
    (reads : (normalize M X Y).thenMap other = f) : other = respects.descend := by
  apply Simplicial.Map.ext
  intro n word
  have value := congrArg (fun map : Simplicial.Map (rawSpace M X Y) Z => map.apply (toRaw M X Y word)) reads
  exact (congrArg other.apply (congrArg (Sigma.mk word.1) (Word.reduce_reduced word.2))).symm.trans value

end RespectsTail

/-- The distinguished-column model is precisely the quotient by
    tail reduction. No relation also changes the leading column. -/
theorem normalization_universal (f : Simplicial.Map (rawSpace M X Y) Z) :
    RespectsTail M X Y f ↔
      ∃ g : Simplicial.Map (space M X Y) Z, (normalize M X Y).thenMap g = f := by
  constructor
  · intro respects
    exact ⟨respects.descend, respects.reads⟩
  · rintro ⟨g, rfl⟩ n head first next step
    exact congrArg g.apply (congrArg (Sigma.mk head) (Word.reduce_eq_of_steps (.single step)))

end SyntacticCwF.Hammock.DistinguishedColumn
