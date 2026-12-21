import SyntacticCwFHammockHorizontalReplacementHomotopy
import SyntacticCwFHammockRelativeReductionResolution

namespace SyntacticCwF.Hammock.HorizontalReplacement

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofNerves
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)
open NatCubical.Glue.Sections.SignatureSimplicialBoundaryProduct (Subobject)

universe u
noncomputable section

variable {C : SortCategory.{u,u}} (M V : Marking C)

theorem restrictStrong {m n : Nat} (shape : Nerve.OrdinalMap m n) :
    ∀ {A B : Column M n} (word : Word (Column.marking M n) A B) (_ : strongBackwards M (V := V.weak) word),
    strongBackwards M (V := V.weak) (word.map (Column.marking M m)
      (Column.restrictFunctor M shape) (fun _ mark => Column.restrict_marked shape mark))
  | _, _, .nil _, _ => trivial
  | _, _, .cons .forward _ tail, strong => restrictStrong shape tail strong
  | _, _, .cons .backward _ tail, strong =>
    ⟨fun i => strong.1 (shape.value i), restrictStrong shape tail strong.2⟩

private theorem protectsStep {n : Nat} :
    ∀ {A B : Column M n} {before after : Word (Column.marking M n) A B}
    (_step : Word.Step before after),
    strongBackwards M (V := V.weak) before → strongBackwards M (V := V.weak) after
  | _, _, _, _, .drop .forward _, strong => strong
  | _, _, _, _, .drop .backward _, strong => strong.2
  | _, _, _, _, @Word.Step.fuse _ _ _ _ _ _ .forward _ _ _, strong => strong
  | _, _, _, _, @Word.Step.fuse _ _ _ _ _ _ .backward _ _ _, strong =>
    ⟨fun i => V.compose (strong.2.1 i) (strong.1 i), strong.2.2⟩
  | _, _, _, _, @Word.Step.inside _ _ _ _ _ .forward _ first next sub, strong => by
    change strongBackwards M (V := V.weak) next
    exact protectsStep (before := first) (after := next) sub strong
  | _, _, _, _, @Word.Step.inside _ _ _ _ _ .backward _ first next sub, strong =>
    ⟨strong.1, protectsStep (before := first) (after := next) sub strong.2⟩

private theorem protectsReduction {n : Nat} {A B : Column M n}
    {before after : Word (Column.marking M n) A B} (steps : Word.Steps before after) :
    strongBackwards M (V := V.weak) before → strongBackwards M (V := V.weak) after := by
  induction steps with
  | refl _ => exact id
  | more current _ next => exact fun strong => next (protectsStep M V current strong)

/-- Concatenation preserves the stronger marking on backward
    components, with the two raw words unchanged. -/
theorem append_strong {n : Nat} :
    ∀ {A B D : Column M n} (first : Word (Column.marking M n) A B)
      (next : Word (Column.marking M n) B D),
    strongBackwards M (V := V.weak) first → strongBackwards M (V := V.weak) next →
      strongBackwards M (V := V.weak) (first.append next)
  | _, _, _, .nil _, _, _, next => next
  | _, _, _, .cons .forward _ tail, next, strong, more => append_strong tail next strong more
  | _, _, _, .cons .backward _ tail, next, strong, more => ⟨strong.1, append_strong tail next strong.2 more⟩

theorem reduce_strong {n : Nat} {A B : Column M n} (word : Word (Column.marking M n) A B)
    (holds : strongBackwards M (V := V.weak) word) :
    strongBackwards M (V := V.weak) (Word.reduce word).val :=
  protectsReduction M V (Word.toReduced word) holds

/-- When an old central block already satisfies the stronger
    marking, its simultaneous timed expansion does so at every time. -/
theorem timedExpand_strong (setup : Setup M V.weak) (sweep : Sweep M setup) {n : Nat}
    (time : Nerve.OrdinalMap n 1) :
    ∀ {A B : Column M n} (word : Word (Column.marking M n) A B) (_ : strongBackwards M (V := V.weak) word),
    strongBackwards M (V := V.weak) (timedExpand M setup sweep time word)
  | _, _, .nil _, _ => trivial
  | _, _, .cons .forward _ tail, strong => timedExpand_strong setup sweep time tail strong
  | _, _, .cons .backward edge tail, strong =>
    append_strong M V _ _ (timedBackward_strong M setup sweep edge time strong.1)
      (timedExpand_strong setup sweep time tail strong.2)

theorem path_strong {n : Nat} {A B : Column M n}
    {before after : Word (Column.marking M n) A B} (path : Word.Steps before after)
    (holds : strongBackwards M (V := V.weak) before) :
    strongBackwards M (V := V.weak) after :=
  protectsReduction M V path holds

/-- A true simplicial subcomplex of the full ambient marked
    hammock: the original vertical marking is kept and all reduced
    backward components are required to lie in the stronger class. -/
def horizontalSubcomplex (X Y : C.Obj) : Subobject (mappingSpace M X Y) where
  holds w := strongBackwards M (V := V.weak) w.val
  restrict shape w strong :=
    protectsReduction M V (Word.toReduced _) (restrictStrong M V shape w.val strong)

variable (setup : Setup M V.weak) (sweep : Sweep M setup) (X Y : C.Obj)

/-- The actual horizontal expansion factors, after literal reduction,
    through the stronger-horizontal, ambient-vertical subcomplex. -/
def expandedIntoSubcomplex :
    Simplicial.Map (rawMappingSpace M X Y) (horizontalSubcomplex M V X Y).domain where
  apply word := ⟨((expandRaw M setup X Y).thenMap (normalization M X Y)).apply word,
    protectsReduction M V (Word.toReduced _) (expands_strong M setup word)⟩
  natural shape word := Subtype.ext (((expandRaw M setup X Y).thenMap (normalization M X Y)).natural shape word)

/-- In the full ambient marked hammock the original reduction is
    homotopic to a map through the stated horizontal subcomplex.
    The domain is the complete unreduced word simplicial set. -/
def homotopyIntoSubcomplex :
    Simplicial.Homotopy (normalization M X Y)
      ((expandedIntoSubcomplex M V setup X Y).thenMap (horizontalSubcomplex M V X Y).include_) :=
  expansionHomotopy M setup sweep X Y

/-- Its actual reduction resolution computes the mixed-marking
    subcomplex without assuming cancellation for either marking. -/
def subcomplexResolutionInverse :
    RoofLocalization.Inverse (E := NatCubical.Glue.Sections.SignatureSimplicialKanHomotopyCategory.category)
      (NatCubical.Glue.Sections.SignatureSimplicialFibrantReduction.nativeRealization.functor.map
        (RelativeReductionResolution.projection M X Y (horizontalSubcomplex M V X Y)).diagonal) :=
  RelativeReductionResolution.realizedDiagonal M X Y (horizontalSubcomplex M V X Y)

end
end SyntacticCwF.Hammock.HorizontalReplacement
