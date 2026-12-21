import SyntacticCwFHammockForwardFactorSweep
import SyntacticCwFHammockHorizontalSubcomplex

namespace SyntacticCwF.Hammock.WholeForwardSweep

open NatCubical.Glue.Sections
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofNerves
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialBoundaryProduct (Subobject)
open NatCubical.SimpleFunctions (ReductionPath)

universe u
noncomputable section

variable {C : SortCategory.{u,u}} (V W : Marking C)
  (wide : ∀ {a b} (f : C.Hom a b), W.weak f)
  (F : MovingRoofs.Replacement V W)
  (keeps : ∀ {a b : (UnrestrictedArrowSquares.category W).Obj}
    (q : (UnrestrictedArrowSquares.category W).Hom a b), (ForwardFactorSweep.squares V W).weak q →
      V.weak (F.selected.map q))

private def name {n : Nat} {left right : Column V n} (f : Column.Hom left right) :
    Column (ForwardFactorSweep.squares V W) n where
  diagram :=
    { obj := fun i => ⟨left.diagram.obj i, right.diagram.obj i, f.component i, wide _⟩
      map := fun g => ⟨left.diagram.map g, right.diagram.map g, (f.natural g).symm⟩
      map_id := fun i => UnrestrictedArrowSquares.Square.ext W (left.diagram.map_id i) (right.diagram.map_id i)
      map_comp := fun a b => UnrestrictedArrowSquares.Square.ext W (left.diagram.map_comp a b) (right.diagram.map_comp a b) }
  marked g := ⟨left.marked g, right.marked g⟩

private abbrev change {m n : Nat} (shape : Nerve.OrdinalMap m n) {A B : Column V n}
    (word : Word (Column.marking V n) A B) :=
  word.map (Column.marking V m) (Column.restrictFunctor V shape) (fun _ mark => Column.restrict_marked shape mark)

private abbrev atSlot {n : Nat} {A B : Column V n} (f : Column.Hom A B) (time : Nerve.OrdinalMap n 1) :
    Word (Column.marking V n) A B :=
  ForwardFactorSweep.atTime V W F keeps (name V W wide f) time

private abbrev atRoof {n : Nat} {A B : Column V n} (f : Column.Hom A B) :
    Word (Column.marking V n) A B :=
  ForwardFactorSweep.roof V W F keeps (name V W wide f)

private theorem slot_restrict {m n : Nat} (shape : Nerve.OrdinalMap m n) {A B : Column V n}
    (f : Column.Hom A B) (time : Nerve.OrdinalMap n 1) :
    change V shape (atSlot V W wide F keeps f time) =
      atSlot V W wide F keeps (Column.restrictHom f shape) (shape.comp time) :=
  ForwardFactorSweep.atTime_restrict V W F keeps (name V W wide f) time shape

/-- Sweep all forward occurrences simultaneously. Backward occurrences
    keep their actual original labels and marks at all times. -/
def timed {n : Nat} (time : Nerve.OrdinalMap n 1) :
    ∀ {A B : Column V n}, Word (Column.marking V n) A B → Word (Column.marking V n) A B
  | _, _, .nil A => .nil A
  | _, _, .cons .forward f tail => (atSlot V W wide F keeps f time).append (timed time tail)
  | _, _, .cons .backward f tail => .cons .backward f (timed time tail)

/-- The simultaneous expansion keeps both original marked legs of
    every selected forward roof. -/
def expand {n : Nat} :
    ∀ {A B : Column V n}, Word (Column.marking V n) A B → Word (Column.marking V n) A B
  | _, _, .nil A => .nil A
  | _, _, .cons .forward f tail => (atRoof V W wide F keeps f).append (expand tail)
  | _, _, .cons .backward f tail => .cons .backward f (expand tail)

theorem timed_restrict {m n : Nat} (shape : Nerve.OrdinalMap m n) (time : Nerve.OrdinalMap n 1) :
    ∀ {A B : Column V n} (w : Word (Column.marking V n) A B),
      change V shape (timed V W wide F keeps time w) =
        timed V W wide F keeps (shape.comp time) (change V shape w)
  | _, _, .nil _ => rfl
  | _, _, .cons .forward f tail =>
    (Word.map_append _ _ _ _ _).trans
      ((congrArg (fun w => w.append (change V shape (timed V W wide F keeps time tail)))
        (slot_restrict V W wide F keeps shape f time)).trans
        (congrArg (atSlot V W wide F keeps (Column.restrictHom f shape) (shape.comp time)).append
          (timed_restrict shape time tail)))
  | _, _, .cons .backward f tail =>
    congrArg (Word.cons .backward (Edge.map (Column.marking V n) (Column.marking V m)
      (Column.restrictFunctor V shape) (fun _ h => Column.restrict_marked shape h) f))
      (timed_restrict shape time tail)

theorem expand_restrict {m n : Nat} (shape : Nerve.OrdinalMap m n) :
    ∀ {A B : Column V n} (w : Word (Column.marking V n) A B),
      change V shape (expand V W wide F keeps w) = expand V W wide F keeps (change V shape w)
  | _, _, .nil _ => rfl
  | _, _, .cons .forward f tail =>
    (Word.map_append _ _ _ _ _).trans
      (congrArg (atRoof V W wide F keeps (Column.restrictHom f shape)).append (expand_restrict shape tail))
  | _, _, .cons .backward f tail =>
    congrArg (Word.cons .backward (Edge.map (Column.marking V n) (Column.marking V m)
      (Column.restrictFunctor V shape) (fun _ h => Column.restrict_marked shape h) f))
      (expand_restrict shape tail)

private theorem reduce_append_congr {n : Nat} {A B D : Column V n}
    {a a' : Word (Column.marking V n) A B} {b b' : Word (Column.marking V n) B D}
    (first : Word.reduce a = Word.reduce a') (next : Word.reduce b = Word.reduce b') :
    Word.reduce (a.append b) = Word.reduce (a'.append b') :=
  (Word.reduce_append_left a b).symm.trans
    ((congrArg (fun r => Word.reduce (r.val.append b)) first).trans
      ((Word.reduce_append_left a' b).trans ((Word.reduce_append_right a' b).symm.trans
        ((congrArg (fun r => Word.reduce (a'.append r.val)) next).trans (Word.reduce_append_right a' b')))))

theorem zero {n : Nat} : ∀ {A B : Column V n} (w : Word (Column.marking V n) A B),
    Word.reduce (timed V W wide F keeps (Nerve.constantTime n false) w) = Word.reduce w
  | _, _, .nil _ => rfl
  | _, _, .cons .forward f tail =>
    reduce_append_congr V (ForwardFactorSweep.zero V W F keeps (name V W wide f)) (zero tail)
  | _, _, .cons .backward f tail => by
    change Word.reduce ((Word.cons .backward f (.nil _)).append _) =
      Word.reduce ((Word.cons .backward f (.nil _)).append tail)
    exact reduce_append_congr V rfl (zero tail)

theorem one {n : Nat} : ∀ {A B : Column V n} (w : Word (Column.marking V n) A B),
    Word.reduce (timed V W wide F keeps (Nerve.constantTime n true) w) =
      Word.reduce (expand V W wide F keeps w)
  | _, _, .nil _ => rfl
  | _, _, .cons .forward f tail =>
    reduce_append_congr V (ForwardFactorSweep.one V W F keeps (name V W wide f)) (one tail)
  | _, _, .cons .backward f tail => by
    change Word.reduce ((Word.cons .backward f (.nil _)).append _) =
      Word.reduce ((Word.cons .backward f (.nil _)).append _)
    exact reduce_append_congr V rfl (one tail)

section Marked

/-- Every forward arrow of this raw word is marked at every actual
    row. Every backward arrow already has that mark by its type. -/
def allHorizontal {n : Nat} :
    ∀ {A B : Column V n}, Word (Column.marking V n) A B → Prop
  | _, _, .nil _ => True
  | _, _, .cons .forward f rest => (Column.marking V n).weak f ∧ allHorizontal rest
  | _, _, .cons .backward _ rest => allHorizontal rest

private theorem append_marks {n : Nat} :
    ∀ {A B D : Column V n} (a : Word (Column.marking V n) A B) (b : Word (Column.marking V n) B D),
    allHorizontal V a → allHorizontal V b → allHorizontal V (a.append b)
  | _, _, _, .nil _, _, _, hb => hb
  | _, _, _, .cons .forward _ tail, b, ha, hb => ⟨ha.1, append_marks tail b ha.2 hb⟩
  | _, _, _, .cons .backward _ tail, b, ha, hb => append_marks tail b ha hb

theorem expanded_marks {n : Nat} :
    ∀ {A B : Column V n} (w : Word (Column.marking V n) A B), allHorizontal V (expand V W wide F keeps w)
  | _, _, .nil _ => trivial
  | _, _, .cons .forward f tail =>
    append_marks V (atRoof V W wide F keeps f) _
      ⟨ForwardFactorSweep.roof_forward_marked V W F keeps (name V W wide f), trivial⟩ (expanded_marks tail)
  | _, _, .cons .backward _ tail => expanded_marks tail

private theorem step_marks {n : Nat} :
    ∀ {A B : Column V n} {a b : Word (Column.marking V n) A B},
    Word.Step a b → allHorizontal V a → allHorizontal V b
  | _, _, _, _, .drop .forward _, ha => ha.2
  | _, _, _, _, .drop .backward _, ha => ha
  | _, _, _, _, @Word.Step.fuse _ _ _ _ _ _ .forward _ _ _, ha =>
    ⟨(Column.marking V n).compose ha.1 ha.2.1, ha.2.2⟩
  | _, _, _, _, @Word.Step.fuse _ _ _ _ _ _ .backward _ _ _, ha => ha
  | _, _, _, _, @Word.Step.inside _ _ _ _ _ .forward _ _ _ sub, ha =>
    ⟨ha.1, step_marks sub ha.2⟩
  | _, _, _, _, @Word.Step.inside _ _ _ _ _ .backward _ first next sub, ha => by
    change allHorizontal V next
    exact step_marks (a := first) (b := next) sub ha

private theorem reduce_marks {n : Nat} {A B : Column V n} (w : Word (Column.marking V n) A B)
    (marks : allHorizontal V w) : allHorizontal V (Word.reduce w).val := by
  have via {f g : Word (Column.marking V n) A B} (path : Word.Steps f g) :
      allHorizontal V f → allHorizontal V g := by
    induction path with
    | refl => exact id
    | more step _ next => exact fun first => next (step_marks V step first)
  exact via (Word.toReduced w) marks

private theorem restrict_marks {m n : Nat} (shape : Nerve.OrdinalMap m n) :
    ∀ {A B : Column V n} (w : Word (Column.marking V n) A B),
    allHorizontal V w → allHorizontal V (change V shape w)
  | _, _, .nil _, _ => trivial
  | _, _, .cons .forward _ tail, h => ⟨fun i => h.1 (shape.value i), restrict_marks shape tail h.2⟩
  | _, _, .cons .backward _ tail, h => restrict_marks shape tail h

/-- Both horizontal directions also carry the original marking in
    this genuine subcomplex of the original reduced hammock. -/
def horizontal (X Y : C.Obj) : Subobject (mappingSpace V X Y) where
  holds w := allHorizontal V w.val
  restrict shape w h := by
    let reduced := restrict_word V shape w.val
    rw [Word.reduce_reduced w] at reduced
    exact (congrArg (fun z => allHorizontal V z.val) reduced).mpr (reduce_marks V _ (restrict_marks V shape w.val h))

end Marked

/-- The endpoint of the whole-word sweep lies in the fully originally
    marked horizontal subcomplex after actual reduction. -/
def expanded (X Y : C.Obj) : Simplicial.Map (rawMappingSpace V X Y) (horizontal V X Y).domain where
  apply w := ⟨Word.reduce (expand V W wide F keeps w), reduce_marks V _ (expanded_marks V W wide F keeps w)⟩
  natural shape w := Subtype.ext <|
    ((congrArg Word.reduce (expand_restrict V W wide F keeps shape w)).symm.trans
      (restrict_word V shape (expand V W wide F keeps w)).symm)

/-- The original normalization of all unreduced words is homotopic to
    the actual fully originally marked horizontal expansion. -/
def homotopy (X Y : C.Obj) : Simplicial.Homotopy (normalization V X Y)
    ((expanded V W wide F keeps X Y).thenMap (horizontal V X Y).include_) where
  value w time := Word.reduce (timed V W wide F keeps time w)
  zero := zero V W wide F keeps
  one := one V W wide F keeps
  natural shape w time :=
    ((congrArg Word.reduce (timed_restrict V W wide F keeps shape time w)).symm.trans
      (restrict_word V shape (timed V W wide F keeps time w)).symm)

end
end SyntacticCwF.Hammock.WholeForwardSweep

namespace NatCubical.Glue.Sections.SignatureNativeFixedSpanForwardFactorSweep

open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Model)
open SignatureNativeEndpointSpanReedyFunctor (ReedySpan)
open SyntacticCwF.Hammock

universe u
noncomputable section

/-- Simultaneously sweep every forward occurrence of an original
    fixed-span ladder to the two actual originally marked legs. -/
abbrev wholeHomotopy {K : Context.{u}} {ends : Bool → Model K} (X Y : ReedySpan ends) :=
  WholeForwardSweep.homotopy (SignatureNativeFixedSpanHammockEntrance.originalMarks ends)
    (SignatureNativeFixedSpanMappingPaths.allWeak ends) (fun _ => trivial)
    (SignatureNativeFixedSpanMovingRoofReplacement.replacement ends) (keeps ends) X Y

end
end NatCubical.Glue.Sections.SignatureNativeFixedSpanForwardFactorSweep
