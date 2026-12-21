import SyntacticCwFHammockWholeForwardSweep
import CubicalSignatureMarkedOnlyNerves
import SyntacticCwFHammockFaithfulMapping

namespace SyntacticCwF.Hammock.MarkedHorizontalChart

open NatCubical.Glue.Sections
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Inverse)
open RoofNerves
open SignatureSimplicialRealization (Simplicial)
open WholeForwardSweep (allHorizontal horizontal)

universe u
noncomputable section

variable {C : SortCategory.{u,u}} (V : Marking C)

abbrev marked := SignatureMarkedOnlyNerves.category V

/-- Every arrow in the marked-only category retains its original
    marking witness. -/
def all : Marking (marked V) where
  weak _ := True
  identity _ := trivial
  compose _ _ := trivial

def forget : Functor (marked V) C where
  obj := id
  map := Subtype.val
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem keeps {a b : C.Obj} (f : (marked V).Hom a b) (_ : (all V).weak f) :
    V.weak ((forget V).map f) :=
  f.property


private def nameColumn {n : Nat} (a : Column V n) : Column (all V) n where
  diagram :=
    { obj := a.diagram.obj
      map := fun g => ⟨a.diagram.map g, a.marked g⟩
      map_id := fun i => Subtype.ext (a.diagram.map_id i)
      map_comp := fun f g => Subtype.ext (a.diagram.map_comp f g) }
  marked _ := trivial

private def nameHom {n : Nat} {A B : Column V n} (f : Column.Hom A B) (marks : (Column.marking V n).weak f) :
    Column.Hom (nameColumn V A) (nameColumn V B) where
  component i := ⟨f.component i, marks i⟩
  natural g := Subtype.ext (f.natural g)

private abbrev forgetWord {n : Nat} {A B : Column (all V) n}
    (w : Word (Column.marking (all V) n) A B) :=
  w.map (Column.marking V n) (Column.mapFunctor V (forget V) (keeps V) n)
    (fun _ h => Column.map_marked V (forget V) (keeps V) h)

private theorem forget_marks {n : Nat} :
    ∀ {A B : Column (all V) n} (w : Word (Column.marking (all V) n) A B), allHorizontal V (forgetWord V w)
  | _, _, .nil _ => trivial
  | _, _, .cons .forward f rest => ⟨fun i => (f.component i).property, forget_marks rest⟩
  | _, _, .cons .backward _ rest => forget_marks rest

private def nameWord {n : Nat} :
    ∀ {A B : Column V n} (w : Word (Column.marking V n) A B), allHorizontal V w →
      Word (Column.marking (all V) n) (nameColumn V A) (nameColumn V B)
  | _, _, .nil A, _ => Word.nil (M := Column.marking (all V) n) (nameColumn V A)
  | _, _, .cons .forward f rest, marked => .cons .forward (nameHom V f marked.1) (nameWord rest marked.2)
  | _, _, .cons .backward f rest, marked =>
    .cons .backward ⟨nameHom V f.val f.property, fun _ => trivial⟩ (nameWord rest marked)

private theorem forget_name {n : Nat} :
    ∀ {A B : Column V n} (w : Word (Column.marking V n) A B) (h : allHorizontal V w),
      forgetWord V (nameWord V w h) = w
  | _, _, .nil _, _ => rfl
  | _, _, .cons .forward f rest, h => congrArg (Word.cons .forward f) (forget_name rest h.2)
  | _, _, .cons .backward f rest, h => congrArg (Word.cons .backward f) (forget_name rest h)

variable (X Y : C.Obj)

/-- Literal underlying inclusion of the marked-only reduced hammock. -/
abbrev inclusion := mapMappingSpace V (forget V) (keeps V) X Y

private theorem mapped_eq {n : Nat} (w : (rawMappingSpace (all V) X Y).grade n) :
    LengthFiltration.mappedWord (all V) V (forget V) (keeps V) X Y w = forgetWord V w :=
  eq_of_heq (LengthFiltration.mappedWord_heq (all V) V (forget V) (keeps V) X Y w)

private theorem reads {n : Nat} (w : Grade (all V) n X Y) :
    ((inclusion V X Y).apply w).val = forgetWord V w.val :=
  (degree_reads (all V) V (forget V) (keeps V) (fun _ _ h => h)
    (fun {_ _} _ _ h => Subtype.ext h) w).trans (mapped_eq V X Y w.val)

/-- The literal inclusion reads every original horizontal and vertical
    marked arrow in place, in all reduced degrees. -/
def comparison : Simplicial.Map (mappingSpace (all V) X Y) (horizontal V X Y).domain where
  apply w := ⟨(inclusion V X Y).apply w, (congrArg (allHorizontal V) (reads V X Y w)).mpr (forget_marks V w.val)⟩
  natural shape w := Subtype.ext ((inclusion V X Y).natural shape w)

private theorem injective (n : Nat) : Function.Injective ((comparison V X Y).apply (n := n)) := by
  intro x y same
  exact degree_injective (all V) V (forget V) (keeps V)
    (fun _ _ h => h) (fun {_ _} _ _ h => Subtype.ext h) X Y n (congrArg Subtype.val same)

private def selected {n : Nat} (w : (horizontal V X Y).domain.grade n) : Grade (all V) n X Y :=
  Word.reduce (nameWord V w.val.val w.property)

private theorem comparison_selected {n : Nat} (w : (horizontal V X Y).domain.grade n) :
    (comparison V X Y).apply (selected V X Y w) = w := by
  let raw : (rawMappingSpace (all V) X Y).grade n := nameWord V w.val.val w.property
  apply Subtype.ext
  change (inclusion V X Y).apply (Word.reduce raw) = _
  exact (LengthFiltration.mapped_reduce (all V) V (forget V) (keeps V) X Y raw).trans
    ((congrArg Word.reduce ((mapped_eq V X Y raw).trans (forget_name V w.val.val w.property))).trans
      (Word.reduce_reduced w.val))

/-- Naming all original verticals and both original horizontal
    directions gives a strict inverse on the actual reduced spaces. -/
def inverse : Inverse (E := Simplicial.category) (comparison V X Y) where
  inv :=
    ⟨selected V X Y, fun shape w => injective V X Y _ <|
      (comparison_selected V X Y _).trans
        ((((comparison V X Y).natural shape (selected V X Y w)).trans
          (congrArg ((horizontal V X Y).domain.restrict shape) (comparison_selected V X Y w))).symm)⟩
  forward_inv := Simplicial.Map.ext fun _w => injective V X Y _ (comparison_selected V X Y _)
  inv_forward := Simplicial.Map.ext (comparison_selected V X Y)

/-- The marked-only hammock is exactly this original horizontal
    subcomplex, with the comparison entering by the underlying arrows. -/
theorem comparison_inclusion :
    (comparison V X Y).thenMap (horizontal V X Y).include_ = inclusion V X Y := rfl

end
end SyntacticCwF.Hammock.MarkedHorizontalChart
