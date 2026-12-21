import SyntacticCwFHammockReductionUniversal
import CubicalSignatureSimplicialFibrantReduction

namespace SyntacticCwF.Hammock.ReductionResolution

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Inverse Transformation)
open RoofNerves
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial Bisimplicial Realization)
open NatCubical.Glue.Sections.SignatureSimplicialFibrantReduction (nativeRealization)
open NatCubical.Glue.Sections.SignatureCocycleNerveInitiality (constant)

universe u v w
noncomputable section

variable {C : SortCategory.{u,u}} (M : Marking C) (X Y : C.Obj)

abbrev Raw (n : Nat) := (rawMappingSpace M X Y).grade n

/-- The width-reduction category retains whole unreduced words. Its
    arrows assert actual finite reductions, not just equality of
    their resulting normal forms. -/
def category (n : Nat) : SortCategory.{u,u} where
  Obj := Raw M X Y n
  Hom first next := ULift.{u} (PLift (Word.Steps first next))
  id a := ⟨⟨.refl a⟩⟩
  thenDo first next := ⟨⟨first.down.down.trans next.down.down⟩⟩
  id_then _ := Subsingleton.elim _ _
  then_id _ := Subsingleton.elim _ _
  assoc _ _ _ := Subsingleton.elim _ _

private theorem thin {n : Nat} {a b : (category M X Y n).Obj} (x y : (category M X Y n).Hom a b) :
    x = y := by
  change (_ : ULift.{u} (PLift (Word.Steps a b))) = _
  exact Subsingleton.elim _ _

def restrict {m n : Nat} (shape : Nerve.OrdinalMap m n) :
    Functor (category M X Y n) (category M X Y m) where
  obj := (rawMappingSpace M X Y).restrict shape
  map f := ⟨⟨f.down.down.lift _ (fun step => .single
    (step.map (Column.marking M m) (Column.restrictFunctor M shape) (fun _ mark => Column.restrict_marked shape mark)))⟩⟩
  map_id _ := thin M X Y _ _
  map_comp _ _ := thin M X Y _ _

theorem restrict_identity (n : Nat) :
    restrict M X Y (Nerve.OrdinalMap.identity n) = Nerve.identity (category M X Y n) := by
  refine Functor.ext_pointwise (fun x => (rawMappingSpace M X Y).ident x) ?_
  intro a b f
  have left := (rawMappingSpace M X Y).ident a
  have right := (rawMappingSpace M X Y).ident b
  have retag {a b a' b' : (category M X Y n).Obj} (first : a = a') (next : b = b')
      (l : (category M X Y n).Hom a b) (r : (category M X Y n).Hom a' b') : HEq l r := by
    cases first
    cases next
    exact heq_of_eq (thin M X Y l r)
  exact retag left right _ _

theorem restrict_comp {l m n : Nat} (first : Nerve.OrdinalMap l m) (next : Nerve.OrdinalMap m n) :
    (restrict M X Y next).comp (restrict M X Y first) = restrict M X Y (first.comp next) := by
  have objects (x : (category M X Y n).Obj) :
      ((restrict M X Y next).comp (restrict M X Y first)).obj x =
        (restrict M X Y (first.comp next)).obj x :=
    (rawMappingSpace M X Y).comp first next x
  refine Functor.ext_pointwise objects ?_
  intro a b f
  have retag {a b a' b' : (category M X Y l).Obj} (first : a = a') (next : b = b')
      (lhs : (category M X Y l).Hom a b) (rhs : (category M X Y l).Hom a' b') : HEq lhs rhs := by
    cases first
    cases next
    exact heq_of_eq (thin M X Y lhs rhs)
  exact retag (objects a) (objects b) _ _

/-- Both ordinal directions are strict: one restricts the original
    ladder, the other restricts its chain of reductions. -/
def resolution : Bisimplicial.{u} where
  row n := Simplicial.nerve (category M X Y n)
  restrict shape := Simplicial.nerveMap (restrict M X Y shape)
  ident n := by rw [restrict_identity]; rfl
  comp first next := by
    change Simplicial.nerveMap ((restrict M X Y next).comp (restrict M X Y first)) =
      Simplicial.nerveMap (restrict M X Y (first.comp next))
    exact congrArg Simplicial.nerveMap (restrict_comp M X Y first next)

private theorem reduced_chain {n d : Nat} (word : Nerve.Simplex (category M X Y n) d) (i : Fin (d+1)) :
    Word.reduce (word.obj 0) = Word.reduce (word.obj i) :=
  Word.reduce_eq_of_steps (word.map (⟨Nat.zero_le i.val⟩ : (Nerve.ordinal d).Hom 0 i)).down.down

def rowProjection (n : Nat) :
    Simplicial.Map ((resolution M X Y).row n) (Simplicial.constant (Grade M n X Y)) where
  apply word := Word.reduce (word.obj 0)
  natural shape word := (reduced_chain M X Y word (shape.value 0)).symm

def rowSection (n : Nat) :
    Simplicial.Map (Simplicial.constant (Grade M n X Y)) ((resolution M X Y).row n) where
  apply {_} w := constant _ _ w.val
  natural _ _ := rfl

private def endofunctor (n : Nat) : Functor (category M X Y n) (category M X Y n) where
  obj word := (Word.reduce word).val
  map f := ⟨⟨(congrArg Subtype.val (Word.reduce_eq_of_steps f.down.down)) ▸ .refl _⟩⟩
  map_id _ := thin M X Y _ _
  map_comp _ _ := thin M X Y _ _

private def contract (n : Nat) : Transformation (Nerve.identity (category M X Y n)) (endofunctor M X Y n) where
  component x := ⟨⟨Word.toReduced x⟩⟩
  natural _ := thin M X Y _ _

theorem section_projection (n : Nat) :
    (rowSection M X Y n).thenMap (rowProjection M X Y n) = Simplicial.Map.identity _ :=
  Simplicial.Map.ext (Word.reduce_reduced)

private theorem projection_section (n : Nat) :
    (rowProjection M X Y n).thenMap (rowSection M X Y n) =
      Simplicial.nerveMap (endofunctor M X Y n) := by
  apply Simplicial.Map.ext
  intro d simplex
  have here (i : Fin (d+1)) :
      (((rowProjection M X Y n).thenMap (rowSection M X Y n)).apply simplex).obj i =
        ((Simplicial.nerveMap (endofunctor M X Y n)).apply simplex).obj i :=
    congrArg Subtype.val (reduced_chain M X Y simplex i)
  refine Functor.ext_pointwise here ?_
  intro i j f
  have retag {a b a' b' : (category M X Y n).Obj} (first : a = a') (next : b = b')
      (l : (category M X Y n).Hom a b) (r : (category M X Y n).Hom a' b') : HEq l r := by
    cases first
    cases next
    exact heq_of_eq (thin M X Y l r)
  exact retag (here i) (here j) _ _

/-- The normal word is terminal in its reduction fibre. The indicated
    section and reduction path therefore realize the row projection
    as a homotopy equivalence, with its actual simplex restrictions. -/
def realizedRow {T : SortCategory.{v,w}} (eval : Realization.{u,v,w} T) (n : Nat) :
    Inverse (eval.functor.map (rowProjection M X Y n)) := by
  let r := eval.functor
  let down := rowProjection M X Y n
  let up := rowSection M X Y n
  exact ⟨r.map up, (r.map_comp down up).symm.trans
    ((congrArg r.map (projection_section M X Y n)).trans
      ((eval.nerveZigzag (.step (Nerve.transformationHomotopy (contract M X Y n)))).symm.trans
        (eval.nerveFunctor.map_id _))),
    (r.map_comp up down).symm.trans ((congrArg r.map (section_projection M X Y n)).trans (r.map_id _))⟩

/-- Normalize a raw reduction ladder while preserving all original
    simplicial restrictions. -/
def projection : Bisimplicial.Map (resolution M X Y) (Bisimplicial.outer (mappingSpace M X Y)) where
  row := rowProjection M X Y
  natural shape := Simplicial.Map.ext fun s => (restrict_word M shape (s.obj 0)).symm

/-- The diagonal of the genuine reduction-path resolution computes
    the original reduced hammock after native realization. -/
def realizedDiagonal :
    Inverse (nativeRealization.functor.map (projection M X Y).diagonal) :=
  nativeRealization.rows (projection M X Y) (realizedRow M X Y nativeRealization)

end
end SyntacticCwF.Hammock.ReductionResolution
