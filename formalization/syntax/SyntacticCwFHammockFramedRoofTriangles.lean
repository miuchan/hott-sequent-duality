import SyntacticCwFHammockFramedRoofNerve
import CubicalSignatureSimplicialHorn

namespace SyntacticCwF.Hammock.FramedRoofTriangles

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open RoofNerves
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)
open NatCubical.Glue.Sections.SignatureBisimplicialSkeletalAttachment (representable)
open NatCubical.Glue.Sections.SignatureSimplicialHorn (omitVertex)

universe u
noncomputable section

variable {D : SortCategory.{u,u}} {a b c : D.Obj}

private def vertex (a b c : D.Obj) : Fin 3 → D.Obj
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | _ => c

private def arc (f : D.Hom a b) (g : D.Hom b c) : ∀ {i j : Fin 3}, i ≤ j → D.Hom (vertex a b c i) (vertex a b c j)
  | ⟨0, _⟩, ⟨0, _⟩, _ => D.id a
  | ⟨0, _⟩, ⟨1, _⟩, _ => f
  | ⟨0, _⟩, ⟨2, _⟩, _ => D.thenDo f g
  | ⟨1, _⟩, ⟨1, _⟩, _ => D.id b
  | ⟨1, _⟩, ⟨2, _⟩, _ => g
  | ⟨2, _⟩, ⟨2, _⟩, _ => D.id c
  | ⟨1, _⟩, ⟨0, _⟩, h => False.elim ((by decide : ¬ (1 : Fin 3) ≤ 0) h)
  | ⟨2, _⟩, ⟨0, _⟩, h => False.elim ((by decide : ¬ (2 : Fin 3) ≤ 0) h)
  | ⟨2, _⟩, ⟨1, _⟩, h => False.elim ((by decide : ¬ (2 : Fin 3) ≤ 1) h)
  | ⟨i+3, hi⟩, _, _ => False.elim (by omega)
  | _, ⟨j+3, hj⟩, _ => False.elim (by omega)

private theorem three (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  rcases i with ⟨i, bound⟩
  by_cases zero : i = 0
  · exact Or.inl (Fin.ext zero)
  by_cases one : i = 1
  · exact Or.inr (Or.inl (Fin.ext one))
  · exact Or.inr (Or.inr (Fin.ext (show i = 2 by omega)))

/-- Two composable strict refinements and their literal composite
    determine an actual two-simplex of the original category. -/
def triangle (f : D.Hom a b) (g : D.Hom b c) : Nerve.Simplex D 2 where
  obj := vertex a b c
  map h := arc f g h.down
  map_id i := by rcases three i with rfl | rfl | rfl <;> rfl
  map_comp {i j k} h l := by
    rcases three i with rfl | rfl | rfl <;> rcases three j with rfl | rfl | rfl <;> rcases three k with rfl | rfl | rfl <;> first
      | exact False.elim ((by decide : ¬ (_ ≤ _)) h.down)
      | exact False.elim ((by decide : ¬ (_ ≤ _)) l.down)
      | exact (D.id_then _).symm
      | exact (D.then_id _).symm
      | rfl

private def endVertex (a b : D.Obj) : Fin 2 → D.Obj
  | ⟨0, _⟩ => a
  | _ => b

private def endArc (f : D.Hom a b) : ∀ {i j : Fin 2}, i ≤ j → D.Hom (endVertex a b i) (endVertex a b j)
  | ⟨0, _⟩, ⟨0, _⟩, _ => D.id a
  | ⟨0, _⟩, ⟨1, _⟩, _ => f
  | ⟨1, _⟩, ⟨1, _⟩, _ => D.id b
  | ⟨1, _⟩, ⟨0, _⟩, h => False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) h)
  | ⟨i+2, hi⟩, _, _ => False.elim (by omega)
  | _, ⟨j+2, hj⟩, _ => False.elim (by omega)

private theorem two (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨i, bound⟩
  by_cases zero : i = 0
  · exact Or.inl (Fin.ext zero)
  · exact Or.inr (Fin.ext (show i = 1 by omega))

def side (f : D.Hom a b) : Nerve.Simplex D 1 where
  obj := endVertex a b
  map h := endArc f h.down
  map_id i := by rcases two i with rfl | rfl <;> rfl
  map_comp {i j k} h g := by
    rcases two i with rfl | rfl <;> rcases two j with rfl | rfl <;> rcases two k with rfl | rfl <;> first
      | exact False.elim ((by decide : ¬ (_ ≤ _)) h.down)
      | exact False.elim ((by decide : ¬ (_ ≤ _)) g.down)
      | exact (D.id_then _).symm
      | exact (D.then_id _).symm
      | rfl

theorem triangle_first (f : D.Hom a b) (g : D.Hom b c) : Nerve.restrict (triangle f g) (omitVertex (2 : Fin 3)) = side f := by
  have rows (i : Fin 2) : (Nerve.restrict (triangle f g) (omitVertex (2 : Fin 3))).obj i = (side f).obj i := by
    rcases two i with rfl | rfl <;> rfl
  apply Functor.ext_pointwise rows
  intro i j h
  rcases two i with rfl | rfl <;> rcases two j with rfl | rfl <;> first
    | rfl
    | exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) h.down)

theorem triangle_second (f : D.Hom a b) (g : D.Hom b c) : Nerve.restrict (triangle f g) (omitVertex (0 : Fin 3)) = side g := by
  have rows (i : Fin 2) : (Nerve.restrict (triangle f g) (omitVertex (0 : Fin 3))).obj i = (side g).obj i := by
    rcases two i with rfl | rfl <;> rfl
  apply Functor.ext_pointwise rows
  intro i j h
  rcases two i with rfl | rfl <;> rcases two j with rfl | rfl <;> first
    | rfl
    | exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) h.down)

theorem triangle_diagonal (f : D.Hom a b) (g : D.Hom b c) :
    Nerve.restrict (triangle f g) (omitVertex (1 : Fin 3)) = side (D.thenDo f g) := by
  have rows (i : Fin 2) : (Nerve.restrict (triangle f g) (omitVertex (1 : Fin 3))).obj i = (side (D.thenDo f g)).obj i := by
    rcases two i with rfl | rfl <;> rfl
  apply Functor.ext_pointwise rows
  intro i j h
  rcases two i with rfl | rfl <;> rcases two j with rfl | rfl <;> first
    | rfl
    | exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) h.down)

variable {X Y : Simplicial.{u}} (draw : Simplicial.Map (simplicialProduct X (Simplicial.nerve D)) Y)

def render {n : Nat} (phase : Nerve.Simplex D n) : Simplicial.Map (simplicialProduct X (representable n)) Y where
  apply x := draw.apply (x.1, Nerve.restrict phase x.2.down)
  natural shape x := draw.natural shape (x.1, Nerve.restrict phase x.2.down)

def faceInput {m n : Nat} (shape : Nerve.OrdinalMap m n) :
    Simplicial.Map (simplicialProduct X (representable m)) (simplicialProduct X (representable n)) where
  apply x := (x.1, ⟨x.2.down.comp shape⟩)
  natural _ _ := rfl

theorem render_first (f : D.Hom a b) (g : D.Hom b c) : (faceInput (X := X) (omitVertex (2 : Fin 3))).thenMap
    (render draw (triangle f g)) = render draw (side f) := congrArg (render draw) (triangle_first f g)

theorem render_second (f : D.Hom a b) (g : D.Hom b c) : (faceInput (X := X) (omitVertex (0 : Fin 3))).thenMap
    (render draw (triangle f g)) = render draw (side g) := congrArg (render draw) (triangle_second f g)

theorem render_diagonal (f : D.Hom a b) (g : D.Hom b c) : (faceInput (X := X) (omitVertex (1 : Fin 3))).thenMap
    (render draw (triangle f g)) = render draw (side (D.thenDo f g)) := congrArg (render draw) (triangle_diagonal f g)

end
end SyntacticCwF.Hammock.FramedRoofTriangles
