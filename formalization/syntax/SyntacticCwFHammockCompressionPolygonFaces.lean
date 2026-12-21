import SyntacticCwFHammockMovingCompressionPolygon
import CubicalSignatureSimplicialHorn

namespace SyntacticCwF.Hammock.CompressionPolygonFaces

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open RoofNerves
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)
open NatCubical.Glue.Sections.SignatureBisimplicialSkeletalAttachment (representable)
open NatCubical.Glue.Sections.SignatureSimplicialHorn (omitVertex)
open TripleCompressionPolygon (Stage reaches stages)

universe u
noncomputable section

private theorem reaches_refl (a : Stage) : reaches a a = true := (stages.{0}.id (ULift.up a)).down.down
private theorem reaches_trans {a b c : Stage} (f : reaches a b = true) (g : reaches b c = true) : reaches a c = true :=
  ((stages.{0}).thenDo (a := ULift.up a) (b := ULift.up b) (c := ULift.up c) ⟨⟨f⟩⟩ ⟨⟨g⟩⟩).down.down

private def chain {n : Nat} (name : Fin (n+1) → Stage) (monotone : ∀ i j, i ≤ j → reaches (name i) (name j) = true) :
    Nerve.Simplex stages.{u} n where
  obj i := ⟨name i⟩
  map {i j} f := ⟨⟨monotone i j f.down⟩⟩
  map_id _ := by change (_ : ULift (PLift (_ = true))) = _; exact Subsingleton.elim _ _
  map_comp _ _ := by change (_ : ULift (PLift (_ = true))) = _; exact Subsingleton.elim _ _

private theorem stages_heq {a b c d : stages.{u}.Obj} (left : a = c) (right : b = d)
    (f : stages.{u}.Hom a b) (g : stages.{u}.Hom c d) : HEq f g := by
  cases left
  cases right
  have same := @Subsingleton.elim (ULift.{u} (PLift (reaches a.down b.down = true))) inferInstance f g
  exact heq_of_eq same

private theorem stageExt {n : Nat} {a b : Nerve.Simplex stages.{u} n} (same : ∀ i, a.obj i = b.obj i) : a = b :=
  Functor.ext_pointwise same (fun {_ _} _ => stages_heq (same _) (same _) _ _)

private abbrev two (a b : Stage) (i : Fin 2) : Stage := if i.val = 0 then a else b
private abbrev three (a b c : Stage) (i : Fin 3) : Stage := if i.val = 0 then a else if i.val = 1 then b else c

def side {a b : Stage} (change : reaches a b = true) : Nerve.Simplex stages.{u} 1 :=
  chain (two a b) fun i j le => by
    have ordered : i.val ≤ j.val := le
    unfold two
    split <;> split <;> first | exact reaches_refl _ | exact change | omega

private theorem threeValues (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  rcases i with ⟨i, bound⟩
  by_cases first : i = 0
  · exact Or.inl (Fin.ext first)
  by_cases second : i = 1
  · exact Or.inr (Or.inl (Fin.ext second))
  · exact Or.inr (Or.inr (Fin.ext (show i = 2 by omega)))

def triangle {a b c : Stage} (first : reaches a b = true) (next : reaches b c = true) : Nerve.Simplex stages.{u} 2 :=
  chain (three a b c) fun i j le => by
    rcases threeValues i with rfl | rfl | rfl <;> rcases threeValues j with rfl | rfl | rfl <;> first
    | exact reaches_refl _
    | exact first
    | exact next
    | exact reaches_trans first next
    | exact False.elim ((by decide : ¬ (_ ≤ _)) le)

private theorem twoValues (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨i, bound⟩
  by_cases low : i = 0
  · exact Or.inl (Fin.ext low)
  · exact Or.inr (Fin.ext (show i = 1 by omega))

theorem triangle_face01 {a b c : Stage} (first : reaches a b = true) (next : reaches b c = true) :
    Nerve.restrict (triangle first next) (omitVertex (2 : Fin 3)) = side first := by
  apply stageExt
  intro i
  rcases twoValues i with rfl | rfl <;> rfl

theorem triangle_face12 {a b c : Stage} (first : reaches a b = true) (next : reaches b c = true) :
    Nerve.restrict (triangle first next) (omitVertex (0 : Fin 3)) = side next := by
  apply stageExt
  intro i
  rcases twoValues i with rfl | rfl <;> rfl

theorem triangle_face02 {a b c : Stage} (first : reaches a b = true) (next : reaches b c = true) :
    Nerve.restrict (triangle first next) (omitVertex (1 : Fin 3)) = side (reaches_trans first next) := by
  apply stageExt
  intro i
  rcases twoValues i with rfl | rfl <;> rfl

/-- These three triangles fill the pentagon between the two orders of
    adjacent pullback compression and the associator. -/
abbrev leftTriangle : Nerve.Simplex stages.{u} 2 :=
  triangle (a := .fullLeft) (b := .collapsed12) (c := .split) rfl rfl
abbrev centralTriangle : Nerve.Simplex stages.{u} 2 :=
  triangle (a := .fullLeft) (b := .fullRight) (c := .collapsed23) rfl rfl
abbrev rightTriangle : Nerve.Simplex stages.{u} 2 :=
  triangle (a := .fullLeft) (b := .collapsed23) (c := .split) rfl rfl

theorem inner_diagonal : Nerve.restrict centralTriangle (omitVertex (1 : Fin 3)) =
    Nerve.restrict rightTriangle (omitVertex (2 : Fin 3)) :=
  (triangle_face02 rfl rfl).trans (triangle_face01 rfl rfl).symm

theorem outer_diagonal : Nerve.restrict leftTriangle (omitVertex (1 : Fin 3)) =
    Nerve.restrict rightTriangle (omitVertex (1 : Fin 3)) :=
  (triangle_face02 rfl rfl).trans (triangle_face02 rfl rfl).symm

variable {X Y : Simplicial.{u}} (draw : Simplicial.Map (simplicialProduct X (Simplicial.nerve stages.{u})) Y)

/-- A selected phase simplex supplies an actual simplex of maps over
    every original frame, by its literal ordinal substitutions. -/
def render {n : Nat} (phase : Nerve.Simplex stages.{u} n) :
    Simplicial.Map (simplicialProduct X (representable n)) Y where
  apply x := draw.apply (x.1, Nerve.restrict phase x.2.down)
  natural shape x := draw.natural shape (x.1, Nerve.restrict phase x.2.down)

def faceInput {m n : Nat} (shape : Nerve.OrdinalMap m n) :
    Simplicial.Map (simplicialProduct X (representable m)) (simplicialProduct X (representable n)) where
  apply x := (x.1, ⟨x.2.down.comp shape⟩)
  natural _ _ := rfl

theorem render_face {m n : Nat} (shape : Nerve.OrdinalMap m n) (phase : Nerve.Simplex stages.{u} n) :
    (faceInput (X := X) shape).thenMap (render draw phase) = render draw (Nerve.restrict phase shape) := rfl

/-- The two common diagonals of the actual rendered triangles agree
    as maps on every original frame and in every simplicial degree. -/
theorem rendered_inner : (faceInput (X := X) (omitVertex (1 : Fin 3))).thenMap (render draw centralTriangle) =
    (faceInput (X := X) (omitVertex (2 : Fin 3))).thenMap (render draw rightTriangle) :=
  congrArg (render draw) inner_diagonal

theorem rendered_outer : (faceInput (X := X) (omitVertex (1 : Fin 3))).thenMap (render draw leftTriangle) =
    (faceInput (X := X) (omitVertex (1 : Fin 3))).thenMap (render draw rightTriangle) :=
  congrArg (render draw) outer_diagonal

end
end SyntacticCwF.Hammock.CompressionPolygonFaces
