import SyntacticCwFHammockDiagramHypercovers
import SyntacticCwFHammockHorizontalSubcomplex

namespace SyntacticCwF.Hammock.MovingDiagramEvaluation

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation)
open RoofNerves

universe u
noncomputable section

variable {C J H : SortCategory.{u,u}}
private abbrev D := DiagramHypercovers.category (C := C) J
local infixr:70 " ≫ " => C.thenDo

private theorem crossingComp {A B D E K P : C.Obj}
    (a : C.Hom A B) (b : C.Hom B D) (c : C.Hom D E) (d : C.Hom E P)
    (f : C.Hom B K) (g : C.Hom K E) (square : b ≫ c = f ≫ g) :
    (a ≫ f) ≫ (g ≫ d) = (a ≫ b) ≫ (c ≫ d) := by
  exact (C.assoc _ _ _).trans (congrArg (C.thenDo a)
    ((C.assoc _ _ _).symm.trans ((congrArg (· ≫ d) square.symm).trans (C.assoc _ _ _)))) |>.trans
      (C.assoc _ _ _).symm

variable (F : Functor H (D (C := C) (J := J))) {n : Nat}
  (old : Nerve.Simplex J n) (stage : Nerve.Simplex H n)

/-- Diagonal evaluation of varying diagrams. A vertical step first
    moves in the original index and then uses the selected phase map. -/
def diagram : Nerve.Simplex C n where
  obj i := (F.obj (stage.obj i)).obj (old.obj i)
  map {i j} h := (F.obj (stage.obj i)).map (old.map h) ≫ ((F.map (stage.map h)).component (old.obj j))
  map_id i := by
    rw [old.map_id, (F.obj (stage.obj i)).map_id, stage.map_id, F.map_id]
    exact C.id_then _
  map_comp {i j k} f g := by
    rw [old.map_comp, (F.obj (stage.obj i)).map_comp, stage.map_comp, F.map_comp]
    exact crossingComp _ _ _ _ _ _ ((F.map (stage.map f)).natural (old.map g)).symm

theorem diagram_restrict {m : Nat} (shape : Nerve.OrdinalMap m n) :
    diagram F (Nerve.restrict old shape) (Nerve.restrict stage shape) = Nerve.restrict (diagram F old stage) shape := rfl

variable {F} {G : Functor H (D (C := C) (J := J))} (θ : Transformation F G)

/-- Exact natural squares on the two original axes give the actual
    horizontal map between the simultaneously moving columns. -/
def transform : Transformation (diagram F old stage) (diagram G old stage) where
  component i := (θ.component (stage.obj i)).component (old.obj i)
  natural {i j} h := by
    have phase := congrArg (fun η => η.component (old.obj j)) (θ.natural (stage.map h))
    change (_ ≫ _) ≫ _ = _ ≫ _ ≫ _
    exact (C.assoc _ _ _).trans ((congrArg (C.thenDo ((F.obj (stage.obj i)).map (old.map h))) phase).trans
      ((C.assoc _ _ _).symm.trans
        ((congrArg (· ≫ ((G.map (stage.map h)).component (old.obj j))) ((θ.component (stage.obj i)).natural (old.map h))).trans
          (C.assoc _ _ _))))

theorem transform_restrict {m : Nat} (shape : Nerve.OrdinalMap m n) :
    transform (Nerve.restrict old shape) (Nerve.restrict stage shape) θ =
      Nerve.restrictTransformation (transform old stage θ) shape := rfl

end
end SyntacticCwF.Hammock.MovingDiagramEvaluation
