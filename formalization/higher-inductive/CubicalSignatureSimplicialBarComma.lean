import CubicalSignatureSimplicialRepresentableBar
import SyntacticCwFQuillenBFiniteSimplex

namespace NatCubical.Glue.Sections.SignatureSimplicialBarComma

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Inverse)
open RoofNerves
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialRepresentableBar (Simplex space restrict toLast)
open SyntacticCwF.QuillenB (fibre FibreObject FibreMove)

universe u

variable {D C : SortCategory.{u,u}} (P : Functor D C) (Y : C.Obj)

local infixr:70 " ≫ " => C.thenDo

def forget : Functor (fibre P Y) D := ⟨FibreObject.source, FibreMove.source, fun _ => rfl, fun _ _ => rfl⟩

private def read {n : Nat} (chain : Nerve.Simplex (fibre P Y) n) : Simplex P Y n :=
  ⟨chain.comp (forget P Y), (chain.obj (Fin.last n)).route⟩

private def edgeLast {n : Nat} (i : Fin (n+1)) : (Nerve.ordinal n).Hom i (Fin.last n) := ⟨Fin.le_last i⟩

private def rightAt {n : Nat} (s : Simplex P Y n) (i : Fin (n+1)) : C.Hom (P.obj (s.1.obj i)) Y :=
  P.map (s.1.map (edgeLast i)) ≫ s.2

private theorem rightAt_natural {n : Nat} (s : Simplex P Y n) {i j : Fin (n+1)} (step : (Nerve.ordinal n).Hom i j) :
    P.map (s.1.map step) ≫ rightAt P Y s j = rightAt P Y s i := by
  have same : (Nerve.ordinal n).thenDo step (edgeLast j) = edgeLast i := Subsingleton.elim _ _
  have walks := (s.1.map_comp step (edgeLast j)).symm.trans (congrArg s.1.map same)
  exact (C.assoc _ _ _).symm.trans
    (congrArg (· ≫ s.2) ((P.map_comp _ _).symm.trans (congrArg P.map walks)))

private def draw {n : Nat} (s : Simplex P Y n) : Nerve.Simplex (fibre P Y) n where
  obj i := ⟨s.1.obj i, rightAt P Y s i⟩
  map f := ⟨s.1.map f, rightAt_natural P Y s f⟩
  map_id i := FibreMove.ext (s.1.map_id i)
  map_comp f g := FibreMove.ext (s.1.map_comp f g)

private theorem read_draw {n : Nat} (s : Simplex P Y n) : read P Y (draw P Y s) = s := by
  refine Sigma.ext rfl (heq_of_eq ?_)
  change P.map (s.1.map (edgeLast (Fin.last n))) ≫ s.2 = s.2
  have stop : edgeLast (Fin.last n) = (Nerve.ordinal n).id (Fin.last n) := Subsingleton.elim _ _
  exact ((congrArg (fun f => P.map (s.1.map f) ≫ s.2) stop).trans
    (congrArg (· ≫ s.2) ((congrArg P.map (s.1.map_id _)).trans (P.map_id _)))).trans (C.id_then _)

private theorem draw_read {n : Nat} (chain : Nerve.Simplex (fibre P Y) n) : draw P Y (read P Y chain) = chain := by
  have vertices (i : Fin (n+1)) : (draw P Y (read P Y chain)).obj i = chain.obj i :=
    congrArg (FibreObject.mk (chain.obj i).source) (chain.map (edgeLast i)).square
  refine Functor.ext_pointwise vertices (fun {i j} f => ?_)
  have ext {a b a' b' : (fibre P Y).Obj} (s : a = a') (t : b = b')
      {left : (fibre P Y).Hom a b} {right : (fibre P Y).Hom a' b'} (read : HEq left.source right.source) : HEq left right := by
    cases s
    cases t
    exact heq_of_eq (FibreMove.ext (eq_of_heq read))
  exact ext (vertices i) (vertices j) HEq.rfl

/-- The strict over-comma nerve is exactly the last-vertex
    replacement of the diagram of representable homs. -/
def chart : Simplicial.Map (Simplicial.nerve (fibre P Y)) (space P Y) :=
  ⟨read P Y, fun a chain => Sigma.ext rfl (heq_of_eq (chain.map (toLast a)).square.symm)⟩

def chartInverse : Inverse (E := Simplicial.category) (chart P Y) := by
  let back : Simplicial.Map (space P Y) (Simplicial.nerve (fibre P Y)) :=
    ⟨draw P Y, fun a s => by
      have names : restrict P a s = read P Y (Nerve.restrict (draw P Y s) a) :=
        (congrArg (restrict P a) (read_draw P Y s)).symm.trans ((chart P Y).natural a _).symm
      exact (congrArg (draw P Y) names).trans (draw_read P Y _)⟩
  exact ⟨back, Simplicial.Map.ext (draw_read P Y), Simplicial.Map.ext (read_draw P Y)⟩

theorem chart_vertex (x : (fibre P Y).Obj) {n : Nat} :
    (chart P Y).apply ((Simplicial.vertex (D := fibre P Y) x).apply (n := n) PUnit.unit) =
      ⟨SignatureCocycleNerveInitiality.constant (Nerve.ordinal n) D x.source, x.route⟩ := rfl

theorem target_natural {Z : C.Obj} (f : C.Hom Y Z) :
    (Simplicial.nerveMap (SyntacticCwF.QuillenB.transport P f)).thenMap (chart P Z) =
      (chart P Y).thenMap ((SignatureSimplicialRepresentableBar.diagram P).map f) := rfl

end NatCubical.Glue.Sections.SignatureSimplicialBarComma
