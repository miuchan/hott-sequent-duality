import CubicalSignatureRelativeQuillenOverRealization
import CubicalSignatureQuillenLargeSimplex

namespace NatCubical.Glue.Sections.SignatureRelativeQuillenOverRealization

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Inverse Transformation)
open GuardedCarrierReflection
open RoofNerves
open SignatureSimplicialRealization (Simplicial Realization)
open SignatureCocycleNerveInitiality (constant)
open SyntacticCwF.QuillenB (total Move toLast atVertex realizedToLast transport resolution lastArrow)

universe u v w

variable {A A' B J : SortCategory.{u,u}} (F : Functor A B) (G : Functor A' B) (K : Functor A A')
  (change : Transformation (K.comp G) F) (diagram : Functor J B)

local infixr:70 " ≫ " => B.thenDo

/-- Compare the actual comma resolutions over a fixed diagram,
    retaining each base vertex and each base arrow exactly. -/
def onTotal : Functor (total F diagram) (total G diagram) where
  obj x := ⟨x.base, K.obj x.source, change.component x.source ≫ x.route⟩
  map {a b} f := ⟨f.base, K.map f.source, (B.assoc _ _ _).symm.trans
    ((congrArg (· ≫ b.route) (change.natural f.source)).trans
      ((B.assoc _ _ _).trans ((congrArg (B.thenDo (change.component a.source)) f.square).trans (B.assoc _ _ _).symm)))⟩
  map_id x := Move.ext rfl (K.map_id x.source)
  map_comp f g := Move.ext rfl (K.map_comp f.source g.source)

theorem onTotal_base :
    (onTotal F G K change diagram).comp (SyntacticCwF.QuillenB.base G diagram) =
      SyntacticCwF.QuillenB.base F diagram := rfl

theorem atVertex_reads (j : J.Obj) :
    (atVertex F diagram j).comp (onTotal F G K change diagram) =
      (onFibre F G K change (diagram.obj j)).comp (atVertex G diagram j) := rfl

variable (final : J.Obj) (toFinal : ∀ j : J.Obj, J.Hom j final)
  (unique : ∀ {j : J.Obj} (first next : J.Hom j final), first = next)

/-- Reading the complete comparison at the terminal vertex of the
    earlier diagram agrees strictly with comparing its old and new
    terminal fibres. -/
theorem toLast_reads :
    (onTotal F G K change diagram).comp (toLast G diagram final toFinal unique) =
      (toLast F diagram final toFinal unique).comp (onFibre F G K change (diagram.obj final)) := by
  let first := (onTotal F G K change diagram).comp (toLast G diagram final toFinal unique)
  let next := (toLast F diagram final toFinal unique).comp (onFibre F G K change (diagram.obj final))
  have onObj (x : (total F diagram).Obj) : first.obj x = next.obj x :=
    congrArg (SyntacticCwF.QuillenB.FibreObject.mk (K.obj x.source)) (B.assoc _ _ _)
  refine Functor.ext_pointwise onObj ?_
  intro a b move
  have ext {r s r' s' : (SyntacticCwF.QuillenB.fibre G (diagram.obj final)).Obj}
      (a : r = r') (b : s = s') {f : SyntacticCwF.QuillenB.FibreMove r s}
      {g : SyntacticCwF.QuillenB.FibreMove r' s'} (same : HEq f.source g.source) : HEq f g := by
    cases a
    cases b
    exact heq_of_eq (SyntacticCwF.QuillenB.FibreMove.ext (eq_of_heq same))
  exact ext (onObj a) (onObj b) HEq.rfl

variable {T : SortCategory.{v,w}} (eval : Realization.{u,v,w} T)

/-- On a full earlier comma diagram with a terminal vertex the
    relative comparison inverts exactly when its actual terminal
    vertex comparison does. Other transitions are not hypotheses. -/
def realizedTotalOfLast
    (inverted : Inverse (eval.nerveFunctor.map (onFibre F G K change (diagram.obj final)))) :
    Inverse (eval.nerveFunctor.map (onTotal F G K change diagram)) := by
  let r := eval.nerveFunctor
  let upper := onTotal F G K change diagram
  let lower := onFibre F G K change (diagram.obj final)
  let first := toLast F diagram final toFinal unique
  let next := toLast G diagram final toFinal unique
  have strict := (r.map_comp upper next).symm.trans
    ((congrArg r.map (toLast_reads F G K change diagram final toFinal unique)).trans (r.map_comp first lower))
  exact InvertibleSquare.top strict (realizedToLast F diagram final toFinal unique eval)
    (realizedToLast G diagram final toFinal unique eval) inverted

def realizedLastOfTotal
    (inverted : Inverse (eval.nerveFunctor.map (onTotal F G K change diagram))) :
    Inverse (eval.nerveFunctor.map (onFibre F G K change (diagram.obj final))) := by
  let r := eval.nerveFunctor
  let upper := onTotal F G K change diagram
  let lower := onFibre F G K change (diagram.obj final)
  let first := toLast F diagram final toFinal unique
  let next := toLast G diagram final toFinal unique
  have strict := (r.map_comp upper next).symm.trans
    ((congrArg r.map (toLast_reads F G K change diagram final toFinal unique)).trans (r.map_comp first lower))
  exact InvertibleSquare.bottom strict (realizedToLast F diagram final toFinal unique eval)
    (realizedToLast G diagram final toFinal unique eval) inverted

section Simplex

open SyntacticCwF.QuillenB.Large (simplexPullback simplexChange vertexIntoSimplex realizedVertexIntoSimplex)

variable {n : Nat} (σ : Nerve.Simplex B n)

/-- Compare the literal strict inverse images of a representable
    simplex. Its ordinal clock and original base chain are unchanged. -/
def onSimplex : Simplicial.Map (simplexPullback F σ) (simplexPullback G σ) where
  apply x := ⟨(Nerve.map (onTotal F G K change (Nerve.identity B)) x.val.1, x.val.2), x.property⟩
  natural a x := Subtype.ext (Prod.ext
    (Nerve.map_restrict (onTotal F G K change (Nerve.identity B)) x.val.1 a) rfl)

theorem onSimplex_clock {m : Nat} (x : (simplexPullback F σ).grade m) :
    ((onSimplex F G K change σ).apply x).val.2 = x.val.2 := rfl

/-- Full comparison of the original simplex preimages commutes with
    restriction along any face or degeneracy operator. -/
theorem onSimplex_change {m : Nat} (a : Nerve.OrdinalMap m n) :
    (onSimplex F G K change (Nerve.restrict σ a)).thenMap (simplexChange G σ a) =
      (simplexChange F σ a).thenMap (onSimplex F G K change σ) := rfl

theorem onSimplex_vertex (i : Fin (n+1)) :
    (vertexIntoSimplex F σ i).thenMap (onSimplex F G K change σ) =
      (Simplicial.nerveMap (onFibre F G K change (σ.obj i))).thenMap (vertexIntoSimplex G σ i) := rfl

/-- A comparison on an actual earlier vertex of a simplex yields the
    entire simplex-preimage comparison, provided the two corresponding
    changes from that vertex to the last vertex are inverted. -/
def realizedSimplexOfVertex (i : Fin (n+1))
    (first : Inverse (eval.nerveFunctor.map (transport F (σ.map (lastArrow n i)))))
    (next : Inverse (eval.nerveFunctor.map (transport G (σ.map (lastArrow n i)))))
    (atVertexInv : Inverse (eval.nerveFunctor.map (onFibre F G K change (σ.obj i)))) :
    Inverse (eval.functor.map (onSimplex F G K change σ)) := by
  let r := eval.functor
  let firstMap := vertexIntoSimplex F σ i
  let nextMap := vertexIntoSimplex G σ i
  let vertexMap := Simplicial.nerveMap (onFibre F G K change (σ.obj i))
  let simplexMap := onSimplex F G K change σ
  have square := (r.map_comp firstMap simplexMap).symm.trans
    ((congrArg r.map (onSimplex_vertex F G K change σ i)).trans (r.map_comp vertexMap nextMap))
  exact InvertibleSquare.bottom square.symm (realizedVertexIntoSimplex F σ eval i first)
    (realizedVertexIntoSimplex G σ eval i next) atVertexInv

private theorem transportIdentity {C : SortCategory.{u,u}} (H : Functor C B) (atBase : B.Obj) :
    transport H (B.id atBase) = Nerve.identity (SyntacticCwF.QuillenB.fibre H atBase) := by
  have objects (x : (SyntacticCwF.QuillenB.fibre H atBase).Obj) :
      (transport H (B.id atBase)).obj x = x :=
    congrArg (SyntacticCwF.QuillenB.FibreObject.mk x.source) (B.then_id x.route)
  refine Functor.ext_pointwise objects ?_
  intro a b f
  have ext {p q p' q' : (SyntacticCwF.QuillenB.fibre H atBase).Obj} (ap : p = p') (aq : q = q')
      {f : SyntacticCwF.QuillenB.FibreMove p q} {g : SyntacticCwF.QuillenB.FibreMove p' q'}
      (read : HEq f.source g.source) : HEq f g := by
    cases ap
    cases aq
    exact heq_of_eq (SyntacticCwF.QuillenB.FibreMove.ext (eq_of_heq read))
  exact ext (objects a) (objects b) HEq.rfl

private def vertexAtLastInverse {C : SortCategory.{u,u}} (H : Functor C B) :
    Inverse (eval.functor.map (vertexIntoSimplex H σ (Fin.last n))) := by
  have edge : σ.map (lastArrow n (Fin.last n)) = B.id (σ.obj (Fin.last n)) :=
    (congrArg σ.map (Subsingleton.elim _ _)).trans (σ.map_id _)
  have law : transport H (σ.map (lastArrow n (Fin.last n))) = Nerve.identity _ :=
    (congrArg (transport H) edge).trans (transportIdentity H (σ.obj (Fin.last n)))
  let r := eval.nerveFunctor
  have point : r.map (transport H (σ.map (lastArrow n (Fin.last n)))) = T.id _ :=
    (congrArg r.map law).trans (r.map_id _)
  exact realizedVertexIntoSimplex H σ eval (Fin.last n)
    (point.symm ▸ ⟨T.id _, T.id_then _, T.id_then _⟩)

/-- The comparison on the terminal vertex suffices for the entire
    literal simplex preimage, without any extra edge condition. -/
def realizedSimplexOfLast
    (inverted : Inverse (eval.nerveFunctor.map (onFibre F G K change (σ.obj (Fin.last n))))) :
    Inverse (eval.functor.map (onSimplex F G K change σ)) := by
  let r := eval.functor
  have square := (r.map_comp (vertexIntoSimplex F σ (Fin.last n)) (onSimplex F G K change σ)).symm.trans
    ((congrArg r.map (onSimplex_vertex F G K change σ (Fin.last n))).trans (r.map_comp _ (vertexIntoSimplex G σ (Fin.last n))))
  exact InvertibleSquare.bottom square.symm (vertexAtLastInverse eval σ F) (vertexAtLastInverse eval σ G) inverted

/-- Inversion on the whole strict simplex preimage also detects it on
    the original last vertex. -/
def realizedLastOfSimplex (inverted : Inverse (eval.functor.map (onSimplex F G K change σ))) :
    Inverse (eval.nerveFunctor.map (onFibre F G K change (σ.obj (Fin.last n)))) := by
  let r := eval.functor
  have square := (r.map_comp (vertexIntoSimplex F σ (Fin.last n)) (onSimplex F G K change σ)).symm.trans
    ((congrArg r.map (onSimplex_vertex F G K change σ (Fin.last n))).trans (r.map_comp _ (vertexIntoSimplex G σ (Fin.last n))))
  exact InvertibleSquare.top square.symm (vertexAtLastInverse eval σ F) (vertexAtLastInverse eval σ G) inverted

end Simplex

/-- Inversion on the original strict inverse images of all earlier
    simplices gives the global relative Quillen comparison. The
    terminal-vertex result reduces this test to literal vertices. -/
def realizedInverseOfSimplexMaps
    (inverted : ∀ {n : Nat} (σ : Nerve.Simplex B n), Inverse (eval.functor.map (onSimplex F G K change σ))) :
    Inverse (eval.functor.map (Simplicial.nerveMap K)) :=
  realizedInverse F G K change eval fun b =>
    realizedLastOfSimplex F G K change eval (constant (Nerve.ordinal 0) B b)
      (inverted (constant (Nerve.ordinal 0) B b))

end NatCubical.Glue.Sections.SignatureRelativeQuillenOverRealization
