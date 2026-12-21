import CubicalSignatureQuillenOverDoubleRealization
import CubicalSignatureLocalizationTransformations

namespace NatCubical.Glue.Sections.SignatureRelativeQuillenOverRealization

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Inverse Transformation)
open GuardedCarrierReflection
open RoofNerves
open SignatureQuillenOverDoubleRealization
open SignatureSimplicialRealization (Simplicial Bisimplicial Realization)
open SyntacticCwF.QuillenB (fibre FibreObject FibreMove)

universe u v w

variable {A A' B : SortCategory.{u,u}} (F : Functor A B) (G : Functor A' B) (K : Functor A A')
  (change : Transformation (K.comp G) F)

local infixr:70 " ≫ " => B.thenDo

/-- The actual over-comma comparison keeps the new source object
    and precomposes its original route with the given component. -/
def onFibre (b : B.Obj) : Functor (fibre F b) (fibre G b) where
  obj r := ⟨K.obj r.source, change.component r.source ≫ r.route⟩
  map {r s} f := ⟨K.map f.source, (B.assoc _ _ _).symm.trans
    ((congrArg (· ≫ s.route) (change.natural f.source)).trans
      ((B.assoc _ _ _).trans (congrArg (B.thenDo (change.component r.source)) f.square)))⟩
  map_id _ := FibreMove.ext (K.map_id _)
  map_comp f g := FibreMove.ext (K.map_comp f.source g.source)

def move {p q : Nat} (x : Resolution F p q) : Resolution G p q :=
  ⟨x.base, Nerve.map K x.source, change.component (x.source.obj (Fin.last q)) ≫ x.route⟩

private theorem move_inner {p q q' : Nat} (x : Resolution F p q) (shape : Nerve.OrdinalMap q' q) :
    move F G K change (restrictSource x shape) = restrictSource (move F G K change x) shape := by
  refine Resolution.ext ?_ ?_ ?_
  · rfl
  · rfl
  · apply heq_of_eq
    let step := SignatureQuillenDoubleNerve.lastEdge x.source shape
    exact (B.assoc _ _ _).symm.trans
      ((congrArg (· ≫ x.route) (change.natural step).symm).trans (B.assoc _ _ _))

private theorem move_outer {p p' q : Nat} (x : Resolution F p q) (shape : Nerve.OrdinalMap p' p) :
    move F G K change (restrictBase x shape) = restrictBase (move F G K change x) shape :=
  Resolution.ext rfl rfl (heq_of_eq (B.assoc _ _ _).symm)

/-- The comparison preserves both ordinal actions on the actual
    over-oriented double resolution. -/
def doubleMap : Bisimplicial.Map (double F) (double G) where
  row p := ⟨move F G K change (p := p), fun a x => move_inner F G K change x a⟩
  natural a := Simplicial.Map.ext fun x => move_outer F G K change x a

private theorem fibre_eq {b : B.Obj} {a c : FibreObject G b} (source : a.source = c.source)
    (route : HEq a.route c.route) : a = c := by
  cases a
  cases c
  cases source
  cases route
  rfl

private theorem move_heq {b : B.Obj} {a c a' c' : FibreObject G b}
    (first : a = a') (next : c = c') {f : FibreMove a c} {g : FibreMove a' c'}
    (same : HEq f.source g.source) : HEq f g := by
  cases first
  cases next
  exact heq_of_eq (FibreMove.ext (eq_of_heq same))

private theorem onSourceInFibre {p q : Nat} (x : Resolution F p q) :
    sourceInFibre (move F G K change x) =
      Nerve.map (onFibre F G K change (x.base.obj 0)) (sourceInFibre x) := by
  have objects (i : Fin (q+1)) :
      (sourceInFibre (move F G K change x)).obj i =
        (Nerve.map (onFibre F G K change (x.base.obj 0)) (sourceInFibre x)).obj i := by
    let step := SignatureQuillenDoubleNerve.edge x.source (i := i) (j := Fin.last q) (Nat.le_of_lt_succ i.isLt)
    refine fibre_eq G ?_ ?_
    · rfl
    · exact heq_of_eq ((B.assoc _ _ _).symm.trans ((congrArg (· ≫ x.route) (change.natural step)).trans (B.assoc _ _ _)))
  exact Functor.ext_pointwise objects (fun {i j} _ => move_heq G (objects i) (objects j) HEq.rfl)

private def rowMap (p : Nat) := Simplicial.sumMap (fun σ : Nerve.Simplex B p =>
  Simplicial.nerveMap (onFibre F G K change (σ.obj 0)))

/-- Rowwise, the comparison is exactly the coproduct of original
    over-comma comparisons over the first vertex of each same base
    chain. -/
theorem row_reads (p : Nat) :
    ((doubleMap F G K change).row p).thenMap (baseChart G p) =
      (baseChart F p).thenMap (rowMap F G K change p) :=
  Simplicial.Map.ext fun x => congrArg (Sigma.mk x.base) (onSourceInFibre F G K change x)

theorem source_reads :
    (doubleMap F G K change).diagonal.thenMap (sourceAugmentation G).diagonal =
      (sourceAugmentation F).diagonal.thenMap (Simplicial.nerveMap K) := rfl

variable {T : SortCategory.{v,w}} (eval : Realization.{u,v,w} T)

def realizedDoubleInverse
    (inverted : ∀ b : B.Obj, Inverse (eval.functor.map (Simplicial.nerveMap (onFibre F G K change b)))) :
    Inverse (eval.functor.map (doubleMap F G K change).diagonal) :=
  eval.rows (doubleMap F G K change) fun p => by
    let r := eval.functor
    let left := baseChartInverse F p
    let right := baseChartInverse G p
    have square := (r.map_comp ((doubleMap F G K change).row p) (baseChart G p)).symm.trans
      ((congrArg r.map (row_reads F G K change p)).trans (r.map_comp (baseChart F p) (rowMap F G K change p)))
    exact InvertibleSquare.top square
      (eval.strictInverse _ left.inv left.forward_inv left.inv_forward)
      (eval.strictInverse _ right.inv right.forward_inv right.inv_forward)
      (eval.sums _ (fun σ => inverted (σ.obj 0)))

/-- Relative Quillen comparison for actual over-commas. Inversion
    on the vertex nerves implies inversion of the original source
    comparison, using the fully coherent chains and restrictions. -/
def realizedInverse
    (inverted : ∀ b : B.Obj, Inverse (eval.functor.map (Simplicial.nerveMap (onFibre F G K change b)))) :
    Inverse (eval.functor.map (Simplicial.nerveMap K)) := by
  let r := eval.functor
  let top := (doubleMap F G K change).diagonal
  let left := (sourceAugmentation F).diagonal
  let right := (sourceAugmentation G).diagonal
  have square := (r.map_comp top right).symm.trans
    ((congrArg r.map (source_reads F G K change)).trans (r.map_comp left (Simplicial.nerveMap K)))
  exact InvertibleSquare.bottom square (sourceInverse F eval) (sourceInverse G eval)
    (realizedDoubleInverse F G K change eval inverted)

end NatCubical.Glue.Sections.SignatureRelativeQuillenOverRealization
