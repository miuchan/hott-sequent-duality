import CubicalSignatureQuillenRealizedEquivalence

namespace NatCubical.Glue.Sections.SignatureRelativeQuillenRealization

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Inverse Transformation)
open GuardedCarrierReflection
open GuardedCarrierReflection.MarkedComma (replace)
open RoofNerves
open SignatureQuillenDoubleNerve (Resolution BaseFibre double baseChart baseChartBack sourceAugmentation sourceInverse edge)
open SignatureSimplicialRealization (Simplicial Bisimplicial Realization)

universe u v w

variable {A A' B : SortCategory.{u,u}} (F : Functor A B) (G : Functor A' B) (K : Functor A A')
  (change : Transformation F (K.comp G))

local infixr:70 " ≫ " => B.thenDo

/-- Compare double resolutions over the same base. A changing source
    column uses its exact mapped chain and the original comparison
    component at its initial vertex. -/
def move {p q : Nat} (r : Resolution F p q) : Resolution G p q :=
  ⟨r.base, Nerve.map K r.source, r.route ≫ change.component (r.source.obj 0)⟩

private theorem move_inner {p q q' : Nat} (r : Resolution F p q) (shape : Nerve.OrdinalMap q' q) :
    move F G K change (SignatureQuillenDoubleNerve.restrictSource r shape) =
      SignatureQuillenDoubleNerve.restrictSource (move F G K change r) shape := by
  refine Resolution.ext ?_ ?_ ?_
  · rfl
  · rfl
  apply heq_of_eq
  let f := SignatureQuillenDoubleNerve.firstEdge r.source shape
  exact (B.assoc r.route (F.map f) (change.component (r.source.obj (shape.value 0)))).trans
    ((congrArg (B.thenDo r.route) (change.natural f)).trans
      (B.assoc r.route (change.component (r.source.obj 0)) (G.map (K.map f))).symm)

private theorem move_outer {p p' q : Nat} (r : Resolution F p q) (shape : Nerve.OrdinalMap p' p) :
    move F G K change (SignatureQuillenDoubleNerve.restrictBase r shape) =
      SignatureQuillenDoubleNerve.restrictBase (move F G K change r) shape :=
  Resolution.ext rfl rfl (heq_of_eq (B.assoc _ _ _))

/-- The relative comparison respects both independent ordinal actions
    on the actual original double nerve. -/
def doubleMap : Bisimplicial.Map (double F) (double G) where
  row p := ⟨move F G K change (p := p), fun shape x => move_inner F G K change x shape⟩
  natural shape := Simplicial.Map.ext fun x => move_outer F G K change x shape

private def rowCover (n : Nat) := Simplicial.sumMap (fun σ : Nerve.Simplex B n =>
  Simplicial.nerveMap (replace F (σ.obj (Fin.last n)) K change))

private theorem fixedVertex {p q : Nat} (x : Resolution F p q) :
    BaseFibre.toComma (F := G) (base := x.base)
      ⟨(move F G K change x).source, (move F G K change x).route⟩ =
    Nerve.map (replace F (x.base.obj (Fin.last p)) K change)
      (BaseFibre.toComma (F := F) (base := x.base) ⟨x.source, x.route⟩) := by
  have onObjects (j : Fin (q+1)) :
      (BaseFibre.toComma (F := G) (base := x.base)
        ⟨(move F G K change x).source, (move F G K change x).route⟩).obj j =
      (Nerve.map (replace F (x.base.obj (Fin.last p)) K change)
        (BaseFibre.toComma (F := F) (base := x.base) ⟨x.source, x.route⟩)).obj j := by
    let f := edge x.source (i := 0) (j := j) (Nat.zero_le j.val)
    have h : (x.route ≫ change.component (x.source.obj 0)) ≫ G.map (K.map f) =
        (x.route ≫ F.map f) ≫ change.component (x.source.obj j) :=
      (B.assoc _ _ _).trans
        ((congrArg (B.thenDo x.route) (change.natural f).symm).trans (B.assoc _ _ _).symm)
    exact congrArg (GuardedCarrierReflection.MarkedComma.Object.mk (K.obj (x.source.obj j))) h
  refine Functor.ext_pointwise onObjects ?_
  intro i j f
  have mapExt {P Q P' Q' : (GuardedCarrierReflection.MarkedComma.category G (x.base.obj (Fin.last p))).Obj}
      (a : P = P') (b : Q = Q')
      {g : GuardedCarrierReflection.MarkedComma.Arrow P Q} {h : GuardedCarrierReflection.MarkedComma.Arrow P' Q'}
      (same : HEq g.val h.val) : HEq g h := by
    cases a
    cases b
    exact heq_of_eq (Subtype.ext (eq_of_heq same))
  exact mapExt (onObjects i) (onObjects j) HEq.rfl

/-- On each original base chain, the relative comparison is the
    actual induced functor on the under-comma at its last vertex. -/
theorem row_reads (n : Nat) :
    ((doubleMap F G K change).row n).thenMap (baseChart G n) =
      (baseChart F n).thenMap (rowCover F G K change n) :=
  Simplicial.Map.ext fun x => congrArg (Sigma.mk x.base) (fixedVertex F G K change x)

/-- Both the entire source chain and its base projection are retained,
    including endpoints of all original signed ordinal segments. -/
theorem source_reads :
    (doubleMap F G K change).diagonal.thenMap (sourceAugmentation G).diagonal =
      (sourceAugmentation F).diagonal.thenMap (Simplicial.nerveMap K) := rfl

variable {T : SortCategory.{v,w}} (eval : Realization.{u,v,w} T)

private def chartInverse (J : Functor A B) (n : Nat) :
    Inverse (eval.functor.map (baseChart J n)) := by
  let f := baseChart J n
  let b := baseChartBack J n
  have first : f.thenMap b = Simplicial.Map.identity _ :=
    Simplicial.Map.ext fun x => congrArg (fun fibre => (BaseFibre.pack fibre).val)
      (BaseFibre.from_to (⟨x.source, x.route⟩ : BaseFibre J x.base _))
  have next : b.thenMap f = Simplicial.Map.identity _ :=
    Simplicial.Map.ext fun x => congrArg (Sigma.mk x.1) (BaseFibre.to_from x.2)
  exact eval.strictInverse f b first next

/-- A relative comparison over the same base is inverted after
    realization as soon as it is inverted on the original
    under-comma nerve at every base vertex. -/
def realizedDoubleInverse
    (inverted : ∀ b : B.Obj, Inverse (eval.functor.map (Simplicial.nerveMap (replace F b K change)))) :
    Inverse (eval.functor.map (doubleMap F G K change).diagonal) :=
  eval.rows (doubleMap F G K change) fun n => by
    let r := eval.functor
    let top := (doubleMap F G K change).row n
    let bottom := rowCover F G K change n
    have square := (r.map_comp top (baseChart G n)).symm.trans
      ((congrArg r.map (row_reads F G K change n)).trans (r.map_comp (baseChart F n) bottom))
    exact InvertibleSquare.top square (chartInverse eval F n) (chartInverse eval G n)
      (eval.sums _ (fun σ => inverted (σ.obj (Fin.last n))))

/-- Relative Quillen comparison follows from the actual pointwise
    comma functors, with no choice of lifts along arrows of the base.
    The inverse compares the original source augmentations of the
    two strict double nerves. -/
def realizedInverse
    (inverted : ∀ b : B.Obj, Inverse (eval.functor.map (Simplicial.nerveMap (replace F b K change)))) :
    Inverse (eval.functor.map (Simplicial.nerveMap K)) := by
  let r := eval.functor
  let top := (doubleMap F G K change).diagonal
  let left := (sourceAugmentation F).diagonal
  let right := (sourceAugmentation G).diagonal
  let bottom := Simplicial.nerveMap K
  have square := (r.map_comp top right).symm.trans
    ((congrArg r.map (source_reads F G K change)).trans (r.map_comp left bottom))
  exact InvertibleSquare.bottom square (sourceInverse F eval) (sourceInverse G eval)
    (realizedDoubleInverse F G K change eval inverted)

end NatCubical.Glue.Sections.SignatureRelativeQuillenRealization
