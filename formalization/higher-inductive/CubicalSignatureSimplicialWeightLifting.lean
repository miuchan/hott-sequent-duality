import CubicalSignatureSimplicialWeightCellGluing
import CubicalSignatureSimplicialTrivialExtension
import CubicalSignatureSimplicialMonoProduct

namespace NatCubical.Glue.Sections.SignatureSimplicialWeightLifting

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation)
open GuardedCarrierReflection.LocalizedEquivalence (compose)
open RoofNerves
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialMappingObject (product productMap)
open SignatureSimplicialDiagramMapping (Diagram tensor mapping transformation_ext reparametrize evaluate parametrize)
open SignatureSimplicialRepresentableWeight (Weight diagram space Simplex tail)
open SignatureSimplicialNondegenerate (Nondegenerate dimension dimension_restrict_le)
open SignatureSimplicialWeightSkeleta
open SignatureSimplicialWeightCellGluing (Data glue glue_reads_old onCell)
open SignatureSimplicialBoundaryProduct (Subobject box boxPushout takeBoundary takeInner)
open SignatureSimplicialFiltrationLifting (Square Filler Lifts Pushout)
open SignatureSimplicialTrivialExtension (Trivial)

universe u
noncomputable section

variable {C : SortCategory.{u,u}} (W : Weight C)
  {F G : Diagram.{u,u} C} (map : Transformation F G)
  {K : Simplicial.{u}} (A : Subobject K)
  (cellLifts : ∀ {n} (shape : W.shapes.grade n),
    Lifts (box n A).include_ (map.component (lastSource W shape)))
  (top : Transformation (tensor (diagram W) A.domain) F)
  (bottom : Transformation (tensor (diagram W) K) G)

/-- The given square uses the whole original parameter and a strict
    transformation of coefficient diagrams. -/
abbrev Agrees := compose top map = compose (reparametrize (diagram W) A.include_) bottom

variable (agrees : Agrees W map A top bottom)

private abbrev delta := SignatureBisimplicialSkeletalAttachment.representable.{u}
private abbrev boundary := SignatureBisimplicialSkeletalAttachment.boundary.{u}
private abbrev stagePoint (n : Nat) (Y : C.Obj) (m : Nat) := ((stage W n).obj Y).grade m

/-- A solution on the current indexing-chain skeleton records its
    two exact identities on arbitrary original parameter simplices. -/
structure State (n : Nat) where
  lift : Transformation (tensor (stage W n) K) F
  readsTop : ∀ (Y : C.Obj) {m : Nat} (x : stagePoint W n Y m) (a : A.domain.grade m),
    (lift.component Y).apply (x, a.val) = (top.component Y).apply (x.val, a)
  readsBottom : ∀ (Y : C.Obj) {m : Nat} (x : stagePoint W n Y m) (a : K.grade m),
    (map.component Y).apply ((lift.component Y).apply (x, a)) = (bottom.component Y).apply (x.val, a)

private theorem empty {Y : C.Obj} {m : Nat} (p : stagePoint W 0 Y m) : False := Nat.not_lt_zero _ p.property

def start : State W map A top bottom 0 where
  lift := ⟨fun _ => ⟨fun x => (empty W x.1).elim, fun _ x => (empty W x.1).elim⟩,
    fun _ => Simplicial.Map.ext fun x => (empty W x.1).elim⟩
  readsTop _ {_} x _ := (empty W x).elim
  readsBottom _ {_} x _ := (empty W x).elim

section Cell

variable {n : Nat} (old : State W map A top bottom n) (chain : W.shapes.grade n)

private abbrev centre := lastSource W chain

private def newCell : Simplicial.Map (delta n) (space W (centre W chain)) where
  apply a := cellValue W chain (C.id _) a.down
  natural a x := ((space W (centre W chain)).comp a x.down ⟨chain, C.id _⟩).symm

private def oldCell : Simplicial.Map (boundary n) ((stage W n).obj (centre W chain)) :=
  ⟨fun a => ⟨cellValue W chain (C.id _) a.val.down, boundary_below W a.val.down chain a.property⟩,
    fun a x => Subtype.ext (((space W (centre W chain)).comp a x.val.down ⟨chain, C.id _⟩).symm)⟩

private def fromParameter (chain : W.shapes.grade n) :
    Simplicial.Map (product (delta n) A.domain) (F.obj (centre W chain)) :=
  (productMap (newCell W chain) (Simplicial.Map.identity _)).thenMap (top.component _)

private def fromBoundary : Simplicial.Map (product (boundary n) K) (F.obj (centre W chain)) :=
  (productMap (oldCell W chain) (Simplicial.Map.identity _)).thenMap (old.lift.component _)

private def underCell (chain : W.shapes.grade n) : Simplicial.Map (product (delta n) K) (G.obj (centre W chain)) :=
  (productMap (newCell W chain) (Simplicial.Map.identity _)).thenMap (bottom.component _)

private theorem boxAgreement :
    (SignatureSimplicialBoundaryProduct.intersectionToBoundary n A).thenMap (fromBoundary W map A top bottom old chain) =
      (SignatureSimplicialBoundaryProduct.intersectionToInner n A).thenMap (fromParameter W A top chain) :=
  Simplicial.Map.ext fun x => old.readsTop _ ((oldCell W chain).apply x.1) x.2

private def boxTop : Simplicial.Map (box n A).domain (F.obj (centre W chain)) :=
  (boxPushout n A).glue (fromBoundary W map A top bottom old chain) (fromParameter W A top chain)
    (boxAgreement W map A top bottom old chain)

private theorem boxTop_boundary {m : Nat} (x : (product (boundary n) K).grade m) :
    (boxTop W map A top bottom old chain).apply ((takeBoundary n A).apply x) =
      (fromBoundary W map A top bottom old chain).apply x :=
  congrArg (fun f => f.apply x) ((boxPushout n A).readsLeft (fromBoundary W map A top bottom old chain)
    (fromParameter W A top chain) (boxAgreement W map A top bottom old chain))

private theorem boxTop_parameter {m : Nat} (x : (product (delta n) A.domain).grade m) :
    (boxTop W map A top bottom old chain).apply ((takeInner n A).apply x) = (fromParameter W A top chain).apply x :=
  congrArg (fun f => f.apply x) ((boxPushout n A).readsRight (fromBoundary W map A top bottom old chain)
    (fromParameter W A top chain) (boxAgreement W map A top bottom old chain))

/-- The boundary problem of one actual represented cell, with the
    lower skeleton and the given parameter wall held fixed. -/
def cellSquare : Square (box n A).include_ (map.component (centre W chain)) :=
  ⟨boxTop W map A top bottom old chain, underCell W bottom chain, by
    apply (boxPushout n A).unique
    · apply Simplicial.Map.ext
      intro m x
      change (map.component (centre W chain)).apply
        ((boxTop W map A top bottom old chain).apply ((takeBoundary n A).apply x)) = _
      rw [boxTop_boundary]
      exact old.readsBottom _ ((oldCell W chain).apply x.1) x.2
    · apply Simplicial.Map.ext
      intro m x
      change (map.component (centre W chain)).apply
        ((boxTop W map A top bottom old chain).apply ((takeInner n A).apply x)) = _
      rw [boxTop_parameter]
      exact congrArg (fun f => (f.component (centre W chain)).apply ((newCell W chain).apply x.1, x.2)) agrees
  ⟩

/-- The named cell square reads the exact boundary already chosen
    on the lower skeleton. -/
theorem cellSquare_boundary {m : Nat} (a : (boundary n).grade m) (x : K.grade m) :
    (cellSquare W map A top bottom agrees old chain).top.apply ((takeBoundary n A).apply (a, x)) =
      (old.lift.component (centre W chain)).apply ((oldCell W chain).apply a, x) :=
  boxTop_boundary W map A top bottom old chain (a, x)

private theorem cell_reads_boundary
    (filler : Filler (cellSquare W map A top bottom agrees old chain)) {m : Nat} (shape : Nerve.OrdinalMap m n)
    (wall : ¬ Function.Surjective shape.value) (x : K.grade m) :
    filler.map.apply (ULift.up shape, x) =
      (old.lift.component (centre W chain)).apply (⟨cellValue W chain (C.id _) shape, boundary_below W shape chain wall⟩, x) :=
  let point := (⟨ULift.up shape, wall⟩, x)
  (congrArg (fun f => f.apply ((takeBoundary n A).apply point))
    filler.readsTop).trans (boxTop_boundary W map A top bottom old chain point)

private theorem cell_reads_parameter
    (filler : Filler (cellSquare W map A top bottom agrees old chain)) {m : Nat} (shape : Nerve.OrdinalMap m n) (x : A.domain.grade m) :
    filler.map.apply (ULift.up shape, x.val) =
      (top.component (centre W chain)).apply (cellValue W chain (C.id _) shape, x) :=
  let point := (ULift.up shape, x)
  (congrArg (fun f => f.apply ((takeInner n A).apply point))
    filler.readsTop).trans (boxTop_parameter W map A top bottom old chain point)

end Cell

/-- It suffices to solve the actual list of nondegenerate-cell boundary
    problems over the current lift. -/
abbrev CellFillers {n : Nat} (old : State W map A top bottom n) :=
  ∀ (x : W.shapes.grade n), Nondegenerate W.shapes x →
    Filler (cellSquare W map A top bottom agrees old x)

private def pieces {n : Nat} (old : State W map A top bottom n)
    (fillers : CellFillers W map A top bottom agrees old) : SignatureSimplicialWeightCellGluing.Data W F K n where
  old := old.lift
  fresh x proof := (fillers x proof).map
  boundary x proof := cell_reads_boundary W map A top bottom agrees old x (fillers x proof)

theorem cell_natural {n m : Nat} (chain : W.shapes.grade n) (a : Nerve.OrdinalMap m n)
    {Y : C.Obj} (f : C.Hom (centre W chain) Y) :
    ((diagram W).map f).apply (cellValue W chain (C.id (centre W chain)) a) = cellValue W chain f a := by
  change (⟨W.shapes.restrict a chain, C.thenDo (C.thenDo (tail W a chain) (C.id _)) f⟩ : Simplex W Y m) = _
  exact Sigma.ext rfl (heq_of_eq (congrArg (fun g => C.thenDo g f) (C.then_id _)))

/-- Assemble the solved cells into the next skeleton, with the exact
    two readback identities on every represented right arrow. -/
def extendStage {n : Nat} (old : State W map A top bottom n)
    (fillers : CellFillers W map A top bottom agrees old) : State W map A top bottom (n+1) where
  lift := glue W F K n (pieces W map A top bottom agrees old fillers)
  readsTop Y {m} x a := by
    by_cases before : dimension W.shapes x.val.1 < n
    · exact (glue_reads_old W F K n (pieces W map A top bottom agrees old fillers) Y ⟨x.val, before⟩ a.val).trans
        (old.readsTop Y ⟨x.val, before⟩ a)
    · let p := present W x.val (Nat.le_antisymm (Nat.le_of_lt_succ x.property) (Nat.le_of_not_gt before))
      have reads : x = ((cell W p.chain).component Y).apply (p.name, ULift.up p.index) := Subtype.ext p.reads.symm
      rw [reads]
      exact (onCell W F K n (pieces W map A top bottom agrees old fillers) Y
        p.chain p.nondegenerate p.name p.index a.val).trans
        ((congrArg (F.map p.name).apply (cell_reads_parameter W map A top bottom agrees old p.chain (fillers p.chain p.nondegenerate) p.index a)).trans
          ((congrArg (fun f => f.apply (cellValue W p.chain (C.id _) p.index, a)) (top.natural p.name)).symm.trans
            (congrArg (fun z => (top.component Y).apply (z, a)) (cell_natural W p.chain p.index p.name))))
  readsBottom Y {m} x a := by
    by_cases before : dimension W.shapes x.val.1 < n
    · exact (congrArg (map.component Y).apply
        (glue_reads_old W F K n (pieces W map A top bottom agrees old fillers) Y ⟨x.val, before⟩ a)).trans
        (old.readsBottom Y ⟨x.val, before⟩ a)
    · let p := present W x.val (Nat.le_antisymm (Nat.le_of_lt_succ x.property) (Nat.le_of_not_gt before))
      have reads : x = ((cell W p.chain).component Y).apply (p.name, ULift.up p.index) := Subtype.ext p.reads.symm
      let filler := fillers p.chain p.nondegenerate
      rw [reads]
      exact (congrArg (map.component Y).apply (onCell W F K n (pieces W map A top bottom agrees old fillers) Y
        p.chain p.nondegenerate p.name p.index a)).trans
        ((congrArg (fun f => f.apply (filler.map.apply (ULift.up p.index, a))) (map.natural p.name)).trans
          ((congrArg (G.map p.name).apply (congrArg (fun f => f.apply (ULift.up p.index, a)) filler.readsBottom)).trans
            ((congrArg (fun f => f.apply (cellValue W p.chain (C.id _) p.index, a)) (bottom.natural p.name)).symm.trans
              (congrArg (fun z => (bottom.component Y).apply (z, a)) (cell_natural W p.chain p.index p.name)))))

/-- Strict agreement of two skeleton lifts on the entire smaller
    skeleton, for every represented object and every parameter. -/
abbrev Retains {i j : Nat} (le : i ≤ j) (small : State W map A top bottom i)
    (large : State W map A top bottom j) :=
  ∀ (Y : C.Obj) {m : Nat} (x : stagePoint W i Y m) (k : K.grade m),
    (large.lift.component Y).apply (⟨x.val, Nat.lt_of_lt_of_le x.property le⟩, k) =
      (small.lift.component Y).apply (x, k)

theorem extendStage_retains {n : Nat} (old : State W map A top bottom n)
    (fillers : CellFillers W map A top bottom agrees old) :
    Retains W map A top bottom (Nat.le_succ n) old (extendStage W map A top bottom agrees old fillers) :=
  fun Y {_} x k => glue_reads_old W F K n (pieces W map A top bottom agrees old fillers) Y x k

/-- The extended lift reads the chosen filler on each attached cell,
    including its arbitrary original represented arrow. -/
theorem extendStage_cell {n m : Nat} (old : State W map A top bottom n)
    (fillers : CellFillers W map A top bottom agrees old)
    (q : W.shapes.grade n) (active : Nondegenerate W.shapes q) (Y : C.Obj)
    (f : C.Hom (lastSource W q) Y) (a : Nerve.OrdinalMap m n) (k : K.grade m) :
    ((extendStage W map A top bottom agrees old fillers).lift.component Y).apply
        (((cell W q).component Y).apply (f, ULift.up a), k) =
      (F.map f).apply ((fillers q active).map.apply (ULift.up a, k)) :=
  onCell W F K n (pieces W map A top bottom agrees old fillers) Y q active f a k

/-- A lift on the next skeleton that retains the given lower lift
    supplies a filler of the actual boundary square of each cell. -/
def readCellFiller {n : Nat} (old : State W map A top bottom n) (next : State W map A top bottom (n+1))
    (kept : Retains W map A top bottom (Nat.le_succ n) old next) (x : W.shapes.grade n) :
    Filler (cellSquare W map A top bottom agrees old x) := by
  let Y := lastSource W x
  let enter : Simplicial.Map (product (delta n) K) ((tensor (stage W (n+1)) K).obj Y) :=
    ⟨fun z => (((cell W x).component Y).apply (C.id Y, z.1), z.2),
      fun a z => Prod.ext (((cell W x).component Y).natural a (C.id Y, z.1)) rfl⟩
  let lifted := enter.thenMap (next.lift.component Y)
  refine ⟨lifted, ?_, ?_⟩
  · apply (boxPushout n A).unique
    · apply Simplicial.Map.ext
      intro m point
      change (next.lift.component Y).apply (((cell W x).component Y).apply (C.id Y, point.1.val), point.2) =
        (boxTop W map A top bottom old x).apply ((takeBoundary n A).apply point)
      exact (kept Y ((oldCell W x).apply point.1) point.2).trans (boxTop_boundary W map A top bottom old x point).symm
    · apply Simplicial.Map.ext
      intro m point
      change (next.lift.component Y).apply (((cell W x).component Y).apply (C.id Y, point.1), point.2.val) =
        (boxTop W map A top bottom old x).apply ((takeInner n A).apply point)
      exact (next.readsTop Y (((cell W x).component Y).apply (C.id Y, point.1)) point.2).trans
        (boxTop_parameter W map A top bottom old x point).symm
  · exact Simplicial.Map.ext fun z => next.readsBottom Y (((cell W x).component Y).apply (C.id Y, z.1)) z.2

/-- The strict next-skeleton extension problem is equivalent to
    fillability of exactly the nondegenerate represented cells. -/
theorem extendStage_iff {n : Nat} (old : State W map A top bottom n) :
    Nonempty { next : State W map A top bottom (n+1) //
      Retains W map A top bottom (Nat.le_succ n) old next } ↔
    ∀ (x : W.shapes.grade n), Nondegenerate W.shapes x →
      Nonempty (Filler (cellSquare W map A top bottom agrees old x)) := by
  refine ⟨fun ⟨next⟩ x _ => ⟨readCellFiller W map A top bottom agrees old next.val next.property x⟩, fun h => ?_⟩
  let fillers : CellFillers W map A top bottom agrees old := fun x active => Classical.choice (h x active)
  exact ⟨⟨extendStage W map A top bottom agrees old fillers, extendStage_retains W map A top bottom agrees old fillers⟩⟩

/-- A sequence of strict lifts on the actual indexing skeleta. -/
structure Tower where
  state : ∀ n, State W map A top bottom n
  retains : ∀ n, Retains W map A top bottom (Nat.le_succ n) (state n) (state (n+1))

namespace Tower

variable (tower : Tower W map A top bottom)

theorem agree {i j : Nat} (le : i ≤ j) :
    Retains W map A top bottom le (tower.state i) (tower.state j) := by
  intro Y m x k
  induction j with
  | zero => have same : i = 0 := Nat.eq_zero_of_le_zero le; subst i; rfl
  | succ j ih =>
    obtain same | earlier := Nat.eq_or_lt_of_le le
    · subst i; rfl
    · have small : i ≤ j := Nat.le_of_lt_succ earlier
      exact (tower.retains j Y ⟨x.val, Nat.lt_of_lt_of_le x.property small⟩ k).trans (ih small)

private def finalValue (Y : C.Obj) {m : Nat} (x : Simplex W Y m) (k : K.grade m) : (F.obj Y).grade m :=
  let rank := dimension W.shapes x.1
  ((tower.state (rank+1)).lift.component Y).apply (⟨x, Nat.lt_succ_self rank⟩, k)

/-- Assemble the chosen tower, preserving every lower skeletal lift. -/
def assemble : Transformation (tensor (diagram W) K) F where
  component Y := ⟨fun x => finalValue W map A top bottom tower Y x.1 x.2, fun a x => by
    let rank := dimension W.shapes x.1.1
    let next := dimension W.shapes (SignatureSimplicialRepresentableWeight.restrict W a x.1).1
    have smaller : next ≤ rank := dimension_restrict_le (X := W.shapes) a x.1.1
    let old := tower.state (rank+1)
    exact (agree W map A top bottom tower (Nat.succ_le_succ smaller) Y
      ⟨SignatureSimplicialRepresentableWeight.restrict W a x.1, Nat.lt_succ_self next⟩ (K.restrict a x.2)).symm.trans
      ((old.lift.component Y).natural a (⟨x.1, Nat.lt_succ_self rank⟩, x.2))⟩
  natural {Y Z} f := by
    apply Simplicial.Map.ext
    intro m x
    let rank := dimension W.shapes x.1.1
    let data := tower.state (rank+1)
    exact congrArg (fun p => p.apply (⟨x.1, Nat.lt_succ_self rank⟩, x.2)) (data.lift.natural f)

theorem assemble_reads (n : Nat) (Y : C.Obj) {m : Nat} (x : stagePoint W n Y m) (k : K.grade m) :
    ((assemble W map A top bottom tower).component Y).apply (x.val, k) = ((tower.state n).lift.component Y).apply (x, k) :=
  (agree W map A top bottom tower x.property Y ⟨x.val, Nat.lt_succ_self _⟩ k).symm

theorem assemble_top : compose (reparametrize (diagram W) A.include_) (assemble W map A top bottom tower) = top :=
  transformation_ext fun Y => Simplicial.Map.ext fun x =>
    (tower.state (dimension W.shapes x.1.1 + 1)).readsTop Y ⟨x.1, Nat.lt_succ_self _⟩ x.2

theorem assemble_bottom : compose (assemble W map A top bottom tower) map = bottom :=
  transformation_ext fun Y => Simplicial.Map.ext fun x =>
    (tower.state (dimension W.shapes x.1.1 + 1)).readsBottom Y ⟨x.1, Nat.lt_succ_self _⟩ x.2

end Tower

/-- Build a tower from a prescribed zero skeleton and relative
    positive-stage solutions. The initial stage is empty. -/
def towerFromZero (zero : State W map A top bottom 1)
    (extendPositive : ∀ n, (old : State W map A top bottom (n+1)) →
      CellFillers W map A top bottom agrees old) : Tower W map A top bottom := by
  let positive : ∀ n, State W map A top bottom (n+1) :=
    Nat.rec zero (fun n old => extendStage W map A top bottom agrees old (extendPositive n old))
  let states : ∀ n, State W map A top bottom n
    | 0 => start W map A top bottom
    | n+1 => positive n
  refine ⟨states, ?_⟩
  intro n
  cases n with
  | zero => exact fun _ {_} x _ => (empty W x).elim
  | succ n => exact extendStage_retains W map A top bottom agrees (states (n+1)) (extendPositive n (states (n+1)))

theorem towerFromZero_reads (zero : State W map A top bottom 1)
    (extendPositive : ∀ n, (old : State W map A top bottom (n+1)) →
      CellFillers W map A top bottom agrees old) :
    (towerFromZero W map A top bottom agrees zero extendPositive).state 1 = zero := rfl

private def steps : ∀ n, State W map A top bottom n
  | 0 => start W map A top bottom
  | n+1 => extendStage W map A top bottom agrees (steps n) (fun x _ => cellLifts x _)

private def canonicalTower : Tower W map A top bottom where
  state := steps W map A cellLifts top bottom agrees
  retains n := extendStage_retains W map A top bottom agrees (steps W map A cellLifts top bottom agrees n)
    (fun x _ => cellLifts x _)

/-- A pointwise lifting problem for strict diagrams lifts across the weight
    with an arbitrary simplicial subobject of the common parameter.
    The assembled lift retains the actual represented right arrows. -/
def extension : Transformation (tensor (diagram W) K) F :=
  (canonicalTower W map A cellLifts top bottom agrees).assemble

theorem extension_top : compose (reparametrize (diagram W) A.include_) (extension W map A cellLifts top bottom agrees) = top :=
  (canonicalTower W map A cellLifts top bottom agrees).assemble_top

theorem extension_bottom : compose (extension W map A cellLifts top bottom agrees) map = bottom :=
  (canonicalTower W map A cellLifts top bottom agrees).assemble_bottom

/-- Every ordinal map into the zero-dimensional simplex is surjective. -/
theorem ontoZero {m : Nat} (a : Nerve.OrdinalMap m 0) : Function.Surjective a.value :=
  fun x => ⟨⟨0, Nat.zero_lt_succ m⟩, Fin.ext (by
    have first := (a.value ⟨0, Nat.zero_lt_succ m⟩).isLt
    have last := x.isLt
    omega)⟩

/-- The prescribed square on a selected degree-zero cell. -/
def zeroSquare (q : W.shapes.grade 0) : Square (box 0 A).include_ (map.component (centre W q)) :=
  cellSquare W map A top bottom agrees (start W map A top bottom) q

theorem zeroSquare_top (q : W.shapes.grade 0) {m : Nat} (p : (box 0 A).domain.grade m) :
    (zeroSquare W map A top bottom agrees q).top.apply p =
      (top.component (centre W q)).apply (cellValue W q (C.id _) p.val.1.down,
        ⟨p.val.2, p.property.resolve_left (fun n => n (ontoZero p.val.1.down))⟩) := by
  let inner : (product (delta 0) A.domain).grade m :=
    (p.val.1, ⟨p.val.2, p.property.resolve_left (fun n => n (ontoZero p.val.1.down))⟩)
  have rep : p = (takeInner 0 A).apply inner := Subtype.ext rfl
  exact (congrArg (zeroSquare W map A top bottom agrees q).top.apply rep).trans
    (boxTop_parameter W map A top bottom (start W map A top bottom) q inner)

/-- Every degree of a chosen initial cell retains the selected lift. -/
theorem extension_zero (q : W.shapes.grade 0) {m : Nat} (a : Nerve.OrdinalMap m 0) (k : K.grade m) :
    ((extension W map A cellLifts top bottom agrees).component (centre W q)).apply
        (cellValue W q (C.id _) a, k) =
      (cellLifts q (zeroSquare W map A top bottom agrees q)).map.apply (ULift.up a, k) := by
  have active : Nondegenerate W.shapes q :=
    (SignatureSimplicialNondegenerate.nondegenerate_iff q).mpr
      (Nat.eq_zero_of_le_zero (SignatureSimplicialNondegenerate.Form.normalize q).degree_le)
  let data := pieces W map A top bottom agrees (start W map A top bottom) (fun x _ => cellLifts x _)
  change ((steps W map A cellLifts top bottom agrees
      (dimension W.shapes (W.shapes.restrict a q) + 1)).lift.component _).apply _ = _
  have reads : ((steps W map A cellLifts top bottom agrees
      (dimension W.shapes (W.shapes.restrict a q) + 1)).lift.component _).apply
      (⟨cellValue W q (C.id _) a, Nat.lt_succ_self _⟩, k) =
      ((steps W map A cellLifts top bottom agrees 1).lift.component _).apply
      (((cell W q).component (centre W q)).apply (C.id _, ULift.up a), k) :=
    Tower.agree W map A top bottom (canonicalTower W map A cellLifts top bottom agrees)
      (Nat.succ_le_succ (Nat.zero_le _)) (centre W q)
      (((cell W q).component (centre W q)).apply (C.id _, ULift.up a)) k
  exact reads.trans ((onCell W F K 0 data (centre W q) q active (C.id _) a k).trans
    (congrArg (fun f => f.apply ((cellLifts q (zeroSquare W map A top bottom agrees q)).map.apply (ULift.up a, k)))
      (F.map_id _)))

private def liftSubobject (s : Square A.include_ (SignatureSimplicialDiagramMapping.post (F := diagram W) map)) :
    Filler s := by
  let t := evaluate s.top
  let b := evaluate s.bottom
  have readTop := SignatureSimplicialDiagramMapping.evaluate_preparametrize A.include_ s.bottom
  have readBottom := SignatureSimplicialDiagramMapping.evaluate_post map s.top
  have square : Agrees W map A t b :=
    readBottom.symm.trans ((congrArg evaluate s.commutes).trans readTop)
  let lift := extension W map A cellLifts t b square
  let output := parametrize lift
  have fromOutput := SignatureSimplicialDiagramMapping.evaluate_parametrize lift
  have left : evaluate (A.include_.thenMap output) = evaluate s.top :=
    (SignatureSimplicialDiagramMapping.evaluate_preparametrize A.include_ output).trans
      ((congrArg (compose (reparametrize (diagram W) A.include_)) fromOutput).trans
        (extension_top W map A cellLifts t b square))
  have right : evaluate (output.thenMap (SignatureSimplicialDiagramMapping.post (F := diagram W) map)) = evaluate s.bottom :=
    (SignatureSimplicialDiagramMapping.evaluate_post map output).trans
      ((congrArg (fun d => compose d map) fromOutput).trans (extension_bottom W map A cellLifts t b square))
  refine ⟨output, ?_, ?_⟩
  · exact (SignatureSimplicialDiagramMapping.parametrize_evaluate _).symm.trans
      ((congrArg parametrize left).trans (SignatureSimplicialDiagramMapping.parametrize_evaluate _))
  · exact (SignatureSimplicialDiagramMapping.parametrize_evaluate _).symm.trans
      ((congrArg parametrize right).trans (SignatureSimplicialDiagramMapping.parametrize_evaluate _))

/-- Mapping out of a represented weight sends pointwise trivial
    fibrations to actual trivial fibrations of simplicial sets. -/
def postTrivial (trivial : ∀ Y, Trivial (map.component Y)) :
    Trivial (SignatureSimplicialDiagramMapping.post (F := diagram W) map) := fun i monic =>
  let A := SignatureSimplicialMonoProduct.image i
  let into := SignatureSimplicialMonoProduct.imageName i
  let out := SignatureSimplicialMonoProduct.imageRead i monic
  SignatureSimplicialMonoProduct.imageName_original i ▸
    Lifts.compose (Lifts.alongInverse into out (SignatureSimplicialMonoProduct.imageName_read i monic)
      (SignatureSimplicialMonoProduct.imageRead_name i monic))
      (liftSubobject W map A (fun {n} x => trivial (lastSource W x) (box n A).include_ (fun _ _ _ same => Subtype.ext same)))

/-- The boundary-by-horn lifts give a Kan fibration on the mapping
    object whenever the original projection is pointwise Kan. -/
def postKan (kan : ∀ Y, SignatureSimplicialHorn.Kan (map.component Y)) :
    SignatureSimplicialHorn.Kan (SignatureSimplicialDiagramMapping.post (F := diagram W) map) :=
  fun horn => liftSubobject W map (SignatureSimplicialHorn.subobject horn) (fun {n} x =>
    SignatureSimplicialHornGridAttachment.basicProducts n horn (map.component (lastSource W x)) (kan _))

section FibrantTarget

variable (H : Diagram.{u,u} C) (kan : ∀ Y, SignatureSimplicialHorn.Kan (Simplicial.point (H.obj Y)))

private abbrev terminalDiagram := SignatureCocycleNerveInitiality.constant C Simplicial.category Simplicial.Point

private def toTerminal : Transformation H (terminalDiagram (C := C)) :=
  ⟨fun _ => Simplicial.point _, fun _ => rfl⟩

private def constPoint : Simplicial.Map Simplicial.Point (mapping (diagram W) (terminalDiagram (C := C))) :=
  ⟨fun _ => ⟨fun _ => Simplicial.point _, fun _ => rfl⟩, fun _ _ => transformation_ext fun _ => rfl⟩

private theorem terminalMapUnique {J : Simplicial.{u}} (f g : Simplicial.Map J (mapping (diagram W) (terminalDiagram (C := C)))) :
    f = g := Simplicial.Map.ext (fun _ => transformation_ext fun _ => Simplicial.Map.ext fun _ =>
      (show (_ : PUnit) = _ from Subsingleton.elim _ _))

/-- The actual simplicial mapping object out of a weight is Kan when
    the receiving diagram is Kan at every original object. -/
def mappingKan : SignatureSimplicialHorn.Kan (Simplicial.point (mapping (diagram W) H)) := by
  intro horn s
  let next := s.bottom.thenMap (constPoint W)
  let lifted := postKan W (toTerminal H) kan horn
    ⟨s.top, next, terminalMapUnique W _ _⟩
  exact ⟨lifted.map, lifted.readsTop, Simplicial.Map.ext (fun _ => (show (_ : PUnit) = _ from Subsingleton.elim _ _))⟩

end FibrantTarget

end
end NatCubical.Glue.Sections.SignatureSimplicialWeightLifting
