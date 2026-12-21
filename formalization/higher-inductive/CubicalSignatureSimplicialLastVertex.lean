import CubicalSignatureQuillenDoubleRealization
import CubicalSignatureSimplicialMappingObject
import CubicalSignatureSimplicialOrdinalFactorization
import CubicalSignatureSimplicialZeroBoundary

namespace NatCubical.Glue.Sections.SignatureSimplicialLastVertex

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation Inverse)
open GuardedCarrierReflection
open RoofNerves
open SignatureSimplicialRealization (Simplicial Bisimplicial Realization)
open SignatureQuillenDoubleNerve (edge edge_comp edge_id)
open SignatureCocycleNerveInitiality (Contraction constant)
open SignatureSimplicialOrdinals (ext)

universe u v w
noncomputable section

variable (S : Simplicial.{u})

/-- The category of actual simplices, including their full ordinal
    operator in every arrow. -/
structure Simplex where
  rank : Nat
  value : S.grade rank

private structure Operator (a b : Simplex S) where
  shape : Nerve.OrdinalMap a.rank b.rank
  reads : S.restrict shape b.value = a.value

private theorem Operator.ext {a b : Simplex S} {f g : Operator S a b} (same : f.shape = g.shape) : f = g := by
  cases f
  cases g
  cases same
  rfl

def category : SortCategory.{u,u} where
  Obj := Simplex S
  Hom a b := ULift.{u} (Operator S a b)
  id a := ⟨⟨Nerve.OrdinalMap.identity a.rank, S.ident a.value⟩⟩
  thenDo {_ _ c} f g := ⟨⟨f.down.shape.comp g.down.shape,
    (S.comp _ _ c.value).symm.trans ((congrArg (S.restrict f.down.shape) g.down.reads).trans f.down.reads)⟩⟩
  id_then _ := congrArg ULift.up (Operator.ext S rfl)
  then_id _ := congrArg ULift.up (Operator.ext S rfl)
  assoc _ _ _ := congrArg ULift.up (Operator.ext S rfl)

/-- Forget only the equality checking that an operator maps to the
    original source simplex. -/
abbrev shape {a b : (category S).Obj} (f : (category S).Hom a b) := f.down.shape

def arrow {a b : (category S).Obj} (index : Nerve.OrdinalMap a.rank b.rank) (reads : S.restrict index b.value = a.value) :
    (category S).Hom a b := ⟨⟨index, reads⟩⟩

theorem shape_reads {a b : (category S).Obj} (f : (category S).Hom a b) : S.restrict (shape S f) b.value = a.value :=
  f.down.reads

theorem arrow_ext {a b : (category S).Obj} {f g : (category S).Hom a b} (same : shape S f = shape S g) : f = g :=
  congrArg ULift.up (Operator.ext S same)

abbrev shapeAt {n : Nat} (chain : Nerve.Simplex (category S) n) {i j : Fin (n+1)} (le : i ≤ j) :=
  shape S (edge chain le)

private theorem shapeAt_comp {n : Nat} (chain : Nerve.Simplex (category S) n) {i j k : Fin (n+1)}
    (a : i ≤ j) (b : j ≤ k) : (shapeAt S chain a).comp (shapeAt S chain b) = shapeAt S chain (Nat.le_trans a b) :=
  congrArg (shape S) (edge_comp chain a b)

private theorem shapeAt_id {n : Nat} (chain : Nerve.Simplex (category S) n) (i : Fin (n+1)) :
    shapeAt S chain (Nat.le_refl i.val) = Nerve.OrdinalMap.identity (chain.obj i).rank :=
  congrArg (shape S) (edge_id chain i)

private def liftLast {n : Nat} (chain : Nerve.Simplex (category S) n) (i : Fin (n+1)) : Fin ((chain.obj (Fin.last n)).rank+1) :=
  (shapeAt S chain (Fin.le_last i)).value (Fin.last (chain.obj i).rank)

private theorem liftLast_mono {n : Nat} (chain : Nerve.Simplex (category S) n) {i j : Fin (n+1)} (order : i ≤ j) :
    liftLast S chain i ≤ liftLast S chain j := by
  let first := shapeAt S chain order
  let next := shapeAt S chain (Fin.le_last j)
  have joins : (first.comp next).value (Fin.last (chain.obj i).rank) = liftLast S chain i :=
    congrArg (fun m => m.value (Fin.last (chain.obj i).rank)) (shapeAt_comp S chain order (Fin.le_last j))
  exact joins ▸ next.mono (Fin.le_last _)

private def lastOrdinal {n : Nat} (chain : Nerve.Simplex (category S) n) : Nerve.OrdinalMap n (chain.obj (Fin.last n)).rank :=
  ⟨liftLast S chain, liftLast_mono S chain⟩

private theorem lastOrdinal_restrict {m n : Nat} (chain : Nerve.Simplex (category S) n) (a : Nerve.OrdinalMap m n) :
    (lastOrdinal S (Nerve.restrict chain a)).comp (shapeAt S chain (Fin.le_last (a.value (Fin.last m)))) =
      a.comp (lastOrdinal S chain) := by
  apply ext
  intro i
  exact congrArg (fun q => q.value (Fin.last (chain.obj (a.value i)).rank))
    (shapeAt_comp S chain (a.mono (Fin.le_last i)) (Fin.le_last (a.value (Fin.last m))))

/-- The last-vertex map evaluates the last simplex on the ordered
    images of the last vertices of the given simplex chain. -/
def lastVertex : Simplicial.Map (Simplicial.nerve (category S)) S where
  apply chain := S.restrict (lastOrdinal S chain) (chain.obj (Fin.last _)).value
  natural {m n} a chain := by
    let into := edge chain (Fin.le_last (a.value (Fin.last m)))
    change S.restrict (lastOrdinal S (Nerve.restrict chain a)) (chain.obj (a.value (Fin.last _))).value = _
    exact (congrArg (S.restrict (lastOrdinal S (Nerve.restrict chain a))) into.down.reads).symm.trans
      ((S.comp _ _ _).trans ((congrArg (fun m => S.restrict m (chain.obj (Fin.last _)).value)
        (lastOrdinal_restrict S chain a)).trans (S.comp _ _ _).symm))

/-- A simplicial map acts on its category of simplices with the
    original ordinal operators unchanged. -/
def mapCategory {T : Simplicial.{u}} (f : Simplicial.Map S T) : Functor (category S) (category T) where
  obj a := ⟨a.rank, f.apply a.value⟩
  map a := arrow T (shape S a) ((f.natural _ _).symm.trans (congrArg f.apply (shape_reads S a)))
  map_id _ := arrow_ext T rfl
  map_comp _ _ := arrow_ext T rfl

/-- Last vertices commute with the actual maps of simplicial sets,
    without passing to components. -/
theorem lastVertex_natural {T : Simplicial.{u}} (f : Simplicial.Map S T) :
    (lastVertex S).thenMap f = (Simplicial.nerveMap (mapCategory S f)).thenMap (lastVertex T) :=
  Simplicial.Map.ext (fun x => f.natural (lastOrdinal S x) (x.obj (Fin.last _)).value)

theorem lastVertex_vertex (a : Simplex S) {n : Nat} :
    (lastVertex S).apply ((Simplicial.vertex (D := category S) a).apply (n := n) PUnit.unit) =
      S.restrict ⟨fun _ => Fin.last a.rank, fun _ => Nat.le_refl _⟩ a.value := rfl

private abbrev Entry (p q : Nat) := Σ chain : Nerve.Simplex (category S) p,
  ULift.{u} (Nerve.OrdinalMap q (chain.obj 0).rank)

private def inner {p q q' : Nat} (a : Nerve.OrdinalMap q' q) (r : Entry S p q) : Entry S p q' :=
  ⟨r.1, ⟨a.comp r.2.down⟩⟩

private def outer {p p' q : Nat} (a : Nerve.OrdinalMap p' p) (r : Entry S p q) : Entry S p' q :=
  ⟨Nerve.restrict r.1 a, ⟨r.2.down.comp (shapeAt S r.1 (Fin.zero_le (a.value 0)))⟩⟩

private def double : Bisimplicial.{u} where
  row p := ⟨Entry S p, inner S, fun _ => rfl, fun _ _ _ => rfl⟩
  restrict a := ⟨outer S a, fun _ _ => rfl⟩
  ident _ := Simplicial.Map.ext fun r => Sigma.ext rfl (heq_of_eq (congrArg (fun m => ULift.up (r.2.down.comp m)) (shapeAt_id S r.1 0)))
  comp a b := Simplicial.Map.ext fun r => Sigma.ext rfl (heq_of_eq
    (congrArg (fun m => ULift.up (r.2.down.comp m))
      (shapeAt_comp S r.1 (Fin.zero_le (b.value 0)) (b.mono (Fin.zero_le (a.value 0))))))

private def evaluate {p q : Nat} (r : Entry S p q) : S.grade q := S.restrict r.2.down (r.1.obj 0).value

private theorem evaluate_outer {p p' q : Nat} (a : Nerve.OrdinalMap p' p) (r : Entry S p q) :
    evaluate S (outer S a r) = evaluate S r :=
  (S.comp _ _ _).symm.trans (congrArg (S.restrict r.2.down) (edge r.1 (Fin.zero_le (a.value 0))).down.reads)

private def toIndex : Bisimplicial.Map (double S) (Bisimplicial.outer (Simplicial.nerve (category S))) where
  row _ := ⟨Sigma.fst, fun _ _ => rfl⟩
  natural _ := rfl

private def toValue : Bisimplicial.Map (double S) (Bisimplicial.inner S) where
  row _ := ⟨evaluate S, fun _ _ => (S.comp _ _ _).symm⟩
  natural a := Simplicial.Map.ext (evaluate_outer S a)

section Rows

private def lastPoint (k : Nat) : Simplicial.Map Simplicial.Point (SignatureBisimplicialSkeletalAttachment.representable.{u} k) :=
  ⟨fun _ => ⟨SignatureSimplicialZeroBoundary.constantOrdinal (Fin.last k)⟩, fun _ _ => rfl⟩

private def coneOrdinal (k : Nat) :
    Simplicial.Homotopy (Simplicial.Map.identity (SignatureBisimplicialSkeletalAttachment.representable.{u} k))
      ((Simplicial.point _).thenMap (lastPoint k)) where
  value x time := ⟨⟨fun i => if time.value i = 0 then x.down.value i else Fin.last k, by
    intro i j le
    have grows := time.mono le
    by_cases low : time.value j = 0
    · have earlier : time.value i = 0 := Fin.le_zero_iff.mp (low ▸ grows)
      simp [low, earlier, x.down.mono le]
    · simp [low]
      exact Fin.le_last _⟩⟩
  zero x := by
    apply congrArg ULift.up
    apply ext
    intro i
    simp [Nerve.constantTime]
  one x := by
    apply congrArg ULift.up
    apply ext
    intro i
    simp [Nerve.constantTime, SignatureSimplicialZeroBoundary.constantOrdinal]
  natural _ _ _ := rfl

private def representablePoint {T : SortCategory.{v,w}} (eval : Realization.{u,v,w} T) (k : Nat) :
    Inverse (eval.functor.map (Simplicial.point (SignatureBisimplicialSkeletalAttachment.representable.{u} k))) := by
  refine ⟨eval.functor.map (lastPoint k), (eval.functor.map_comp _ _).symm.trans ?_,
    (eval.functor.map_comp _ _).symm.trans (eval.functor.map_id _)⟩
  exact (eval.homotopy (coneOrdinal k)).symm.trans (eval.functor.map_id _)

private def rowsInverse {T : SortCategory.{v,w}} (eval : Realization.{u,v,w} T) :
    Inverse (eval.functor.map (toIndex S).diagonal) :=
  eval.rows (toIndex S) (fun n =>
    let G := fun c : Nerve.Simplex (category S) n => SignatureBisimplicialSkeletalAttachment.representable.{u} (c.obj 0).rank
    let forget := Simplicial.sumMap (fun c => Simplicial.point (G c))
    let point := Simplicial.sumIndex (fun _ : Nerve.Simplex (category S) n => (Simplicial.Point : Simplicial.{u}))
    show Inverse (eval.functor.map (forget.thenMap point)) from eval.composed
      (eval.sums (fun c => Simplicial.point (G c)) (fun c => representablePoint eval (c.obj 0).rank))
      (eval.strictInverse point (Simplicial.indexPoint _) rfl rfl))

end Rows

section Cols

open MarkedComma

private abbrev under (x : Simplex S) := MarkedComma.category (Nerve.identity (category S)) x

private def chainUnder {p q : Nat} (r : Entry S p q) : Nerve.Simplex (under S ⟨q, evaluate S r⟩) p where
  obj i := ⟨r.1.obj i, ⟨⟨r.2.down.comp (shapeAt S r.1 (Fin.zero_le i)),
    (S.comp _ _ _).symm.trans (congrArg (S.restrict r.2.down) (edge r.1 (Fin.zero_le i)).down.reads)⟩⟩⟩
  map {i _j} f := ⟨r.1.map f, arrow_ext S (congrArg r.2.down.comp (shapeAt_comp S r.1 (Fin.zero_le i) f.down))⟩
  map_id _ := Subtype.ext (r.1.map_id _)
  map_comp _ _ := Subtype.ext (r.1.map_comp _ _)

private abbrev colSum (q : Nat) := Simplicial.sum (fun x : S.grade q => Simplicial.nerve (under S (⟨q, x⟩ : Simplex S)))

private def forgetUnder {x : Simplex S} : Functor (under S x) (category S) :=
  ⟨fun x => x.model, Subtype.val, fun _ => rfl, fun _ _ => rfl⟩

private def toCol {p q : Nat} (r : Entry S p q) : (colSum S q).grade p := ⟨evaluate S r, chainUnder S r⟩

private def fromCol {p q : Nat} (r : (colSum S q).grade p) : Entry S p q :=
  ⟨r.2.comp (forgetUnder S), ⟨(r.2.obj 0).route.down.shape⟩⟩

private theorem from_to {p q : Nat} (r : Entry S p q) : fromCol S (toCol S r) = r :=
  Sigma.ext rfl (heq_of_eq (congrArg ULift.up (congrArg r.2.down.comp (shapeAt_id S r.1 0))))

private theorem fromCol_natural {p p' q : Nat} (a : Nerve.OrdinalMap p' p) (r : (colSum S q).grade p) :
    fromCol S ((colSum S q).restrict a r) = outer S a (fromCol S r) :=
  Sigma.ext rfl (heq_of_eq (congrArg (fun f => ULift.up (shape S f))
    (r.2.map (⟨Fin.zero_le (a.value 0)⟩ : (Nerve.ordinal p).Hom 0 (a.value 0))).property.symm))

private theorem underObjectExt {x : Simplex S} {a b : (under S x).Obj} (models : a.model = b.model)
    (shapes : HEq a.route.down.shape b.route.down.shape) : a = b := by
  cases a with
  | mk a u =>
    cases b with
    | mk b v =>
      change a = b at models
      subst b
      exact congrArg (fun route => (⟨a, route⟩ : MarkedComma.Object (Nerve.identity (category S)) x))
        (arrow_ext S (eq_of_heq shapes))

private theorem chainUnder_reads {p q : Nat} (r : (colSum S q).grade p) : toCol S (fromCol S r) = r := by
  have start : evaluate S (fromCol S r) = r.1 := (r.2.obj 0).route.down.reads
  obtain ⟨x, chain⟩ := r
  apply Sigma.ext start
  have compare : ∀ {x' : S.grade q} (same : x' = x) (first : Nerve.Simplex (under S ⟨q, x'⟩) p)
      (objects : ∀ i, (first.obj i).model = (chain.obj i).model)
      (routes : ∀ i, HEq (first.obj i).route.down.shape (chain.obj i).route.down.shape)
      (maps : ∀ {i j} (f : (Nerve.ordinal p).Hom i j), HEq (first.map f).val (chain.map f).val), HEq first chain := by
    intro x' same first objects routes maps
    cases same
    apply heq_of_eq
    have points (i : Fin (p+1)) : first.obj i = chain.obj i := underObjectExt S (objects i) (routes i)
    refine Functor.ext_pointwise points ?_
    intro i j f
    have equal {a b a' b' : (under S ⟨q,x⟩).Obj} (ai : a = a') (bi : b = b')
        {v : (under S ⟨q,x⟩).Hom a b} {w : (under S ⟨q,x⟩).Hom a' b'} (reads : HEq v.val w.val) : HEq v w := by
      cases ai
      cases bi
      exact heq_of_eq (Subtype.ext (eq_of_heq reads))
    exact equal (points i) (points j) (maps f)
  apply compare start
  · intro _; rfl
  · intro i
    exact heq_of_eq (congrArg (shape S) (chain.map (⟨Fin.zero_le i⟩ : (Nerve.ordinal p).Hom 0 i)).property)
  · intro _ _ _; rfl

private def fromColMap (q : Nat) : Simplicial.Map (colSum S q) ((double S).col q) := ⟨fromCol S, fromCol_natural S⟩

private def toColMap (q : Nat) : Simplicial.Map ((double S).col q) (colSum S q) :=
  ⟨toCol S, fun a r => by
    have reflects {k : Nat} : Function.Injective (fromCol S (p := k) (q := q)) := fun x y eq =>
      (chainUnder_reads S x).symm.trans ((congrArg (toCol S) eq).trans (chainUnder_reads S y))
    exact reflects ((from_to S _).trans (((fromCol_natural S a (toCol S r)).trans
      (congrArg (outer S a) (from_to S r))).symm))⟩

private def underContraction (x : Simplex S) : Contraction (under S x) := by
  let centre : (under S x).Obj := ⟨x, (category S).id x⟩
  refine ⟨centre, .reverse (.step (Nerve.transformationHomotopy {
    component y := ⟨y.route, (category S).id_then _⟩
    natural f := Subtype.ext ((category S).id_then _ |>.trans f.property.symm) }))⟩

private def colsInverse {T : SortCategory.{v,w}} (eval : Realization.{u,v,w} T) :
    Inverse (eval.functor.map (toValue S).diagonal) :=
  eval.columns (toValue S) (fun q =>
    eval.composed (eval.strictInverse (toColMap S q) (fromColMap S q)
      (Simplicial.Map.ext (from_to S)) (Simplicial.Map.ext (chainUnder_reads S)))
      (eval.contractedSum (fun x : S.grade q => underContraction S ⟨q, x⟩)))

end Cols

section Compare

private def ordinalBetween {n : Nat} (r : Entry S n n) (time : Nerve.OrdinalMap n 1) :
    Nerve.OrdinalMap n (r.1.obj (Fin.last n)).rank where
  value i := if time.value i = 0 then (shapeAt S r.1 (Fin.zero_le (Fin.last n))).value (r.2.down.value i)
    else liftLast S r.1 i
  mono {i j} le := by
    by_cases later : time.value j = 0
    · have earlier : time.value i = 0 := Fin.le_zero_iff.mp (later ▸ time.mono le)
      simp [later, earlier, (shapeAt S r.1 (Fin.zero_le (Fin.last n))).mono (r.2.down.mono le)]
    · by_cases earlier : time.value i = 0
      · rw [ite_eq_left earlier, ite_eq_right later]
        let first := shapeAt S r.1 (Fin.zero_le j)
        let next := shapeAt S r.1 (Fin.le_last j)
        have together : next.value (first.value (r.2.down.value i)) =
            (shapeAt S r.1 (Fin.zero_le (Fin.last n))).value (r.2.down.value i) :=
          congrArg (fun m => m.value (r.2.down.value i)) (shapeAt_comp S r.1 (Fin.zero_le j) (Fin.le_last j))
        rw [← together]
        exact next.mono (Fin.le_last _)
      · rw [ite_eq_right earlier, ite_eq_right later]
        exact liftLast_mono S r.1 le

private theorem ordinalBetween_lower {n : Nat} (r : Entry S n n) :
    ordinalBetween S r (Nerve.constantTime n false) = r.2.down.comp (shapeAt S r.1 (Fin.zero_le (Fin.last n))) := by
  apply ext
  intro i
  simp [ordinalBetween, Nerve.constantTime, Nerve.OrdinalMap.comp]

private theorem ordinalBetween_upper {n : Nat} (r : Entry S n n) :
    ordinalBetween S r (Nerve.constantTime n true) = lastOrdinal S r.1 := by
  apply ext
  intro i
  simp [ordinalBetween, Nerve.constantTime, lastOrdinal]

private theorem ordinalBetween_restrict {m n : Nat} (a : Nerve.OrdinalMap m n) (r : Entry S n n) (time : Nerve.OrdinalMap n 1) :
    (ordinalBetween S (inner S a (outer S a r)) (a.comp time)).comp
      (shapeAt S r.1 (Fin.le_last (a.value (Fin.last m)))) = a.comp (ordinalBetween S r time) := by
  apply ext
  intro i
  change (shapeAt S r.1 (Fin.le_last (a.value (Fin.last m)))).value
      ((ordinalBetween S (inner S a (outer S a r)) (a.comp time)).value i) = (ordinalBetween S r time).value (a.value i)
  by_cases before : time.value (a.value i) = 0
  · simp only [ordinalBetween, Nerve.OrdinalMap.comp, Function.comp_apply, before, ite_eq_left]
    let head := shapeAt S r.1 (Fin.zero_le (a.value 0))
    let middle := shapeAt S r.1 (a.mono (Fin.zero_le (Fin.last m)))
    let tail := shapeAt S r.1 (Fin.le_last (a.value (Fin.last m)))
    have first : head.comp middle = shapeAt S r.1 (Fin.zero_le (a.value (Fin.last m))) := shapeAt_comp S r.1 _ _
    have next : (shapeAt S r.1 (Fin.zero_le (a.value (Fin.last m)))).comp tail =
        shapeAt S r.1 (Fin.zero_le (Fin.last n)) := shapeAt_comp S r.1 _ _
    exact (congrArg (fun b => tail.value (b.value (r.2.down.value (a.value i)))) first).trans
      (congrArg (fun b => b.value (r.2.down.value (a.value i))) next)
  · simp only [ordinalBetween, Nerve.OrdinalMap.comp, Function.comp_apply, before, ite_false, liftLast]
    exact congrArg (fun b => b.value (Fin.last (r.1.obj (a.value i)).rank))
      (shapeAt_comp S r.1 (a.mono (Fin.le_last i)) (Fin.le_last (a.value (Fin.last m))))

/-- The two augmentations agree up to the actual joining simplex,
    with a monotone homotopy in each original simplicial degree. -/
private def compare : Simplicial.Homotopy (toValue S).diagonal ((toIndex S).diagonal.thenMap (lastVertex S)) where
  value r time := S.restrict (ordinalBetween S r time) (r.1.obj (Fin.last _)).value
  zero r := (congrArg (fun m => S.restrict m (r.1.obj (Fin.last _)).value) (ordinalBetween_lower S r)).trans
    ((S.comp _ _ _).symm.trans (congrArg (S.restrict r.2.down) (edge r.1 (Fin.zero_le (Fin.last _))).down.reads))
  one r := congrArg (fun m => S.restrict m (r.1.obj (Fin.last _)).value) (ordinalBetween_upper S r)
  natural {m n} a r clock := by
    let b := ordinalBetween S (inner S a (outer S a r)) (a.comp clock)
    let tail := edge r.1 (Fin.le_last (a.value (Fin.last m)))
    change S.restrict b (r.1.obj (a.value (Fin.last m))).value = S.restrict a (S.restrict (ordinalBetween S r clock) (r.1.obj (Fin.last n)).value)
    exact (congrArg (S.restrict b) tail.down.reads.symm).trans ((S.comp _ _ _).trans
      ((congrArg (fun t => S.restrict t (r.1.obj (Fin.last n)).value) (ordinalBetween_restrict S a r clock)).trans
        (S.comp _ _ _).symm))

/-- The last-vertex comparison from the actual category of simplices
    is a realized equivalence. The proof uses the two original
    augmentations and their explicit joining homotopy. -/
def realizedInverse {T : SortCategory.{v,w}} (eval : Realization.{u,v,w} T) :
    Inverse (eval.functor.map (lastVertex S)) := by
  let R := eval.functor
  let a := (toIndex S).diagonal
  let b := (toValue S).diagonal
  have route : T.thenDo (R.map b) (T.id _) = T.thenDo (R.map a) (R.map (lastVertex S)) :=
    (T.then_id _).trans ((eval.homotopy (compare S)).trans (R.map_comp a (lastVertex S)))
  exact InvertibleSquare.bottom route (rowsInverse S eval) ⟨_, T.id_then _, T.id_then _⟩ (colsInverse S eval)

end Compare

end
end NatCubical.Glue.Sections.SignatureSimplicialLastVertex
