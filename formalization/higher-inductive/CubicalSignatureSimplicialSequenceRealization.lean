import CubicalSignatureSimplicialSequence

namespace NatCubical.Glue.Sections.SignatureSimplicialSequence.Chain

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Inverse)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves.Nerve
  (OrdinalMap constantTime)
open SignatureSimplicialRealization (Simplicial Bisimplicial Realization)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedCarrierReflection
  (composeInverse)

universe u v w

noncomputable section

structure Comparison (C D : Chain.{u}) where
  atStage : ∀ k, Simplicial.Map (C.stage k) (D.stage k)
  square : ∀ k, (C.step k).thenMap (atStage (k+1)) = (atStage k).thenMap (D.step k)

namespace Comparison

variable {C D : Chain.{u}} (f : Comparison C D)

private def cone : C.Cocone D.colimit where
  stage k := (f.atStage k).thenMap (D.inclusion k)
  step k := (congrArg (·.thenMap (D.inclusion (k+1))) (f.square k)).trans
    (congrArg (f.atStage k).thenMap (D.inclusion_step k))

def colimit : Simplicial.Map C.colimit D.colimit := f.cone.glue

theorem reads (k : Nat) : (C.inclusion k).thenMap f.colimit = (f.atStage k).thenMap (D.inclusion k) :=
  f.cone.glue_reads k

end Comparison

variable (C : Chain.{u})

private def Appears {n : Nat} (x : C.colimit.grade n) (k : Nat) : Prop :=
  ∃ source : (C.stage k).grade n, (C.inclusion k).apply source = x

private theorem appearsLater {n i j : Nat} {x : C.colimit.grade n}
    (h : C.Appears x i) (later : i ≤ j) : C.Appears x j := by
  obtain ⟨source, reads⟩ := h
  exact ⟨(C.advance later).apply source, (congrArg (fun f : Simplicial.Map (C.stage i) C.colimit =>
    f.apply (n := n) source) (C.inclusion_advance later)).trans reads⟩

private structure Stages (m : Nat) where
  value : Fin (m+1) → Nat
  order : ∀ {i j}, i ≤ j → value i ≤ value j

private def Stages.restrict {m n : Nat} (index : Stages n) (shape : OrdinalMap m n) : Stages m :=
  ⟨index.value ∘ shape.value, fun le => index.order (shape.mono le)⟩

/-- Each simplex records a colimit value together with the ordered stages
    in which it occurs. The two simplicial directions act independently. -/
private def row (m : Nat) : Simplicial.{u} where
  grade n := Σ index : ULift.{u} (Stages m),
    {x : C.colimit.grade n // ∀ i, C.Appears x (index.down.value i)}
  restrict {_ n} shape point := ⟨point.1, C.colimit.restrict shape point.2.val, fun i => by
    obtain ⟨source, reads⟩ := point.2.property i
    exact ⟨(C.stage (point.1.down.value i)).restrict shape source,
      ((C.inclusion (point.1.down.value i)).natural shape source).trans (congrArg (C.colimit.restrict shape) reads)⟩⟩
  ident point := congrArg (Sigma.mk point.1) (Subtype.ext (C.colimit.ident point.2.val))
  comp a b point := congrArg (Sigma.mk point.1) (Subtype.ext (C.colimit.comp a b point.2.val))

private def replacement : Bisimplicial.{u} where
  row := C.row
  restrict shape := ⟨fun point => ⟨⟨point.1.down.restrict shape⟩, point.2.val,
    fun i => point.2.property (shape.value i)⟩, fun _ _ => rfl⟩
  ident _ := Simplicial.Map.ext (fun _ => rfl)
  comp _ _ := Simplicial.Map.ext (fun _ => rfl)

private def augmentation : Bisimplicial.Map C.replacement (Bisimplicial.inner C.colimit) where
  row _ := ⟨fun point => point.2.val, fun _ _ => rfl⟩
  natural _ := Simplicial.Map.ext (fun _ => rfl)

private theorem leastStageExists (P : Nat → Prop) (witness : ∃ i, P i) :
    ∃ i, P i ∧ ∀ j, P j → i ≤ j := by
  classical
  have bounded : ∀ bound, P bound → ∃ i, P i ∧ ∀ j, P j → i ≤ j := by
    intro bound
    induction bound using Nat.strongRecOn with
    | ind bound previous =>
      intro appears
      by_cases earlier : ∃ j, j < bound ∧ P j
      · obtain ⟨j, before, found⟩ := earlier
        exact previous j before found
      · exact ⟨bound, appears, fun j present => Nat.le_of_not_gt (fun before => earlier ⟨j, before, present⟩)⟩
  obtain ⟨bound, appears⟩ := witness
  exact bounded bound appears

private def first {n : Nat} (x : C.colimit.grade n) : Nat :=
  Classical.choose (leastStageExists (C.Appears x) (C.represented x))

private theorem firstAppears {n : Nat} (x : C.colimit.grade n) : C.Appears x (C.first x) :=
  (Classical.choose_spec (leastStageExists (C.Appears x) (C.represented x))).1

private theorem firstLe {n k : Nat} {x : C.colimit.grade n} (h : C.Appears x k) : C.first x ≤ k :=
  (Classical.choose_spec (leastStageExists (C.Appears x) (C.represented x))).2 k h

private def sectionAt (n : Nat) : Simplicial.Map
    ((Bisimplicial.inner C.colimit).col n) (C.replacement.col n) :=
  ⟨fun x => ⟨⟨⟨fun _ => C.first x, fun _ => Nat.le_refl _⟩⟩, x, fun _ => C.firstAppears x⟩,
    fun _ _ => rfl⟩

private def sweepValue {m n : Nat} (point : (C.replacement.col n).grade m)
    (time : OrdinalMap m 1) : (C.replacement.col n).grade m :=
  let stageAt := fun i => if (time.value i).val = 0 then C.first point.2.val else point.1.down.value i
  ⟨⟨⟨stageAt, fun {i j} le => by
    have times := time.mono le
    dsimp only [stageAt]
    split <;> split
    · exact Nat.le_refl _
    · exact C.firstLe (point.2.property j)
    · have earlier : (time.value i).val ≤ (time.value j).val := times
      omega
    · exact point.1.down.order le⟩⟩, point.2.val, fun i => by
      dsimp only [stageAt]
      split
      · exact C.firstAppears _
      · exact point.2.property i⟩

private theorem sweep_eq {m n : Nat} (left right : (C.replacement.col n).grade m)
    (index : left.1.down.value = right.1.down.value) (same : left.2.val = right.2.val) :
    left = right := by
  rcases left with ⟨⟨⟨l, _⟩⟩, ⟨x, _⟩⟩
  rcases right with ⟨⟨⟨r, _⟩⟩, ⟨y, _⟩⟩
  cases index
  cases same
  rfl

private def sweep (n : Nat) : Simplicial.Homotopy
    ((C.augmentation.col n).thenMap (C.sectionAt n)) (Simplicial.Map.identity (C.replacement.col n)) where
  value := C.sweepValue
  zero _ := C.sweep_eq _ _ (funext fun _ => rfl) rfl
  one _ := C.sweep_eq _ _ (funext fun _ => rfl) rfl
  natural _ _ _ := rfl

variable {T : SortCategory.{v,w}} (eval : Realization.{u,v,w} T)

private def augmentationInverse : Inverse (eval.functor.map C.augmentation.diagonal) :=
  eval.columns C.augmentation fun n =>
    ⟨eval.functor.map (C.sectionAt n),
      (eval.functor.map_comp _ _).symm.trans ((eval.homotopy (C.sweep n)).trans (eval.functor.map_id _)),
      (eval.functor.map_comp _ _).symm.trans (eval.functor.map_id _)⟩

private abbrev Monic := ∀ k n, Function.Injective ((C.step k).apply (n := n))

private def chart (m : Nat) : Simplicial.{u} :=
  Simplicial.sum fun index : ULift.{u} (Stages m) => C.stage (index.down.value 0)

private def chartMap (m : Nat) : Simplicial.Map (C.chart m) (C.row m) where
  apply point := ⟨point.1, (C.inclusion _).apply point.2, fun i =>
    C.appearsLater ⟨point.2, rfl⟩ (point.1.down.order (Nat.zero_le i.val))⟩
  natural shape point := congrArg (Sigma.mk point.1) (Subtype.ext ((C.inclusion _).natural shape point.2).symm)

private theorem chart_injective (monic : C.Monic) (m n : Nat) :
    Function.Injective ((C.chartMap m).apply (n := n)) := by
  rintro ⟨tag, left⟩ ⟨other, right⟩ same
  have index : tag = other := congrArg Sigma.fst same
  subst other
  have reads := congrArg (fun p : (C.row m).grade n => p.2.val) same
  exact congrArg (Sigma.mk tag) (C.inclusion_injective monic _ n reads)

private theorem chart_surjective (m n : Nat) :
    Function.Surjective ((C.chartMap m).apply (n := n)) := by
  intro point
  obtain ⟨source, reads⟩ := point.2.property 0
  exact ⟨⟨point.1, source⟩, congrArg (Sigma.mk point.1) (Subtype.ext reads)⟩

private def chartInverse (monic : C.Monic) (m : Nat) : Inverse (E := Simplicial.category) (C.chartMap m) := by
  let recover {n} (point : (C.row m).grade n) := Classical.choose (C.chart_surjective m n point)
  have reads {n} (point : (C.row m).grade n) : (C.chartMap m).apply (recover point) = point :=
    Classical.choose_spec (C.chart_surjective m n point)
  let back : Simplicial.Map (C.row m) (C.chart m) :=
    ⟨recover, fun shape point => C.chart_injective monic m _
      ((reads _).trans (((C.chartMap m).natural shape (recover point)).trans (congrArg _ (reads point))).symm)⟩
  exact ⟨back, Simplicial.Map.ext (fun point => C.chart_injective monic m _ (reads ((C.chartMap m).apply point))),
    Simplicial.Map.ext reads⟩

namespace Comparison

variable {C D : Chain.{u}} (f : Comparison C D)

private def barMap : Bisimplicial.Map C.replacement D.replacement where
  row m := ⟨fun {n} point => ⟨point.1, f.colimit.apply point.2.val, fun i => by
    obtain ⟨source, reads⟩ := point.2.property i
    refine ⟨(f.atStage _).apply source, ?_⟩
    exact (congrArg (fun g : Simplicial.Map (C.stage (point.1.down.value i)) D.colimit => g.apply (n := n) source)
      (f.reads _)).symm.trans (congrArg f.colimit.apply reads)⟩,
    fun shape point => congrArg (Sigma.mk point.1) (Subtype.ext (f.colimit.natural shape point.2.val))⟩
  natural _ := Simplicial.Map.ext (fun _ => rfl)

private theorem chart_square (m : Nat) :
    (C.chartMap m).thenMap (f.barMap.row m) =
      (Simplicial.sumMap fun index : ULift.{u} (Stages m) => f.atStage (index.down.value 0)).thenMap (D.chartMap m) :=
  Simplicial.Map.ext fun {n} point => congrArg (Sigma.mk point.1)
    (Subtype.ext (congrArg (fun g : Simplicial.Map (C.stage (point.1.down.value 0)) D.colimit => g.apply (n := n) point.2)
      (f.reads _)))

private def cancelFirst {A B E : T.Obj} {before : T.Hom A B} {after : T.Hom B E}
    (first : Inverse before) (both : Inverse (T.thenDo before after)) : Inverse after := by
  have reads : T.thenDo first.inv (T.thenDo before after) = after :=
    (T.assoc _ _ _).symm.trans ((congrArg (T.thenDo · after) first.inv_forward).trans (T.id_then after))
  exact reads ▸ composeInverse ⟨before, first.inv_forward, first.forward_inv⟩ both

/-- A comparison of monic chains which is realized as an equivalence at
    every stage is realized as an equivalence of their actual colimits. -/
def realizedColimitInverse (source : C.Monic) (target : D.Monic)
    (stage : ∀ k, Inverse (eval.functor.map (f.atStage k))) : Inverse (eval.functor.map f.colimit) := by
  have oneRow (m : Nat) : Inverse (eval.functor.map (f.barMap.row m)) := by
    let before := C.chartInverse source m
    let after := D.chartInverse target m
    have first := eval.strictInverse _ before.inv before.forward_inv before.inv_forward
    let each := fun index : ULift.{u} (Stages m) => f.atStage (index.down.value 0)
    have sums := eval.sums each (fun i => stage (i.down.value 0))
    have last := eval.strictInverse _ after.inv after.forward_inv after.inv_forward
    have both := eval.composed sums last
    have named := (congrArg eval.functor.map (f.chart_square m).symm).trans
      (eval.functor.map_comp (C.chartMap m) (f.barMap.row m))
    exact cancelFirst first (named ▸ both)
  let compare := eval.rows f.barMap oneRow
  let upper := C.augmentationInverse eval
  let lower := D.augmentationInverse eval
  have both := eval.composed compare lower
  have square : f.barMap.diagonal.thenMap D.augmentation.diagonal = C.augmentation.diagonal.thenMap f.colimit := rfl
  have names := (congrArg eval.functor.map square).trans (eval.functor.map_comp _ _)
  exact cancelFirst upper (names ▸ both)

end Comparison
end
end NatCubical.Glue.Sections.SignatureSimplicialSequence.Chain

namespace NatCubical.Glue.Sections.SignatureSimplicialFiltrationLifting.Filtration

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Inverse)
open SignatureSimplicialRealization (Simplicial Realization)
open SignatureSimplicialSequence (Chain)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedCarrierReflection
  (composeInverse)

universe u v w

noncomputable section

variable {X Y : Simplicial.{u}} (levels : Filtration X)

def chain : Chain where
  stage := levels.stage
  step := levels.step

private theorem chain_monic (k n : Nat) : Function.Injective ((levels.chain.step k).apply (n := n)) :=
  fun _ _ same => Subtype.ext (congrArg (fun point : (levels.stage (k+1)).grade n => point.val) same)

private def toFilteredObject : Simplicial.Map levels.chain.colimit X :=
  Chain.Cocone.glue ⟨levels.toOriginal, fun _ => rfl⟩

private theorem toFilteredObject_reads (k : Nat) :
    (levels.chain.inclusion k).thenMap levels.toFilteredObject = levels.toOriginal k := rfl

private theorem advance_toOriginal {a b : Nat} (le : a ≤ b) :
    (levels.chain.advance le).thenMap (levels.toOriginal b) = levels.toOriginal a :=
  (congrArg (·.thenMap levels.toFilteredObject) (levels.chain.inclusion_advance le))

private def fromFilteredObject : Simplicial.Map X levels.chain.colimit :=
  Family.glue levels ⟨levels.chain.inclusion, fun {i j} le => by
    have reads : levels.includeStage le = levels.chain.advance le := Simplicial.Map.ext fun value =>
      Subtype.ext (congrArg (fun f : Simplicial.Map (levels.stage i) X => f.apply value)
        (levels.advance_toOriginal le)).symm
    rw [reads]
    exact levels.chain.inclusion_advance le⟩

private theorem fromFilteredObject_reads (k : Nat) :
    (levels.toOriginal k).thenMap levels.fromFilteredObject = levels.chain.inclusion k :=
  Family.glue_reads levels _ k

private def toFilteredObject_inverse : Inverse (E := Simplicial.category) levels.toFilteredObject where
  inv := levels.fromFilteredObject
  forward_inv := levels.chain.ext (fun k => levels.fromFilteredObject_reads k)
  inv_forward := Simplicial.Map.ext fun {n} x => by
    obtain ⟨k, appears⟩ := levels.covers x
    exact congrArg (fun f : Simplicial.Map (levels.stage k) X => f.apply (n := n) ⟨x, appears⟩)
      (congrArg (·.thenMap levels.toFilteredObject) (levels.fromFilteredObject_reads k))

variable (other : Filtration Y) (f : Simplicial.Map X Y)
  (filtered : ∀ k {n} (x : X.grade n), levels.contains k x → other.contains k (f.apply x))

def filteredMap (k : Nat) : Simplicial.Map (levels.stage k) (other.stage k) :=
  ⟨fun x => ⟨f.apply x.val, filtered k x.val x.property⟩, fun a x => Subtype.ext (f.natural a x.val)⟩

private def comparison : Chain.Comparison levels.chain other.chain :=
  ⟨levels.filteredMap other f filtered, fun _ => rfl⟩

private theorem compare_colimit :
    (levels.comparison other f filtered).colimit.thenMap other.toFilteredObject =
      levels.toFilteredObject.thenMap f := by
  apply levels.chain.ext
  intro k
  exact congrArg (·.thenMap other.toFilteredObject) ((levels.comparison other f filtered).reads k)

/-- A length-preserving or length-decreasing map is inverted on the
    full objects as soon as each bounded restriction is inverted. -/
def realizedFilteredInverse {T : SortCategory.{v,w}} (eval : Realization.{u,v,w} T)
    (stage : ∀ k, Inverse (eval.functor.map (levels.filteredMap other f filtered k))) :
    Inverse (eval.functor.map f) := by
  let compare := (levels.comparison other f filtered).realizedColimitInverse eval
    levels.chain_monic other.chain_monic stage
  let readSource := levels.toFilteredObject_inverse
  let readTarget := other.toFilteredObject_inverse
  let enter := eval.strictInverse readSource.inv levels.toFilteredObject
    readSource.inv_forward readSource.forward_inv
  let leave := eval.strictInverse other.toFilteredObject readTarget.inv
    readTarget.forward_inv readTarget.inv_forward
  have reads : readSource.inv.thenMap
      ((levels.comparison other f filtered).colimit.thenMap other.toFilteredObject) = f :=
    (congrArg readSource.inv.thenMap (levels.compare_colimit other f filtered)).trans
      (congrArg (·.thenMap f) readSource.inv_forward)
  exact (congrArg eval.functor.map reads) ▸ eval.composed enter (eval.composed compare leave)

end
end NatCubical.Glue.Sections.SignatureSimplicialFiltrationLifting.Filtration
