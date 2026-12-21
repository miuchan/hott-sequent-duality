import CubicalSignatureBisimplicialDiagonalAttachment
import CubicalSignatureBisimplicialRelativeRowAttachment
import CubicalSignatureSimplicialBoundaryProduct
import CubicalSignatureBisimplicialInnerMappingCylinder
import CubicalSignatureBisimplicialTranspose

namespace NatCubical.Glue.Sections.SignatureSimplicialReedyComparison

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Inverse)
open GuardedCarrierReflection (composeInverse)
open SignatureSimplicialRealization (Simplicial Bisimplicial Realization)
open SignatureSimplicialFiltrationLifting (Lifts Pushout)
open SignatureBisimplicialRelativeAttachment
open SignatureBisimplicialRelativeRowAttachment (attach attachCell sumInclusion)
open SignatureSimplicialBoundaryProduct (box latchingSubobject attachmentChart attachmentChartBack attachmentChart_split
  attachmentChartBack_split attachmentChart_reads)

universe u v w

noncomputable section

abbrev TestClass := ∀ {A B : Simplicial.{u}}, Simplicial.Map A B → Prop

abbrev Against (tests : TestClass.{u}) {A B : Simplicial.{u}} (f : Simplicial.Map A B) :=
  ∀ {E T : Simplicial.{u}} (test : Simplicial.Map E T), tests test → Lifts f test

/-- Ordinary Kan–Quillen rules used by the comparison. All the lifting
    tests concern maps of single simplicial sets. The last rule is the
    pushout-product rule with the boundary of a standard simplex. -/
structure OrdinaryRules {T : SortCategory.{v,w}} (F : Functor Simplicial.category.{u} T) where
  tests : TestClass.{u}
  inverseFromLifts : ∀ {A B : Simplicial.{u}} (f : Simplicial.Map A B), Against tests f → Inverse (F.map f)
  liftsFromInverseMono : ∀ {A B : Simplicial.{u}} (f : Simplicial.Map A B),
    (∀ n, Function.Injective (f.apply (n := n))) → Inverse (F.map f) → Against tests f
  boundaryProduct : ∀ {X : Simplicial.{u}} (n : Nat) (C : SignatureSimplicialBoundaryProduct.Subobject X),
    Against tests C.include_ → Against tests (box n C).include_

variable {T : SortCategory.{v,w}} {F : Functor Simplicial.category.{u} T} (rules : OrdinaryRules F)
variable {X Y : Bisimplicial.{u}} (f : Bisimplicial.Map X Y)

abbrev Monic := ∀ p q, Function.Injective ((f.row p).apply (n := q))

abbrev latchingProjection (k : Nat) := (latchingSubobject k f).include_

private def rowPushout (p k : Nat) : Pushout (attach f p k) (sumInclusion f p k)
    ((stageStep f k).row p) (attachCell f p k) where
  square := SignatureBisimplicialRelativeRowAttachment.square f p k
  glue old cell agrees := SignatureBisimplicialRelativeRowAttachment.glue f p k old cell agrees
  readsLeft old cell agrees := SignatureBisimplicialRelativeRowAttachment.glue_reads_old f p k old cell agrees
  readsRight old cell agrees := SignatureBisimplicialRelativeRowAttachment.glue_reads_new f p k old cell agrees
  unique first next agreesOld agreesCell := by
    apply Simplicial.Map.ext
    intro q value
    rcases SignatureBisimplicialRelativeRowAttachment.covered_onto f p k value with ⟨old, reads⟩ | ⟨cell, reads⟩
    · rw [← reads]
      exact congrArg (fun g : Simplicial.Map ((stage f k).row p) _ => g.apply (n := q) old) agreesOld
    · rw [← reads]
      exact congrArg (fun g : Simplicial.Map (SignatureBisimplicialRelativeRowAttachment.CellSum (Y := Y) p k) _ =>
        g.apply (n := q) cell) agreesCell

private abbrev sourceAt (p k : Nat) := ((imageAtZero f).row p).thenMap ((stageInclude f (Nat.zero_le k)).row p)

/-- The original row enters each relative stage by finitely many
    pushouts of sums of the earlier relative latching inclusions. -/
def earlierLifts (mono : Monic f) (p n : Nat)
    (lower : ∀ k, k < n → Against rules.tests (latchingProjection f k)) :
    Against rules.tests (sourceAt f p n) := fun test fib => by
  induction n with
  | zero =>
    exact Lifts.alongInverse ((imageAtZero f).row p) ((zeroToSource f mono).row p)
      (Simplicial.Map.ext (zero_source_round f mono)) (Simplicial.Map.ext (source_zero_round f mono))
  | succ n previous =>
    let stageLift := previous (fun k smaller => lower k (Nat.lt_trans smaller (Nat.lt_succ_self n)))
    let cellLift := Lifts.sums (fun _ : SignatureBisimplicialRelativeRowAttachment.Shapes.{u} p n => latchingProjection f n)
      (fun _ => lower n (Nat.lt_succ_self n) test fib)
    exact Lifts.compose (first := sourceAt f p n) (second := (stageStep f n).row p)
      stageLift ((rowPushout f p n).lift test cellLift)

private def cancelFirst {A B C : T.Obj} {f : T.Hom A B} {g : T.Hom B C}
    (first : Inverse f) (both : Inverse (T.thenDo f g)) : Inverse g := by
  let back : Inverse first.inv := ⟨f, first.inv_forward, first.forward_inv⟩
  have reads : T.thenDo first.inv (T.thenDo f g) = g :=
    (T.assoc _ _ _).symm.trans ((congrArg (T.thenDo · g) first.inv_forward).trans (T.id_then g))
  exact reads ▸ composeInverse back both

/-- For a levelwise equivalence which is pointwise monic, each relative
    latching projection is an ordinary trivial cofibration. -/
def relativeLifts (mono : Monic f) (rows : ∀ n, Inverse (F.map (f.row n))) (n : Nat) :
    Against rules.tests (latchingProjection f n) := by
  induction n using Nat.strongRecOn with
  | ind n received =>
    have earlier := rules.inverseFromLifts (sourceAt f n n) (earlierLifts rules f mono n n received)
    have paired : Inverse (T.thenDo (F.map (sourceAt f n n)) (F.map (latchingProjection f n))) :=
      F.map_comp (sourceAt f n n) (latchingProjection f n) ▸ rows n
    exact fun {_ _} test fib => rules.liftsFromInverseMono (latchingProjection f n)
      (fun _ _ _ same => Subtype.ext same) (cancelFirst earlier paired) test fib

/-- The diagonal of a pointwise monic levelwise equivalence inverts
    under the given ordinary model-category interpretation. -/
def monicDiagonal (mono : Monic f) (rows : ∀ n, Inverse (F.map (f.row n))) : Inverse (F.map f.diagonal) :=
  rules.inverseFromLifts f.diagonal fun test fib =>
    SignatureBisimplicialDiagonalAttachment.liftDiagonal f test mono (fun n => by
      have product := rules.boundaryProduct n (latchingSubobject n f) (relativeLifts rules f mono rows n) test fib
      have useChart : Lifts (attachmentChart n f) test :=
        Lifts.alongInverse (attachmentChart n f) (attachmentChartBack n f)
          (attachmentChart_split n f) (attachmentChartBack_split n f)
      exact attachmentChart_reads n f ▸ Lifts.compose useChart product)

section Cylinder

open SignatureBisimplicialInnerMappingCylinder (upper retraction sectionMap upper_injective
  section_retraction upper_retraction diagonal_section_retraction diagonal_upper_retraction diagonalHomotopy)

variable (homotopy : ∀ {A B : Simplicial.{u}} {a b : Simplicial.Map A B}, Simplicial.Homotopy a b → F.map a = F.map b)

private def inverseFromContraction {A B : Simplicial.{u}} (p : Simplicial.Map A B) (s : Simplicial.Map B A)
    (split : s.thenMap p = Simplicial.Map.identity B) (sweep : Simplicial.Homotopy (p.thenMap s) (Simplicial.Map.identity A)) :
    Inverse (F.map p) where
  inv := F.map s
  forward_inv := (F.map_comp p s).symm.trans ((homotopy sweep).trans (F.map_id A))
  inv_forward := (F.map_comp s p).symm.trans ((congrArg F.map split).trans (F.map_id B))

private def cancelLast {A B C : T.Obj} {a : T.Hom A B} {b : T.Hom B C}
    (last : Inverse b) (both : Inverse (T.thenDo a b)) : Inverse a := by
  let back : Inverse last.inv := ⟨b, last.inv_forward, last.forward_inv⟩
  have reads : T.thenDo (T.thenDo a b) last.inv = a :=
    (T.assoc _ _ _).trans ((congrArg (T.thenDo a) last.forward_inv).trans (T.then_id a))
  exact reads ▸ composeInverse both back

/-- The rowwise realization lemma follows from ordinary simplicial
    lifting rules. The mapping cylinder reduces the map to a pointwise
    monomorphism without losing any of its outer substitutions. -/
def diagonalInverse (rows : ∀ n, Inverse (F.map (f.row n))) : Inverse (F.map f.diagonal) := by
  have upperRows (n : Nat) : Inverse (F.map ((upper f).row n)) := by
    have rest := inverseFromContraction homotopy ((retraction f).row n) ((sectionMap f).row n)
      (section_retraction f n) (SignatureBisimplicialInnerMappingCylinder.Row.contraction (f.row n))
    have reads := (congrArg F.map (upper_retraction f n).symm).trans (F.map_comp ((upper f).row n) ((retraction f).row n))
    exact cancelLast rest (reads ▸ rows n)
  have monoInverse := monicDiagonal rules (upper f) (upper_injective f) upperRows
  have rest := inverseFromContraction homotopy (retraction f).diagonal (sectionMap f).diagonal
    (diagonal_section_retraction f) (diagonalHomotopy f)
  have reads := (F.map_comp (upper f).diagonal (retraction f).diagonal).symm.trans (congrArg F.map (diagonal_upper_retraction f))
  exact reads ▸ composeInverse monoInverse rest

end Cylinder

section Coproducts

open SignatureBisimplicialInnerMappingCylinder.Row

variable {I : Type u} {A B : I → Simplicial.{u}} (maps : ∀ i, Simplicial.Map (A i) (B i))

private abbrev sumUpper := Simplicial.sumMap (fun i => upper (maps i))
private abbrev sumSection := Simplicial.sumMap (fun i => sectionMap (maps i))
private abbrev sumRetract := Simplicial.sumMap (fun i => retraction (maps i))

private def sumSweep : Simplicial.Homotopy ((sumRetract maps).thenMap (sumSection maps))
    (Simplicial.Map.identity (Simplicial.sum (fun i => cylinder (maps i)))) where
  value x time := ⟨x.1, (contraction (maps x.1)).value x.2 time⟩
  zero x := congrArg (Sigma.mk x.1) ((contraction (maps x.1)).zero x.2)
  one x := congrArg (Sigma.mk x.1) ((contraction (maps x.1)).one x.2)
  natural a x time := congrArg (Sigma.mk x.1) ((contraction (maps x.1)).natural a x.2 time)

/-- Each component can use its own mapping cylinder. The chosen
    homotopies then share the canonical time and assemble on the sum. -/
def sumInverse
    (homotopy : ∀ {A B : Simplicial.{u}} {a b : Simplicial.Map A B}, Simplicial.Homotopy a b → F.map a = F.map b)
    (inverses : ∀ i, Inverse (F.map (maps i))) : Inverse (F.map (Simplicial.sumMap maps)) := by
  have upperInverse (i : I) : Inverse (F.map (upper (maps i))) := by
    let rest := inverseFromContraction homotopy (retraction (maps i)) (sectionMap (maps i))
      (section_retraction (maps i)) (contraction (maps i))
    have reads := (congrArg F.map (upper_retraction (maps i)).symm).trans (F.map_comp (upper (maps i)) (retraction (maps i)))
    exact cancelLast rest (reads ▸ inverses i)
  have sumUpperInverse := rules.inverseFromLifts (sumUpper maps) fun test fib =>
    Lifts.sums (fun i => upper (maps i)) (fun i => rules.liftsFromInverseMono (upper (maps i))
      (fun _ => upper_injective (maps i)) (upperInverse i) test fib)
  have sumRetractInverse := inverseFromContraction homotopy (sumRetract maps) (sumSection maps) rfl (sumSweep maps)
  have compare : (sumUpper maps).thenMap (sumRetract maps) = Simplicial.sumMap maps :=
    Simplicial.Map.ext fun {n} x => congrArg (Sigma.mk x.1)
      (congrArg (fun g : Simplicial.Map (A x.1) (B x.1) => g.apply (n := n) x.2) (upper_retraction (maps x.1)))
  exact ((F.map_comp (sumUpper maps) (sumRetract maps)).symm.trans (congrArg F.map compare)) ▸
    composeInverse sumUpperInverse sumRetractInverse

end Coproducts

def realization
    (homotopy : ∀ {A B : Simplicial.{u}} {a b : Simplicial.Map A B}, Simplicial.Homotopy a b → F.map a = F.map b) :
    Realization.{u,v,w} T :=
  Realization.ofRows F homotopy (fun f => diagonalInverse rules f homotopy) (fun maps => sumInverse rules maps homotopy)

end
end NatCubical.Glue.Sections.SignatureSimplicialReedyComparison
