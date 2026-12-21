import CubicalSignatureCubicalElementPullback
import CubicalSignatureCubicalSingularSlices
import CubicalSignatureNativeVerticalSliceAdjunction
import CubicalSignatureSimplicialFibreFromBaseVertex

namespace NatCubical.Glue.Sections.SignatureCubicalSingularProducts

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower (Object Move)
open SignatureNativeVerticalBaseChange (pull pullMove)
open SignatureNativeVerticalSliceAdjunction (push curry uncurry uncurry_curry curry_uncurry uncurry_pre)
open SignatureCubicalElementsAdjunction (elements elementMap)
open SignatureCubicalSingularSlices (right name read name_read read_name read_precompose SectionMap)
open SignatureSimplicialRealization (Simplicial)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Inverse)
open CubicalMaps (Iso)

universe u
noncomputable section

variable {A N : Context.{u}} (p : Map N A)

private abbrev Pullback (X : Object A) := SignatureSimplicialDependentSections.pullback (elementMap p) (elementMap X.project)

def pullChart (X : Object A) : Simplicial.Map (elements (pull p X).total) (Pullback p X) :=
  (SignatureCubicalElementPullback.toPullback X.project p).thenMap
    (SignatureSimplicialFibreFromBaseVertex.swap (elementMap X.project) (elementMap p))

def pullChartInverse (X : Object A) : Inverse (E := Simplicial.category) (pullChart p X) :=
  GuardedCarrierReflection.composeInverse (SignatureCubicalElementPullback.comparison X.project p)
    (SignatureSimplicialFibreFromBaseVertex.swapInverse (elementMap X.project) (elementMap p))

theorem pullChart_left (X : Object A) :
    (pullChart p X).thenMap (SignatureSimplicialDependentSections.left (elementMap p) (elementMap X.project)) =
      elementMap (pull p X).project :=
  rfl

private theorem inverse_left (X : Object A) :
    (pullChartInverse p X).inv.thenMap (elementMap (pull p X).project) =
      SignatureSimplicialDependentSections.left (elementMap p) (elementMap X.project) :=
  (congrArg (pullChartInverse p X).inv.thenMap (pullChart_left p X)).symm.trans
    (congrArg (·.thenMap (SignatureSimplicialDependentSections.left (elementMap p) (elementMap X.project))) (pullChartInverse p X).inv_forward)

private def onPullback {X Y : Object A} (f : Move X Y) :
    Simplicial.Map (Pullback p X) (Pullback p Y) :=
  SignatureSimplicialDependentSections.pullMap (elementMap p) (elementMap f.val) (congrArg elementMap f.property)

theorem pullChart_natural {X Y : Object A} (f : Move X Y) :
    (elementMap (pullMove p f).val).thenMap (pullChart p Y) =
      (pullChart p X).thenMap (onPullback p f) :=
  rfl

private theorem inverse_natural {X Y : Object A} (f : Move X Y) :
    (onPullback p f).thenMap (pullChartInverse p Y).inv =
      (pullChartInverse p X).inv.thenMap (elementMap (pullMove p f).val) := by
  apply Inverse.cancel_left (pullChartInverse p X)
  exact (congrArg (·.thenMap (pullChartInverse p Y).inv) (pullChart_natural p f).symm).trans
    ((congrArg (elementMap (pullMove p f).val).thenMap (pullChartInverse p Y).forward_inv).trans
      (congrArg (·.thenMap (elementMap (pullMove p f).val)) (pullChartInverse p X).forward_inv.symm))

variable {E : Simplicial.{u+1}} (q : Simplicial.Map E (elements N))

abbrev source := push p (right N q)
abbrev target := right A (SignatureSimplicialDependentSections.project (elementMap p) q)

section Names

variable {X : Object A}

private def nameProduct (s : SectionMap N q (pull p X)) :
    SectionMap A (SignatureSimplicialDependentSections.project (elementMap p) q) X :=
  ⟨SignatureSimplicialDependentSections.transpose (elementMap p) q (elementMap X.project) ((pullChartInverse p X).inv.thenMap s.val)
    ((congrArg (pullChartInverse p X).inv.thenMap s.property).trans (inverse_left p X)), rfl⟩

private def readProduct (s : SectionMap A (SignatureSimplicialDependentSections.project (elementMap p) q) X) : SectionMap N q (pull p X) :=
  let found := SignatureSimplicialDependentSections.evaluate (elementMap p) q (elementMap X.project) s.val s.property
  ⟨(pullChart p X).thenMap found,
    (congrArg (pullChart p X).thenMap (SignatureSimplicialDependentSections.evaluate_reads (elementMap p) q (elementMap X.project) s.val s.property)).trans
      (pullChart_left p X)⟩

private theorem read_nameProduct (s : SectionMap N q (pull p X)) :
    readProduct p q (nameProduct p q s) = s := by
  apply Subtype.ext
  have read := SignatureSimplicialDependentSections.evaluate_transpose (elementMap p) q (elementMap X.project) ((pullChartInverse p X).inv.thenMap s.val)
    ((congrArg (pullChartInverse p X).inv.thenMap s.property).trans (inverse_left p X))
  exact (congrArg (pullChart p X).thenMap read).trans
    (congrArg (·.thenMap s.val) (pullChartInverse p X).forward_inv)

private theorem name_readProduct (s : SectionMap A (SignatureSimplicialDependentSections.project (elementMap p) q) X) :
    nameProduct p q (readProduct p q s) = s := by
  let q' := elementMap p
  let g := elementMap X.project
  let actual := SignatureSimplicialDependentSections.evaluate q' q g s.val s.property
  let names := {map : Simplicial.Map (Pullback p X) E // map.thenMap q = SignatureSimplicialDependentSections.left q' g}
  have reads : (pullChartInverse p X).inv.thenMap ((pullChart p X).thenMap actual) = actual :=
    congrArg (·.thenMap actual) (pullChartInverse p X).inv_forward
  have oldFits := (congrArg (·.thenMap q) reads).trans (SignatureSimplicialDependentSections.evaluate_reads q' q g s.val s.property)
  have same : (⟨(pullChartInverse p X).inv.thenMap ((pullChart p X).thenMap actual), oldFits⟩ : names) =
      ⟨actual, SignatureSimplicialDependentSections.evaluate_reads q' q g s.val s.property⟩ := Subtype.ext reads
  apply Subtype.ext
  exact (congrArg (fun m : names => SignatureSimplicialDependentSections.transpose q' q g m.val m.property) same).trans
    (SignatureSimplicialDependentSections.transpose_evaluate q' q g s.val s.property)

private def precompose {X Y : Object A} {T : Simplicial.{u+1}} {over : Simplicial.Map T (elements A)}
    (f : Move X Y) (s : SectionMap A over Y) : SectionMap A over X :=
  ⟨(elementMap f.val).thenMap s.val, (congrArg (elementMap f.val).thenMap s.property).trans
    (congrArg elementMap f.property)⟩

private theorem readProduct_precompose {Y : Object A} (f : Move X Y)
    (s : SectionMap A (SignatureSimplicialDependentSections.project (elementMap p) q) Y) :
    readProduct p q (precompose f s) = precompose (pullMove p f) (readProduct p q s) := by
  apply Subtype.ext
  have reads : SignatureSimplicialDependentSections.evaluate (elementMap p) q (elementMap X.project) (precompose f s).val (precompose f s).property =
      (onPullback p f).thenMap (SignatureSimplicialDependentSections.evaluate (elementMap p) q (elementMap Y.project) s.val s.property) :=
    rfl
  exact (congrArg (pullChart p X).thenMap reads).trans
    (congrArg (·.thenMap (SignatureSimplicialDependentSections.evaluate (elementMap p) q (elementMap Y.project) s.val s.property)) (pullChart_natural p f).symm)

private theorem nameProduct_precompose {Y : Object A} (f : Move X Y) (s : SectionMap N q (pull p Y)) :
    nameProduct p q (precompose (pullMove p f) s) = precompose f (nameProduct p q s) := by
  have reads : readProduct p q (nameProduct p q (precompose (pullMove p f) s)) =
      readProduct p q (precompose f (nameProduct p q s)) :=
    (read_nameProduct p q _).trans
      ((congrArg (precompose (pullMove p f)) (read_nameProduct p q s)).symm.trans
        (readProduct_precompose p q f (nameProduct p q s)).symm)
  exact (name_readProduct p q _).symm.trans ((congrArg (nameProduct p q) reads).trans (name_readProduct p q _))

/-- A dependent product of singular-relative families can be named as
    the singular-relative family of the actual simplicial dependent product. -/
def name (f : Move X (source p q)) : Move X (target p q) :=
  SignatureCubicalSingularSlices.name A _ (nameProduct p q (read N q (uncurry p f)))

def read (f : Move X (target p q)) : Move X (source p q) :=
  curry p (SignatureCubicalSingularSlices.name N q (readProduct p q (SignatureCubicalSingularSlices.read A _ f)))

theorem read_name (f : Move X (source p q)) : read p q (name p q f) = f := by
  unfold read name
  rw [SignatureCubicalSingularSlices.read_name, read_nameProduct, SignatureCubicalSingularSlices.name_read, curry_uncurry]

theorem name_read (f : Move X (target p q)) : name p q (read p q f) = f := by
  unfold read name
  rw [uncurry_curry, SignatureCubicalSingularSlices.read_name, name_readProduct, SignatureCubicalSingularSlices.name_read]

private theorem name_precompose {Y : Object A} (f : Move X Y) (g : Move Y (source p q)) :
    name p q (f.thenDo g) = f.thenDo (name p q g) := by
  have r₁ : SignatureCubicalSingularSlices.read N q ((pullMove p f).thenDo (uncurry p g)) =
      precompose (pullMove p f) (SignatureCubicalSingularSlices.read N q (uncurry p g)) :=
    Subtype.ext (read_precompose N q (pullMove p f) (uncurry p g))
  have r₂ : SignatureCubicalSingularSlices.read A _ (f.thenDo (name p q g)) =
      precompose f (nameProduct p q (SignatureCubicalSingularSlices.read N q (uncurry p g))) := by
    have same : SignatureCubicalSingularSlices.read A _ (f.thenDo (name p q g)) =
        precompose f (SignatureCubicalSingularSlices.read A _ (name p q g)) :=
      Subtype.ext (read_precompose A _ f (name p q g))
    exact same.trans (congrArg (precompose f) (SignatureCubicalSingularSlices.read_name A _ _))
  unfold name
  rw [uncurry_pre, r₁, nameProduct_precompose, ← r₂, SignatureCubicalSingularSlices.name_read]
  rfl

end Names

def forward : Move (source p q) (target p q) := name p q (Move.id _)
def backward : Move (target p q) (source p q) := read p q (Move.id _)

theorem sectionReads {X : Object A} (f : Move X (source p q)) :
    f.thenDo (forward p q) = name p q f :=
  (name_precompose p q f (Move.id _)).symm

theorem forward_backward : (forward p q).thenDo (backward p q) = Move.id _ := by
  have agrees : name p q ((forward p q).thenDo (backward p q)) = forward p q := by
    rw [name_precompose, forward, backward, name_read]
    rfl
  exact (read_name p q _).symm.trans ((congrArg (read p q) agrees).trans (read_name p q _))

theorem backward_forward : (backward p q).thenDo (forward p q) = Move.id _ :=
  (sectionReads p q (backward p q)).trans (name_read p q _)

/-- Dependent products commute with the relative singular adjunction.
    This is a strict native display isomorphism over the actual
    parameter space, retaining the actual named section readback. -/
def comparison : Iso (source p q).total (target p q).total where
  forward := (forward p q).val
  backward := (backward p q).val
  backward_forward x :=
    congrArg (fun m : Move (source p q) _ => m.val.apply x) (forward_backward p q)
  forward_backward x :=
    congrArg (fun m : Move (target p q) _ => m.val.apply x) (backward_forward p q)

theorem comparison_over : (comparison p q).forward.thenMap (target p q).project = (source p q).project :=
  (forward p q).property

end
end NatCubical.Glue.Sections.SignatureCubicalSingularProducts
