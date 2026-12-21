import CubicalSignatureSimplicialRepresentableBar
import CubicalSignatureCocycleNerveInitiality

namespace NatCubical.Glue.Sections.SignatureSimplicialConstantWeightedLimit

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Transformation Inverse)
open RoofNerves
open SignatureSimplicialRealization (Simplicial Realization)
open SignatureSimplicialMappingObject (product productMap exponent precompose curry)
open SignatureSimplicialDiagramMapping (mapping tensor transformation_ext)
open SignatureSimplicialRepresentableBar (sliceWeight Simplex)
open SignatureCocycleNerveInitiality (constant)

universe u v w

structure Terminal (D : SortCategory.{u,u}) where
  obj : D.Obj
  arrow : ∀ X, D.Hom X obj
  unique : ∀ {X} (f : D.Hom X obj), f = arrow X

variable {D : SortCategory.{u,u}} (center : Terminal D) (K : Simplicial.{u})

abbrev coefficients := constant D Simplicial.category K
abbrev Weighted := mapping (sliceWeight D) (coefficients K)

private def drop (Y : D.Obj) : Simplicial.Map ((sliceWeight D).obj Y) (Simplicial.nerve D) :=
  ⟨Sigma.fst, fun _ _ => rfl⟩

private def name : Simplicial.Map (Simplicial.nerve D) ((sliceWeight D).obj center.obj) where
  apply {n} chain := ⟨chain, center.arrow (chain.obj (Fin.last n))⟩
  natural _ _ := Sigma.ext rfl (heq_of_eq (center.unique _).symm)

private theorem name_drop (Y : D.Obj) :
    (drop Y).thenMap (name center) = (sliceWeight D).map (center.arrow Y) :=
  Simplicial.Map.ext fun _ => Sigma.ext rfl (heq_of_eq (center.unique _).symm)

/-- A constant-coefficient weighted family is determined by its
    value at the terminal target with the uniquely appended arrow. -/
def toExponent : Simplicial.Map (Weighted (D := D) K) (exponent (Simplicial.nerve D) K) where
  apply family := (productMap (name center) (Simplicial.Map.identity _)).thenMap (family.component center.obj)
  natural _ _ := Simplicial.Map.ext (fun _ => rfl)

/-- A map of the nerve extends to every receiving object by ignoring
    the appended arrow. -/
def fromExponent : Simplicial.Map (exponent (Simplicial.nerve D) K) (Weighted (D := D) K) where
  apply f :=
    ⟨fun Y => (productMap (drop Y) (Simplicial.Map.identity _)).thenMap f, fun _ => rfl⟩
  natural _ _ := transformation_ext (fun _ => Simplicial.Map.ext (fun _ => rfl))

theorem to_from :
    (toExponent center K).thenMap (fromExponent (D := D) K) = Simplicial.Map.identity (Weighted K) := by
  apply Simplicial.Map.ext
  intro n family
  apply transformation_ext
  intro Y
  apply Simplicial.Map.ext
  intro d point
  have named := congrArg (fun arrow : Simplicial.Map ((sliceWeight D).obj Y) ((sliceWeight D).obj center.obj) =>
    arrow.apply point.1) (name_drop center Y)
  exact (congrArg (fun x => (family.component center.obj).apply (x, point.2)) named).trans
    (congrArg (fun map => map.apply point) (family.natural (center.arrow Y)))

theorem from_to :
    (fromExponent (D := D) K).thenMap (toExponent center K) = Simplicial.Map.identity (exponent (Simplicial.nerve D) K) :=
  Simplicial.Map.ext (fun _ => Simplicial.Map.ext (fun _ => rfl))

def toExponentInverse : Inverse (E := Simplicial.category) (toExponent center K) :=
  ⟨fromExponent K, to_from center K, from_to center K⟩

section ExponentHomotopy

variable {X Y Z : Simplicial.{u}} {a b : Simplicial.Map X Y}

/-- A whole homotopy in the domain acts by precomposition on the
    actual mapping simplicial set, using the same parameter probe. -/
def precomposeHomotopy (motion : Simplicial.Homotopy a b) :
    Simplicial.Homotopy (precompose (Y := Z) a) (precompose (Y := Z) b) where
  value f time :=
    ⟨fun point => f.apply (motion.value point.1 (point.2.down.comp time), point.2), fun sub point =>
      (congrArg (fun value => f.apply (value, _)) (motion.natural sub point.1 (point.2.down.comp time))).trans
        (f.natural sub (motion.value point.1 (point.2.down.comp time), point.2))⟩
  zero f := Simplicial.Map.ext fun point => congrArg (fun value => f.apply (value, point.2)) (motion.zero point.1)
  one f := Simplicial.Map.ext fun point => congrArg (fun value => f.apply (value, point.2)) (motion.one point.1)
  natural _ _ _ := Simplicial.Map.ext fun _ => rfl

end ExponentHomotopy

private def towardTerminal : Transformation (Nerve.identity D) (constant D D center.obj) where
  component := center.arrow
  natural f := (center.unique (D.thenDo f (center.arrow _))).trans (D.then_id _).symm

private abbrev terminalChain (n : Nat) : Nerve.Simplex D n :=
  (Simplicial.vertex center.obj).apply PUnit.unit

/-- Evaluation uses the constant terminal chain and the original
    identity name of the varying simplex. -/
def evaluateExponent : Simplicial.Map (exponent (Simplicial.nerve D) K) K where
  apply {n} f := f.apply (terminalChain center n, ⟨Nerve.OrdinalMap.identity n⟩)
  natural {m n} shape f := by
    have names := (Simplicial.vertex center.obj).natural shape PUnit.unit
    exact (congrArg (fun chain => f.apply (chain, ⟨shape⟩)) names).trans
      (f.natural shape (terminalChain center n, ⟨Nerve.OrdinalMap.identity n⟩))

private def constants : Simplicial.Map K (exponent (Simplicial.nerve D) K) :=
  curry (⟨Prod.snd, fun _ _ => rfl⟩ : Simplicial.Map (product (Simplicial.nerve D) K) K)

private theorem constants_evaluate :
    (constants (D := D) K).thenMap (evaluateExponent center K) = Simplicial.Map.identity K :=
  Simplicial.Map.ext (fun value => K.ident value)

private abbrev contraction : Simplicial.Map (Simplicial.nerve D) (Simplicial.nerve D) :=
  (Simplicial.point (Simplicial.nerve D)).thenMap (Simplicial.vertex center.obj)

private theorem evaluate_constants :
    (evaluateExponent center K).thenMap (constants (D := D) K) = precompose (Y := K) (contraction center) := by
  apply Simplicial.Map.ext
  intro n value
  apply Simplicial.Map.ext
  intro d point
  exact (value.natural point.2.down (terminalChain center n, ⟨Nerve.OrdinalMap.identity n⟩)).symm

private def terminalHomotopy :
    Simplicial.Homotopy (Simplicial.Map.identity (Simplicial.nerve D)) (contraction center) :=
  Simplicial.nerveHomotopy (Nerve.transformationHomotopy (towardTerminal center))

private def exponentRealizedInverse {T : SortCategory.{v,w}} (eval : Realization.{u,v,w} T) :
    Inverse (eval.functor.map (evaluateExponent center K)) :=
  let contracting := precomposeHomotopy (Z := K) (terminalHomotopy center)
  ⟨eval.functor.map (constants (D := D) K), (eval.functor.map_comp _ _).symm.trans
    ((congrArg eval.functor.map (evaluate_constants center K)).trans
      ((eval.homotopy contracting).symm.trans (eval.functor.map_id _))),
    (eval.functor.map_comp _ _).symm.trans
      ((congrArg eval.functor.map (constants_evaluate center K)).trans (eval.functor.map_id _))⟩

/-- Evaluate the entire family at the constant terminal chain. -/
def evaluate : Simplicial.Map (Weighted (D := D) K) K :=
  (toExponent center K).thenMap (evaluateExponent center K)

theorem evaluate_reads {n : Nat} (family : (Weighted (D := D) K).grade n) :
    (evaluate center K).apply family = (family.component center.obj).apply
      (⟨terminalChain center n, D.id center.obj⟩, ⟨Nerve.OrdinalMap.identity n⟩) :=
  congrArg (fun arrow : D.Hom center.obj center.obj => (family.component center.obj).apply
    (⟨terminalChain center n, arrow⟩, ⟨Nerve.OrdinalMap.identity n⟩)) (center.unique _).symm

/-- The terminal chain evaluation is an equivalence in any realization
    identifying simplicial homotopies. -/
def realizedInverse {T : SortCategory.{v,w}} (eval : Realization.{u,v,w} T) :
    Inverse (eval.functor.map (evaluate center K)) :=
  eval.composed (eval.strictInverse _ _ (to_from center K) (from_to center K))
    (exponentRealizedInverse center K eval)

end NatCubical.Glue.Sections.SignatureSimplicialConstantWeightedLimit
