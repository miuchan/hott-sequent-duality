import CubicalSignatureSimplicialMappingObject
import CubicalSignatureLocalizationTransformations

namespace NatCubical.Glue.Sections.SignatureSimplicialDiagramMapping

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation Inverse)
open GuardedCarrierReflection.LocalizedEquivalence (compose)
open RoofNerves
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialMappingObject (product productMap exponent curry uncurry simplexMap uncurry_curry curry_uncurry)

universe j u

abbrev Diagram (C : SortCategory.{j,j}) := Functor C Simplicial.category.{u}

private abbrev delta := SignatureBisimplicialSkeletalAttachment.representable.{u}

variable {C : SortCategory.{j,j}} (F : Diagram.{j,u} C)

/-- Tensor a diagram with a single simplicial parameter. -/
def tensor (K : Simplicial.{u}) : Diagram C where
  obj i := product (F.obj i) K
  map f := productMap (F.map f) (Simplicial.Map.identity K)
  map_id i := congrArg (fun m => productMap m (Simplicial.Map.identity K)) (F.map_id i)
  map_comp f g := congrArg (fun m => productMap m (Simplicial.Map.identity K)) (F.map_comp f g)

variable {F}

theorem transformation_ext {F G : Diagram.{j,u} C} {a b : Transformation F G}
    (same : ∀ i, a.component i = b.component i) : a = b := by
  cases a with
  | mk a an =>
    cases b with
    | mk b bn =>
      have read : a = b := funext same
      cases read
      rfl

/-- Each ordinal restriction changes only the common parameter. -/
def reparametrize (F : Diagram.{j,u} C) {J K : Simplicial.{u}} (map : Simplicial.Map J K) :
    Transformation (tensor F J) (tensor F K) :=
  ⟨fun i => productMap (Simplicial.Map.identity (F.obj i)) map, fun _ => rfl⟩

variable (F G : Diagram.{j,u} C)

/-- The simplicial set of natural maps of two strict simplicial
    diagrams, using the whole represented parameter in each degree. -/
def mapping : Simplicial.{max j u} where
  grade n := Transformation (tensor F (delta n)) G
  restrict a d := compose (reparametrize F (simplexMap a)) d
  ident _ := transformation_ext (fun _ => rfl)
  comp _ _ _ := transformation_ext (fun _ => rfl)

section Maps

variable {F G} {F' G' : Diagram.{j,u} C}

def pre (f : Transformation F' F) : Simplicial.Map (mapping F G) (mapping F' G) where
  apply {n} x :=
    let change : Transformation (tensor F' (delta n)) (tensor F (delta n)) :=
      ⟨fun i => productMap (f.component i) (Simplicial.Map.identity (delta n)),
        fun g => congrArg (fun m => productMap m (Simplicial.Map.identity (delta n))) (f.natural g)⟩
    compose change x
  natural _ _ := transformation_ext (fun _ => rfl)

def post (f : Transformation G G') : Simplicial.Map (mapping F G) (mapping F G') where
  apply x := compose x f
  natural _ _ := transformation_ext (fun _ => rfl)

theorem pre_post (f : Transformation F' F) (g : Transformation G G') :
    (pre (G := G) f).thenMap (post (F := F') g) = (post (F := F) g).thenMap (pre (G := G') f) :=
  Simplicial.Map.ext fun _ => transformation_ext (fun _ => rfl)

theorem post_comp {G'' : Diagram.{j,u} C} (f : Transformation G G') (g : Transformation G' G'') :
    (post (F := F) f).thenMap (post (F := F) g) = post (F := F) (compose f g) :=
  Simplicial.Map.ext fun _ => transformation_ext (fun _ => rfl)

theorem pre_comp {F'' : Diagram.{j,u} C} (a : Transformation F'' F') (b : Transformation F' F) :
    (pre (G := G) b).thenMap (pre (G := G) a) = pre (G := G) (compose a b) :=
  Simplicial.Map.ext fun _ => transformation_ext (fun _ => rfl)

/-- A strict diagram isomorphism gives a strict change of source on the
    entire mapping space, with its original transformation parameters. -/
def preInverse (f : Transformation F' F) (inv : ∀ Y, Inverse (f.component Y)) :
    Inverse (E := Simplicial.category) (pre (G := G) f) := by
  let back := GuardedCarrierReflection.LocalizedEquivalence.reverse f inv
  refine ⟨pre (G := G) back, ?_, ?_⟩
  · apply Simplicial.Map.ext
    intro _ t
    apply transformation_ext
    intro Y
    apply Simplicial.Map.ext
    intro _ x
    exact congrArg (fun z => (t.component Y).apply (z, x.2))
      (congrArg (fun m => m.apply x.1) (inv Y).inv_forward)
  · apply Simplicial.Map.ext
    intro _ t
    apply transformation_ext
    intro Y
    apply Simplicial.Map.ext
    intro _ x
    exact congrArg (fun z => (t.component Y).apply (z, x.2))
      (congrArg (fun m => m.apply x.1) (inv Y).forward_inv)

end Maps

section Reindex

variable {I : SortCategory.{j,j}} (P : Functor I C)

/-- Reindex a natural transformation, keeping its entire component
    at the original image object. -/
def reindexTransformation {F G : Diagram.{j,u} C} (t : Transformation F G) :
    Transformation (P.comp F) (P.comp G) := ⟨fun i => t.component (P.obj i), fun f => t.natural (P.map f)⟩

/-- Reindexing acts in all degrees of the strict mapping object. -/
def reindex (F G : Diagram.{j,u} C) : Simplicial.Map (mapping F G) (mapping (P.comp F) (P.comp G)) :=
  ⟨reindexTransformation P, fun _ _ => rfl⟩

theorem reindex_pre {F G F' : Diagram.{j,u} C} (t : Transformation F' F) :
    (reindex P F G).thenMap (pre (G := P.comp G) (reindexTransformation P t)) =
      (pre (G := G) t).thenMap (reindex P F' G) :=
  Simplicial.Map.ext fun _ => transformation_ext (fun _ => rfl)

theorem reindex_post {F G G' : Diagram.{j,u} C} (t : Transformation G G') :
    (reindex P F G).thenMap (post (F := P.comp F) (reindexTransformation P t)) =
      (post (F := F) t).thenMap (reindex P F G') :=
  Simplicial.Map.ext fun _ => transformation_ext (fun _ => rfl)

end Reindex

section SmallIndex

-- When the diagram has an index universe no larger than the simplex
-- universe, the parameter adjunction applies without changing simplices.
variable {I : SortCategory.{u,u}} {P Q : Diagram.{u,u} I} {K : Simplicial.{u}}

private def component (i : I.Obj) :
    Simplicial.Map (mapping P Q) (exponent (P.obj i) (Q.obj i)) := ⟨fun d => d.component i, fun _ _ => rfl⟩

/-- Read a natural map with a general parameter as a simplicial map
    into the mapping object of the diagrams. -/
def parametrize (t : Transformation (tensor P K) Q) : Simplicial.Map K (mapping P Q) where
  apply x :=
    ⟨fun i => (curry (t.component i)).apply x, fun a => by
      apply Simplicial.Map.ext
      intro _ value
      exact congrArg (fun (p : Simplicial.Map (product (P.obj _) K) (Q.obj _)) =>
        p.apply (value.1, (SignatureSimplicialMappingObject.sample x).apply value.2)) (t.natural a)⟩
  natural _ _ := transformation_ext (fun i => (curry (t.component i)).natural _ _)

/-- Evaluate a map into the simplicial mapping object at its actual
    generalized parameter cube. -/
def evaluate (p : Simplicial.Map K (mapping P Q)) : Transformation (tensor P K) Q where
  component i := uncurry (p.thenMap (component i))
  natural a := by
    apply Simplicial.Map.ext
    intro n x
    exact congrArg (fun (f : Simplicial.Map (product (P.obj _) (delta n)) (Q.obj _)) =>
      f.apply (x.1, ULift.up (Nerve.OrdinalMap.identity n))) ((p.apply x.2).natural a)

theorem evaluate_parametrize (t : Transformation (tensor P K) Q) : evaluate (parametrize t) = t :=
  transformation_ext (fun i => uncurry_curry (t.component i))

theorem parametrize_evaluate (f : Simplicial.Map K (mapping P Q)) : parametrize (evaluate f) = f :=
  Simplicial.Map.ext fun x => transformation_ext (fun i =>
    congrArg (fun (m : Simplicial.Map K (exponent (P.obj i) (Q.obj i))) => m.apply x)
      (curry_uncurry (f.thenMap (component i))))

theorem evaluate_preparametrize {L : Simplicial.{u}} (m : Simplicial.Map L K) (f : Simplicial.Map K (mapping P Q)) :
    evaluate (m.thenMap f) = compose (reparametrize P m) (evaluate f) :=
  transformation_ext (fun _ => rfl)

theorem evaluate_post {Q' : Diagram.{u,u} I} (t : Transformation Q Q') (f : Simplicial.Map K (mapping P Q)) :
    evaluate (f.thenMap (post t)) = compose (evaluate f) t :=
  transformation_ext (fun _ => rfl)

/-- Read a vertex of the mapping object as an actual strict map of
    diagrams, evaluating at the generic parameter in each degree. -/
def atPoint (p : Simplicial.Map Simplicial.Point (mapping P Q)) : Transformation P Q where
  component i := ⟨fun {n} x => ((p.apply (n := n) PUnit.unit).component i).apply (x, ⟨Nerve.OrdinalMap.identity n⟩),
    fun a x => ((evaluate p).component i).natural a (x, PUnit.unit)⟩
  natural a := Simplicial.Map.ext fun x => congrArg (fun f => f.apply (x, PUnit.unit)) ((evaluate p).natural a)

/-- A homotopy in the mapping object gives an actual simplicial
    homotopy at every original object of the diagram. -/
def atHomotopy {f g : Simplicial.Map Simplicial.Point (mapping P Q)} (h : Simplicial.Homotopy f g) (i : I.Obj) :
    Simplicial.Homotopy ((atPoint f).component i) ((atPoint g).component i) where
  value {n} x clock := ((h.value PUnit.unit clock).component i).apply (x, ⟨Nerve.OrdinalMap.identity n⟩)
  zero x := congrArg (fun t => (t.component i).apply (x, ⟨Nerve.OrdinalMap.identity _⟩)) (h.zero PUnit.unit)
  one x := congrArg (fun t => (t.component i).apply (x, ⟨Nerve.OrdinalMap.identity _⟩)) (h.one PUnit.unit)
  natural a x clock :=
    (congrArg (fun t => (t.component i).apply ((P.obj i).restrict a x, ⟨Nerve.OrdinalMap.identity _⟩))
      (h.natural a PUnit.unit clock)).trans
      (((h.value PUnit.unit clock).component i).natural a (x, ⟨Nerve.OrdinalMap.identity _⟩))

end SmallIndex
end NatCubical.Glue.Sections.SignatureSimplicialDiagramMapping
