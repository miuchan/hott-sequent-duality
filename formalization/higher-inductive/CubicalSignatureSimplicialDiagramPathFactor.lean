import CubicalSignatureSimplicialDiagramMapping
import CubicalSignatureSimplicialLiteralPaths
import CubicalSignatureSimplicialFibrationRecognition

namespace NatCubical.Glue.Sections.SignatureSimplicialDiagramPathFactor

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Transformation Inverse)
open GuardedCarrierReflection (composeInverse)
open RoofNerves.Nerve (OrdinalMap constantTime)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialLiteralPaths (paths endpointPair endpointKan constantPath constantPath_ends constantPathHomotopy)
open SignatureSimplicialMappingObject (product productMap postcompose)
open SignatureSimplicialProductRealization (fst snd)
open SignatureSimplicialDependentSections (pullback baseChangeKan)
open SignatureSimplicialFibrantTests (composeKan)
open SignatureSimplicialFibrantReduction (nativeRealization)
open SignatureSimplicialTrivialExtension (Trivial)
open SignatureSimplicialFibrationRecognition (trivialOfInverted)
open SignatureSimplicialDiagramMapping (Diagram tensor transformation_ext)
open SignatureSimplicialKanFibrationInversion (homotopyMap)

universe j u v w

noncomputable section

abbrev IsKan {X Y : Simplicial.{u}} (map : Simplicial.Map X Y) := SignatureSimplicialHorn.Kan map

section Pointwise

variable {A B A' B' : Simplicial.{u}} (f : Simplicial.Map A B)

private abbrev sourceClock (B : Simplicial.{u}) := (endpointPair B).thenMap (fst B B)
private abbrev targetClock (B : Simplicial.{u}) := (endpointPair B).thenMap (snd B B)

/-- Keep the actual source, target and full target path. The original
arrow determines the lower endpoint, and the target is the upper one. -/
abbrev pathObject := pullback (endpointPair B) (productMap f (Simplicial.Map.identity B))

private abbrev pairAt := SignatureSimplicialDependentSections.right (endpointPair B) (productMap f (Simplicial.Map.identity B))

def sourceMap : Simplicial.Map (pathObject f) A := (pairAt f).thenMap (fst A B)
def targetMap : Simplicial.Map (pathObject f) B := (pairAt f).thenMap (snd A B)

private theorem constSource (B : Simplicial.{u}) {n : Nat} (x : B.grade n) :
    (sourceClock B).apply ((constantPath B).apply x) = x :=
  congrArg (fun m => (m.apply x).1) (constantPath_ends B)

private theorem constTarget (B : Simplicial.{u}) {n : Nat} (x : B.grade n) :
    (targetClock B).apply ((constantPath B).apply x) = x :=
  congrArg (fun m => (m.apply x).2) (constantPath_ends B)

/-- The graph names the actual constant path at the original image. -/
def graphMap : Simplicial.Map A (pathObject f) where
  apply x := ⟨((constantPath B).apply (f.apply x), (x, f.apply x)),
    congrArg (fun m => m.apply (f.apply x)) (constantPath_ends B)⟩
  natural a x := Subtype.ext (Prod.ext ((f.thenMap (constantPath B)).natural a x)
    (Prod.ext rfl (f.natural a x)))

theorem graph_source : (graphMap f).thenMap (sourceMap f) = Simplicial.Map.identity A := rfl
theorem graph_target : (graphMap f).thenMap (targetMap f) = f := rfl

variable {f} {g : Simplicial.Map A' B'} (a : Simplicial.Map A A') (b : Simplicial.Map B B')
  (reads : a.thenMap g = f.thenMap b)

/-- A commuting square moves both retained endpoints and postcomposes
the whole target path. No new filler is selected. -/
def mapPath : Simplicial.Map (pathObject f) (pathObject g) where
  apply x := ⟨(x.val.1.thenMap b, (a.apply x.val.2.1, b.apply x.val.2.2)),
    Prod.ext ((congrArg b.apply (congrArg Prod.fst x.property)).trans
      (congrArg (fun m => m.apply x.val.2.1) reads).symm) (congrArg b.apply (congrArg Prod.snd x.property))⟩
  natural shape x := Subtype.ext (Prod.ext ((postcompose b).natural shape x.val.1)
    (Prod.ext (a.natural shape x.val.2.1) (b.natural shape x.val.2.2)))

theorem mapPath_source : (mapPath a b reads).thenMap (sourceMap g) = (sourceMap f).thenMap a := rfl
theorem mapPath_target : (mapPath a b reads).thenMap (targetMap g) = (targetMap f).thenMap b := rfl

theorem mapPath_graph : (graphMap f).thenMap (mapPath a b reads) = a.thenMap (graphMap g) := by
  apply Simplicial.Map.ext
  intro n point
  have same := congrArg (fun m => m.apply point) reads
  refine Subtype.ext (Prod.ext ?_ (Prod.ext rfl same.symm))
  exact Simplicial.Map.ext fun x => (b.natural x.2.down (f.apply point)).trans (congrArg (B'.restrict x.2.down) same.symm)

end Pointwise

section Kan

open SignatureSimplicialFiltrationLifting (Square)

private def fstKan (A B : Simplicial.{u}) (fib : IsKan (Simplicial.point B)) : IsKan (fst A B) :=
  fun horn square => by
    let filled := fib horn (⟨square.top.thenMap (snd A B), Simplicial.point _, rfl⟩ :
      Square (SignatureSimplicialHorn.inclusion horn) (Simplicial.point B))
    exact ⟨SignatureSimplicialProductRealization.pair square.bottom filled.map,
      Simplicial.Map.ext fun x => Prod.ext
        (congrArg (fun map => map.apply x) square.commutes).symm
        (congrArg (fun map => map.apply x) filled.readsTop), rfl⟩

private def sndKan (A B : Simplicial.{u}) (fib : IsKan (Simplicial.point A)) : IsKan (snd A B) :=
  fun horn square => by
    let filled := fib horn (⟨square.top.thenMap (fst A B), Simplicial.point _, rfl⟩ :
      Square (SignatureSimplicialHorn.inclusion horn) (Simplicial.point A))
    exact ⟨SignatureSimplicialProductRealization.pair filled.map square.bottom,
      Simplicial.Map.ext fun x => Prod.ext (congrArg (fun map => map.apply x) filled.readsTop)
        (congrArg (fun map => map.apply x) square.commutes).symm, rfl⟩

variable {A B : Simplicial.{u}} (f : Simplicial.Map A B)

def sourceKan (target : IsKan (Simplicial.point B)) : IsKan (sourceMap f) :=
  composeKan _ _ (baseChangeKan (endpointPair B) (productMap f (Simplicial.Map.identity B)) (endpointKan B target))
    (fstKan A B target)

def targetKan (source : IsKan (Simplicial.point A)) (target : IsKan (Simplicial.point B)) : IsKan (targetMap f) :=
  composeKan _ _ (baseChangeKan (endpointPair B) (productMap f (Simplicial.Map.identity B)) (endpointKan B target))
    (sndKan A B source)

private theorem fixedLower {n : Nat} (line : (paths B).grade n) (time : OrdinalMap n 1) :
    (sourceClock B).apply ((constantPathHomotopy B).value line time) = (sourceClock B).apply line := by
  refine congrArg (fun clock => line.apply (⟨clock⟩, ⟨OrdinalMap.identity n⟩)) ?_
  apply SignatureSimplicialOrdinals.ext
  intro i
  exact Fin.ext (Nat.zero_min _)

/-- Contract each path to its lower endpoint over the unchanged
source. The target coordinate follows the true upper endpoint of the
interpolated path, so the entire factor is preserved. -/
def graphHomotopy : Simplicial.Homotopy ((sourceMap f).thenMap (graphMap f)) (Simplicial.Map.identity (pathObject f)) where
  value x time := by
    let moved := (constantPathHomotopy B).value x.val.1 time
    have first : (sourceClock B).apply moved = f.apply x.val.2.1 :=
      (fixedLower x.val.1 time).trans (congrArg Prod.fst x.property)
    exact ⟨(moved, (x.val.2.1, (targetClock B).apply moved)), Prod.ext first rfl⟩
  zero {n} x := by
    have first : (constantPathHomotopy B).value x.val.1 (constantTime n false) =
        (constantPath B).apply (f.apply x.val.2.1) :=
      ((constantPathHomotopy B).zero x.val.1).trans
        (congrArg (constantPath B).apply (congrArg Prod.fst x.property))
    exact Subtype.ext (Prod.ext first (Prod.ext rfl
      ((congrArg (targetClock B).apply first).trans (constTarget B (f.apply x.val.2.1)))))
  one {n} x := by
    have whole := (constantPathHomotopy B).one x.val.1
    exact Subtype.ext (Prod.ext whole (Prod.ext rfl
      ((congrArg (targetClock B).apply whole).trans (congrArg Prod.snd x.property))))
  natural a x t := by
    have whole := (constantPathHomotopy B).natural a x.val.1 t
    exact Subtype.ext (Prod.ext whole (Prod.ext rfl
      ((congrArg (targetClock B).apply whole).trans ((targetClock B).natural a _))))

private abbrev eval := nativeRealization.functor

def graphInverse : Inverse (eval.map (graphMap f)) :=
  ⟨eval.map (sourceMap f), (eval.map_comp _ _).symm.trans (eval.map_id _),
    (eval.map_comp _ _).symm.trans ((nativeRealization.homotopy (graphHomotopy f)).trans (eval.map_id _))⟩

def sourceInverse : Inverse (eval.map (sourceMap f)) :=
  ⟨eval.map (graphMap f), (graphInverse f).inv_forward, (graphInverse f).forward_inv⟩

private def cancelSource {T : SortCategory.{v,w}} {X Y Z : T.Obj} {a : T.Hom X Y} {b : T.Hom Y Z}
    (first : Inverse a) (whole : Inverse (T.thenDo a b)) : Inverse b := by
  have reads : T.thenDo first.inv (T.thenDo a b) = b :=
    (T.assoc _ _ _).symm.trans ((congrArg (fun map => T.thenDo map b) first.inv_forward).trans (T.id_then _))
  exact reads ▸ composeInverse ⟨a, first.inv_forward, first.forward_inv⟩ whole

def targetInverse (inverted : Inverse (eval.map f)) : Inverse (eval.map (targetMap f)) := by
  let D := SignatureSimplicialKanHomotopyCategory.category.{u}
  have factors : D.thenDo (eval.map (graphMap f)) (eval.map (targetMap f)) = eval.map f :=
    (eval.map_comp (graphMap f) (targetMap f)).symm.trans (congrArg eval.map (graph_target f))
  exact cancelSource (T := D) (a := eval.map (graphMap f)) (b := eval.map (targetMap f))
    (graphInverse f) (factors.symm ▸ inverted)

/-- The source leg is already trivial with fibrant target, without
using a pointwise equivalence for the original transformation. -/
def sourceTrivial (target : IsKan (Simplicial.point B)) : Trivial (sourceMap f) :=
  trivialOfInverted (sourceMap f) (sourceKan f target) (sourceInverse f)

/-- Pointwise native equivalences between Kan complexes have trivial
target legs in the same literal path factor. -/
def targetTrivial (source : IsKan (Simplicial.point A)) (target : IsKan (Simplicial.point B))
    (inverted : Inverse (eval.map f)) : Trivial (targetMap f) :=
  trivialOfInverted (targetMap f) (targetKan f source target) (targetInverse f inverted)

end Kan

section Diagrams

variable {C : SortCategory.{j,j}} {F G : Diagram.{j,u} C} (change : Transformation F G)

/-- The mapping-path diagram strictly preserves the original diagram
maps, with all three simplex coordinates retained. -/
def factor : Diagram C where
  obj i := pathObject (change.component i)
  map move := mapPath (F.map move) (G.map move) (change.natural move)
  map_id i := by
    apply Simplicial.Map.ext
    intro n x
    exact Subtype.ext (Prod.ext (Simplicial.Map.ext fun y => congrArg (fun m => m.apply (x.val.1.apply y)) (G.map_id i))
      (Prod.ext (congrArg (fun m => m.apply x.val.2.1) (F.map_id i))
        (congrArg (fun m => m.apply x.val.2.2) (G.map_id i))))
  map_comp move next := by
    apply Simplicial.Map.ext
    intro n x
    exact Subtype.ext (Prod.ext (Simplicial.Map.ext fun y => congrArg (fun m => m.apply (x.val.1.apply y)) (G.map_comp move next))
      (Prod.ext (congrArg (fun m => m.apply x.val.2.1) (F.map_comp move next))
        (congrArg (fun m => m.apply x.val.2.2) (G.map_comp move next))))

def graph : Transformation F (factor change) :=
  ⟨fun i => graphMap (change.component i), fun move => (mapPath_graph (F.map move) (G.map move) (change.natural move)).symm⟩

def left : Transformation (factor change) F :=
  ⟨fun i => sourceMap (change.component i), fun move => mapPath_source (F.map move) (G.map move) (change.natural move)⟩

def right : Transformation (factor change) G :=
  ⟨fun i => targetMap (change.component i), fun move => mapPath_target (F.map move) (G.map move) (change.natural move)⟩

theorem factorizes : GuardedCarrierReflection.LocalizedEquivalence.compose (graph change) (right change) = change :=
  transformation_ext (fun _ => rfl)

theorem graph_left : ∀ i, ((graph change).component i).thenMap ((left change).component i) = Simplicial.Map.identity (F.obj i) :=
  fun _ => rfl

/-- The strict mapping-path diagram is local wherever its source
    diagram is local. This uses its actual left projection. -/
def mapInverseOfSource {Y Z : C.Obj} (f : C.Hom Y Z)
    (known : Inverse (nativeRealization.functor.map (F.map f))) :
    Inverse (nativeRealization.functor.map ((factor change).map f)) := by
  let R := nativeRealization.functor
  have reads := (R.map_comp ((factor change).map f) ((left change).component Z)).symm.trans
    ((congrArg R.map ((left change).natural f)).trans (R.map_comp ((left change).component Y) (F.map f)))
  exact GuardedCarrierReflection.InvertibleSquare.top reads (sourceInverse (change.component Y))
    (sourceInverse (change.component Z)) known

/-- The lower-fixed deformation itself is a strict natural map of
diagrams with one common interval parameter. -/
def deformation : Transformation
    (tensor (factor change) (SignatureBisimplicialSkeletalAttachment.representable.{u} 1)) (factor change) where
  component i := homotopyMap (graphHomotopy (change.component i))
  natural _ := Simplicial.Map.ext fun _ => rfl

/-- The same strict diagram is objectwise Kan; no separate diagram
replacement is needed to access its two trivial projections. -/
def factorKan (source : ∀ i, IsKan (Simplicial.point (F.obj i))) (target : ∀ i, IsKan (Simplicial.point (G.obj i)))
    (i : C.Obj) : IsKan (Simplicial.point ((factor change).obj i)) :=
  composeKan ((left change).component i) (Simplicial.point (F.obj i)) (sourceKan (change.component i) (target i)) (source i)

def left_trivial (target : ∀ i, IsKan (Simplicial.point (G.obj i))) (i : C.Obj) : Trivial ((left change).component i) :=
  sourceTrivial (change.component i) (target i)

def right_trivial (source : ∀ i, IsKan (Simplicial.point (F.obj i))) (target : ∀ i, IsKan (Simplicial.point (G.obj i)))
    (inverted : ∀ i, Inverse (nativeRealization.functor.map (change.component i))) (i : C.Obj) :
    Trivial ((right change).component i) :=
  targetTrivial (change.component i) (source i) (target i) (inverted i)

end Diagrams

end
end NatCubical.Glue.Sections.SignatureSimplicialDiagramPathFactor
