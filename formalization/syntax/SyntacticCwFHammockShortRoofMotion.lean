import SyntacticCwFHammockPrefixShortLift
import CubicalSignatureSimplicialDiagramVerticalPaths
import CubicalSignatureSimplicialEdgeBoundary

namespace SyntacticCwF.Hammock.ShortRoofMotion

open NatCubical.Glue.Sections
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Transformation Inverse)
open RoofNerves
open GuardedCarrierReflection.LocalizedEquivalence (compose)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialDiagramMapping
  (tensor mapping pre namePoint namePoint_pre namePoint_post atHomotopy atPoint_namePoint transformation_ext)
open SignatureSimplicialDiagramPathNames (endpoint)
open SignatureSimplicialDiagramVerticalPaths (interval diagram name name_end name_agrees forgetTime atEnd constant)
open SignatureSimplicialWeightVertex (relativeMap RelativeTarget summand)
open SignatureSimplicialFibrantReduction (nativeRealization)
open SignatureRoofLocalizedRepresentable (roofs)
open CoherentSection (testProjection testDiagram)
open DerivedRoofEntrance (Entrance)
open MarkedRoofDiagram (markedRoofs domains graph identityDenominator)

universe u
noncomputable section

variable {C : SortCategory.{u,u}} (M : Marking C) (X U : C.Obj) (d : Entrance M X)
  (locality : ∀ {Y Z} (f : C.Hom Y Z), M.weak f →
    Inverse (nativeRealization.functor.map ((roofs M X).map f)))

private abbrev p := testProjection M X d
private abbrev E := testDiagram M X d
private abbrev W := SignatureSimplicialBarWeight.weight (domains M U)
private abbrev point := (Simplicial.vertex (identityDenominator M U).obj).apply (n := 0) PUnit.unit
private abbrev compare := relativeMap (W M U) (point M U) (p M X d)

variable {a b : Transformation (markedRoofs M U) (E M X d)}

private theorem sameCoordinates
    (over : compose a (p M X d) = compose b (p M X d))
    (onGraph : compose (graph M U) a = compose (graph M U) b) :
    (namePoint a).thenMap (compare M X U d) = (namePoint b).thenMap (compare M X U d) := by
  have target := (namePoint_post a (p M X d)).trans
    ((congrArg namePoint over).trans (namePoint_post b (p M X d)).symm)
  let vertex := summand (W M U) (point M U)
  have graphRead : vertex = graph M U :=
    SignatureSimplicialBarLocality.summandWeight_reads (identityDenominator M U) (domains M U)
  have vertexRead : compose vertex a = compose vertex b :=
    (congrArg (fun t => compose t a) graphRead).trans
      (onGraph.trans (congrArg (fun t => compose t b) graphRead).symm)
  have maps := (namePoint_pre vertex a).trans
    ((congrArg namePoint vertexRead).trans (namePoint_pre vertex b).symm)
  have evaluated := congrArg (fun m => m.thenMap (SignatureSimplicialDiagramYoneda.read U (E M X d))) maps
  exact Simplicial.Map.ext fun x =>
    Subtype.ext (Prod.ext (congrArg (fun m => m.apply x) target) (congrArg (fun m => m.apply x) evaluated))

private def comparison
    (over : compose a (p M X d) = compose b (p M X d))
    (onGraph : compose (graph M U) a = compose (graph M U) b) :
    { motion : Simplicial.Homotopy (namePoint a) (namePoint b) //
      ∀ {n} (time : Nerve.OrdinalMap n 1),
        (compare M X U d).apply (motion.value PUnit.unit time) =
          ((namePoint a).thenMap (compare M X U d)).apply PUnit.unit } :=
  let base := (namePoint a).thenMap (compare M X U d)
  let fixed : Simplicial.Homotopy base base :=
    ⟨fun x _ => base.apply x, fun _ => rfl, fun _ => rfl, fun f x _ => base.natural f x⟩
  SignatureSimplicialEdgeBoundary.liftPointMotion (compare M X U d)
    (PrefixShortLift.relativeLift M X U d locality) fixed rfl
    (sameCoordinates M X U d over onGraph).symm

private def clock (motion : Simplicial.Homotopy (namePoint a) (namePoint b)) :
    Transformation (tensor (markedRoofs M U) interval) (E M X d) where
  component Y := SignatureSimplicialKanFibrationInversion.homotopyMap (atHomotopy motion Y)
  natural f := Simplicial.Map.ext fun x =>
    congrArg (fun m => m.apply (x.1, ⟨Nerve.OrdinalMap.identity _⟩))
      ((motion.value PUnit.unit x.2.down).natural f)

private theorem fixedGraph {n : Nat}
    (before after : (mapping (markedRoofs M U) (E M X d)).grade n)
    (same : (compare M X U d).apply before = (compare M X U d).apply after)
    (Y : C.Obj) (f : C.Hom U Y) :
    (before.component Y).apply (((graph M U).component Y).apply f, ⟨Nerve.OrdinalMap.identity n⟩) =
      (after.component Y).apply (((graph M U).component Y).apply f, ⟨Nerve.OrdinalMap.identity n⟩) := by
  let vertex := summand (W M U) (point M U)
  let read := SignatureSimplicialDiagramYoneda.read U (E M X d)
  let inv := (SignatureSimplicialDiagramYoneda.chart U (E M X d))
  have evaluated : read.apply ((pre vertex).apply before) = read.apply ((pre vertex).apply after) :=
    congrArg (fun q => q.val.2) same
  have cancel (x : (mapping (SignatureSimplicialRepresentableBar.representable U) (E M X d)).grade n) :
      inv.inv.apply (read.apply x) = x :=
    congrArg (fun m : Simplicial.Map _ _ => m.apply x) inv.forward_inv
  have maps := (cancel ((pre vertex).apply before)).symm.trans
    ((congrArg inv.inv.apply evaluated).trans (cancel ((pre vertex).apply after)))
  have graphRead : vertex = graph M U :=
    SignatureSimplicialBarLocality.summandWeight_reads (identityDenominator M U) (domains M U)
  have reads := (congrArg (fun g => (pre (G := E M X d) g).apply before) graphRead).symm.trans
    (maps.trans (congrArg (fun g => (pre (G := E M X d) g).apply after) graphRead))
  exact congrArg (fun t => (t.component Y).apply (f, ⟨Nerve.OrdinalMap.identity n⟩)) reads

/-- Relative homotopy of strict short-roof lifts over a held intermediate object. -/
structure Motion (a b : Transformation (markedRoofs M U) (E M X d)) where
  paths : Transformation (markedRoofs M U) (diagram (p M X d))
  zero : compose paths (atEnd (p M X d) false) = a
  one : compose paths (atEnd (p M X d) true) = b
  onGraph : compose (graph M U) paths = compose (compose (graph M U) a) (constant (p M X d))

/-- Agreement on the target and identity roof gives a vertical homotopy
    stationary over the full represented forward graph. -/
def between
    (over : compose a (p M X d) = compose b (p M X d))
    (onGraph : compose (graph M U) a = compose (graph M U) b) : Motion M X U d a b := by
  let chosen := comparison M X U d locality over onGraph
  let line := clock M X U d chosen.val
  let base := compose a (p M X d)
  have projects : compose line (p M X d) = compose (forgetTime (markedRoofs M U)) base :=
    transformation_ext fun Y => Simplicial.Map.ext fun x =>
      congrArg (fun (q : (RelativeTarget (W M U) (point M U) (p M X d)).grade _) =>
        (q.val.1.component Y).apply (x.1, ⟨Nerve.OrdinalMap.identity _⟩)) (chosen.property x.2.down)
  refine ⟨name (p M X d) base line projects, ?_, ?_, ?_⟩
  · exact (name_end (p M X d) base line projects false).trans
      ((transformation_ext fun Y => Simplicial.Map.ext fun x => (atHomotopy chosen.val Y).zero x).trans
        (atPoint_namePoint a))
  · exact (name_end (p M X d) base line projects true).trans
      ((transformation_ext fun Y => Simplicial.Map.ext fun x => (atHomotopy chosen.val Y).one x).trans
        (atPoint_namePoint b))
  · apply name_agrees (p M X d) (graph M U) (compose (graph M U) a)
      base (p M X d) line (forgetTime (E M X d)) projects rfl
    · rfl
    · intro Y n f time
      exact fixedGraph M X U d (chosen.val.value PUnit.unit time) ((namePoint a).apply PUnit.unit)
        (chosen.property time) Y f

end
end SyntacticCwF.Hammock.ShortRoofMotion
