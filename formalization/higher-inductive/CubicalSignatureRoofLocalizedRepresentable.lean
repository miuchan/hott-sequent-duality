import CubicalSignatureSimplicialBarLocality
import CubicalSignatureRoofRepresentableReplacement
import CubicalSignatureSimplicialZeroBoundary
import SyntacticCwFHammockWords

namespace NatCubical.Glue.Sections.SignatureRoofLocalizedRepresentable

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation Inverse)
open GuardedCarrierReflection
open GuardedCarrierReflection.LocalizedEquivalence (compose)
open OperationalHypercovers (Cocycle)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialDiagramMapping (Diagram mapping pre transformation_ext)
open SignatureSimplicialFibrantReduction (nativeRealization)
open SyntacticCwF.Hammock (Marking)

universe u
noncomputable section

variable {C : SortCategory.{u,u}} (W : Marking C) (X : C.Obj)

private abbrev domains := SignatureMarkedRoofOverComma.forget W.weak X
private abbrev bar := SignatureSimplicialRepresentableBar.diagram (domains W X)
private abbrev h := SignatureSimplicialRepresentableBar.representable X
private abbrev R := nativeRealization.functor
private abbrev KanHom := SignatureSimplicialKanHomotopyCategory.category

/-- The original roof nerve is strictly the represented bar on the
    actual domains of the original marked denominators. -/
def atTarget (Y : C.Obj) : Simplicial.Map (Simplicial.nerve (Cocycle.category W.weak X Y)) ((bar W X).obj Y) :=
  (SignatureRoofRepresentableReplacement.chart W X Y).thenMap ⟨fun x => x, fun _ _ => rfl⟩

def atTargetInverse (Y : C.Obj) : Inverse (E := Simplicial.category) (atTarget W X Y) :=
  let original := SignatureRoofRepresentableReplacement.chartInverse W X Y
  composeInverse original ⟨⟨fun x => x, fun _ _ => rfl⟩, rfl, rfl⟩

private abbrev postRoof {Y Z : C.Obj} (f : C.Hom Y Z) :=
  Simplicial.nerveMap (SignatureMarkedRoofTargetChange.post W.weak X f)

private theorem atTarget_natural {Y Z : C.Obj} (f : C.Hom Y Z) :
    (postRoof W X f).thenMap (atTarget W X Z) = (atTarget W X Y).thenMap ((bar W X).map f) := rfl

/-- This diagram acts by actual strict postcomposition on roofs, in
    every simplicial degree and without changing refinements. -/
def roofs : Diagram.{u,u} C where
  obj Y := Simplicial.nerve (Cocycle.category W.weak X Y)
  map f := postRoof W X f
  map_id Y := by
    apply Inverse.cancel_right (atTargetInverse W X Y)
    change (postRoof W X (C.id Y)).thenMap (atTarget W X Y) = atTarget W X Y
    exact (atTarget_natural W X (C.id Y)).trans (congrArg (atTarget W X Y).thenMap ((bar W X).map_id Y))
  map_comp {Y Z T} f g := by
    apply Inverse.cancel_right (atTargetInverse W X T)
    calc
      (postRoof W X (C.thenDo f g)).thenMap (atTarget W X T) =
          (atTarget W X Y).thenMap ((bar W X).map (C.thenDo f g)) := atTarget_natural W X _
      _ = ((atTarget W X Y).thenMap ((bar W X).map f)).thenMap ((bar W X).map g) :=
        congrArg (atTarget W X Y).thenMap ((bar W X).map_comp f g)
      _ = ((postRoof W X f).thenMap (atTarget W X Z)).thenMap ((bar W X).map g) :=
        congrArg (fun m => m.thenMap ((bar W X).map g)) (atTarget_natural W X f).symm
      _ = ((postRoof W X f).thenMap (postRoof W X g)).thenMap (atTarget W X T) :=
        congrArg (postRoof W X f).thenMap (atTarget_natural W X g).symm

def asBar : Transformation (roofs W X) (bar W X) := ⟨atTarget W X, atTarget_natural W X⟩

def asRoof : Transformation (bar W X) (roofs W X) :=
  LocalizedEquivalence.reverse (asBar W X) (atTargetInverse W X)

/-- The graph of an original arrow is the identity-denominator
    inclusion of the ordinary covariant representable. -/
def graph : Transformation (h X) (roofs W X) :=
  ⟨fun _ => SignatureRoofRepresentableReplacement.graph W X, fun _ => rfl⟩

private theorem graph_asBar : compose (graph W X) (asBar W X) =
    SignatureRoofWeightedGraphEvaluation.summand
      (SignatureRoofWeightedGraphEvaluation.coveredTerminal W.weak X (W.identity X)) (domains W X) :=
  transformation_ext fun Y => Simplicial.Map.ext (SignatureRoofRepresentableReplacement.graph_reads W X (target := Y))

private def preBarChart (H : Diagram.{u,u} C) :
    Inverse (E := Simplicial.category) (pre (G := H) (asBar W X)) :=
  SignatureSimplicialDiagramMapping.preInverse (asBar W X) (atTargetInverse W X)

/-- The actual identity-roof inclusion into the full original roof
    diagram has the local representable mapping-space property
    against strict objectwise Kan local diagrams. -/
def graphInverse (H : Diagram.{u,u} C)
    (kan : ∀ Y, SignatureSimplicialHorn.Kan (Simplicial.point (H.obj Y)))
    (locality : ∀ {Y Z} (f : C.Hom Y Z), W.weak f → Inverse (R.map (H.map f))) :
    Inverse (R.map (pre (G := H) (graph W X))) := by
  let point := SignatureRoofWeightedGraphEvaluation.coveredTerminal W.weak X (W.identity X)
  let chosen := SignatureSimplicialBarLocality.summandInverse point (domains W X) H kan (fun i => locality i.name i.marked)
  let a := pre (G := H) (asBar W X)
  let g := pre (G := H) (graph W X)
  have whole : a.thenMap g = pre (G := H) (SignatureRoofWeightedGraphEvaluation.summand point (domains W X)) :=
    (Simplicial.Map.ext fun _ => transformation_ext (fun _ => rfl)).trans (congrArg (pre (G := H)) (graph_asBar W X))
  let exactBar := preBarChart W X H
  exact InvertibleSquare.bottom ((KanHom.then_id (R.map (a.thenMap g))).trans
    (R.map_comp a g)) (nativeRealization.strictInverse a exactBar.inv exactBar.forward_inv exactBar.inv_forward)
    ⟨_, KanHom.id_then _, KanHom.id_then _⟩ (whole.symm ▸ chosen)

private def renameKan {A B : Simplicial.{u}} (f : Simplicial.Map A B) (iso : Inverse (E := Simplicial.category) f)
    (kan : SignatureSimplicialHorn.Kan (Simplicial.point A)) : SignatureSimplicialHorn.Kan (Simplicial.point B) :=
  fun horn s => by
    let filled := kan horn ⟨s.top.thenMap iso.inv, Simplicial.point _, Simplicial.Map.ext fun _ =>
      (show (_ : PUnit) = _ from Subsingleton.elim _ _)⟩
    refine ⟨filled.map.thenMap f, ?_, Simplicial.Map.ext fun _ => (show (_ : PUnit) = _ from Subsingleton.elim _ _)⟩
    exact (congrArg (fun g => g.thenMap f) filled.readsTop).trans (congrArg s.top.thenMap iso.inv_forward)

def mapsKan (H : Diagram.{u,u} C) (kan : ∀ Y, SignatureSimplicialHorn.Kan (Simplicial.point (H.obj Y))) :
    SignatureSimplicialHorn.Kan (Simplicial.point (mapping (roofs W X) H)) :=
  renameKan _ (preBarChart W X H) (SignatureSimplicialBarLifting.mappingKan (domains W X) H kan)

/-- Two parametrized roof diagrams with homotopic restrictions at
    the original graph are themselves homotopic through actual
    natural maps. The homotopy is one simplicial interval in the
    mapping object of diagrams. -/
theorem graphReflectsHomotopy (H : Diagram.{u,u} C)
    (kan : ∀ Y, SignatureSimplicialHorn.Kan (Simplicial.point (H.obj Y)))
    (locality : ∀ {Y Z} (f : C.Hom Y Z), W.weak f → Inverse (R.map (H.map f)))
    {f g : Simplicial.Map Simplicial.Point (mapping (roofs W X) H)}
    (same : SignatureSimplicialHomotopyCategory.Zigzag (f.thenMap (pre (G := H) (graph W X)))
      (g.thenMap (pre (G := H) (graph W X)))) : Nonempty (Simplicial.Homotopy f g) := by
  let start : SignatureSimplicialKanHomotopyCategory.KanComplex.{u} :=
    ⟨Simplicial.Point, ⟨SignatureSimplicialZeroBoundary.discreteKan _⟩⟩
  let base : SignatureSimplicialKanHomotopyCategory.KanComplex.{u} := ⟨_, ⟨mapsKan W X H kan⟩⟩
  let yoneda := SignatureSimplicialDiagramYoneda.chart X H
  let stop : SignatureSimplicialKanHomotopyCategory.KanComplex.{u} :=
    ⟨_, ⟨renameKan yoneda.inv ⟨_, yoneda.inv_forward, yoneda.forward_inv⟩ (kan X)⟩⟩
  let q := SignatureSimplicialKanHomotopyCategory.quotient
  let map := pre (G := H) (graph W X)
  let inverted := SignatureSimplicialFibrantReduction.quotientInverse (A := base) (B := stop) map (graphInverse W X H kan locality)
  have agrees : KanHom.thenDo (q.map (a := start) (b := base) f) (q.map (a := base) (b := stop) map) =
      KanHom.thenDo (q.map (a := start) (b := base) g) (q.map (a := base) (b := stop) map) :=
    SignatureSimplicialHomotopyCategory.homClass_eq_iff.mpr same
  exact SignatureSimplicialKanFibrationInversion.zigzagHasHomotopy (K := base)
    (SignatureSimplicialHomotopyCategory.homClass_eq_iff.mp (inverted.cancel_right agrees))

end
end NatCubical.Glue.Sections.SignatureRoofLocalizedRepresentable
