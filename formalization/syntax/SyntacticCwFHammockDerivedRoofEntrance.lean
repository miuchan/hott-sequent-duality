import CubicalSignatureRoofLocalizedRepresentable
import SyntacticCwFHammockComponentActions
import SyntacticCwFHammockMarkedTransformationInversion
import CubicalSignatureSimplicialNamedHomotopyFibre
import CubicalSignatureSimplicialFunctorialHornCompletion
import CubicalSignatureSimplicialFunctorialDerivedPullback
import SyntacticCwFHammockForwardFunctoriality
import CubicalSignatureSimplicialDiagramCompletion

namespace SyntacticCwF.Hammock.DerivedRoofEntrance

open NatCubical.Glue.Sections
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation Inverse)
open GuardedCarrierReflection
open GuardedCarrierReflection.LocalizedEquivalence (compose)
open OperationalHypercovers (Cocycle)
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialDiagramMapping (Diagram tensor mapping pre parametrize evaluate)
open SignatureRoofLocalizedRepresentable (roofs graph graphInverse graphReflectsHomotopy)
open SignatureSimplicialKanHomotopyCategory (complete)
open SignatureSimplicialKanHomotopyCategory renaming unit → completionUnit
open SignatureSimplicialFunctorialHornCompletion (completeStrict completeStrict_reads strictCompletion)
open SignatureSimplicialFibrantReduction (nativeRealization)
open SignatureSimplicialHomotopyCategory (Zigzag)
open SignatureSimplicialNamedHomotopyFibre (targetInverse)

universe u
noncomputable section

variable {C : SortCategory.{u,u}} (M : Marking C) (source : C.Obj)

private abbrev R := nativeRealization.functor
private abbrev KanHom := SignatureSimplicialKanHomotopyCategory.category

/-- The actual reduced hammocks with fixed source form a strict
    simplicial diagram by postcomposition with the given forward edge. -/
def hammockDiagram : Diagram.{u,u} C where
  obj Y := mappingSpace M source Y
  map f := postPoint M source (forward M f)
  map_id Y := (congrArg (postPoint M source) (forward_id M Y)).trans (Simplicial.Map.ext (right_unit M))
  map_comp f g := Simplicial.Map.ext fun x =>
    (congrArg (fun r => (composition M source _ _).apply (x, r)) (forward_comp M f g).symm).trans
      ((associative M x ((forward M f).apply PUnit.unit) ((forward M g).apply PUnit.unit)).symm)

private def forgetKan : Functor SignatureSimplicialKanHomotopyCategory.simplicial.{u} Simplicial.category.{u} :=
  ⟨Subtype.val, fun f => f, fun _ => rfl, fun _ _ => rfl⟩

/-- Keep the actual chosen functorial Kan completion of each
    original reduced hammock, with strict target changes. -/
def completed : Diagram.{u,u} C :=
  SignatureSimplicialDiagramCompletion.completed (hammockDiagram M source)

def completedKan (Y : C.Obj) : SignatureSimplicialHorn.Kan (Simplicial.point ((completed M source).obj Y)) :=
  Classical.choice (complete (mappingSpace M source Y)).property

/-- Marked arrows act invertibly on the full completed mapping
    spaces, by their original forward and backward hammocks. -/
def markedTarget {Y Z : C.Obj} (f : C.Hom Y Z) (marked : M.weak f) :
    Inverse (R.map ((completed M source).map f)) := by
  let raw := (hammockDiagram M source).map f
  have square : SignatureSimplicialKanHomotopyCategory.category.thenDo (R.map raw) (R.map (completionUnit (mappingSpace M source Z))) =
      SignatureSimplicialKanHomotopyCategory.category.thenDo (R.map (completionUnit (mappingSpace M source Y))) (R.map (completeStrict raw)) :=
    (R.map_comp raw _).symm.trans ((congrArg R.map (completeStrict_reads raw).symm).trans (R.map_comp _ _))
  exact InvertibleSquare.bottom square targetInverse targetInverse
    (MarkedTransformation.postInverse M nativeRealization source f marked)

private abbrev h := SignatureSimplicialRepresentableBar.representable source

/-- The original one-forward-column name of each arrow in the
    strict representable, read in the chosen hammock completion. -/
def graphTarget : Transformation (h source) (completed M source) where
  component Y :=
    (⟨fun f => (forward M f).apply PUnit.unit, fun a f => (forward M f).natural a PUnit.unit⟩ :
      Simplicial.Map (Simplicial.constant (C.Hom source Y)) (mappingSpace M source Y)).thenMap (completionUnit (mappingSpace M source Y))
  natural {Y Z} f := by
    apply Simplicial.Map.ext
    intro n arrow
    let raw := (hammockDiagram M source).map f
    exact (congrArg (completionUnit (mappingSpace M source Z)).apply (forward_comp M arrow f).symm).trans
      (congrArg (fun m => m.apply ((forward M arrow).apply (n := n) PUnit.unit)) (completeStrict_reads raw)).symm

private def withPoint {J : Diagram.{u,u} C} : Transformation (tensor J Simplicial.Point) J :=
  ⟨fun _ => ⟨Prod.fst, fun _ _ => rfl⟩, fun _ => rfl⟩

private def targetPoint : Simplicial.Map Simplicial.Point (mapping (h source) (completed M source)) :=
  parametrize (compose withPoint (graphTarget M source))

/-- A derived entrance from all strict roofs to the actual completed
    reduced hammock diagram. Its graph agrees with the original
    forward graph by a zigzag in the simplicial mapping object of
    diagrams, so the comparison includes all target arrows at once. -/
structure Entrance where
  point : Simplicial.Map Simplicial.Point (mapping (roofs M source) (completed M source))
  agrees : Zigzag (point.thenMap (pre (G := completed M source) (graph M source))) (targetPoint M source)

/-- The local representable property supplies an actual all-degree
    natural entrance. Strict roof refinements can be unmarked. -/
def entrance : Entrance M source := by
  have inverted := graphInverse M source (completed M source) (completedKan M source) (markedTarget M source)
  let chosen := Components.point_preimage _ inverted (targetPoint M source)
  exact ⟨Classical.choose chosen, Classical.choose_spec chosen⟩

/-- Interpret an entrance as a strict natural map on the whole
    unabridged roof nerves. Its parameter is the unique point. -/
def Entrance.maps (d : Entrance M source) : Transformation (roofs M source) (completed M source) where
  component := (SignatureSimplicialDiagramMapping.atPoint d.point).component
  natural := (SignatureSimplicialDiagramMapping.atPoint d.point).natural

/-- Any two entrances are related by one simplicial homotopy in the
    actual mapping object of strict diagrams. -/
theorem Entrance.homotopy (first next : Entrance M source) : Nonempty (Simplicial.Homotopy first.point next.point) :=
  graphReflectsHomotopy M source (completed M source) (completedKan M source) (markedTarget M source)
    (first.agrees.trans next.agrees.symm)

/-- The literal identity roof reaches the image of the literal
    hammock identity in the chosen completion, in the original
    component quotient of that completion. -/
theorem Entrance.identity_component (d : Entrance M source) :
    Components.classOf (((d.maps M source).component source).apply
      ((Simplicial.vertex (D := Cocycle.category (D := C) M.weak source source)
        ⟨source, C.id source, C.id source, M.identity source⟩).apply (n := 0) PUnit.unit)) =
      Components.classOf ((completionUnit (mappingSpace M source source)).apply ((unit M source).apply PUnit.unit)) := by
  have reads := Components.of_zigzag (d.agrees.postcompose (SignatureSimplicialDiagramYoneda.read source (completed M source)))
  change Components.classOf (((d.maps M source).component source).apply _) =
    Components.classOf ((completionUnit (mappingSpace M source source)).apply ((forward M (C.id source)).apply PUnit.unit)) at reads
  exact reads.trans (congrArg (fun p : Simplicial.Map Simplicial.Point (mappingSpace M source source) =>
    Components.classOf ((completionUnit (mappingSpace M source source)).apply (p.apply PUnit.unit))) (forward_id M source))

private def choiceDiagram : SignatureSimplicialFunctorialDerivedPullback.Cospan :=
  ⟨mapping (roofs M source) (completed M source), mapping (h source) (completed M source), Simplicial.Point,
    pre (G := completed M source) (graph M source), targetPoint M source⟩

/-- The full chosen homotopy fibre of extensions of the original
    graph; all target changes remain part of its points and simplices. -/
abbrev choices := SignatureSimplicialFunctorialDerivedPullback.resolved (choiceDiagram M source)

private def completedPointInverse :
    Inverse (R.map (Simplicial.point (complete (Simplicial.Point : Simplicial.{u})).val)) := by
  let first := completionUnit (Simplicial.Point : Simplicial.{u})
  let last := Simplicial.point (complete (Simplicial.Point : Simplicial.{u})).val
  have reads : first.thenMap last = Simplicial.Map.identity Simplicial.Point :=
    Simplicial.Map.ext fun _ => (show (_ : PUnit) = _ from Subsingleton.elim _ _)
  have both : KanHom.thenDo (R.map first) (R.map last) = KanHom.id _ :=
    (R.map_comp first last).symm.trans ((congrArg R.map reads).trans (R.map_id _))
  have square : KanHom.thenDo (KanHom.id _) (KanHom.id _) = KanHom.thenDo (R.map first) (R.map last) :=
    (KanHom.id_then _).trans both.symm
  exact InvertibleSquare.bottom square targetInverse ⟨_, KanHom.id_then _, KanHom.id_then _⟩
    ⟨_, KanHom.id_then _, KanHom.id_then _⟩

/-- The whole space of coherent entrances is contractible after the
    chosen Kan completion, with a simplicial contraction in every
    degree. -/
theorem choices_contractible : ∃ center : Simplicial.Map Simplicial.Point (complete (choices M source)).val,
    Nonempty (Simplicial.Homotopy ((Simplicial.point _).thenMap center) (Simplicial.Map.identity _)) :=
  let projection := SignatureSimplicialFunctorialDerivedPullback.resolvedProjectionInverse (choiceDiagram M source)
    (graphInverse M source (completed M source) (completedKan M source) (markedTarget M source))
  SignatureSimplicialFibrantReduction.completedContraction (choices M source)
    (nativeRealization.composed projection completedPointInverse)

section Compare

open SignatureSimplicialDiagramMapping (post reindex reindexTransformation pre_comp pre_post reindex_pre)
open SignatureSimplicialDiagramMapping (transformation_ext)

variable {D : SortCategory.{u,u}} (N : Marking D) (F : Functor C D)
  (preserves : ∀ {Y Z} (f : C.Hom Y Z), M.weak f → N.weak (F.map f))

/-- Transport the original roof diagrams by the actual marked
    functor, preserving arbitrary strict refinements. -/
def roofAction : Transformation (roofs M source) (F.comp (roofs N (F.obj source))) where
  component Y := Simplicial.nerveMap (SignatureGraphRoofPostcomparison.render F M.weak N.weak preserves source Y)
  natural f := congrArg Simplicial.nerveMap (SignatureGraphRoofPostcomparison.render_post F M.weak N.weak preserves source f)

private def rawAction : Transformation (hammockDiagram M source) (F.comp (hammockDiagram N (F.obj source))) where
  component Y := mapMappingSpace N F preserves source Y
  natural {Y Z} f := by
    apply Simplicial.Map.ext
    intro n simplex
    have forwardRead := congrArg (fun name : Simplicial.Map Simplicial.Point (mappingSpace N (F.obj Y) (F.obj Z)) =>
      name.apply (n := n) PUnit.unit) (mapMappingSpace_forward M N F preserves f)
    exact (mapMappingSpace_composition N F preserves simplex ((forward M f).apply PUnit.unit)).trans
      (congrArg (fun r => (composition N (F.obj source) (F.obj Y) (F.obj Z)).apply
        ((mapMappingSpace N F preserves source Y).apply simplex, r)) forwardRead)

/-- The actual map of reduced hammocks, completed by the strict
    horn functor at every target. -/
def hammockAction : Transformation (completed M source) (F.comp (completed N (F.obj source))) where
  component Y := completeStrict ((rawAction M source N F preserves).component Y)
  natural {Y Z} f := by
    let Q := strictCompletion.comp forgetKan
    let t := rawAction M source N F preserves
    exact (Q.map_comp _ _).symm.trans
      ((congrArg Q.map (t.natural f)).trans (Q.map_comp _ _))

private def homAction : Transformation (h source) (F.comp (h (F.obj source))) where
  component _ := ⟨F.map, fun _ _ => rfl⟩
  natural f := Simplicial.Map.ext fun g => F.map_comp g f

private theorem roof_graph : compose (graph M source) (roofAction M source N F preserves) =
    compose (homAction source F) (reindexTransformation F (graph N (F.obj source))) :=
  transformation_ext fun _ => Simplicial.Map.ext fun _ =>
    SignatureRoofRepresentableReplacement.render_graph M source N F preserves _

private theorem hammock_graph : compose (graphTarget M source) (hammockAction M source N F preserves) =
    compose (homAction source F) (reindexTransformation F (graphTarget N (F.obj source))) := by
  apply transformation_ext
  intro Y
  apply Simplicial.Map.ext
  intro n f
  let actual := mapMappingSpace N F preserves source Y
  exact (congrArg (fun a => a.apply ((forward M f).apply (n := n) PUnit.unit)) (completeStrict_reads actual)).trans
    (congrArg (completionUnit (mappingSpace N (F.obj source) (F.obj Y))).apply
      (congrArg (fun z => z.apply (n := n) PUnit.unit) (mapMappingSpace_forward M N F preserves f)))

private theorem target_natural :
    (targetPoint M source).thenMap (post (F := h source) (hammockAction M source N F preserves)) =
      ((targetPoint N (F.obj source)).thenMap (reindex F _ _)).thenMap (pre (homAction source F)) :=
  congrArg (fun t => parametrize (compose withPoint t)) (hammock_graph M source N F preserves)

/-- Derived entrances for both marked categories give a commuting
    comparison up to one simplicial homotopy of strict diagrams.
    The domain is the whole original roof diagram. -/
theorem entrance_natural (a : Entrance M source) (b : Entrance N (F.obj source)) :
    Nonempty (Simplicial.Homotopy
      (a.point.thenMap (post (F := roofs M source) (hammockAction M source N F preserves)))
      ((b.point.thenMap (reindex F _ _)).thenMap (pre (roofAction M source N F preserves)))) := by
  let A := graph M source
  let B := hammockAction M source N F preserves
  let Fwd := roofAction M source N F preserves
  let backGraph := graph N (F.obj source)
  let afterA := (a.point.thenMap (post (F := roofs M source) B)).thenMap (pre A)
  let afterB := ((b.point.thenMap (reindex F _ _)).thenMap (pre Fwd)).thenMap (pre A)
  have left : afterA = (a.point.thenMap (pre A)).thenMap (post (F := h source) B) :=
    congrArg a.point.thenMap (pre_post A B).symm
  have right : afterB = (((b.point.thenMap (pre backGraph)).thenMap (reindex F _ _)).thenMap (pre (homAction source F))) := by
    calc
      afterB = (b.point.thenMap (reindex F _ _)).thenMap (pre (compose A Fwd)) :=
        congrArg (b.point.thenMap (reindex F _ _)).thenMap (pre_comp A Fwd)
      _ = (b.point.thenMap (reindex F _ _)).thenMap (pre (compose (homAction source F) (reindexTransformation F backGraph))) :=
        congrArg (fun t => (b.point.thenMap (reindex F _ _)).thenMap (pre t)) (roof_graph M source N F preserves)
      _ = ((b.point.thenMap (reindex F _ _)).thenMap (pre (reindexTransformation F backGraph))).thenMap (pre (homAction source F)) :=
        congrArg (b.point.thenMap (reindex F _ _)).thenMap (pre_comp (homAction source F) (reindexTransformation F backGraph)).symm
      _ = _ := congrArg (fun t => (b.point.thenMap t).thenMap (pre (homAction source F))) (reindex_pre F backGraph)
  let first := a.agrees.postcompose (post (F := h source) B)
  let next := (b.agrees.postcompose (reindex F _ _)).postcompose (pre (homAction source F))
  have same : Zigzag afterA afterB := left.symm ▸ right.symm ▸
    first.trans ((target_natural M source N F preserves).symm ▸ next.symm)
  exact graphReflectsHomotopy M source (F.comp (completed N (F.obj source)))
    (fun Y => completedKan N (F.obj source) (F.obj Y))
    (fun f marked => markedTarget N (F.obj source) (F.map f) (preserves f marked)) same

/-- At each target the coherent naturality interval gives the
    original roof-to-hammock square, with its actual two composites. -/
theorem maps_natural (a : Entrance M source) (b : Entrance N (F.obj source)) (Y : C.Obj) :
    Nonempty (Simplicial.Homotopy
      ((a.maps M source).component Y |>.thenMap ((hammockAction M source N F preserves).component Y))
      (((roofAction M source N F preserves).component Y).thenMap ((b.maps N (F.obj source)).component (F.obj Y)))) := by
  obtain ⟨motion⟩ := entrance_natural M source N F preserves a b
  exact ⟨SignatureSimplicialDiagramMapping.atHomotopy motion Y⟩

end Compare

end
end SyntacticCwF.Hammock.DerivedRoofEntrance
