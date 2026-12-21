import CubicalSignatureSimplicialBarLifting
import CubicalSignatureSimplicialDiagramPathFactor
import CubicalSignatureRoofWeightedGraphEvaluation
import CubicalSignatureSimplicialWeightVertex
import CubicalSignatureSimplicialFibrationRecognition

namespace NatCubical.Glue.Sections.SignatureSimplicialBarLocality

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation Inverse)
open GuardedCarrierReflection
open GuardedCarrierReflection.LocalizedEquivalence (compose)
open RoofNerves
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialBarLifting (postTrivial)
open SignatureSimplicialRepresentableBar (diagram sliceWeight)
open SignatureSimplicialDiagramMapping (Diagram mapping pre post post_comp transformation_ext)
open SignatureSimplicialFibrantReduction (nativeRealization)
open SignatureSimplicialConstantWeightedLimit (Terminal coefficients)
open SignatureSimplicialDiagramPathFactor (graph left right)

universe u
noncomputable section

private abbrev R := nativeRealization.functor
private abbrev KanHom := SignatureSimplicialKanHomotopyCategory.category

section Mapping

variable {C : SortCategory.{u,u}} (A : Diagram.{u,u} C) {F G : Diagram.{u,u} C} (move : Transformation F G)

private theorem graph_then_left :
    (post (F := A) (graph move)).thenMap (post (F := A) (left move)) = Simplicial.Map.identity _ := by
  apply Simplicial.Map.ext
  intro _ t
  apply transformation_ext
  intro Y
  apply Simplicial.Map.ext
  intro _ x
  exact congrArg (fun m => m.apply ((t.component Y).apply x)) (SignatureSimplicialDiagramPathFactor.graph_left move Y)

/-- Preservation of trivial fibrations by strict mapping out of a
    diagram gives homotopy invariance among objectwise Kan targets. -/
def postInverseOfTrivial
    (preserves : ∀ {L K : Diagram.{u,u} C} (f : Transformation L K),
      (∀ i, SignatureSimplicialTrivialExtension.Trivial (f.component i)) →
      SignatureSimplicialTrivialExtension.Trivial (post (F := A) f))
    (source : ∀ i, SignatureSimplicialHorn.Kan (Simplicial.point (F.obj i)))
    (target : ∀ i, SignatureSimplicialHorn.Kan (Simplicial.point (G.obj i)))
    (inverted : ∀ i, Inverse (R.map (move.component i))) : Inverse (R.map (post (F := A) move)) := by
  let enter := post (F := A) (graph move)
  let back := post (F := A) (left move)
  let forward := post (F := A) (right move)
  have iBack : Inverse (R.map back) := SignatureSimplicialTrivialInversion.inverseInRealization back nativeRealization
    (preserves (left move) (SignatureSimplicialDiagramPathFactor.left_trivial move target))
  have iForward : Inverse (R.map forward) := SignatureSimplicialTrivialInversion.inverseInRealization forward nativeRealization
    (preserves (right move) (SignatureSimplicialDiagramPathFactor.right_trivial move source target inverted))
  have restores : KanHom.thenDo (R.map enter) (R.map back) = KanHom.id _ :=
    (R.map_comp enter back).symm.trans ((congrArg R.map (graph_then_left A move)).trans (R.map_id _))
  have roundtrip : KanHom.thenDo (R.map back) (R.map enter) = KanHom.id _ := by
    apply Inverse.cancel_right iBack
    exact (KanHom.assoc _ _ _).trans ((congrArg (KanHom.thenDo (R.map back)) restores).trans
      ((KanHom.then_id _).trans (KanHom.id_then _).symm))
  have factors : enter.thenMap forward = post (F := A) move :=
    (post_comp (F := A) (graph move) (right move)).trans
      (congrArg (post (F := A)) (SignatureSimplicialDiagramPathFactor.factorizes move))
  exact ((R.map_comp enter forward).symm.trans (congrArg R.map factors)) ▸
    composeInverse ⟨R.map back, restores, roundtrip⟩ iForward

end Mapping

/-- Mapping out of the represented bar preserves pointwise inverted
    maps of objectwise Kan diagrams. -/
def postInverse {D C : SortCategory.{u,u}} (P : Functor D C) {F G : Diagram.{u,u} C}
    (move : Transformation F G)
    (source : ∀ i, SignatureSimplicialHorn.Kan (Simplicial.point (F.obj i)))
    (target : ∀ i, SignatureSimplicialHorn.Kan (Simplicial.point (G.obj i)))
    (inverted : ∀ i, Inverse (R.map (move.component i))) :
    Inverse (R.map (post (F := diagram P) move)) :=
  postInverseOfTrivial (diagram P) move (fun f => postTrivial P f) source target inverted

section TerminalIndex

variable {D C : SortCategory.{u,u}} (center : Terminal D) (P : Functor D C) (H : Diagram.{u,u} C)

/-- The actual identity summand is the vertex at the terminal index
    in the strict represented weight of the bar. -/
theorem summandWeight_reads :
    SignatureSimplicialWeightVertex.summand (SignatureSimplicialBarWeight.weight P)
      ((Simplicial.vertex center.obj).apply (n := 0) PUnit.unit) =
        SignatureRoofWeightedGraphEvaluation.summand center P :=
  transformation_ext fun _ => Simplicial.Map.ext fun x =>
    Sigma.ext rfl (heq_of_eq ((congrArg (fun m => C.thenDo m x) (P.map_id _)).trans (C.id_then x)))

/-- The literal terminal summand is the represented zero-cell of the
    bar weight. Its restriction therefore has coherent Kan lifts. -/
def summandKan
    (kan : ∀ Y, SignatureSimplicialHorn.Kan (Simplicial.point (H.obj Y))) :
    SignatureSimplicialHorn.Kan (pre (G := H) (SignatureRoofWeightedGraphEvaluation.summand center P)) := by
  let W := SignatureSimplicialBarWeight.weight P
  let q := (Simplicial.vertex center.obj).apply (n := 0) PUnit.unit
  exact summandWeight_reads center P ▸ SignatureSimplicialWeightVertex.restrictionKan W q H kan

private def terminalAction : Transformation (P.comp H) (coefficients (D := D) (H.obj (P.obj center.obj))) where
  component i := H.map (P.map (center.arrow i))
  natural {_ j} f := ((H.map_comp _ _).symm.trans
    (congrArg H.map ((P.map_comp f (center.arrow j)).symm.trans
      (congrArg P.map (center.unique (D.thenDo f (center.arrow j))))))).trans rfl

private theorem terminalAction_reads :
    (terminalAction center P H).component center.obj = Simplicial.Map.identity (H.obj (P.obj center.obj)) :=
  (congrArg (fun a => H.map (P.map a)) (center.unique (D.id center.obj)).symm).trans
    ((congrArg H.map (P.map_id center.obj)).trans (H.map_id (P.obj center.obj)))

/-- A locally inverted family of arrows to the terminal index makes
    weighted evaluation an equivalence at the actual identity chain. -/
def weightedReadInverse
    (kan : ∀ Y, SignatureSimplicialHorn.Kan (Simplicial.point (H.obj Y)))
    (locality : ∀ i, Inverse (R.map (H.map (P.map (center.arrow i))))) :
    Inverse (R.map (SignatureRoofWeightedGraphEvaluation.read center (P.comp H))) := by
  let L := H.obj (P.obj center.obj)
  let F := P.comp H
  let G := coefficients (D := D) L
  let change := terminalAction center P H
  let evaluation := SignatureRoofWeightedGraphEvaluation.read center G
  have constantInverse : Inverse (R.map evaluation) :=
    (congrArg R.map (SignatureRoofWeightedGraphEvaluation.read_constant center L)).symm ▸
      SignatureSimplicialConstantWeightedLimit.realizedInverse center L nativeRealization
  have into : Inverse (R.map (post (F := sliceWeight D) change)) :=
    postInverse (Nerve.identity D) change (fun i => kan (P.obj i)) (fun _ => kan (P.obj center.obj)) locality
  have reads : (post (F := sliceWeight D) change).thenMap evaluation =
      SignatureRoofWeightedGraphEvaluation.read center F :=
    (SignatureRoofWeightedGraphEvaluation.read_natural center change).trans
      (congrArg (SignatureRoofWeightedGraphEvaluation.read center F).thenMap (terminalAction_reads center P H))
  exact reads ▸ nativeRealization.composed into constantInverse

/-- The original terminal summand gives the realized universal
    mapping-space comparison into any objectwise Kan diagram local
    at the images of the arrows to the terminal index. -/
def summandInverse
    (kan : ∀ Y, SignatureSimplicialHorn.Kan (Simplicial.point (H.obj Y)))
    (locality : ∀ i, Inverse (R.map (H.map (P.map (center.arrow i))))) :
    Inverse (R.map (pre (G := H) (SignatureRoofWeightedGraphEvaluation.summand center P))) := by
  let change := SignatureSimplicialBarMapping.compare P H
  let read := SignatureRoofWeightedGraphEvaluation.read center (P.comp H)
  let graph := pre (G := H) (SignatureRoofWeightedGraphEvaluation.summand center P)
  let atIdentity := SignatureSimplicialDiagramYoneda.read (P.obj center.obj) H
  let graphCone := SignatureSimplicialBarMapping.compareInverse P H
  let yoneda := SignatureSimplicialDiagramYoneda.chart (P.obj center.obj) H
  let whole := nativeRealization.composed (nativeRealization.strictInverse change graphCone.inv
    graphCone.forward_inv graphCone.inv_forward) (weightedReadInverse center P H kan locality)
  have square : KanHom.thenDo (R.map graph) (R.map atIdentity) = KanHom.thenDo (KanHom.id _) (R.map (change.thenMap read)) :=
    (R.map_comp graph atIdentity).symm.trans
      ((congrArg R.map (SignatureRoofWeightedGraphEvaluation.compare_read center P H).symm).trans (KanHom.id_then _).symm)
  exact InvertibleSquare.top square ⟨_, KanHom.id_then _, KanHom.id_then _⟩
    (nativeRealization.strictInverse atIdentity yoneda.inv yoneda.forward_inv yoneda.inv_forward) whole

private abbrev terminalVertex := (Simplicial.vertex center.obj).apply (n := 0) PUnit.unit

private def terminalReadInverse
    (kan : ∀ Y, SignatureSimplicialHorn.Kan (Simplicial.point (H.obj Y)))
    (locality : ∀ i, Inverse (R.map (H.map (P.map (center.arrow i))))) :
    Inverse (R.map (SignatureSimplicialWeightVertex.read (SignatureSimplicialBarWeight.weight P) (terminalVertex center) H)) := by
  let atIdentity := SignatureSimplicialDiagramYoneda.read (P.obj center.obj) H
  let yoneda := SignatureSimplicialDiagramYoneda.chart (P.obj center.obj) H
  unfold SignatureSimplicialWeightVertex.read
  rw [summandWeight_reads center P]
  exact nativeRealization.composed (summandInverse center P H kan locality)
    (nativeRealization.strictInverse atIdentity yoneda.inv yoneda.forward_inv yoneda.inv_forward)

omit H in
/-- A pointwise Kan map of local diagrams has the relative trivial
    lifting property against the original terminal summand. Both the
    receiving diagram and the assigned value on that summand stay exact. -/
def summandRelativeTrivial {F G : Diagram.{u,u} C} (move : Transformation F G)
    (source : ∀ Y, SignatureSimplicialHorn.Kan (Simplicial.point (F.obj Y)))
    (target : ∀ Y, SignatureSimplicialHorn.Kan (Simplicial.point (G.obj Y)))
    (sourceLocal : ∀ i, Inverse (R.map (F.map (P.map (center.arrow i)))))
    (targetLocal : ∀ i, Inverse (R.map (G.map (P.map (center.arrow i)))))
    (fib : ∀ Y, SignatureSimplicialHorn.Kan (move.component Y)) :
    SignatureSimplicialTrivialExtension.Trivial
      (SignatureSimplicialWeightVertex.relativeMap (SignatureSimplicialBarWeight.weight P) (terminalVertex center) move) := by
  let W := SignatureSimplicialBarWeight.weight P
  let q := terminalVertex center
  let readG := SignatureSimplicialWeightVertex.read W q G
  let readF := SignatureSimplicialWeightVertex.read W q F
  let compare := SignatureSimplicialWeightVertex.relativeMap W q move
  let edge := move.component (P.obj center.obj)
  let project := SignatureSimplicialDependentSections.right readG edge
  have trivRead : SignatureSimplicialTrivialExtension.Trivial readG :=
    SignatureSimplicialFibrationRecognition.trivialOfInverted readG (SignatureSimplicialWeightVertex.readKan W q G target)
      (terminalReadInverse center P G target targetLocal)
  have projectInv := SignatureSimplicialTrivialInversion.inverseInRealization project nativeRealization
    (SignatureSimplicialTrivialExtension.pullbackTrivial readG edge trivRead)
  have reads : KanHom.thenDo (R.map compare) (R.map project) = KanHom.thenDo (KanHom.id _) (R.map readF) :=
    (R.map_comp _ _).symm.trans (KanHom.id_then _).symm
  have inv := InvertibleSquare.top reads ⟨_, KanHom.id_then _, KanHom.id_then _⟩ projectInv
    (terminalReadInverse center P F source sourceLocal)
  exact fun {_ _} i mono => SignatureSimplicialFibrationRecognition.trivialOfInverted compare
    (SignatureSimplicialWeightVertex.relativeKan W q move fib) inv i mono

end TerminalIndex
end
end NatCubical.Glue.Sections.SignatureSimplicialBarLocality
