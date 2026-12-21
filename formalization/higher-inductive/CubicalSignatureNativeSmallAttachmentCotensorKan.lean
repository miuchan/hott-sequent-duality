import CubicalSignatureNativeSmallAttachmentCotensorMaps
import CubicalSignatureNativeUniverseCotensorChosenAction

namespace NatCubical.Glue.Sections.SignatureNativeSmallAttachmentCotensor

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Attachment Model)
open SignatureNativeUniverseCotensors (cotensor exterior clocks join join_after exterior_join clocks_join specialize_join
  asCube asCube_injective element element_joined enlargeBox composeCotensor_asCube nameFamily_asCube)

universe u

noncomputable section

section Geometry

variable {rank degree : Nat}

/-- Change only the parameter block, behind all exterior axes. -/
def block (sub : CubeSub rank degree) (d : Nat) : CubeSub (rank+d) (degree+d) :=
  join (exterior degree d) (sub.thenDo (clocks degree d))

private theorem join_lift {d e : Nat} (outer : CubeSub d e) (ticks : CubeSub rank e) :
    join outer.lift (ticks.thenDo CubeSub.weaken) = (join outer ticks).lift := by
  funext axis
  refine Fin.cases rfl (fun old => ?_) axis
  exact congrFun (join_after outer ticks CubeSub.weaken).symm old

theorem exterior_block (sub : CubeSub rank degree) (d : Nat) :
    (exterior rank d).thenDo (block sub d) = exterior degree d :=
  exterior_join _ _

theorem clocks_block (sub : CubeSub rank degree) (d : Nat) :
    (clocks rank d).thenDo (block sub d) = sub.thenDo (clocks degree d) :=
  clocks_join _ _

theorem block_lift (sub : CubeSub rank degree) (d : Nat) :
    block sub (d+1) = (block sub d).lift := by
  unfold block
  change join (exterior degree d).lift (sub.thenDo ((clocks degree d).thenDo CubeSub.weaken)) = _
  rw [← cube_compose, join_lift]

private abbrev vertexAt (vertex : CubeSub rank 0) (d : Nat) : CubeSub rank d :=
  vertex.thenDo Fin.elim0

abbrev vertexBlock (vertex : CubeSub rank 0) (d : Nat) : CubeSub (rank+d) d :=
  join CubeSub.identity (vertexAt vertex d)

private theorem vertexAfter (vertex : CubeSub rank 0) {d e : Nat} (move : CubeSub d e) :
    (vertexAt vertex d).thenDo move = vertexAt vertex e :=
  (cube_compose _ _ _).trans (congrArg vertex.thenDo (funext fun i => Fin.elim0 i))

private theorem vertexBlock_lift (vertex : CubeSub rank 0) (d : Nat) :
    vertexBlock vertex (d+1) = (vertexBlock vertex d).lift := by
  change join (CubeSub.identity : CubeSub (d+1) (d+1)) (vertexAt vertex (d+1)) = _
  rw [← vertexAfter vertex CubeSub.weaken, ← join_lift]
  rfl

end Geometry

variable {B : Context.{u}} (family : Fibrant.{u+1,u} B) {rank degree d : Nat}

theorem restrictFamily_asCube (sub : CubeSub rank degree) (point : (cotensor family rank).family.total.At d) :
    asCube family degree ((restrictFamily family sub).value.apply point) =
      family.family.total.restrict (asCube family rank point) (block sub d) := by
  unfold restrictFamily
  rw [nameFamily_asCube]
  change element family rank ((cotensor family rank).family.total.restrict point (exterior degree d))
    (sub.thenDo (clocks degree d)) = _
  exact element_joined family rank point (exterior degree d) (sub.thenDo (clocks degree d))

/-- Pulling the enlarged original box along a pure parameter change
    gives precisely the enlarged box of the restricted family. -/
theorem enlargeBox_restrict (sub : CubeSub rank degree) (box : Box (cotensor family rank).family.projection d) :
    (enlargeBox family rank box).pull (block sub d) =
      enlargeBox family degree ((restrictFamily family sub).mapBox box) := by
  apply Box.ext_components
  · change B.restrict (B.restrict box.parameter (exterior rank (d+1))) (block sub d).lift =
      B.restrict box.parameter (exterior degree (d+1))
    rw [← block_lift, B.compose, exterior_block]
  · change (box.extent.pull (exterior rank d)).pull (block sub d) = box.extent.pull (exterior degree d)
    rw [Extent.pull_compose_extent, exterior_block]
  · exact (restrictFamily_asCube family sub box.cap).symm
  · intro e into before after
    have outside : (exterior rank d).thenDo ((block sub d).thenDo into) = (exterior degree d).thenDo into := by
      rw [← cube_compose, exterior_block]
    have inside : ((clocks rank d).thenDo ((block sub d).thenDo into)).thenDo CubeSub.weaken =
        sub.thenDo (((clocks degree d).thenDo into).thenDo CubeSub.weaken) := by
      rw [← cube_compose (clocks rank d), clocks_block, cube_compose, cube_compose,
        ← cube_compose (clocks degree d) into]
    change element family rank (box.side.value ((exterior rank d).thenDo ((block sub d).thenDo into)) before)
      (((clocks rank d).thenDo ((block sub d).thenDo into)).thenDo CubeSub.weaken) =
        element family degree
          ((restrictFamily family sub).value.apply (box.side.value ((exterior degree d).thenDo into) after))
          (((clocks degree d).thenDo into).thenDo CubeSub.weaken)
    exact (congrArg (fun point => element family rank point _) (box.side.value_congr outside before after)).trans
      ((congrArg (element family rank (box.side.value ((exterior degree d).thenDo into) after)) inside).trans
        (element_restrict family sub _ _).symm)

/-- Every literal parameter substitution preserves the chosen cotensor composition. -/
theorem restrictFamily_kan (sub : CubeSub rank degree) :
    (restrictFamily family sub).Preserves (cotensor family rank).kan (cotensor family degree).kan := by
  intro d box allowed
  apply asCube_injective family degree
  exact (restrictFamily_asCube family sub _).trans
    ((congrArg (fun chosen => family.family.total.restrict chosen (block sub d))
      (composeCotensor_asCube family rank box allowed)).trans
        ((family.kan.natural (enlargeBox family rank box) _ (block sub d)).trans
          ((family.kan.compose_equal (enlargeBox_restrict family sub box) _ _).trans
            (composeCotensor_asCube family degree ((restrictFamily family sub).mapBox box) allowed).symm)))

/-- At a vertex the original composed box is read directly in the
    old family, with the same cap and every signed wall. -/
theorem enlargeBox_evaluate (vertex : CubeSub rank 0) (box : Box (cotensor family rank).family.projection d) :
    (enlargeBox family rank box).pull (vertexBlock vertex d) = (evaluateFamily family vertex).mapBox box := by
  apply Box.ext_components
  · change B.restrict (B.restrict box.parameter (exterior rank (d+1))) (vertexBlock vertex d).lift = box.parameter
    rw [← vertexBlock_lift, B.compose, specialize_join, B.identity]
  · change (box.extent.pull (exterior rank d)).pull (vertexBlock vertex d) = box.extent
    rw [Extent.pull_compose_extent, specialize_join]
    apply Extent.ext_holds
    intro e into
    change box.extent.holds (CubeSub.identity.thenDo into) ↔ box.extent.holds into
    rw [cube_left_identity]
  · rfl
  · intro e into before after
    have outside : (exterior rank d).thenDo ((vertexBlock vertex d).thenDo into) = into := by
      rw [← cube_compose, specialize_join, cube_left_identity]
    have inside : ((clocks rank d).thenDo ((vertexBlock vertex d).thenDo into)).thenDo CubeSub.weaken =
        vertexAt vertex (e+1) := by
      rw [← cube_compose (clocks rank d), show (clocks rank d).thenDo (vertexBlock vertex d) =
        vertexAt vertex d from clocks_join _ _]
      exact (cube_compose (vertexAt vertex d) into CubeSub.weaken).trans
        (vertexAfter vertex (into.thenDo CubeSub.weaken))
    change element family rank (box.side.value ((exterior rank d).thenDo ((vertexBlock vertex d).thenDo into)) before)
      (((clocks rank d).thenDo ((vertexBlock vertex d).thenDo into)).thenDo CubeSub.weaken) =
        element family rank (box.side.value into after) (vertexAt vertex (e+1))
    exact (congrArg (fun point => element family rank point _) (box.side.value_congr outside before after)).trans
      (congrArg (element family rank (box.side.value into after)) inside)

theorem evaluateFamily_kan (vertex : CubeSub rank 0) :
    (evaluateFamily family vertex).Preserves (cotensor family rank).kan family.kan := by
  intro d box allowed
  change family.family.total.restrict (asCube family rank (SignatureNativeUniverseCotensors.composeCotensor family rank box allowed))
    (vertexBlock vertex d) = family.kan.compose ((evaluateFamily family vertex).mapBox box) allowed
  exact (congrArg (fun chosen => family.family.total.restrict chosen (vertexBlock vertex d))
    (composeCotensor_asCube family rank box allowed)).trans
      ((family.kan.natural (enlargeBox family rank box) _ (vertexBlock vertex d)).trans
        (family.kan.compose_equal (enlargeBox_evaluate family vertex box) _ _))

private theorem preserves_relabel {E F A : Context.{u}} {source : Map E A} {target : Map F A}
    {sourceKan : Kan Cofibrations.original source} {targetKan : Kan Cofibrations.original target}
    {old next : Map A A} (sameBase : old = next) (first : FamilyMap source target old)
    (second : FamilyMap source target next) (sameValues : first.value = second.value)
    (preserves : first.Preserves sourceKan targetKan) : second.Preserves sourceKan targetKan := by
  cases sameBase
  have same : first = second := FamilyMap.equal_of_value_eq fun point =>
    congrArg (fun move => move.apply point) sameValues
  cases same
  intro d box allowed
  exact preserves box allowed


variable {K : Context.{u}} {P : Prefix K} {arity : Shape P.paths}
  (attached : Attachment arity) (X : Model attached)

theorem restrict_kan (sub : CubeSub rank degree) :
    (restrict attached X sub).display.value.Preserves
      (model attached X rank).family.kan (model attached X degree).family.kan :=
  preserves_relabel (arity.change_id X.old).symm (restrictFamily X.family sub)
    (restrict attached X sub).display.value rfl (restrictFamily_kan X.family sub)

/-- Every vertex evaluation preserves the chosen Kan operation in the
    original named model. -/
theorem evaluate_kan (vertex : CubeSub rank 0) :
    (evaluate attached X vertex).display.value.Preserves (model attached X rank).family.kan X.family.kan :=
  preserves_relabel (arity.change_id X.old).symm (evaluateFamily X.family vertex)
    (evaluate attached X vertex).display.value rfl (evaluateFamily_kan X.family vertex)

end
end NatCubical.Glue.Sections.SignatureNativeSmallAttachmentCotensor
