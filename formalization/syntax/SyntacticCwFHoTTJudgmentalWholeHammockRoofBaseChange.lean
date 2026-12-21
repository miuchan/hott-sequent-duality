import SyntacticCwFHoTTJudgmentalFixedEndpointRoofReindex
import SyntacticCwFHoTTJudgmentalFibrantSliceHammockChange
import SyntacticCwFHammockRoofPreNaturality

namespace SyntacticCwF.HoTTComprehension.Judgmental.Identities

open NatCubical.Glue.Sections
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers
  (Cocycle)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)
open SignatureMarkedRoofTargetChange (post)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialHomotopyCategory.Homotopy (precompose)
open SyntacticCwF.Hammock (mappingSpace forward backward prePoint postPoint prePointHomotopy associative)
open SyntacticCwF.Hammock.RoofWords (extendSource toHammock_post toHammock_extendSource backwardIsoForward)
open HammockRoofWords (sliceMarking sliceAcyclicToHammock sliceAcyclicRefinement_marked)
open FibrantSlice (Object terminal terminalComparisonInverse toTerminal)
open FibrantSlice.BaseChange (object map mapAcyclicRoofs reindexHammock acyclicRoofHammock_natural)

noncomputable section

variable {Γ Δ : TelescopeContext} (u : Arrow Δ Γ) (A : Family Γ) (a b : Member A)

private abbrev new := pullFamily A u
private abbrev oldWhole := wholePathObject (familyRepresentative A)
private abbrev newWhole := wholePathObject (familyRepresentative (new u A))
private abbrev whole := (writtenEndpointPullback A a b).right
private abbrev newProof := (writtenEndpointPullback (new u A) (pullMember u a) (pullMember u b)).right
private abbrev oldBase := terminal Γ
private abbrev newBase := terminal Δ
private abbrev moveBase := toTerminal (object u (oldBase (Γ := Γ)))
private abbrev moveWhole := reindexWholePathDisplay A u
private abbrev W {Γ : TelescopeContext} {X Y : Object Γ} (f : FibrantSlice.Arrow X Y) := FibrantSlice.Marked f
private abbrev C (B : TelescopeContext) := FibrantSlice.category B

private theorem covered : W (moveBase u) :=
  (FibrantSlice.hypercovers Δ).isomorphisms ⟨terminalComparisonInverse u⟩

private def oldProjection := post (C := C Γ) W oldBase (whole A a b)
private def newProjection := post (C := C Δ) W newBase (newProof u A a b)
private def moveRoofWhole := mapAcyclicRoofs u oldBase (oldWhole A)
private def postRoofs := post (C := C Δ) W (object u oldBase) (moveWhole u A)
private def preRoofs :
    Functor (Cocycle.category (D := C Δ) W (object u oldBase) (newWhole u A))
      (Cocycle.category (D := C Δ) W newBase (newWhole u A)) :=
  extendSource (C := C Δ) W (X := object u oldBase) (X' := newBase) (Y := newWhole u A)
    (FibrantSlice.hypercovers Δ) (moveBase u) (covered u)

private theorem roof_ext {D : SortCategory} {X Y : D.Obj}
    {V : ∀ {a b : D.Obj}, D.Hom a b → Prop} {first next : Cocycle V X Y}
    (apex : first.apex = next.apex) (left : HEq first.left next.left) (right : HEq first.right next.right) :
    first = next := by
  cases first
  cases next
  cases apex
  cases left
  cases right
  rfl

private theorem refinement_ext {D : SortCategory} {X Y : D.Obj}
    {V : ∀ {a b : D.Obj}, D.Hom a b → Prop} {S T S' T' : Cocycle V X Y}
    (source : S = S') (target : T = T') {f : Cocycle.Refinement V S T} {g : Cocycle.Refinement V S' T'}
    (value : HEq f.value g.value) : HEq f g := by
  cases source
  cases target
  exact heq_of_eq (Cocycle.Refinement.ext V (eq_of_heq value))

private theorem roofFactor :
    ((reindexFixedEndpointRoofs u A a b).comp (newProjection u A a b)) =
      ((oldProjection A a b).comp ((moveRoofWhole u A).comp ((postRoofs u A).comp (preRoofs u A)))) := by
  apply Functor.ext_pointwise
  · intro roof
    exact roof_ext rfl HEq.rfl (heq_of_eq (reindexFixedEndpointRoofs_whole u A a b roof))
  · intro X Y f
    have atSource := roof_ext (first := ((reindexFixedEndpointRoofs u A a b).comp (newProjection u A a b)).obj X)
      (next := ((oldProjection A a b).comp ((moveRoofWhole u A).comp ((postRoofs u A).comp (preRoofs u A)))).obj X)
      rfl HEq.rfl (heq_of_eq (reindexFixedEndpointRoofs_whole u A a b X))
    have atTarget := roof_ext (first := ((reindexFixedEndpointRoofs u A a b).comp (newProjection u A a b)).obj Y)
      (next := ((oldProjection A a b).comp ((moveRoofWhole u A).comp ((postRoofs u A).comp (preRoofs u A)))).obj Y)
      rfl HEq.rfl (heq_of_eq (reindexFixedEndpointRoofs_whole u A a b Y))
    exact refinement_ext atSource atTarget HEq.rfl

private abbrev postHammock := postPoint (sliceMarking Δ) (object u oldBase) (forward (sliceMarking Δ) (moveWhole u A))
private abbrev preBackward :=
  prePoint (sliceMarking Δ) (newWhole u A) (backward (sliceMarking Δ) (moveBase u) (covered u).2)

private abbrev reindexBackward :=
  (reindexHammock u oldBase (oldWhole A)).thenMap ((postHammock u A).thenMap (preBackward u A))

private theorem fusePre :
    (Simplicial.nerveMap (preRoofs u A)).thenMap (sliceAcyclicToHammock newBase (newWhole u A)) =
      (sliceAcyclicToHammock (object u oldBase) (newWhole u A)).thenMap (preBackward u A) :=
  toHammock_extendSource (C := C Δ) (sliceMarking Δ) W (X := object u oldBase) (X' := newBase) (Y := newWhole u A)
    (FibrantSlice.hypercovers Δ) (moveBase u) (covered u)
    sliceAcyclicRefinement_marked sliceAcyclicRefinement_marked (fun _ mark => mark.2)

private theorem fusePost :
    (Simplicial.nerveMap (postRoofs u A)).thenMap (sliceAcyclicToHammock (object u oldBase) (newWhole u A)) =
      (sliceAcyclicToHammock (object u oldBase) (object u (oldWhole A))).thenMap (postHammock u A) :=
  toHammock_post (sliceMarking Δ) W sliceAcyclicRefinement_marked sliceAcyclicRefinement_marked
    (fun _ mark => mark.2) (moveWhole u A)

/-- The actual roof entrance strictly commutes with reindexing when
    the terminal comparison is read as a backward hammock. -/
theorem wholeHammock_reindex_backward :
    (reindexFixedEndpointRoofNerve u A a b).thenMap (wholeHammock (new u A) (pullMember u a) (pullMember u b)) =
      (wholeHammock A a b).thenMap (reindexBackward u A) := by
  let entry := sliceAcyclicToHammock newBase (newWhole u A)
  have stepOne := congrArg (fun F => (Simplicial.nerveMap F).thenMap entry) (roofFactor u A a b)
  have stepTwo := congrArg (fun m => ((Simplicial.nerveMap (oldProjection A a b)).thenMap
    (Simplicial.nerveMap (moveRoofWhole u A))).thenMap ((Simplicial.nerveMap (postRoofs u A)).thenMap m))
    (fusePre u A)
  have stepThree := congrArg (fun m => ((Simplicial.nerveMap (oldProjection A a b)).thenMap
    (Simplicial.nerveMap (moveRoofWhole u A))).thenMap (m.thenMap (preBackward u A))) (fusePost u A)
  have stepFour := congrArg (fun m => (Simplicial.nerveMap (oldProjection A a b)).thenMap
    (m.thenMap ((postHammock u A).thenMap (preBackward u A))))
    (acyclicRoofHammock_natural u oldBase (oldWhole A)).symm
  exact stepOne.trans (stepTwo.trans (stepThree.trans stepFour))

/-- Reindexing the original proof roof and then entering the hammock
    agrees up to homotopy with entering the whole-path hammock first.
    The strict comparison uses the original backward terminal leg;
    the actual displayed inverse of that terminal isomorphism gives
    the forward leg by an explicit simplicial homotopy. -/
def wholeHammock_reindex :
    Simplicial.Homotopy
      ((reindexFixedEndpointRoofNerve u A a b).thenMap (wholeHammock (new u A) (pullMember u a) (pullMember u b)))
      ((wholeHammock A a b).thenMap (reindexWholePathHammock u A)) := by
  let mark := sliceMarking Δ
  let moved := ((wholeHammock A a b).thenMap (reindexHammock u oldBase (oldWhole A))).thenMap (postHammock u A)
  let comp := terminalComparisonInverse u
  let h := precompose (prePointHomotopy mark (newWhole u A)
    (backwardIsoForward mark (moveBase u) (covered u).2 comp)) moved
  have left :
      moved.thenMap (preBackward u A) =
        (reindexFixedEndpointRoofNerve u A a b).thenMap (wholeHammock (new u A) (pullMember u a) (pullMember u b)) :=
    (wholeHammock_reindex_backward u A a b).symm
  have right :
      moved.thenMap (prePoint mark (newWhole u A) (forward mark comp.inv)) =
        (wholeHammock A a b).thenMap (reindexWholePathHammock u A) := by
    apply Simplicial.Map.ext
    intro n roof
    let word := (reindexHammock u oldBase (oldWhole A)).apply ((wholeHammock A a b).apply roof)
    let first := (forward mark comp.inv).apply (n := n) PUnit.unit
    let last := (forward mark (moveWhole u A)).apply (n := n) PUnit.unit
    exact (associative mark first word last).symm
  exact Eq.mp (congrArg (Simplicial.Homotopy _) right)
    (Eq.mp (congrArg (fun m => Simplicial.Homotopy m _) left) h)

end
end SyntacticCwF.HoTTComprehension.Judgmental.Identities
