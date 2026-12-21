import SyntacticCwFHoTTJudgmentalFibrantSliceBaseChange

namespace SyntacticCwF.HoTTComprehension.Judgmental

open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers (Pullback)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Inverse)

local infixr:70 " ≫ " => comp

variable {A B E : TelescopeContext}

namespace Pullback

/-- Both legs of a pullback of displays carry display presentations.
    The opposite leg uses the exact comparison of the two pullbacks. -/
noncomputable def rightDisplay {f : Arrow A B} {g : Arrow E B}
    (square : Pullback (D := category) f g) (display : PresentedDisplay f) :
    PresentedDisplay square.right := by
  let flipped := display.pullback g
  let compared := comparePullbacks (swapPullback square) flipped.square
  have reads : compared.forward ≫ flipped.square.left = square.right := compared.readsLeft
  exact reads ▸ flipped.display.precomposeIso compared.inverse

theorem rightWeak_of_comparison {f : Arrow A B} {g : Arrow E B}
    {first next : Pullback (D := category) f g} (weak : Weak first.right) : Weak next.right := by
  let compared := comparePullbacks first next
  have upper := actualContextualPathObjects.weak_of_iso compared.inverse
  have reads : compared.forward ≫ next.right = first.right := compared.readsRight
  have both : Weak (compared.forward ≫ next.right) := reads.symm ▸ weak
  exact (weak_two_of_three compared.forward next.right).2.1 upper both

end Pullback

/-- Brown's pullback lemma for a section of an acyclic display. The
    section is first expressed as a slice map between displayed objects,
    where the written base change theorem applies. -/
theorem pullbackSectionWeak {i : Arrow A B} {r : Arrow B A} {p : Arrow E B}
    (retracts : i ≫ r = category.id A) (displayR : PresentedDisplay r) (weakR : Weak r)
    (displayP : PresentedDisplay p) (square : Pullback (D := category) i p) : Weak square.right := by
  let doubled := (displayP.compose displayR).pullback r
  let span := doubled.square
  have graphSquare : p ≫ r = category.id E ≫ p ≫ r := (category.id_then _).symm
  let graph := span.lift p (category.id E) graphSquare
  have graphLeft : graph ≫ span.left = p := span.lift_left _ _ _
  have graphRight : graph ≫ span.right = category.id E := span.lift_right _ _ _
  have weakRight : Weak span.right :=
    actualBrownAxioms.acyclicBaseChange displayR weakR (p ≫ r) (swapPullback span)
  have weakIdentity : Weak (category.id E) :=
    actualContextualPathObjects.weak_of_iso ⟨category.id E, category.id_then _, category.id_then _⟩
  have graphTotal : Weak (graph ≫ span.right) := graphRight.symm ▸ weakIdentity
  have graphWeak : Weak graph := (weak_two_of_three graph span.right).2.2 weakRight graphTotal

  let original : FibrantSlice.Object B := ⟨E, p, ⟨displayP⟩⟩
  let enlarged : FibrantSlice.Object B := ⟨span.apex, span.left, ⟨doubled.display⟩⟩
  let change : FibrantSlice.Arrow original enlarged := ⟨graph, graphLeft⟩
  let source := (FibrantSlice.BaseChange.selected i original).square
  let target := (FibrantSlice.BaseChange.selected i enlarged).square
  let moved := (FibrantSlice.BaseChange.map i change).value
  have movedWeak : Weak moved := FibrantSlice.BaseChange.preservesWeak i change graphWeak
  let pasted := pastePullbacks (swapPullback span) (swapPullback target)
  let idInverse : Inverse (E := category) (category.id A) :=
    ⟨category.id A, category.id_then _, category.id_then _⟩
  let alongInverse : Inverse (E := category) (i ≫ r) := retracts.symm ▸ idInverse
  have pastingWeak : Weak pasted.left :=
    actualContextualPathObjects.weak_of_iso (inverseOfPullbackRight (swapPullback pasted) alongInverse)
  have reindexed : moved ≫ target.right = source.right ≫ graph :=
    FibrantSlice.BaseChange.map_right i change
  have pastedLeft : pasted.left = target.right ≫ span.right := rfl
  have result : moved ≫ pasted.left = source.right :=
    (congrArg (comp moved) pastedLeft).trans
      ((category.assoc moved target.right span.right).symm.trans
        ((congrArg (fun f => f ≫ span.right) reindexed).trans
          ((category.assoc source.right graph span.right).trans
            ((congrArg (comp source.right) graphRight).trans (category.then_id source.right)))))
  have sourceWeak : Weak source.right := result ▸ (weak_two_of_three moved pasted.left).1 movedWeak pastingWeak
  exact Pullback.rightWeak_of_comparison (first := source) (next := square) sourceWeak

private theorem paste_weak_relabel {p : Arrow E B} {f g : Arrow A B}
    (read : f = g) (square : Pullback (D := category) p f) (weak : Weak square.left) :
    Weak ((read ▸ square : Pullback (D := category) p g).left) := by
  cases read
  exact weak

set_option maxHeartbeats 700000 in
/-- Pulling back any contextual weak equivalence along a display gives
    a weak equivalence on the original right leg of the pullback. -/
theorem pullbackWeakAlongDisplay {f : Arrow A B} {p : Arrow E B}
    (weak : Weak f) (display : PresentedDisplay p) (square : Pullback (D := category) f p) : Weak square.right := by
  let path := sourceMappingPath f
  let incoming := path.incoming
  let endpoint := path.square.right ≫ (contextualPath B).target
  have incomingWeak : Weak incoming := sourceMappingPath_incoming_weak f
  have factors : incoming ≫ endpoint = f := path.incoming_target
  have endpointWeak : Weak endpoint :=
    (weak_two_of_three incoming endpoint).2.1 incomingWeak (factors.symm ▸ weak)
  have sourceWeak : Weak path.square.left := path.incoming_weak_iff_source_weak.mp incomingWeak
  let outer := path.targetDisplay.pullback p
  have outerWeak : Weak outer.square.left :=
    actualBrownAxioms.acyclicBaseChange path.targetDisplay endpointWeak p outer.square
  let outerRight := Pullback.rightDisplay outer.square display
  let inner := outerRight.pullback incoming
  have innerWeak : Weak inner.square.right :=
    pullbackSectionWeak path.incoming_source path.sourceDisplay sourceWeak outerRight inner.square
  let pasted := pastePullbacks outer.square (swapPullback inner.square)
  have pastedWeak : Weak pasted.left := (weak_two_of_three inner.square.right outer.square.left).1 innerWeak outerWeak
  let exactSquare : Pullback (D := category) p f := factors ▸ pasted
  have exactWeak : Weak exactSquare.left := paste_weak_relabel factors pasted pastedWeak
  exact Pullback.rightWeak_of_comparison (first := swapPullback exactSquare) (next := square) exactWeak

end SyntacticCwF.HoTTComprehension.Judgmental
