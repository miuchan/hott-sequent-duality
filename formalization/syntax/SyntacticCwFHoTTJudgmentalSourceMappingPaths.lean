import SyntacticCwFHoTTJudgmentalMappingPaths

namespace SyntacticCwF.HoTTComprehension.Judgmental

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers (Pullback)

variable {X Y : TelescopeContext}

private abbrev terminal (X : TelescopeContext) : Arrow X emptyContext := classOf (forgetAll X)

private noncomputable abbrev product (X Y : TelescopeContext) : DisplayedPullback (terminal X) (terminal Y) :=
  (terminalDisplay (terminal Y)).pullback (terminal X)

private theorem terminal_agrees {R X Y : TelescopeContext} (a : Arrow R X) (b : Arrow R Y) :
    comp a (terminal X) = comp b (terminal Y) :=
  (forget_unique _).trans (forget_unique _).symm

private theorem pullback_ext {T X Y : TelescopeContext} {f : Arrow X T} {g : Arrow Y T}
    (pb : Pullback (D := category) f g) {R : TelescopeContext} {a b : Arrow R pb.apex}
    (first : comp a pb.left = comp b pb.left) (next : comp a pb.right = comp b pb.right) :
    a = b := by
  have agrees : comp (comp b pb.left) f = comp (comp b pb.right) g :=
    (category.assoc _ _ _).trans ((congrArg (comp b) pb.square).trans (category.assoc _ _ _).symm)
  exact (pb.unique _ _ agrees a first next).trans (pb.unique _ _ agrees b rfl rfl).symm

private noncomputable def productRightDisplay (X Y : TelescopeContext) :
    PresentedDisplay (product X Y).square.right := by
  let flipped := product Y X
  let compared := comparePullbacks (swapPullback (product X Y).square) flipped.square
  have reads : comp compared.forward flipped.square.left = (product X Y).square.right := compared.readsLeft
  exact reads ▸ flipped.display.precomposeIso compared.inverse

/-- The right leg is the actual extension of `f` to the two endpoint
    products. Its pullback property holds for every quotient substitution. -/
private noncomputable def productSourcePullback (f : Arrow X Y) :
    Pullback (D := category) f (actualEndpointLimit Y).square.first := by
  let p := (product X Y).square
  let e := (actualEndpointLimit Y).square
  let along := e.pair (comp p.left f) p.right
  let named {T : TelescopeContext} (a : Arrow T X) (b : Arrow T e.total) :=
    p.lift a (comp b e.second) (terminal_agrees a (comp b e.second))
  have namesLeft {T : TelescopeContext} (a : Arrow T X) (b : Arrow T e.total) :
      comp (named a b) p.left = a := p.lift_left _ _ _
  have namesRight {T : TelescopeContext} (a : Arrow T X) (b : Arrow T e.total) :
      comp (named a b) p.right = comp b e.second := p.lift_right _ _ _
  have readsFirst : comp along e.first = comp p.left f := e.pair_first _ _
  have readsSecond : comp along e.second = p.right := e.pair_second _ _
  refine
    { apex := p.apex
      left := p.left
      right := along
      square := readsFirst.symm
      lift := fun a b _ => named a b
      lift_left := fun a b _ => namesLeft a b
      lift_right := ?_
      unique := ?_ }
  · intro T a b agrees
    apply e.ext
    · calc
        _ = comp (named a b) (comp along e.first) := category.assoc _ _ _
        _ = comp (named a b) (comp p.left f) := congrArg (comp (named a b)) readsFirst
        _ = comp (comp (named a b) p.left) f := (category.assoc (named a b) p.left f).symm
        _ = comp a f := congrArg (fun v => comp v f) (namesLeft a b)
        _ = _ := agrees
    · exact (category.assoc _ _ _).trans ((congrArg (comp (named a b)) readsSecond).trans (namesRight a b))
  · intro T a b agrees g atLeft atRight
    apply pullback_ext p
    · exact atLeft.trans (namesLeft a b).symm
    · calc
        _ = comp g (comp along e.second) := congrArg (comp g) readsSecond.symm
        _ = comp (comp g along) e.second := (category.assoc _ _ _).symm
        _ = comp b e.second := congrArg (fun v => comp v e.second) atRight
        _ = _ := (namesRight a b).symm

/-- A mapping path with the chosen pullback of the original source
    projection, preserving both original path coordinates. -/
structure SourceMappingPath (f : Arrow X Y) where
  square : Pullback (D := category) f (contextualPath Y).source
  sourceDisplay : PresentedDisplay square.left
  targetDisplay : PresentedDisplay (comp square.right (contextualPath Y).target)

/-- Paste the actual joint endpoint pullback with the first projection
    square, so the same object is also a source-oriented pullback. -/
noncomputable def sourceMappingPath (f : Arrow X Y) : SourceMappingPath f := by
  let p := productSourcePullback f
  let j := (jointDisplay Y).pullback p.right
  let pasted := pastePullbacks p j.square
  have sourceRead : comp (joint Y) (actualEndpointLimit Y).square.first =
      (contextualPath Y).source := joint_first Y (actualEndpointLimit Y)
  have outputRead : comp j.square.right (contextualPath Y).target =
      comp j.square.left (product X Y).square.right := by
    calc
      _ = comp j.square.right (comp (joint Y) (actualEndpointLimit Y).square.second) :=
        congrArg (comp j.square.right) (joint_second Y (actualEndpointLimit Y)).symm
      _ = comp (comp j.square.right (joint Y)) (actualEndpointLimit Y).square.second :=
        (category.assoc j.square.right (joint Y) (actualEndpointLimit Y).square.second).symm
      _ = comp (comp j.square.left p.right) (actualEndpointLimit Y).square.second :=
        congrArg (fun a => comp a (actualEndpointLimit Y).square.second) j.square.square.symm
      _ = comp j.square.left (comp p.right (actualEndpointLimit Y).square.second) :=
        category.assoc j.square.left p.right (actualEndpointLimit Y).square.second
      _ = _ := congrArg (comp j.square.left) ((actualEndpointLimit Y).square.pair_second _ _)
  have overLeft : PresentedDisplay pasted.left := j.display.compose (product X Y).display
  have overRight : PresentedDisplay (comp pasted.right (contextualPath Y).target) :=
    outputRead.symm ▸ (j.display.compose (productRightDisplay X Y))
  let reconcile (source : Arrow (contextualPath Y).total Y)
      (same : comp (joint Y) (actualEndpointLimit Y).square.first = source) :
      Σ square : Pullback (D := category) f source,
        PresentedDisplay square.left × PresentedDisplay (comp square.right (contextualPath Y).target) := by
    subst source
    exact ⟨pasted, overLeft, overRight⟩
  let selected := reconcile (contextualPath Y).source sourceRead
  exact ⟨selected.1, selected.2.1, selected.2.2⟩

namespace SourceMappingPath

variable {f : Arrow X Y} (selected : SourceMappingPath f)

/-- The comparison with the reindexed written source display keeps
    the original path leg and the projection back to the domain. -/
noncomputable def compareReindexed :
    PullbackComparison selected.square (chosenDisplayedPullback f (Judgmental.sourceDisplay Y)).square :=
  comparePullbacks selected.square _

private theorem graph_agrees :
    comp (category.id X) f = comp (comp f (contextualPath Y).refl) (contextualPath Y).source :=
  (category.id_then f).trans (((category.assoc _ _ _).trans
    ((congrArg (comp f) (contextualPath Y).refl_source).trans (category.then_id f))).symm)

/-- The graph inserts the reflexivity path at the actual image of `f`. -/
def incoming : Arrow X selected.square.apex :=
  selected.square.lift (category.id X) (comp f (contextualPath Y).refl) graph_agrees

theorem incoming_source : comp selected.incoming selected.square.left = category.id X :=
  selected.square.lift_left _ _ _

theorem incoming_path : comp selected.incoming selected.square.right = comp f (contextualPath Y).refl :=
  selected.square.lift_right _ _ _

theorem incoming_target : comp selected.incoming
    (comp selected.square.right (contextualPath Y).target) = f :=
  (category.assoc _ _ _).symm.trans ((congrArg (fun a => comp a (contextualPath Y).target) selected.incoming_path).trans
    ((category.assoc _ _ _).trans ((congrArg (comp f) (contextualPath Y).refl_target).trans (category.then_id f))))

/-- The strict factorization with original source and target readbacks. -/
def factor : MappingPath f :=
  ⟨selected.square.apex, selected.incoming, comp selected.square.right (contextualPath Y).target,
    selected.targetDisplay, selected.incoming_target, selected.square.left, selected.incoming_source⟩

end SourceMappingPath
end SyntacticCwF.HoTTComprehension.Judgmental
