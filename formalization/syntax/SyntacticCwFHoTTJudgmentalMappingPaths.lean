import SyntacticCwFHoTTJudgmentalDisplays

namespace SyntacticCwF.HoTTComprehension.Judgmental

open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers (Pullback)

variable {X Y : TelescopeContext}

private def terminal (X : TelescopeContext) : Arrow X emptyContext := classOf (forgetAll X)

private theorem agreesTerminal {Z : TelescopeContext} (a : Arrow Z X) (b : Arrow Z Y) :
    comp a (terminal X) = comp b (terminal Y) :=
  (forget_unique _).trans (forget_unique _).symm

/-- The product built from the terminal display, with a presentation
    of each projection as a dependent display. -/
private noncomputable def contextProduct (X Y : TelescopeContext) : DisplayedPullback (terminal X) (terminal Y) :=
  (terminalDisplay (terminal Y)).pullback (terminal X)

private noncomputable def contextProduct_right (X Y : TelescopeContext) : PresentedDisplay (contextProduct X Y).square.right := by
  let source := contextProduct X Y
  let flipped := contextProduct Y X
  let comparison := comparePullbacks (swapPullback source.square) flipped.square
  have showRight : comp comparison.forward flipped.square.left = source.square.right := comparison.readsLeft
  exact showRight ▸ flipped.display.precomposeIso comparison.inverse

/-- The mapping path of a substitution, with the endpoint projection
    displayed and the incoming arrow a strict section of the projection
    back to the domain. -/
structure MappingPath (f : Arrow X Y) where
  total : TelescopeContext
  incoming : Arrow X total
  endpoint : Arrow total Y
  display : PresentedDisplay endpoint
  factors : comp incoming endpoint = f
  domain : Arrow total X
  retracts : comp incoming domain = category.id X

/-- Pull back the joint endpoint display along the map that pairs the
    image of the domain with a freely varying new endpoint. -/
noncomputable def mappingPath (f : Arrow X Y) : MappingPath f := by
  let product := (contextProduct X Y).square
  let dy := (actualEndpointLimit Y).square
  let edge := dy.pair (comp product.left f) product.right
  let selected := (jointDisplay Y).pullback edge
  let graph := product.lift (category.id X) f (agreesTerminal (category.id X) f)
  have graphLeft := product.lift_left (category.id X) f (agreesTerminal (category.id X) f)
  have graphRight := product.lift_right (category.id X) f (agreesTerminal (category.id X) f)
  let diagonal := comp f (contextualPath Y).refl
  have names : comp graph edge = comp diagonal (joint Y) := by
    apply dy.ext
    · calc
      _ = comp graph (comp edge dy.first) := category.assoc _ _ _
      _ = comp graph (comp product.left f) := congrArg (comp graph) (dy.pair_first _ _)
      _ = f := (category.assoc _ _ _).symm.trans ((congrArg (fun arrow => comp arrow f) graphLeft).trans (category.id_then f))
      _ = comp diagonal (contextualPath Y).source :=
        ((category.assoc _ _ _).trans ((congrArg (comp f) (contextualPath Y).refl_source).trans (category.then_id f))).symm
      _ = comp (comp diagonal (joint Y)) dy.first :=
        ((category.assoc _ _ _).trans (congrArg (comp diagonal) (joint_first Y (actualEndpointLimit Y)))).symm
    · calc
      _ = comp graph (comp edge dy.second) := category.assoc _ _ _
      _ = f := (congrArg (comp graph) (dy.pair_second _ _)).trans graphRight
      _ = comp diagonal (contextualPath Y).target :=
        ((category.assoc _ _ _).trans ((congrArg (comp f) (contextualPath Y).refl_target).trans (category.then_id f))).symm
      _ = comp (comp diagonal (joint Y)) dy.second :=
        ((category.assoc _ _ _).trans (congrArg (comp diagonal) (joint_second Y (actualEndpointLimit Y)))).symm
  let incoming := selected.square.lift graph diagonal names
  let projection := comp selected.square.left product.right
  have ontoProduct := selected.square.lift_left graph diagonal names
  exact ⟨selected.square.apex, incoming, projection, selected.display.compose (contextProduct_right X Y),
    (category.assoc _ _ _).symm.trans ((congrArg (fun arrow => comp arrow product.right) ontoProduct).trans graphRight),
    comp selected.square.left product.left,
    (category.assoc _ _ _).symm.trans ((congrArg (fun arrow => comp arrow product.left) ontoProduct).trans graphLeft)⟩

end SyntacticCwF.HoTTComprehension.Judgmental
