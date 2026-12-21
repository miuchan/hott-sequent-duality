import SyntacticCwFHoTTJudgmentalSourceMappingPaths
import SyntacticCwFHoTTJudgmentalLocalization

namespace SyntacticCwF.HoTTComprehension.Judgmental

open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers (Pullback)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Inverse)

variable {X Y : TelescopeContext}

namespace SourceMappingPath

variable {f : Arrow X Y} (selected : SourceMappingPath f)

local infixr:70 " ≫ " => comp

private theorem along_path_source {R : TelescopeContext} {a : Arrow R Y} {b : Arrow R selected.square.apex}
    (fits : a ≫ (contextualPath Y).refl = b ≫ selected.square.right) :
    (b ≫ selected.square.left) ≫ f = a := by
  calc
    _ = b ≫ selected.square.left ≫ f := category.assoc b selected.square.left f
    _ = b ≫ selected.square.right ≫ (contextualPath Y).source := congrArg (comp b) selected.square.square
    _ = (b ≫ selected.square.right) ≫ (contextualPath Y).source :=
      (category.assoc b selected.square.right (contextualPath Y).source).symm
    _ = (a ≫ (contextualPath Y).refl) ≫ (contextualPath Y).source :=
      congrArg (fun u => u ≫ (contextualPath Y).source) fits.symm
    _ = a ≫ (contextualPath Y).refl ≫ (contextualPath Y).source :=
      category.assoc a (contextualPath Y).refl (contextualPath Y).source
    _ = a ≫ category.id Y := congrArg (comp a) (contextualPath Y).refl_source
    _ = a := category.then_id a

/-- The graph is exactly the pullback of the original reflexivity
    substitution along the original path leg. -/
def incomingSquare : Pullback (D := category) (contextualPath Y).refl selected.square.right where
  apex := X
  left := f
  right := selected.incoming
  square := selected.incoming_path.symm
  lift _ b _ := b ≫ selected.square.left
  lift_left _ _ fits := selected.along_path_source fits
  lift_right a b fits := by
    let given := b ≫ selected.square.left
    let found := given ≫ selected.incoming
    have foundSource : found ≫ selected.square.left = given :=
      (category.assoc given selected.incoming selected.square.left).trans
        ((congrArg (comp given) selected.incoming_source).trans (category.then_id given))
    have foundPath : found ≫ selected.square.right = b ≫ selected.square.right := by
      calc
        _ = given ≫ selected.incoming ≫ selected.square.right :=
          category.assoc given selected.incoming selected.square.right
        _ = given ≫ f ≫ (contextualPath Y).refl := congrArg (comp given) selected.incoming_path
        _ = (given ≫ f) ≫ (contextualPath Y).refl := (category.assoc given f (contextualPath Y).refl).symm
        _ = a ≫ (contextualPath Y).refl :=
          congrArg (fun u => u ≫ (contextualPath Y).refl) (selected.along_path_source fits)
        _ = _ := fits
    have same : (b ≫ selected.square.left) ≫ f =
        (b ≫ selected.square.right) ≫ (contextualPath Y).source :=
      (category.assoc b selected.square.left f).trans
        ((congrArg (comp b) selected.square.square).trans
          (category.assoc b selected.square.right (contextualPath Y).source).symm)
    exact (selected.square.unique _ _ same found foundSource foundPath).trans
      (selected.square.unique _ _ same b rfl rfl).symm
  unique _ _ _ candidate _ readsRight := by
    calc
      _ = candidate ≫ category.id X := (category.then_id candidate).symm
      _ = candidate ≫ selected.incoming ≫ selected.square.left :=
        congrArg (comp candidate) selected.incoming_source.symm
      _ = (candidate ≫ selected.incoming) ≫ selected.square.left :=
        (category.assoc candidate selected.incoming selected.square.left).symm
      _ = _ := congrArg (fun u => u ≫ selected.square.left) readsRight

/-- When the original substitution is presented by a finite display,
    the original whole-path leg of its mapping path is also displayed. -/
noncomputable def pathDisplay (display : PresentedDisplay f) : PresentedDisplay selected.square.right := by
  let pulled := display.pullback (contextualPath Y).source
  let comparison := comparePullbacks (swapPullback selected.square) pulled.square
  have reads : comparison.forward ≫ pulled.square.left = selected.square.right := comparison.readsLeft
  exact reads ▸ pulled.display.precomposeIso comparison.inverse

private theorem lifts_precomposeIso {A B C : TelescopeContext} {i : Arrow B C} {v : Arrow A B}
    (inverse : Inverse (E := category) v) (lifts : LiftsWrittenDisplays i) : LiftsWrittenDisplays (v ≫ i) := by
  intro G R upper lower fits
  have input : i ≫ lower = (inverse.inv ≫ upper) ≫ classOf (project R) := by
    calc
      _ = category.id B ≫ (i ≫ lower) := (category.id_then (i ≫ lower)).symm
      _ = (inverse.inv ≫ v) ≫ (i ≫ lower) := congrArg (fun t => t ≫ i ≫ lower) inverse.inv_forward.symm
      _ = inverse.inv ≫ v ≫ (i ≫ lower) := category.assoc inverse.inv v (i ≫ lower)
      _ = inverse.inv ≫ (v ≫ i) ≫ lower := congrArg (comp inverse.inv) (category.assoc v i lower).symm
      _ = inverse.inv ≫ upper ≫ classOf (project R) := congrArg (comp inverse.inv) fits
      _ = _ := (category.assoc inverse.inv upper (classOf (project R))).symm
  obtain ⟨whole, left, right⟩ := lifts R (inverse.inv ≫ upper) lower input
  refine ⟨whole, ?_, right⟩
  calc
    _ = v ≫ i ≫ whole := category.assoc v i whole
    _ = v ≫ inverse.inv ≫ upper := congrArg (comp v) left
    _ = (v ≫ inverse.inv) ≫ upper := (category.assoc v inverse.inv upper).symm
    _ = category.id A ≫ upper := congrArg (fun t => t ≫ upper) inverse.forward_inv
    _ = upper := category.id_then upper

/-- The graph of the original reflexivity substitution is anodyne
    whenever its original path leg is displayed. -/
theorem incoming_lifts_of_pathDisplay (display : PresentedDisplay selected.square.right) :
    LiftsWrittenDisplays selected.incoming := by
  let pulled := chosenDisplayedPullback (contextualPath Y).refl display
  let actual := selected.incomingSquare
  let comparison := comparePullbacks actual pulled.square
  have reads : comparison.forward ≫ pulled.square.right = selected.incoming := comparison.readsRight
  have lifting : LiftsWrittenDisplays pulled.square.right :=
    chosenDisplayedPullback_lifts display (reflexivity_liftsWritten (contextInduction Y).eliminate)
  have moved : LiftsWrittenDisplays (comparison.forward ≫ pulled.square.right) :=
    lifts_precomposeIso comparison.inverse (fun {G} => @lifting G)
  intro G R
  exact reads ▸ @moved G R

theorem incoming_lifts (display : PresentedDisplay f) : LiftsWrittenDisplays selected.incoming :=
  selected.incoming_lifts_of_pathDisplay (selected.pathDisplay display)

theorem incoming_weak (display : PresentedDisplay f) : Weak selected.incoming :=
  weak_of_lifts _ (selected.incoming_lifts display)

end SourceMappingPath
end SyntacticCwF.HoTTComprehension.Judgmental
