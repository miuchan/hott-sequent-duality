import SyntacticCwFHoTTJudgmentalWeakRoofReplacement

namespace SyntacticCwF.HoTTComprehension.Judgmental.WeakRoofReplacement

open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers (Cocycle)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor Transformation)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves

variable {X Y : TelescopeContext}

private noncomputable def reclassify {first next : Cocycle (D := category) RoofDenominator X Y}
    (move : (weakRoofs X Y).Hom ((includeAcyclic X Y).obj first) ((includeAcyclic X Y).obj next)) :
    (strictRoofCategory X Y).Hom first next :=
  ⟨move.value, move.left, move.right⟩

private theorem reflObject (roof : FunctionalRoof X Y) :
    (includeAcyclic X Y).obj ((includeFunctionalAcyclic X Y).obj roof) = (includeFunctional X Y).obj roof := rfl

private noncomputable def comparisonAt (roof : Cocycle (D := category) RoofDenominator X Y)
    (new : FunctionalRoof X Y) (move : (weakRoofs X Y).Hom ((includeAcyclic X Y).obj roof) ((includeFunctional X Y).obj new)) :
    (strictRoofCategory X Y).Hom roof ((includeFunctionalAcyclic X Y).obj new) :=
  reclassify ((reflObject new).symm ▸ move)

noncomputable def acyclicUnit (X Y : TelescopeContext) :
    Transformation (Nerve.identity (strictRoofCategory X Y))
      (((includeAcyclic X Y).comp (replace X Y)).comp (includeFunctionalAcyclic X Y)) where
  component roof :=
    comparisonAt roof ((replace X Y).obj ((includeAcyclic X Y).obj roof))
      ((weakUnit X Y).component ((includeAcyclic X Y).obj roof))
  natural {first next} move := by
    apply Cocycle.Refinement.ext (D := category) RoofDenominator
    change comp move.value (replacementPath ((includeAcyclic X Y).obj next)).incoming =
      comp (replacementPath ((includeAcyclic X Y).obj first)).incoming
        (moveValue ((includeAcyclic X Y).map move))
    exact graph_natural ((includeAcyclic X Y).map move)

noncomputable def acyclicHomotopy (X Y : TelescopeContext) := Nerve.transformationHomotopy (acyclicUnit X Y)


/-- The replacement functor all the way to the original acyclic
    display roofs, with no new choice after choosing the joint factor. -/
noncomputable def replaceAcyclic (X Y : TelescopeContext) :
    Functor (weakRoofs X Y) (strictRoofCategory X Y) :=
  (replace X Y).comp (includeFunctionalAcyclic X Y)

private theorem includeFunctional_reclassifies (X Y : TelescopeContext) :
    (includeFunctionalAcyclic X Y).comp (includeAcyclic X Y) = includeFunctional X Y :=
  Functor.ext_pointwise (fun roof => reflObject roof) (fun _ => HEq.rfl)

/-- The original inclusion of acyclic roofs and the actual
    replacement on arbitrary weak denominators are inverse up to a
    simplicial homotopy in each direction. -/
noncomputable def weak_to_replacedAcyclic (X Y : TelescopeContext) :
    Nerve.SimplicialHomotopy (Nerve.identity (weakRoofs X Y))
      ((replaceAcyclic X Y).comp (includeAcyclic X Y)) := by
  have read : (replaceAcyclic X Y).comp (includeAcyclic X Y) = (replace X Y).comp (includeFunctional X Y) :=
    congrArg (Functor.comp (replace X Y)) (includeFunctional_reclassifies X Y)
  exact read.symm ▸ weakHomotopy X Y

noncomputable def acyclic_to_replacedAcyclic (X Y : TelescopeContext) :
    Nerve.SimplicialHomotopy (Nerve.identity (strictRoofCategory X Y))
      ((includeAcyclic X Y).comp (replaceAcyclic X Y)) :=
  acyclicHomotopy X Y

end SyntacticCwF.HoTTComprehension.Judgmental.WeakRoofReplacement
