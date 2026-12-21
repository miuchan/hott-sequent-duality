import SyntacticCwFHoTTJudgmentalWeakRoofReplacement
import CubicalSignatureCocycleNerveInitiality
import CubicalSignatureMarkedComma

namespace SyntacticCwF.HoTTComprehension.Judgmental.WeakRoofReplacement

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Functor Transformation)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedCarrierReflection
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves
open NatCubical.Glue.Sections.SignatureCocycleNerveInitiality (Contraction constant)

variable {X Y : TelescopeContext} (seed : WeakRoof X Y)

namespace FunctionalComma

noncomputable abbrev comma : SortCategory :=
  MarkedComma.category (includeFunctional X Y) seed

private noncomputable def overComparison (X Y : TelescopeContext) :
    Transformation (includeFunctional X Y)
      (((includeFunctional X Y).comp (replace X Y)).comp (includeFunctional X Y)) where
  component roof := (weakUnit X Y).component roof.val
  natural move := (weakUnit X Y).natural move

/-- Concurrent replacement of each functional object of the actual
    strict under-comma, with its original route retained. -/
noncomputable def middle : Functor (comma seed) (comma seed) :=
  MarkedComma.replace (includeFunctional X Y) seed ((includeFunctional X Y).comp (replace X Y)) (overComparison X Y)

noncomputable def centre : (comma seed).Obj :=
  ⟨(replace X Y).obj seed, (weakUnit X Y).component seed⟩

/-- A strict refinement pushes the old functional arrow into its
    replaced arrow by the original chosen graph refinement. -/
noncomputable def fromOriginal : Transformation (Nerve.identity (comma seed)) (middle seed) where
  component point := ⟨(functionalUnit X Y).component point.model, rfl⟩
  natural move := Subtype.ext ((functionalUnit X Y).natural move.val)

/-- The chosen replacement of the seed reaches every simultaneously
    replaced comma object by the actual replacement of its route. -/
noncomputable def fromCentre :
    Transformation (constant (comma seed) (comma seed) (centre seed)) (middle seed) where
  component point := ⟨(replace X Y).map point.route, ((weakUnit X Y).natural point.route).symm⟩
  natural {first next} move := by
    apply Subtype.ext
    have unitRead : (functionalRoofs X Y).thenDo ((functionalRoofs X Y).id (centre seed).model)
        ((replace X Y).map next.route) = (replace X Y).map next.route :=
      (functionalRoofs X Y).id_then _
    exact unitRead.trans ((congrArg (replace X Y).map move.property.symm).trans
      ((replace X Y).map_comp first.route move.val))

/-- The precise under-comma required for the inclusion of functional
    correspondences has an actual all-degree nerve contraction. -/
noncomputable def contraction : Contraction (comma seed) :=
  ⟨centre seed, .trans (.step (Nerve.transformationHomotopy (fromOriginal seed)))
    (.reverse (.step (Nerve.transformationHomotopy (fromCentre seed))))⟩

end FunctionalComma
end SyntacticCwF.HoTTComprehension.Judgmental.WeakRoofReplacement
