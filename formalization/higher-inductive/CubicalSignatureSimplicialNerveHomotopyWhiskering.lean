import CubicalSignatureSimplicialRealization
import CubicalSignatureLocalizationTransformations

namespace NatCubical.Glue.Sections.SignatureSimplicialNerveHomotopyWhiskering

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor Transformation)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedCarrierReflection.LocalizedEquivalence (precomp postcomp)

universe u

variable {D E B : SortCategory.{u,u}} {F G : Functor D E}
  (change : Transformation F G) (view : Functor E B)

private abbrev atSide (first next : Functor D E) (side : Bool) (x : D.Obj) :=
  if side then next.obj x else first.obj x

private def edge {x y : D.Obj} (f : D.Hom x y) {first next : Bool} (step : Nerve.TimeArrow first next) :
    E.Hom (atSide F G first x) (atSide F G next y) :=
  match step with
  | .stay false => F.map f
  | .stay true => G.map f
  | .cross => E.thenDo (F.map f) (change.component y)

private theorem sideMap (s : Bool) (x : D.Obj) :
    atSide (F.comp view) (G.comp view) s x = view.obj (atSide F G s x) := by
  cases s <;> rfl

private theorem edgeMap {x y : D.Obj} (f : D.Hom x y) {first next : Bool}
    (step : Nerve.TimeArrow first next) :
    HEq (edge (postcomp change view) f step) (view.map (edge change f step)) := by
  cases step with
  | stay => cases first <;> rfl
  | cross => exact heq_of_eq (view.map_comp (F.map f) (change.component y)).symm

/-- Postcompose the entire nerve homotopy by a functor. This preserves
    every original timed edge, including the actual cross component. -/
theorem post_value {n : Nat} (x : Nerve.Simplex D n) (time : Nerve.OrdinalMap n 1) :
    (Nerve.transformationHomotopy (postcomp change view)).value x time =
      Nerve.map view ((Nerve.transformationHomotopy change).value x time) := by
  apply Functor.ext_pointwise
  · intro i
    exact sideMap view _ (x.obj i)
  · intro i j f
    exact edgeMap change view (x.map f) _

/-- Precompose the nerve homotopy by a functor using the original
    restriction of the component at each source vertex. -/
theorem pre_value {J : SortCategory.{u,u}} (before : Functor J D)
    {n : Nat} (x : Nerve.Simplex J n) (time : Nerve.OrdinalMap n 1) :
    (Nerve.transformationHomotopy (precomp before change)).value x time =
      (Nerve.transformationHomotopy change).value (Nerve.map before x) time := rfl

/-- Equal typed endpoints and components give exactly the same
    whole nerve homotopy. -/
theorem congr_value {F' G' : Functor D E} (next : Transformation F' G')
    (source : F = F') (target : G = G') (reads : ∀ x, HEq (change.component x) (next.component x))
    {n : Nat} (x : Nerve.Simplex D n) (time : Nerve.OrdinalMap n 1) :
    (Nerve.transformationHomotopy change).value x time = (Nerve.transformationHomotopy next).value x time := by
  cases source
  cases target
  cases change
  cases next
  congr
  funext point
  exact eq_of_heq (reads point)

end NatCubical.Glue.Sections.SignatureSimplicialNerveHomotopyWhiskering
