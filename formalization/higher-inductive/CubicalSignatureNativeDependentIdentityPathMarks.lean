import CubicalSignatureNativeDependentPathSquareMarks
import CubicalSignatureNativePrefixIdentityPathAction

namespace NatCubical.Glue.Sections.SignatureNativeDependentIdentityPathMarks

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativeDependentSorts (Model Arrow Marked category)
open SignatureNativePrefixIdentityPathAction (path native)
open SignatureNativeDependentPathSquareMarks (map_marked)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)

universe u

noncomputable section

/-- The previously checked strict identity-path action as a functor on
    actual native dependent models. -/
def paths (B : Context.{u}) : Functor (category B) (category B) where
  obj X := (path (Prefix.native B) X).apex
  map := (native B).move
  map_id := (native B).identity
  map_comp := (native B).compose

theorem move_marked {B : Context.{u}} {X Y : Model B} (f : Arrow X Y) (marked : Marked f) :
    Marked ((native B).move f) := map_marked f f _ marked marked

theorem paths_marked {B : Context.{u}} {X Y : Model B} (f : Arrow X Y) (marked : Marked f) :
    Marked ((paths B).map f) := move_marked f marked

end
end NatCubical.Glue.Sections.SignatureNativeDependentIdentityPathMarks
