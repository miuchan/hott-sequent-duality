import CubicalSignatureNativeRawRoofInitiality
import CubicalSignatureNativeCheckedTwoPointsFree
import CubicalSignatureKaposiKovacsDisplayedDeclarativeTelescope

namespace NatCubical.Glue.Sections.SignatureNativeTwoPointRoofContinuation

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope checkSignature)
open SignatureKaposiKovacsDisplayedDeclarativeTelescope (checkSignature_append)
open SignatureNativePrefixPointedUniverseFree (pointProfile)
open SignatureNativeCheckedTwoPointsFree (inhabitedSite finish written checks inhabitedInitial freeAt)
open SignatureNativeRawTapeCompiler (Resolver)
open SignatureNativeRawLocalizedTelescopeInitiality (universes)
open SignatureNativeRawRoofInitiality (Model universeCoverage ofCompilation)

universe u

noncomputable section

variable (host : Host.{u}) (resolver : Resolver (pointProfile.{u} : Context.{u}) host)
  (state : resolver.State (finish inhabitedSite host))

/-- The two actual written points inhabit the earlier initial display.
    The ordinary universe suffix has all-degree initial roof nerves in
    the exact model category returned by the compiler. -/
def run (length : Nat) : Model (universes resolver (finish inhabitedSite host) state length).result.finalPrefix :=
  ofCompilation resolver (universes resolver (finish inhabitedSite host) state length).result
    (universeCoverage resolver (finish inhabitedSite host) state length) (Model.ofInitial (inhabitedInitial host))

theorem checks_source (length : Nat) :
    checkSignature host (Scope.empty (pointProfile.{u} : Context.{u}))
      (written ++ List.replicate length .typeUniverse) =
        some (universes resolver (finish inhabitedSite host) state length).result.finalScope := by
  rw [checkSignature_append, checks inhabitedSite host, Option.bind_some]
  exact (universes resolver (finish inhabitedSite host) state length).result.tape.checks

theorem retains_points :
    (run host resolver state 1).object.old = (Model.ofInitial (inhabitedInitial host)).object := rfl

end
end NatCubical.Glue.Sections.SignatureNativeTwoPointRoofContinuation
