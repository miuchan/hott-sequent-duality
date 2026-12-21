import CubicalSignatureNativeUniverseCotensorRefinementBridge
import CubicalSignatureNativeUniverseCotensorContraction
import CubicalSignatureNativeUniverseRelativeCotensor

namespace NatCubical.Glue.Sections.SignatureNativeUniverseCotensorLocalization

open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Model)
open SignatureNativeUniverseEnrichedRoofs (MarkedCotensor constantLocalizedInverse)
open SignatureNativeUniverseRelativeCotensor (literalCotensor preservesMarking)
open SignatureNativeUniverseCotensorContraction
  (atOrigin constantArrow_atOrigin deformation deformation_lower deformation_upper)

universe u

noncomputable section

variable {B : Context.{u}}

/-- The concrete relative cotensor is available at every exterior rank. -/
theorem literalUniform (B : Context.{u}) (rank : Nat) : MarkedCotensor (literalCotensor B rank) :=
  fun arrow marked => preservesMarking arrow rank marked

/-- The constant map into the small cotensor has the origin evaluation as its
    inverse in the ordinary localized category of components. -/
def constantInverse (target : Model B) (rank : Nat) :=
  constantLocalizedInverse (literalCotensor B rank) target (atOrigin target rank)
    (constantArrow_atOrigin target rank) (deformation target rank)
    (deformation_lower target rank) (deformation_upper target rank)

end
end NatCubical.Glue.Sections.SignatureNativeUniverseCotensorLocalization
