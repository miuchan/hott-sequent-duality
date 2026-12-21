import CubicalSignatureNativeDependentSortPullbacks
import CubicalSignatureNativeCodeLineInitiality

namespace NatCubical.Glue.Sections.SignatureNativeDependentSortInitiality

open SignatureIdentityCompiler (Context)
open SignatureNativeDependentSorts (Model Arrow Marked category)
open SignatureNativeDependentSortPullbacks (hypercovers)
open SignatureNativeCodeLineInitiality (emptyFamily emptyArrow emptyArrow_unique)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedDerivedInitiality
  (Initial nerveContraction)

universe u

noncomputable section

variable {B : Context.{u}}

/-- Over any specified old index, the empty new dependent sort is an actual small model. -/
def emptyOver (index : SignatureNativeUniverseRoofs.Model B) : Model B where
  index := index
  total := emptyFamily B
  projection := emptyArrow index
  kan := {
    compose box _ := box.cap.2.elim
    atUpper box _ := box.cap.2.elim
    natural box _ _ := box.cap.2.elim
    full box _ _ := box.cap.2.elim }

def emptyExtension {index : SignatureNativeUniverseRoofs.Model B} (target : Model B)
    (move : SignatureNativeUniverseRoofs.Arrow index target.index) : Arrow (emptyOver index) target :=
  ⟨move, emptyArrow target.total, FamilyMap.equal_of_value_eq fun point => point.2.elim⟩

theorem emptyExtension_unique {index : SignatureNativeUniverseRoofs.Model B} (target : Model B)
    (other : Arrow (emptyOver index) target) : other = emptyExtension target other.index :=
  Arrow.ext rfl (emptyArrow_unique target.total other.total)

def emptyInitial (B : Context.{u}) : Initial (D := category B) (emptyOver (emptyFamily B)) where
  arrow target := emptyExtension target (emptyArrow target.index)
  unique target other := Arrow.ext (emptyArrow_unique target.index other.index) (emptyArrow_unique target.total other.total)

/-- The actual marked roof nerve out of the two-sort empty model contracts in every degree. -/
def initialRoofContraction (target : Model B) :=
  nerveContraction (emptyInitial B) Marked ((hypercovers B).identities (emptyOver (emptyFamily B))) target

end
end NatCubical.Glue.Sections.SignatureNativeDependentSortInitiality
