import CubicalSignatureNativeCheckedLoopCompletionCone
import CubicalSignatureNativeCheckedLoopNoStrictFree
import CubicalSignatureNativeCheckedTwoPointsFree

namespace NatCubical.Glue.Sections.SignatureNativeInhabitedLoopInitiality

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativeCheckedTwoPointsFree (inhabitedSite)
open SignatureNativePrefixPointedUniverseFree (pointProfile)
open SignatureNativeCheckedPointedLoop (AdmitsPoint)
open SignatureNativeCheckedLoopCompletionCone (ModelCategory candidate localizedInitial)
open SignatureNativeCheckedLoopHomotopy (Localized)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeCodeLineInitiality (emptyFamily)
open SignatureNativeDependentSortInitiality (emptyOver emptyInitial)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedDerivedInitiality (Initial)

universe u

noncomputable section

private abbrev base : Context.{u} := pointProfile.{u}
private abbrev old := Prefix.native base
private abbrev seed : old.models.Obj := emptyOver (emptyFamily base)

private theorem small (X : old.models.Obj) : Small.{u} (inhabitedSite.input.space X) :=
  fun _ => ⟨⟨PUnit.{u+1}, fun _ => PUnit.unit, by rintro ⟨⟩; exact ⟨PUnit.unit, rfl⟩⟩⟩

variable (host : Host.{u}) (accepted : AdmitsPoint inhabitedSite host)

/-- The actual written universe, point and loop have a model whose
    argument arity contains the original point already at the old empty model. -/
def model := candidate inhabitedSite host accepted small (X₀ := seed)

def originalArgument : (inhabitedSite.input.space seed).At 0 := PUnit.unit

def initial : Initial (D := Localized inhabitedSite host accepted) (model host accepted) :=
  localizedInitial inhabitedSite host accepted small (emptyInitial base)

theorem no_strict_initial : ¬ Nonempty (Initial (D := ModelCategory inhabitedSite host accepted) (model host accepted)) := by
  rintro ⟨strict⟩
  exact SignatureNativeCheckedLoopNoStrictFree.no_initial_over_initial inhabitedSite host accepted
    (model host accepted) originalArgument (emptyInitial base) strict

end
end NatCubical.Glue.Sections.SignatureNativeInhabitedLoopInitiality
