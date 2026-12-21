import CubicalSignatureNativeCheckedTorusPhysicalReadUpper
import CubicalSignatureNativeCheckedTorusPhysicalFullAssembly

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusRoofNormalization

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusPrefix (installed)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRoofSetup (setup)
open SignatureNativeCheckedTorusRoofMotion (Setup)
open SignatureNativeCheckedTorusPhysicalRead (motionOnPath chosen upper_apex)
open SignatureNativeCheckedTorusPhysicalFullAssembly (PhysicalReader)
open SignatureNativeRelativeKanSmallness (Small)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
set_option maxHeartbeats 1200000

/-- Read every actual geometric roof by the checker-selected physical
    normalization of its two original legs. -/
def reader : PhysicalReader site host converts := fun {X Y} R smallR smallY =>
  ⟨@motionOnPath K P scope site host converts X Y R smallR smallY,
    @chosen K P scope site host converts X Y R smallR smallY,
    @upper_apex K P scope site host converts X Y R smallR smallY⟩

/-- Every localized geometric arrow between selected fifth models
    is the image of a localized arrow of the original native model category. -/
abbrev full (small : ∀ model : P.models.Obj, Small.{u} (site.input.space model)) :=
  @SignatureNativeCheckedTorusPhysicalFullAssembly.full K P scope site host converts small
    (@reader K P scope site host converts)

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusRoofNormalization
