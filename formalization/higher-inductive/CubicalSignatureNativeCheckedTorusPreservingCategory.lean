import CubicalSignatureNativePullbackDescent
import CubicalSignatureNativeCheckedTorusRecordedPreserves

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusPreservingCategory

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusRecordedArrows.Native (recorded RecordedMarked)
open SignatureNativeCheckedTorusRecordedPreserves (Preserves preserves_id preserves_comp)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
attribute [local irreducible] SignatureNativeCheckedTorusRecordedGlobal.global
set_option allowUnsafeReducibility true in
attribute [local irreducible] SignatureNativeCheckedTorusPrefix.installed
set_option backward.isDefEq.respectTransparency false

/-- Keep every selected fifth object and restrict the arrows to those
    preserving the chosen ambient Kan operations on their displays. -/
abbrev preserving :=
  @SignatureNativePullbackDescent.restricted (recorded site host converts)
    (@Preserves K P scope site host (@converts)) (@preserves_id K P scope site host (@converts))
    (@preserves_comp K P scope site host (@converts))

abbrev marked {A B : (preserving site host converts).Obj} (f : (preserving site host converts).Hom A B) :=
  RecordedMarked site host converts f.val

abbrev forget :=
  @SignatureNativePullbackDescent.forget (recorded site host converts)
    (@Preserves K P scope site host (@converts)) (@preserves_id K P scope site host (@converts))
    (@preserves_comp K P scope site host (@converts))

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusPreservingCategory
