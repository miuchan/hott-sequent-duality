import CubicalSignatureNativeCheckedTorusJointReplacement
import CubicalSignatureNativeCheckedTorusWedge

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusJointMarked

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusPrefix (installed)
open SignatureNativeCheckedTorusFifthStrict.Native (checked diagram)
open SignatureNativeCheckedTorusLoops (display familyArrow)
open SignatureNativeCheckedTorusFifthModels (checkedReader actualChart chosen_family)
open SignatureNativeCheckedTorusFifthCoherentTransport (nativeBoundary family_exact)
open SignatureNativePrefixCodeLineEndpointPaths (readSame)
open SignatureNativeJointMappingPathFactorization (matchLeft)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators
  (UniformFillers)

universe u

noncomputable section

section Relabel

variable {A B : Context.{u}} {F F' : Fibrant.{u+1,u} A} {G G' : Fibrant.{u+1,u} B}
  (source : F = F') (target : G = G') {base : Map A B}
  (map : FamilyMap F'.family.projection G'.family.projection base)

private def relabel : FamilyMap F.family.projection G.family.projection base where
  value := ((readSame source.symm).thenMap map.value).thenMap (readSame target)
  over point := by cases source; cases target; exact map.over point

private def relabelUniform (uniform : UniformFillers (over := matchLeft map) Cofibrations.original) :
    UniformFillers (over := matchLeft (relabel source target map)) Cofibrations.original := by
  cases source
  cases target
  exact uniform

end Relabel

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host) {X Y : (installed site host converts).models.Obj}
  (f : (installed site host converts).models.Hom X Y)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader

private theorem comparison (Z : (installed site host converts).models.Obj) :
    Russell.decodeFibrant (checked site host converts Z).reader.domain.name = (display site host converts Z).family :=
  family_exact (nativeBoundary site host converts Z) (checkedReader site host converts)
    (actualChart site host converts Z) (chosen_family site host converts Z)

set_option maxHeartbeats 650000 in
/-- Read the inherited mark of the original native arrow as uniform
    lifts on its exact lexical checked matching map. -/
def nativeUniform (marked : (installed site host converts).Marked f) :
    UniformFillers (over := matchLeft ((diagram site host converts).family f)) Cofibrations.original :=
  relabelUniform (comparison site host converts X) (comparison site host converts Y) (familyArrow site host converts f).value
    (Classical.choice ((SignatureNativeCheckedTorusWedge.mark_agrees site host converts f).mpr marked).2)

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusJointMarked
