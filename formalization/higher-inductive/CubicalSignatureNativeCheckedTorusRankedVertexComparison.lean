import CubicalSignatureNativeCheckedTorusPreservingVertexRoofs

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusRankedVertexComparison

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusPreservingCategory (preserving)
open SignatureNativeCheckedTorusPreservingVertexRoofs (postVertex pullVertex vertexUnit)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open GuardedCarrierReflection
open RoofNerves

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusRecordedGlobal.global
set_option allowUnsafeReducibility true in
attribute [local irreducible] SignatureNativeCheckedTorusPrefix.installed
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private abbrev S := preserving site host converts

variable (Y : (S site host converts).Obj) {rank : Nat} (vertex : CubeSub rank 0) (X : (S site host converts).Obj)

private abbrev toOrdinary := SignatureNativeCheckedTorusRankedRoofComparison.replacement site host converts rank X Y
private abbrev toRanked := SignatureNativeCheckedTorusRankedRoofComparison.includeOrdinary site host converts rank X Y

/-- A parametrized preserving roof goes to an ordinary roof with the
    original vertex as target, by strict replacement and evaluation. -/
abbrev rankedToVertex := (toOrdinary site host converts Y (rank := rank) X).comp (postVertex site host converts Y vertex X)

/-- Pull an ordinary roof back to the cotensor target and retain its
    full right leg among the rank-parametrized roofs. -/
abbrev vertexToRanked := (pullVertex site host converts Y vertex X).comp (toRanked site host converts Y (rank := rank) X)

/-- This comparison and ranked evaluation share the same source
    functor, the inclusion of the actual relative replacement. -/
abbrev rankedVertexComparison :=
  LocalizedEquivalence.precomp (toOrdinary site host converts Y (rank := rank) X)
    (LocalizedEquivalence.postcomp (vertexUnit site host converts Y vertex X) (toRanked site host converts Y (rank := rank) X))

/-- This comparison and the endpoint counit share the same source
    functor, the postcomposition of the chosen vertex pullback. -/
abbrev ordinaryVertexComparison :=
  LocalizedEquivalence.precomp (pullVertex site host converts Y vertex X)
    (LocalizedEquivalence.postcomp (SignatureNativeCheckedTorusRankedRoofComparison.constants site host converts rank X Y)
      (postVertex site host converts Y vertex X))

abbrev rankedVertexHomotopy := Nerve.transformationHomotopy (rankedVertexComparison site host converts Y vertex X)

abbrev ordinaryVertexHomotopy := Nerve.transformationHomotopy (ordinaryVertexComparison site host converts Y vertex X)


end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusRankedVertexComparison
