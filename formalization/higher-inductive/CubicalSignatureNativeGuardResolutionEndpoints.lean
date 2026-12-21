import CubicalSignatureNativeGuardResolutionSites
import CubicalSignatureNativeResolutionLocalization
import CubicalSignatureNativePrefixGuardedEndpointExpressions

namespace NatCubical.Glue.Sections.SignatureNativeGuardResolutionEndpoints

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism external)
open SignatureNativePrefixRuleCompilation (guardShape guardInclusion)
open SignatureNativeGuardResolutionExtension (full argument fullParameter guarded evaluateGuard evaluate_over nameGuard name_evaluate)
open SignatureNativeResolutionLocalization (Roof)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions total projection)
open SignatureNativePrefixGuardedEndpoints (Rule TerminalFibres adjoin)
open SignatureNativePrefixEndpointPathNames (Naming)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativeMixedPrefixes (Prefix)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)

universe u x y

noncomputable section

variable {B K : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {S D : Shape P} {entry : Endpoint D} {motion : Motions entry}
  (parameter : Morphism S (external P K)) (face : CofibrantParameterFace Cofibrations.original K)
  (localRead : Roof (guardShape S parameter face) (total entry motion)) (index : Morphism S D)

abbrev boundary := (evaluateGuard parameter face localRead.resolution).thenMap localRead.read

variable (typed : localRead.read.thenMap (projection entry motion) =
  (localRead.resolution.toArgument.thenMap (guardInclusion S parameter face)).thenMap index)

/-- A checked guard-local roof is a boundary in its actual dependent
result family. Its full native input is the extended resolution. -/
def rule : Rule entry motion where
  profile := K
  input := full parameter face localRead.resolution
  parameter := fullParameter parameter face localRead.resolution
  face := face
  result := (argument parameter face localRead.resolution).thenMap index
  boundary := boundary parameter face localRead
  describes := (congrArg (evaluateGuard parameter face localRead.resolution).thenMap typed).trans
    (congrArg (fun values => (values.thenMap (guardInclusion S parameter face)).thenMap index)
      (evaluate_over parameter face localRead.resolution))

/-- The original local boundary is recovered through the strict inverse
of guarded evaluation, including its result type and all model motions. -/
theorem boundary_reads :
    (nameGuard parameter face localRead.resolution).thenMap (rule parameter face localRead index typed).boundary = localRead.read :=
  congrArg (fun values => values.thenMap localRead.read) (name_evaluate parameter face localRead.resolution)

section Install

variable (old : Prefix B) {A L : Shape old.paths} {resultFamily : Endpoint L} {trajectory : Motions resultFamily}
  (profile : Morphism A (external old.paths K)) (guard : CofibrantParameterFace Cofibrations.original K)
  (localBoundary : Roof (guardShape A profile guard) (total resultFamily trajectory)) (resultIndex : Morphism A L)
  (resultAt : localBoundary.read.thenMap (projection resultFamily trajectory) =
    (localBoundary.resolution.toArgument.thenMap (guardInclusion A profile guard)).thenMap resultIndex)
  (naming : Naming resultFamily trajectory) (fibres : TerminalFibres
    (rule profile guard localBoundary resultIndex resultAt) old.terminal.obj)
  (base : old.Supported L) (support : EndpointSupport old resultFamily)

def install : Prefix B := adjoin (rule profile guard localBoundary resultIndex resultAt) naming fibres base support

end Install

end
end NatCubical.Glue.Sections.SignatureNativeGuardResolutionEndpoints
