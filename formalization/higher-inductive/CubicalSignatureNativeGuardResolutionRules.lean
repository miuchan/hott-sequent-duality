import CubicalSignatureNativeGuardResolutionSites
import CubicalSignatureNativeResolutionLocalization
import CubicalSignatureNativeMixedPrefixes

namespace NatCubical.Glue.Sections.SignatureNativeGuardResolutionRules

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism external indices totals projection)
open SignatureNativePrefixRuleCompilation (guardShape guardInclusion compile pathEvaluation)
open SignatureNativeGuardResolutionExtension (full argument fullParameter guarded restrictArgument evaluateGuard evaluate_over nameGuard name_evaluate)
open SignatureNativeResolutionLocalization (Roof)
open SignatureNativeGuardedCellModels (Rule)
open SignatureNativeGuardedPrefixPaths (Evaluation)
open SignatureNativeMixedPrefixes (Prefix)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)

universe u x y

noncomputable section

variable {B K : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {S : Shape P} (parameter : Morphism S (external P K)) (face : CofibrantParameterFace Cofibrations.original K)
  (localRead : Roof (guardShape S parameter face) (totals P)) (index : Morphism S (indices P))

/-- The compiled boundary reads only the original guarded roof, via the
actual guarded evaluation of the extended input. -/
def boundary : Morphism (guarded parameter face localRead.resolution) (totals P) :=
  (evaluateGuard parameter face localRead.resolution).thenMap localRead.read

theorem boundary_reads : (nameGuard parameter face localRead.resolution).thenMap (boundary parameter face localRead) = localRead.read :=
  congrArg (fun move => move.thenMap localRead.read) (name_evaluate parameter face localRead.resolution)

abbrev indexOn := (argument parameter face localRead.resolution).thenMap index

variable (typed : localRead.read.thenMap (projection P) =
  (localRead.resolution.toArgument.thenMap (guardInclusion S parameter face)).thenMap index)

include typed in
theorem boundary_over : (boundary parameter face localRead).thenMap (projection P) =
    (guardInclusion (full parameter face localRead.resolution) (fullParameter parameter face localRead.resolution) face).thenMap
      (indexOn parameter face localRead index) :=
  (congrArg (evaluateGuard parameter face localRead.resolution).thenMap typed).trans
    (congrArg (fun move => (move.thenMap (guardInclusion S parameter face)).thenMap index)
      (evaluate_over parameter face localRead.resolution))

/-- Compile and install a native rule on the full resolved input even
when the original checked value is given only on its guard as a roof. -/
def rule : Rule carrier :=
  compile (full parameter face localRead.resolution) (fullParameter parameter face localRead.resolution) face
    (indexOn parameter face localRead index) (boundary parameter face localRead)
    (fun X => congrArg (fun map => map.map X) (boundary_over parameter face localRead index typed))

def motion {X Y : C.Obj} (f : C.Hom X Y) : Evaluation (rule parameter face localRead index typed) (P f) :=
  pathEvaluation (full parameter face localRead.resolution) (fullParameter parameter face localRead.resolution) face f
    (indexOn parameter face localRead index) (boundary parameter face localRead)
    (fun X => congrArg (fun map => map.map X) (boundary_over parameter face localRead index typed))

section Install

variable (old : Prefix B) {A : Shape old.paths} (param : Morphism A (external old.paths K))
  (guard : CofibrantParameterFace Cofibrations.original K)
  (boundaryRoof : Roof (guardShape A param guard) (totals old.paths)) (result : Morphism A (indices old.paths))
  (resultAt : boundaryRoof.read.thenMap (projection old.paths) =
    (boundaryRoof.resolution.toArgument.thenMap (guardInclusion A param guard)).thenMap result)

def install : Prefix B := old.guard (rule param guard boundaryRoof result resultAt)
  (motion param guard boundaryRoof result resultAt)

end Install

end
end NatCubical.Glue.Sections.SignatureNativeGuardResolutionRules
