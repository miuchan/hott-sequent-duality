import CubicalSignatureNativeGuardResolutionExtension
import CubicalSignatureNativePrefixLexicalSites

namespace NatCubical.Glue.Sections.SignatureNativeGuardResolutionSites

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Scope)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism external)
open SignatureNativePrefixRuleCompilation (guardShape guardInclusion)
open SignatureNativePrefixSharedResolutions (Resolution)
open SignatureNativeGuardTableAnchor (anchor slot)
open SignatureNativeGuardResolutionExtension (full argument fullParameter projectTable coordinate nameGuard guarded)
open SignatureNativePrefixExactExpressions (Generated)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixShapePullbacks (AtPullback compatibility_pullback)
open SignatureNativePrefixGuardPullbacks (guard_preserves)
open SignatureNativePrefixTablePullbacks (tabulate_preserves)
open SignatureNativeGuardedCellFilling (inclusion)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Pullback)
open RoofLocalization (Functor)

universe u x y

noncomputable section

variable {B K : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {S : Shape P} (parameter : Morphism S (external P K)) (face : CofibrantParameterFace Cofibrations.original K)
  (localResolution : Resolution (guardShape S parameter face))

/-- Use the existing generated table and compatibility rules to retain
the original native arity support certificate after guard extension. -/
def generated (source : Generated P S) (localInput : Generated P localResolution.arity) :
    Generated P (full parameter face localResolution) :=
  .compatible (anchor parameter face) (projectTable parameter face localResolution) source
    (.table (inclusion face) (coordinate parameter face localResolution) localInput)
    (.table (inclusion face) (slot parameter face) (.guard parameter face source))

variable {X Y Z : C.Obj} {left : C.Hom X Z} {right : C.Hom Y Z} (cone : Pullback left right)

/-- The literal extension preserves any selected model pullback
preserved by the original input and the local filling arity. -/
def preserves (source : AtPullback S cone) (localInput : AtPullback localResolution.arity cone) :
    AtPullback (full parameter face localResolution) cone :=
  compatibility_pullback cone (anchor parameter face) (projectTable parameter face localResolution) source
    (tabulate_preserves (inclusion face) (coordinate parameter face localResolution) cone localInput)
    (tabulate_preserves (inclusion face) (slot parameter face) cone (guard_preserves S parameter face cone source))

section Lexical

variable {scope : Scope.{u}} (site : Site P scope) (guard : CofibrantParameterFace Cofibrations.original scope.base)
  (localRead : Resolution (guardShape site.input site.parameter guard)) (supported : Generated P localRead.arity)

/-- Resolve the original lexical site without changing its written scope.
The chart at every model forgets only the additional guarded choices. -/
def atSite : Site P scope where
  input := full site.parameter guard localRead
  generated := generated site.parameter guard localRead site.generated supported
  parameter := fullParameter site.parameter guard localRead
  chart X := ((argument site.parameter guard localRead).map X).thenMap (site.chart X)
  over X := congrArg ((argument site.parameter guard localRead).map X).thenMap (site.over X)

theorem atSite_chart (X : C.Obj) : (atSite site guard localRead supported).chart X =
    ((argument site.parameter guard localRead).map X).thenMap (site.chart X) := rfl

theorem atSite_guard_chart (X : C.Obj) :
    (((nameGuard site.parameter guard localRead).map X).thenMap
      ((guardInclusion (atSite site guard localRead supported).input (atSite site guard localRead supported).parameter guard).map X)).thenMap
      ((atSite site guard localRead supported).chart X) =
    (((localRead.toArgument.map X).thenMap ((guardInclusion site.input site.parameter guard).map X))).thenMap (site.chart X) := rfl

end Lexical

end
end NatCubical.Glue.Sections.SignatureNativeGuardResolutionSites
