import CubicalSignatureNativeRawCubicalArityActions

namespace NatCubical.Glue.Sections.SignatureNativeWrittenBinderCubicalActions

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawType RawTerm)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Morphism indices projection)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativeMixedRecipeCompiler (Opening)
open SignatureNativePrefixRecursiveCellTower (Object)
open SignatureNativePrefixRawArityMonos (variableArity)
open SignatureNativeSliceShapeCharts (SliceShapeChart)
open SignatureNativeWrittenBinderCharts (SiteChart AlignedOpening externalChart positiveChart resultComparison)
open SignatureNativeRecursiveAlgebraMapSpaces (ArityAction variableAction)
open SignatureNativeRawCubicalBoundaryActions (Stable)
open SignatureNativeRawCubicalArityActions (compatibleAction result_respects externalAction external_stable)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {model : P.models.Obj}
  {seed : Object ((indices P.paths).space model)} {scope : Scope.{u}} {site : Site P.paths scope}
  (active : SliceShapeChart (projection P.paths) seed (variableArity ((indices P.paths).space model)))
  {written : RawTerm} (read : CodeRead host site written) (prior : SiteChart site read.index seed)
  (input : ArityAction prior.arity) (stable : Stable prior.parameter input)

def positiveAction : ArityAction (positiveChart read prior active).arity :=
  compatibleAction (resultComparison prior.arity) (resultComparison (variableArity _)) input variableAction
    (result_respects input) (result_respects variableAction)

include stable in
/-- An ordinary positive opening keeps the original external profile
    while acting on the entire newly bound recursive member. -/
theorem positive_stable : Stable (positiveChart read prior active).parameter (positiveAction active read prior input) := by
  intro X Y d cube e point clock
  exact stable cube point.val.1 clock

/-- Run the cubical action on the very same checked opening used for
    the result arity chart. Cubical stability of the closed profile
    is inherited at every written binder in the opening. -/
def compile :
    {scope : Scope.{u}} → {written : RawType} → {formed : TypeForm scope.total} →
    {recipe : Recipe host scope written formed} → {site : Site P.paths scope} →
    {lastScope : Scope.{u}} → {terminal : RawType} → {lastForm : TypeForm lastScope.total} →
    {last : Recipe host lastScope terminal lastForm} → {reached : Site P.paths lastScope} →
    {opening : Opening host P recipe site last reached} →
    {start : Morphism site.input (indices P.paths)} → {finish : Morphism reached.input (indices P.paths)} →
    (alignment : AlignedOpening host P opening start finish) → (chart : SiteChart site start seed) →
    (action : ArityAction chart.arity) → Stable chart.parameter action →
    {result : ArityAction (alignment.compile active chart).result.arity // Stable (alignment.compile active chart).result.parameter result}
  | _, _, _, _, _, _, _, _, _, _, _, _, _, .done _ _ _, _, action, stable => ⟨action, stable⟩
  | _, _, _, _, _, _, _, _, _, _, _, _, _, .external (domain := domain) _ _ _ _ child, chart, action, stable =>
      compile child (externalChart chart domain) (externalAction action chart.parameter stable domain.family.projection)
        (external_stable action chart.parameter stable domain.family.projection)
  | _, _, _, _, _, _, _, _, _, _, _, _, _, .positive read _ child, chart, action, stable =>
      compile child (positiveChart read chart active) (positiveAction active read chart action)
        (positive_stable active read chart action stable)

end
end NatCubical.Glue.Sections.SignatureNativeWrittenBinderCubicalActions
