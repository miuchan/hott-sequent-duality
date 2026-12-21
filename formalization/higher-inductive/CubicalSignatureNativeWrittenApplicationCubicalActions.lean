import CubicalSignatureNativeWrittenApplicationCharts
import CubicalSignatureNativeWrittenBinderCubicalActions

namespace NatCubical.Glue.Sections.SignatureNativeWrittenApplicationCubicalActions

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Scope Host RawTerm)
open SignatureExternalProducts (Argument)
open SignatureSurface (MemberAt)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (indices)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativePrefixTermExpressions (Member)
open SignatureNativePrefixRecursiveCellTower (Endofunctor)
open SignatureNativePrefixRecursiveFixedGuards (Parameter)
open SignatureNativePrefixDisplayPresentation (native)
open SignatureNativeWrittenBinderCharts (SiteChart nativeCarrierChart)
open SignatureNativeWrittenApplicationCharts (externalCut nativeRead fresh positive)
open SignatureNativeWrittenBinderCubicalActions (positiveAction)
open SignatureNativeRawCubicalArityActions (externalAction)
open SignatureNativeRecursiveAlgebraMapSpaces (ArityAction variableAction)
open SignatureNativeRawCubicalBoundaryActions (Respects Stable)
open SignatureNativeRawValueReads (Realization seed)

universe u

noncomputable section

variable {A K : Context.{u}} {F : Endofunctor A} (parameter : Parameter F K)
  (input : ArityAction F) (stable : Stable parameter input)

/-- The actual external cut uses the checked argument at the original
    profile. Its result and slot therefore commute with every carrier cube. -/
theorem external_respects {domain : Fibrant.{u+1,u} K} (argument : Argument domain) :
    Respects (externalCut parameter argument) input (externalAction input parameter stable domain.family.projection) := by
  intro X Y d cube e point clock
  exact Subtype.ext (Prod.ext rfl (Prod.ext
    (congrArg (fun map => map.apply (point, clock)) (input.apply.apply cube).property)
    (congrArg argument.term.name.apply (stable cube point clock))))

variable {B : Context.{u}} {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope} {host : Host.{u}}
  {domain argument : RawTerm} (X : P.models.Obj) (read : CodeRead host site domain)
  (chart : SiteChart site read.index (seed (entry := (native P.paths).endpoint) X)) (action : ArityAction chart.arity)

/-- The original lexical variable uses the cubical projection of the
    whole raw pair. -/
theorem fresh_respects : Respects (fresh X read chart).expression
    (positiveAction (nativeCarrierChart (P := P.paths) (X := X)) read chart action) variableAction := by
  intro T U d cube e point clock
  rfl

variable (member : Member host site argument) {chosen : MemberAt read.code.name}
  (selected : host.atMember read.code member.lexical = some chosen)
  (atIndex : ∀ Y, member.index.map Y = read.index.map Y)
  (rawArgument : Realization X (nativeRead member) chart.comparison.cells.forward)
  (argumentRespects : Respects rawArgument.expression action variableAction)

include argumentRespects in
/-- The cubical check of the actual positive cut follows from the
    recursive argument check. Both projections are read on the same cube. -/
theorem positive_respects : Respects (positive X read chart member selected atIndex rawArgument).expression action
    (positiveAction (nativeCarrierChart (P := P.paths) (X := X)) read chart action) := by
  intro T U d cube e point clock
  exact Subtype.ext (Prod.ext rfl (argumentRespects cube point clock))

end
end NatCubical.Glue.Sections.SignatureNativeWrittenApplicationCubicalActions
