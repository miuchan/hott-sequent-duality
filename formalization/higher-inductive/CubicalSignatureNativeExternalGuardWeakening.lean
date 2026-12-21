import CubicalSignatureNativeWrittenApplicationCharts

namespace NatCubical.Glue.Sections.SignatureNativeExternalGuardWeakening

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (ScopeWeakening)
open SignatureLexicalChartReindex (eraseCore_weaken_member)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Morphism indices)
open SignatureNativePrefixExternalBindings (oldInput)
open SignatureNativePrefixTermExpressions (Member Substitution)
open SignatureNativePrefixDisplayPresentation (native)
open SignatureNativeCompiledAttachmentTower (rawSeed)
open SignatureNativeWrittenBinderCharts (SiteChart externalChart externalChart_old readProfile fixedDomain)
open SignatureNativeWrittenApplicationCharts (nativeRead)
open SignatureNativeRawValueReads (Realization)
open SignatureNativeRawBoundaryExpressions (compatibleLeft thenMap)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  (external : Fibrant.{u+1,u} scope.base)

/-- The actual external binder retains the earlier lexical scope and
    its corresponding original argument projection. -/
def earlier : Substitution (site.externalBinder external) site where
  arity := oldInput site.parameter external
  lexical := (external.reindex scope.parameters).family.projection
  chart := site.external_chart_old external

variable {slot : Nat} (oldMember : Member host site (.variable slot))

/-- An external binder retains an original member at its original
    variable slot. Only its external context is weakened. -/
def member : Member host (site.externalBinder external) (.variable slot) :=
  Member.shiftVariable (earlier (site := site) external) slot oldMember (ScopeWeakening.external scope external) rfl

theorem member_code : (member external oldMember).code = (earlier (site := site) external).lexical.thenMap oldMember.code :=
  (Classical.choose_spec (Classical.choose_spec
    (eraseCore_weaken_member (earlier (site := site) external).lexical oldMember.erased))).2.code_exact

theorem member_index : (member external oldMember).index = (earlier (site := site) external).arity.thenMap oldMember.index := rfl

variable (X : P.models.Obj) {result : Morphism site.input (indices P.paths)}
  (oldChart : SiteChart site result (rawSeed (entry := (native P.paths).endpoint) X))
  (original : Realization X (nativeRead oldMember) oldChart.comparison.cells.forward)

/-- The raw weakening of an original member follows the left projection
    of the actual checked external opening. -/
def raw : Realization X (nativeRead (member external oldMember)) (externalChart oldChart external).comparison.cells.forward where
  expression := thenMap (compatibleLeft (readProfile oldChart.parameter)
    (fixedDomain external.family.projection)) original.expression
  agrees := (congrArg (fun map => map.thenMap (original.expression.value (rawSeed (entry := (native P.paths).endpoint) X)).val)
    (externalChart_old oldChart external)).trans
    (congrArg ((earlier (site := site) external).arity.map X).thenMap original.agrees)

end
end NatCubical.Glue.Sections.SignatureNativeExternalGuardWeakening
