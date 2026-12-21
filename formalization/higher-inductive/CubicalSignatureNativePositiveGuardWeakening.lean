import CubicalSignatureNativeWrittenApplicationCharts

namespace NatCubical.Glue.Sections.SignatureNativePositiveGuardWeakening

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (ScopeWeakening)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativePrefixTermExpressions (Member Substitution)
open SignatureNativePrefixDisplayPresentation (native)
open SignatureNativeCompiledAttachmentTower (rawSeed)
open SignatureNativeWrittenBinderCharts (SiteChart positiveSite positiveResult positiveChart nativeCarrierChart positiveChart_old resultComparison)
open SignatureNativeWrittenApplicationCharts (nativeRead)
open SignatureNativeRawValueReads (Realization)
open SignatureLexicalChartReindex (eraseCore_weaken_member)
open SignatureNativeRawBoundaryExpressions (compatibleLeft thenMap)
open SignatureNativePrefixRawArityMonos (variableArity)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {source : RawTerm} (domain : CodeRead host site source)

/-- The actual positive binder retains the earlier lexical scope and
    the corresponding earlier native argument projection. -/
def earlier : Substitution (positiveSite domain) site where
  arity := site.selectedOld domain.index
  lexical := (Russell.decodeFibrant domain.code.name).family.projection
  chart := site.positive_chart_old domain.code domain.index domain.agrees

variable {slot : Nat} (oldCode : CodeRead host site (.variable slot))

private abbrev checkedCode := (ScopeWeakening.decoded scope domain.code).variable_code oldCode.checked

/-- Recheck an original code variable at its literal shifted written
    slot, keeping its existing index under the positive projection. -/
def code : CodeRead host (positiveSite domain) (.variable (slot+1)) where
  code := Classical.choose (checkedCode domain oldCode)
  checked := (Classical.choose_spec (checkedCode domain oldCode)).1
  index := (earlier domain).arity.thenMap oldCode.index
  agrees X :=
    (congrArg ((positiveSite domain).chart X).thenMap (Classical.choose_spec (checkedCode domain oldCode)).2).trans
      ((congrArg (fun map => map.thenMap oldCode.code.name) ((earlier domain).chart X)).trans
        (congrArg ((earlier domain).arity.map X).thenMap (oldCode.agrees X)))

theorem code_name : (code domain oldCode).code.name = (earlier domain).lexical.thenMap oldCode.code.name :=
  (Classical.choose_spec (checkedCode domain oldCode)).2

variable (oldMember : Member host site (.variable slot))

/-- The original retained member is read at its actual shifted slot,
    rather than recomputed from the newly introduced member. -/
def member : Member host (positiveSite domain) (.variable (slot+1)) :=
  Member.shiftVariable (earlier domain) slot oldMember (ScopeWeakening.decoded scope domain.code) rfl

theorem member_code : (member domain oldMember).code = (earlier domain).lexical.thenMap oldMember.code :=
  (Classical.choose_spec (Classical.choose_spec
    (eraseCore_weaken_member (earlier domain).lexical oldMember.erased))).2.code_exact

theorem member_index : (member domain oldMember).index = (earlier domain).arity.thenMap oldMember.index := rfl

variable (X : P.models.Obj) (oldChart : SiteChart site domain.index (rawSeed (entry := (native P.paths).endpoint) X))
  (original : Realization X (nativeRead oldMember) oldChart.comparison.cells.forward)

abbrev chart := positiveChart domain oldChart (nativeCarrierChart (P := P.paths) (X := X))

/-- The raw opening retains the old interpreted term by its checked
    left projection, with the entire original parameter and result. -/
def raw : Realization X (nativeRead (member domain oldMember)) (chart domain X oldChart).comparison.cells.forward where
  expression := thenMap (compatibleLeft (resultComparison oldChart.arity) (resultComparison (variableArity _))) original.expression
  agrees := (congrArg (fun map => map.thenMap (original.expression.value (rawSeed (entry := (native P.paths).endpoint) X)).val)
    (positiveChart_old domain oldChart (nativeCarrierChart (P := P.paths) (X := X)))).trans
    (congrArg ((earlier domain).arity.map X).thenMap original.agrees)

end
end NatCubical.Glue.Sections.SignatureNativePositiveGuardWeakening
