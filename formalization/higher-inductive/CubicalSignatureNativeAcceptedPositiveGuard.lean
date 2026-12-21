import CubicalSignatureNativeAcceptedExpressionGuards
import CubicalSignatureNativeWrittenApplicationCharts
import CubicalSignatureNativeWrittenApplicationCubicalActions

namespace NatCubical.Glue.Sections.SignatureNativeAcceptedPositiveGuard

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureSurface (MemberAt)
open SignatureLexicalTypeClosure (Value)
open SignatureKaposiKovacsDeclarativeApplications (PositiveCut)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativePrefixTermExpressions (Member Substitution)
open SignatureNativePrefixDisplayPresentation (native)
open SignatureNativePrefixCheckedEndpointBoundaries (Target ValueRead CutChart)
open SignatureNativePrefixResolutionDescent (Guard)
open SignatureNativeCompiledAttachmentTower (rawSeed)
open SignatureNativeWrittenBinderCharts (SiteChart positiveChart nativeCarrierChart)
open SignatureNativeWrittenApplicationCharts (nativeRead positiveApply)
open SignatureNativeWrittenApplicationCubicalActions (positive_respects)
open SignatureNativeWrittenBinderCubicalActions (positiveAction)
open SignatureNativeRawValueReads (Realization)
open SignatureNativeIndexedGeneratedTower (GeneratedRule)
open SignatureNativeRecursiveAlgebraMapSpaces (ArityAction variableAction)
open SignatureNativeGuardRelativeAlgebraMaps (GuardedAction)
open SignatureNativeRawCubicalBoundaryActions (Respects Stable respects_composite)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {function argument domain bodySource : RawTerm} {fn outcome : Value scope.total}
  (read : CodeRead host site domain) (operand : Member host site argument)
  {chosen : MemberAt read.code.name} (selected : host.atMember read.code operand.lexical = some chosen)
  (atIndex : ∀ X, operand.index.map X = read.index.map X)
  (functionRead : RawTerm.elaborate host scope function = some fn)

private abbrev active := native P.paths
private abbrev bodySite := site.positiveBinder read.code read.index read.agrees
private abbrev sub := Substitution.positive read operand selected atIndex

include functionRead in
/-- Recover the actual positive cut from the unannotated checker
    outcome. Uniqueness of the source reads keeps the original operands. -/
theorem checkedCut (accepted : RawTerm.elaborate host scope (.positiveApply function argument) = some outcome) :
    PositiveCut host.identity fn operand.lexical outcome := by
  obtain ⟨originalFunction, originalArgument, gotFunction, gotArgument, cut⟩ :=
    (RawTerm.positive_apply_iff host scope function argument outcome).mp accepted
  have sameFunction := Option.some.inj (gotFunction.symm.trans functionRead)
  have sameArgument := Option.some.inj (gotArgument.symm.trans operand.checked)
  exact sameArgument ▸ sameFunction ▸ (PositiveCut.exact.mpr cut)

variable (body : ValueRead (active (P := P)).motions host (bodySite read) bodySource)
  (accepted : RawTerm.elaborate host scope (.positiveApply function argument) = some outcome)
  (cutChart : CutChart (sub read operand selected atIndex) body outcome)

include accepted in
/-- The exact checked application read, with its original opened body
    and original result index. -/
def value : ValueRead (active (P := P)).motions host site (.positiveApply function argument) :=
  SignatureNativePrefixCheckedEndpointBoundaries.positive read operand selected atIndex body functionRead
    (checkedCut operand functionRead accepted) cutChart

variable (X : P.models.Obj) (arity : SiteChart site read.index (rawSeed (entry := (active (P := P)).endpoint) X))
  (rawOperand : Realization X (nativeRead operand) arity.comparison.cells.forward)
  (rawBody : Realization X body
    (positiveChart read arity (nativeCarrierChart (P := P.paths) (X := X))).comparison.cells.forward)

/-- Interpret the accepted positive application by composing the
    recursively read body with the actual typed operand cut. -/
def interpreted : Realization X (value read operand selected atIndex functionRead body accepted cutChart)
    arity.comparison.cells.forward :=
  positiveApply X read arity operand selected atIndex rawOperand body functionRead (checkedCut operand functionRead accepted)
    cutChart rawBody

variable (input : ArityAction arity.arity)
  (operandRespects : Respects rawOperand.expression input variableAction)
  (bodyRespects : Respects rawBody.expression (positiveAction (nativeCarrierChart (P := P.paths) (X := X)) read arity input) variableAction)

include operandRespects bodyRespects in
/-- The actual positive cut and the checked opened body compose on
    whole carrier cubes as well as at the original lexical value. -/
theorem interpreted_respects : Respects
    (interpreted read operand selected atIndex functionRead body accepted cutChart X arity rawOperand rawBody).expression input variableAction :=
  respects_composite (positive_respects X read arity input operand selected atIndex rawOperand operandRespects) bodyRespects

section Compile

variable {declared : RawTerm}
  (target : Target (active (P := P)).endpoint host site declared)
  (result : target.index = read.index)
  (valueIndex : (value read operand selected atIndex functionRead body accepted cutChart).index = target.index)
  (admitted : host.identity.converts (value read operand selected atIndex functionRead body accepted cutChart).code target.code.name)
  (guards : List (Guard scope.base))

private abbrev reached := value read operand selected atIndex functionRead body accepted cutChart

abbrev compiled := SignatureNativeAcceptedExpressionGuards.compiled target
  (reached read operand selected atIndex functionRead body accepted cutChart) valueIndex admitted guards

private def retargeted : SiteChart site target.index (rawSeed (entry := (active (P := P)).endpoint) X) where
  arity := arity.arity
  generated := arity.generated
  parameter := arity.parameter
  comparison := ⟨arity.comparison.cells, arity.comparison.result.trans (congrArg (fun map => map.map X) result.symm)⟩
  profile := arity.profile

/-- Compile the original application spelling at every original face,
    deriving the guarded recursive rule from the actual check result. -/
def generated : GeneratedRule
    (compiled read operand selected atIndex functionRead body accepted cutChart target valueIndex admitted guards).native X :=
  SignatureNativeAcceptedExpressionGuards.generated target (reached read operand selected atIndex functionRead body accepted cutChart)
    valueIndex admitted guards X (retargeted read X arity target result)
    (interpreted read operand selected atIndex functionRead body accepted cutChart X arity rawOperand rawBody)

def action (stable : Stable arity.parameter input) :
    GuardedAction (generated read operand selected atIndex functionRead body accepted cutChart X arity rawOperand rawBody
      target result valueIndex admitted guards).theory :=
  SignatureNativeAcceptedExpressionGuards.action target (reached read operand selected atIndex functionRead body accepted cutChart)
    valueIndex admitted guards X (retargeted read X arity target result)
    (interpreted read operand selected atIndex functionRead body accepted cutChart X arity rawOperand rawBody) input stable
    (interpreted_respects read operand selected atIndex functionRead body accepted cutChart X arity rawOperand rawBody input
      operandRespects bodyRespects)

end Compile
end
end NatCubical.Glue.Sections.SignatureNativeAcceptedPositiveGuard
