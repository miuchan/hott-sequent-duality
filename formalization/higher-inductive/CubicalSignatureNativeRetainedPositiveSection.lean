import CubicalSignatureNativeAcceptedPositiveGuard
import CubicalSignatureNativeRootSections

namespace NatCubical.Glue.Sections.SignatureNativeRetainedPositiveSection

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureSurface (Term MemberAt)
open SignatureLexicalTypeClosure (Value TypeForm)
open SignatureNativeBoundaryApplications (Section)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativePrefixTermExpressions (Member Substitution)
open SignatureNativePrefixDisplayPresentation (native)
open SignatureNativePrefixCheckedEndpointBoundaries (ValueRead CutChart Target)
open SignatureNativePrefixResolutionDescent (Guard)
open SignatureNativeIndexedGeneratedTower (GeneratedRule)
open SignatureNativeCompiledAttachmentTower (rawSeed)
open SignatureNativeWrittenBinderCharts (SiteChart positiveChart nativeCarrierChart)
open SignatureNativeWrittenApplicationCharts (nativeRead)
open SignatureNativeRawValueReads (Realization)
open SignatureLexicalChartReindex (observeMember observe_lift decodedMap_observe)
open SignatureLargeApplication (decodedArgument decodedArgument_at)

universe u

noncomputable section

private theorem decodedIdentity {Γ : Context.{u}} (code : Map Γ russellUniverse.{u}) :
    (SignatureLexical.decodedMap (Map.identityMap Γ) code).value =
      Map.identityMap (Russell.decodeFibrant code).family.total := by
  apply Map.equal_of_apply_eq
  intro d point
  apply (Russell.decoded.reindexLift code).ext
  · exact (SignatureLexical.decodedMap (Map.identityMap Γ) code).over point
  · exact congrArg (fun map => map.apply point) (decodedMap_observe (Map.identityMap Γ) code)

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {function argument domain bodySource : RawTerm} {fn outcome : Value scope.total}
  (read : CodeRead host site domain) (operand : Member host site argument)
  {chosen : MemberAt read.code.name} (selected : host.atMember read.code operand.lexical = some chosen)
  (atIndex : ∀ X, operand.index.map X = read.index.map X)
  (functionRead : RawTerm.elaborate host scope function = some fn)

private abbrev display := native P.paths
private abbrev opened := site.positiveBinder read.code read.index read.agrees

variable (body : ValueRead (display (P := P)).motions host (opened read) bodySource)

/-- Abstract the actual checked body section. The function may depend
    on the input and on any of the retained lexical parameters. -/
def sectionOfBody : Section (.decoded (Term.named body.code)) :=
  ⟨body.member.term.name, body.member.atParameter⟩

private abbrev abstraction := (sectionOfBody read body).abstractPositive

/-- The actual positive evaluation retains the native dependent body
    and its converted argument at the original result index. -/
def executes (chosen : MemberAt read.code.name) : Value scope.total :=
  Value.applyAt (Map.identityMap _) (.decoded (Term.named body.code))
    (Term.named (abstraction read body).name) (abstraction read body).over
    (decodedArgument (Map.identityMap _) read.code chosen) (decodedArgument_at (Map.identityMap _) read.code chosen)

include selected in
/-- When the lexical slot reads this actual retained abstraction,
    the original written application succeeds with its native evaluation. -/
theorem executes_checked
    (functionAt : RawTerm.elaborate host scope function = some ((abstraction read body).value (Map.identityMap _))) :
    RawTerm.elaborate host scope (.positiveApply function argument) = some (executes read body chosen) := by
  have converted : host.identity.member operand.member = some chosen := by
    unfold Host.atMember at selected
    rw [operand.erased] at selected
    exact selected
  apply (RawTerm.positive_apply_iff host _ _ _ _).mpr
  refine ⟨_, operand.lexical, functionAt, operand.checked, ?_⟩
  exact (Value.positiveApply_product_iff host.identity (Map.identityMap _) read.code _
    (Term.named (abstraction read body).name) (abstraction read body).over operand.lexical (executes read body chosen)).mpr
    ⟨_, operand.member, chosen, operand.erased, converted, rfl⟩

variable (retained : (sectionOfBody read body).abstractPositive.At (Map.identityMap scope.total) fn)
  (checked : RawTerm.elaborate host scope (.positiveApply function argument) = some outcome)

private abbrev sub := Substitution.positive read operand selected atIndex

include functionRead retained checked in
private theorem existsChart :
    ∃ chart : CutChart (sub read operand selected atIndex) body outcome,
      chart.code = (sub read operand selected atIndex).lexical.thenMap body.code := by
  have cut := SignatureNativeAcceptedPositiveGuard.checkedCut operand functionRead checked
  have implements := (sectionOfBody read body).positive_cut host.identity (Map.identityMap scope.total) retained cut
  obtain ⟨inputCode, inputMember, actual, erased, picks, executed⟩ := implements
  have actualRead : host.atMember read.code operand.lexical = some actual := by
    unfold Host.atMember
    rw [erased]
    exact picks
  have same : actual = chosen := Option.some.inj (actualRead.symm.trans selected)
  subst actual
  obtain ⟨name, over, result, represents⟩ := executed
  let argumentAt := (decodedArgument (Map.identityMap scope.total) read.code chosen).name
  have original : argumentAt = (sub read operand selected atIndex).lexical :=
    congrArg chosen.term.name.thenMap (decodedIdentity read.code.name)
  let member := SignatureLexical.member argumentAt body.code name.name over
  refine ⟨⟨argumentAt.thenMap body.code, member, ?_, ?_⟩, congrArg (fun map => map.thenMap body.code) original⟩
  · rw [result]
    rfl
  · exact (observe_lift argumentAt body.code name.name over).trans
      ((congrArg (fun map => map.thenMap (Russell.decoded.reindexFamilyMap body.code).value) represents).trans
        (congrArg (fun map => map.thenMap (observeMember body.member)) original))

/-- Recover the whole original cut chart from the checker success and
    the actual retained abstraction of the checked written body. -/
def cutChart : CutChart (sub read operand selected atIndex) body outcome :=
  Classical.choose (existsChart read operand selected atIndex functionRead body retained checked)

/-- The exact native result of the original accepted application. -/
def value : ValueRead (display (P := P)).motions host site (.positiveApply function argument) :=
  SignatureNativeAcceptedPositiveGuard.value read operand selected atIndex functionRead body checked
    (cutChart read operand selected atIndex functionRead body retained checked)

theorem value_code : (value read operand selected atIndex functionRead body retained checked).code =
    (sub read operand selected atIndex).lexical.thenMap body.code :=
  Classical.choose_spec (existsChart read operand selected atIndex functionRead body retained checked)

variable (X : P.models.Obj) (arity : SiteChart site read.index (rawSeed (entry := (display (P := P)).endpoint) X))
  (rawOperand : Realization X (nativeRead operand) arity.comparison.cells.forward)
  (rawBody : Realization X body
    (positiveChart read arity (nativeCarrierChart (P := P.paths) (X := X))).comparison.cells.forward)

/-- Interpret the retained body on the original actual argument. The
    chart for the result is derived from the executed lexical cut. -/
def interpreted : Realization X (value read operand selected atIndex functionRead body retained checked)
    arity.comparison.cells.forward :=
  SignatureNativeAcceptedPositiveGuard.interpreted read operand selected atIndex functionRead body checked
    (cutChart read operand selected atIndex functionRead body retained checked) X arity rawOperand rawBody

section Compile

variable {declared : RawTerm} (target : Target (display (P := P)).endpoint host site declared)
  (result : target.index = read.index)
  (valueIndex : (value read operand selected atIndex functionRead body retained checked).index = target.index)
  (admitted : host.identity.converts (value read operand selected atIndex functionRead body retained checked).code target.code.name)
  (guards : List (Guard scope.base))

abbrev compiled := SignatureNativeAcceptedPositiveGuard.compiled read operand selected atIndex functionRead body checked
  (cutChart read operand selected atIndex functionRead body retained checked) target valueIndex admitted guards

/-- The actual accepted guarded rule of the retained body, with its cut
    chart recovered from the runtime implementation. -/
def generated : GeneratedRule
    (compiled read operand selected atIndex functionRead body retained checked target valueIndex admitted guards).native X :=
  SignatureNativeAcceptedPositiveGuard.generated read operand selected atIndex functionRead body checked
    (cutChart read operand selected atIndex functionRead body retained checked) X arity rawOperand rawBody
    target result valueIndex admitted guards

end Compile

end
end NatCubical.Glue.Sections.SignatureNativeRetainedPositiveSection
