import CubicalSignatureNativeAcceptedPositiveGuard
import CubicalSignatureNativeRootSections
import CubicalSignatureNativePrefixRetainedApplications

namespace NatCubical.Glue.Sections.SignatureNativeIdentityApplicationGuard

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureSurface (Term MemberAt)
open SignatureLexicalTypeClosure (Value TypeForm)
open SignatureNativeBoundaryApplications (Section)
open SignatureNativePrefixRetainedApplications (decodedVariable decodedVariableCode decoded_variable_observed)
open SignatureLexicalChartReindex (observeMember observe_lift decodedMap_observe)
open SignatureLargeApplication (Over decodedArgument decodedArgument_at)

universe u

noncomputable section

section Lexical

variable {scope : Scope.{u}} (code : Term scope.total russellUniverse.{u})

private abbrev openedCode := Term.named (decodedVariableCode code)
private abbrev resultType : TypeForm (scope.decoded code).total := .decoded (openedCode code)

/-- The retained implementation is the original fresh variable of the
    decoded argument scope, abstracted by the native positive product. -/
def identityBody : Section (resultType code) :=
  ⟨(decodedVariable code).term.name, (decodedVariable code).atParameter⟩

private abbrev retainedFunction := (identityBody code).abstractPositive
private abbrev retainedValue := (retainedFunction code).value (Map.identityMap _)

def retainedScope : Scope.{u} :=
  ⟨scope.base, scope.total, scope.parameters, retainedValue code :: scope.locals⟩

theorem function_checked (host : Host.{u}) :
    RawTerm.elaborate host (retainedScope code) (.variable 0) = some (retainedValue code) := rfl

private abbrev argument (selected : MemberAt code.name) := decodedArgument (Map.identityMap _) code selected
private abbrev argumentOver (selected : MemberAt code.name) :
    Over (Russell.decodeFibrant code.name).family.projection (Map.identityMap _) (argument code selected) :=
  decodedArgument_at (Map.identityMap _) code selected
private abbrev functionTerm := Term.named (retainedFunction code).name

/-- This is the actual native output of the ordinary positive checker,
    retaining the real application expression. -/
def evaluation (selected : MemberAt code.name) : Value scope.total :=
  Value.applyAt (Map.identityMap _) (resultType code) (functionTerm code) (retainedFunction code).over
    (argument code selected) (argumentOver code selected)

private abbrev evaluatedTerm (selected : MemberAt code.name) := SignatureLargeApplication.apply
  (Map.identityMap _) (resultType code).formed (functionTerm code) (retainedFunction code).over
    (argument code selected) (argumentOver code selected)

abbrev evaluatedCode (selected : MemberAt code.name) :=
  (argument code selected).name.thenMap (decodedVariableCode code)

def evaluatedMember (selected : MemberAt code.name) : MemberAt (evaluatedCode code selected) :=
  SignatureLexical.member (argument code selected).name (decodedVariableCode code) (evaluatedTerm code selected).name
    (SignatureLargeApplication.apply_at (Map.identityMap _) (resultType code).formed (functionTerm code)
      (retainedFunction code).over (argument code selected) (argumentOver code selected))

theorem evaluated_erase (selected : MemberAt code.name) :
    (evaluation code selected).eraseCore = some (.member (evaluatedCode code selected) (evaluatedMember code selected)) := rfl

theorem evaluated_code (selected : MemberAt code.name) : evaluatedCode code selected = code.name :=
  Map.equal_of_apply_eq fun point => congrArg code.name.apply (argumentOver code selected point)

private theorem evaluated_name (selected : MemberAt code.name) :
    (evaluatedTerm code selected).name = (argument code selected).name.thenMap (identityBody code).name :=
  Map.equal_of_apply_eq fun _ => rfl

/-- The application to a real converted member observes the very
    original fresh body at the original lexical argument. -/
theorem evaluated_observation (selected : MemberAt code.name) :
    observeMember (evaluatedMember code selected) =
      selected.term.name.thenMap (observeMember (decodedVariable code)) := by
  have actual := observe_lift (argument code selected).name (decodedVariableCode code) (evaluatedTerm code selected).name
    (SignatureLargeApplication.apply_at (Map.identityMap _) (resultType code).formed (functionTerm code)
      (retainedFunction code).over (argument code selected) (argumentOver code selected))
  have projection := congrArg (fun evaluated => evaluated.thenMap
    (Russell.decoded.reindexFamilyMap (decodedVariableCode code)).value) (evaluated_name code selected)
  have body := congrArg (argument code selected).name.thenMap (decoded_variable_observed code)
  have supplied := congrArg selected.term.name.thenMap (decodedMap_observe (Map.identityMap _) code.name)
  exact actual.trans (projection.trans (body.trans
    (supplied.trans (congrArg selected.term.name.thenMap (decoded_variable_observed code).symm))))

theorem application_checked (host : Host.{u}) (slot : Nat) {actual : Value scope.total}
    {actualCode : Map scope.total russellUniverse.{u}} {member : MemberAt actualCode} (selected : MemberAt code.name)
    (operandRead : RawTerm.elaborate host scope (.variable slot) = some actual)
    (erased : actual.eraseCore = some (.member actualCode member))
    (converted : host.identity.member member = some selected) :
    RawTerm.elaborate host (retainedScope code) (.positiveApply (.variable 0) (.variable (slot+1))) =
      some (evaluation code selected) := by
  apply (RawTerm.positive_apply_iff host _ _ _ _).mpr
  refine ⟨_, actual, function_checked code host, operandRead, ?_⟩
  exact (Value.positiveApply_product_iff host.identity (Map.identityMap _) code (resultType code) (functionTerm code)
    (retainedFunction code).over actual (evaluation code selected)).mpr ⟨_, member, selected, erased, converted, rfl⟩

end Lexical

section Native

open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativePrefixTermExpressions (Member Substitution)
open SignatureNativePrefixExpressions (Morphism)
open SignatureNativePrefixDisplayPresentation (native)
open SignatureNativePrefixCheckedEndpointBoundaries (Target CutChart)
open SignatureNativePrefixResolutionDescent (Guard enter)
open SignatureNativePrefixRuleCompilation (guardInclusion)
open SignatureNativePrefixCheckedEndpointBoundaries (cover)
open SignatureNativeCompiledAttachmentTower (rawSeed)
open SignatureNativeWrittenBinderCharts (SiteChart positiveChart nativeCarrierChart)
open SignatureNativeWrittenApplicationCharts (nativeRead fresh)
open SignatureNativeRawValueReads (Realization)
open SignatureNativeIndexedGeneratedTower (GeneratedRule)
open SignatureNativeRawAritySmallSupport (Supported)

variable {B : Context.{u}} {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope} {host : Host.{u}}
  {codeSlot argumentSlot : Nat} (domain : CodeRead host site (.variable codeSlot))
  (operand : Member host site (.variable argumentSlot))

private abbrev display := native P.paths

/-- Retaining the implemented function changes only the lexical locals.
    Its native parameters, carrier and motions are the original ones. -/
def siteWithFunction : Site P.paths (retainedScope domain.code) :=
  ⟨site.input, site.generated, site.parameter, site.chart, site.over⟩

def retainedCode : CodeRead host (siteWithFunction domain) (.variable (codeSlot+1)) :=
  ⟨domain.code, domain.checked, domain.index, domain.agrees⟩

def retainedOperand : Member host (siteWithFunction domain) (.variable (argumentSlot+1)) :=
  ⟨operand.lexical, operand.checked, operand.code, operand.member, operand.erased, operand.native, operand.reads⟩

variable (selected : MemberAt domain.code.name) (converted : host.identity.member operand.member = some selected)
  (index : ∀ X, operand.index.map X = domain.index.map X)

include converted in
private theorem selectedAt : host.atMember (retainedCode domain).code (retainedOperand domain operand).lexical = some selected := by
  unfold Host.atMember
  change (operand.lexical.eraseCore.bind _) = _
  rw [operand.erased]
  exact converted

include operand converted in
private theorem actualApplication : RawTerm.elaborate host (retainedScope domain.code)
    (.positiveApply (.variable 0) (.variable (argumentSlot+1))) = some (evaluation domain.code selected) :=
  application_checked domain.code host argumentSlot selected operand.checked operand.erased converted

private abbrev openedBody := nativeRead (Member.fresh (retainedCode domain))

private def cutChart : CutChart
    (Substitution.positive (retainedCode domain) (retainedOperand domain operand) (selectedAt domain operand selected converted) index)
    (openedBody domain) (evaluation domain.code selected) :=
  ⟨evaluatedCode domain.code selected, evaluatedMember domain.code selected, evaluated_erase domain.code selected,
    evaluated_observation domain.code selected⟩

abbrev positiveValue := SignatureNativeAcceptedPositiveGuard.value (retainedCode domain) (retainedOperand domain operand)
  (selectedAt domain operand selected converted) index (function_checked domain.code host) (openedBody domain)
  (actualApplication domain operand selected converted) (cutChart domain operand selected converted index)

variable (X : P.models.Obj) (arity : SiteChart site domain.index (rawSeed (entry := (display (P := P)).endpoint) X))
  (rawOperand : Realization X (nativeRead operand) arity.comparison.cells.forward)

def retainedArity : SiteChart (siteWithFunction domain) (retainedCode domain).index (rawSeed (entry := (display (P := P)).endpoint) X) :=
  ⟨arity.arity, arity.generated, arity.parameter, arity.comparison, arity.profile⟩

private def retainedRawOperand : Realization X (nativeRead (retainedOperand domain operand))
    (retainedArity domain X arity).comparison.cells.forward :=
  ⟨rawOperand.expression, rawOperand.agrees⟩

private abbrev bodyRaw := fresh X (retainedCode domain) (retainedArity domain X arity)

/-- The original accepted application gets a raw interpretation from
    its original operand and the actual freshly opened body. -/
def interpreted : Realization X (positiveValue domain operand selected converted index)
    (retainedArity domain X arity).comparison.cells.forward :=
  SignatureNativeAcceptedPositiveGuard.interpreted (retainedCode domain) (retainedOperand domain operand)
    (selectedAt domain operand selected converted) index (function_checked domain.code host) (openedBody domain)
    (actualApplication domain operand selected converted) (cutChart domain operand selected converted index) X
    (retainedArity domain X arity) (retainedRawOperand domain operand X arity rawOperand) (bodyRaw domain X arity)

abbrev target : Target (display (P := P)).endpoint host (siteWithFunction domain) (.variable (codeSlot+1)) where
  code := domain.code
  checked := domain.checked
  index := domain.index
  names := domain.agrees

theorem result_index : (positiveValue domain operand selected converted index).index = (target domain).index := by
  apply Morphism.ext
  funext model
  apply Map.equal_of_apply_eq
  intro d point
  let cut := Substitution.positiveArgument (retainedCode domain) (retainedOperand domain operand) index
  let pair := (cut.map model).apply point
  have represented := congrArg (fun map => map.apply pair.val.2) ((display (P := P)).backward_over model)
  have earlier := congrArg (fun map => map.apply point)
    (Substitution.positiveArgument_prior (retainedCode domain) (retainedOperand domain operand) index model)
  exact represented.trans (pair.property.trans (congrArg (domain.index.map model).apply earlier))

variable (self : host.identity.converts domain.code.name domain.code.name)

include self in
private theorem admitted : host.identity.converts (positiveValue domain operand selected converted index).code (target domain).code.name :=
  (evaluated_code domain.code selected).symm ▸ self

variable (guards : List (Guard scope.base))

abbrev compiled := SignatureNativeAcceptedExpressionGuards.compiled (target domain)
  (positiveValue domain operand selected converted index) (result_index domain operand selected converted index)
  (admitted domain operand selected converted index self) guards

abbrev rule := (compiled domain operand selected converted index self guards).native

theorem reads_value (i : Fin (compiled domain operand selected converted index self guards).checked.length) :
    let result := compiled domain operand selected converted index self guards
    (enter (siteWithFunction domain).parameter (cover result.checked) i).thenMap result.native.boundary =
      (guardInclusion (siteWithFunction domain).input (siteWithFunction domain).parameter (result.checked.get i).face).thenMap
        (positiveValue domain operand selected converted index).native :=
  SignatureNativeAcceptedExpressionGuards.reads_value (target domain)
    (positiveValue domain operand selected converted index) (result_index domain operand selected converted index)
    (admitted domain operand selected converted index self) guards i

/-- The actual non-variable guard term now has a generated recursive
    rule. The original binder chart and real positive operands supply
    all compiler evidence used to attach its written faces. -/
def generated : GeneratedRule (rule domain operand selected converted index self guards) X :=
  SignatureNativeAcceptedExpressionGuards.generated (target domain)
    (positiveValue domain operand selected converted index) (result_index domain operand selected converted index)
    (admitted domain operand selected converted index self) guards X (retainedArity domain X arity)
    (interpreted domain operand selected converted index X arity rawOperand)

theorem supported {Support : Type u} (support : Supported Support arity.generated) :
    Supported Support (generated domain operand selected converted index X arity rawOperand self guards).arity :=
  support

end Native
end
end NatCubical.Glue.Sections.SignatureNativeIdentityApplicationGuard
