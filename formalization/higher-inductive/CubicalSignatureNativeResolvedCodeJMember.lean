import CubicalSignatureNativeRawLocalizedCodeJDependentBody
import CubicalSignatureNativeCommonArgumentSpine
import CubicalSignatureNativeLocalizedPointSelection
import CubicalSignatureNativeRawLocalizedCodeJPreparation

namespace NatCubical.Glue.Sections.SignatureNativeResolvedCodeJMember

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureLexicalTypeClosure (Value)
open SignatureSurface (MemberAt)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixCodeJSource (Elimination)
open SignatureNativePrefixBasedCodeMotiveSite (Universe Center CallPath)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions)
open SignatureNativeRawLocalizedCodeJPreparation (SupportedMotive)
open SignatureNativeRawLocalizedCodeJPositive
  (Backend roof resultDisplay resultBase operandMap occurrenceSupported selection selection_base selected_reads)
open SignatureNativeRawLocalizedCodeJDependentBody (resultChart resultChart_reads resultChart_payload)
open SignatureNativeLocalizedPointSelection (Selection)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativePrefixRawCodeElimination (jCode jMember jErased)
open SignatureNativeCommonArgumentSpine (Payload)
open SignatureLexicalChartReindex (observeMember)
open SignatureBasedSourceReindex (universeRead)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}

/-- The motive and argument of an actual checked elimination, before
    choosing a strict or resolved interpretation of its method. -/
structure ProofMotive {start motive method reached proof : RawTerm}
    (found : Elimination host scope start motive method reached proof) where
  codes : Universe P
  center : Center host site codes start found.first
  body : SupportedMotive found center
  path : CallPath found center

/-- A written member represented on its entire uniform resolution. The
    chosen section observes the exact original lexical member. -/
structure ResolvedMember (host : Host.{u}) (site : Site P.paths scope) (source : RawTerm) where
  chosen : Selection site
  payload : Payload chosen.resolution.toArgument
  code : Map scope.total russellUniverse.{u}
  member : MemberAt code
  checked : (RawTerm.elaborate host scope source).bind Value.eraseCore = some (.member code member)
  names : ∀ X, (payload.family.family X).classify = (site.chart X).thenMap code
  observations : ∀ X, (chosen.select X).thenMap ((payload.value.map X).thenMap
    (Russell.classifyTotal (payload.family.family X)).value) = (site.chart X).thenMap (observeMember member)

/-- Try the recognized motive at the real based opening. A consumer
    decides whether its reached method can use this interpretation. -/
abbrev MotiveSearch (host : Host.{u}) (site : Site P.paths scope) :=
  ∀ {start motive method reached proof : RawTerm} {Output : Type (u+2)}
    (found : Elimination host scope start motive method reached proof),
    (ProofMotive (site := site) found → Option Output) → Option Output

variable {start motive method reached proof : RawTerm}
  (found : Elimination host scope start motive method reached proof) (backend : Backend (site := site) found)

theorem backend_observes (X : P.models.Obj) :
    (selection found backend X).thenMap (((operandMap found backend).map X).thenMap
      (Russell.classifyTotal ((resultDisplay found backend).family X)).value) =
      (site.chart X).thenMap (observeMember (jMember found)) := by
  let payload := universeRead (jCode found)
  calc
    _ = (selection found backend X).thenMap (((operandMap found backend).map X).thenMap
        ((resultChart found backend X).thenMap payload)) :=
      congrArg (fun map => (selection found backend X).thenMap (((operandMap found backend).map X).thenMap map))
        (resultChart_payload found backend X).symm
    _ = ((selection found backend X).thenMap
        (((operandMap found backend).map X).thenMap (resultChart found backend X))).thenMap payload := rfl
    _ = (site.chart X).thenMap (observeMember (jMember found)) :=
      congrArg (fun map => map.thenMap payload)
        ((congrArg (selection found backend X).thenMap (resultChart_reads found backend X)).trans (selected_reads found backend X))

def ofBackend (matching : EndpointSupport P backend.motiveRead.endpoint) :
    ResolvedMember host site (.codeJ start motive method reached proof) where
  chosen := ⟨(roof found backend).resolution, occurrenceSupported found backend matching, selection found backend,
    selection_base found backend⟩
  payload := ⟨resultDisplay found backend,
    reindexMotions backend.motiveRead.endpoint (resultBase found backend) backend.motion,
    operandMap found backend, SignatureNativePrefixResolvedCodeJOperand.operand_over _ _ _ _ _ _⟩
  code := jCode found
  member := jMember found
  checked := Option.bind_eq_some_iff.mpr ⟨found.output, found.checks, jErased found⟩
  names := SignatureNativeRawLocalizedCodeJDependentBody.result_classifies found backend
  observations := backend_observes found backend

end
end NatCubical.Glue.Sections.SignatureNativeResolvedCodeJMember
