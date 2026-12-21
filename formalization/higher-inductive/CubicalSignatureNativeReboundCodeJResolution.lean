import CubicalSignatureNativeReboundCodeJStart
import CubicalSignatureNativeSupportedCodeJResolution
import CubicalSignatureNativeSequentialArgumentSpine
import CubicalSignatureNativeResolvedInstalledMotiveInputs

namespace NatCubical.Glue.Sections.SignatureNativeReboundCodeJResolution

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Morphism)
open SignatureNativeCodeJArgumentSpine (Occurrence)
open SignatureNativeInstalledUniverseSpines (Functions Operands parse)
open SignatureKaposiKovacsRawRenaming (term)
open SignatureNativeRawLocalizedCodeJInstalledProducer (genericSource)
open SignatureNativeResolvedCodeJMember (ResolvedMember)
open SignatureNativeResolvedMemberOpening (lexicalScope chart_selected)
open SignatureNativeReboundCodeJStart (openedSite reflexivePath argumentCuts)
open SignatureNativeSupportedBasedCodeMotive (Site Universe Center CallPath opened refl)
open SignatureNativeSupportedCodeJResolution (Body Prepared)
open SignatureNativePrefixCodeJSource (Elimination readCodeJ)
open SignatureNativePrefixRawCodeElimination (jMember)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions)
open SignatureNativePrefixEndpointTotals (projection)
open SignatureNativePrefixDecodedMemberSites (includeTotal includeTotal_over)
open SignatureNativeCommonArgumentSpine (LocalPayload rechartLocal rechartLocal_section)
open SignatureNativeSequentialArgumentSpine (Refinement)
open SignatureBasedSourceReindex (universeRead)
open SignatureLexicalChartReindex (observeMember)

universe u

noncomputable section
set_option maxHeartbeats 2400000

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}}
  {site : SignatureNativePrefixLexicalSites.Site P.paths scope}
  {before start motive method endpoint proof : RawTerm}
  (earlier : ResolvedMember host site before) (original : Elimination host scope start motive method endpoint proof)

/-- A later resolution is added to the actual earlier one. Its local
    result family can depend on earlier fillers, and the final selected
    value reads the original written elimination. -/
structure Result where
  refinement : Refinement earlier.chosen
  payload : LocalPayload refinement.selection.resolution.arity
  observes : ∀ X, (refinement.selection.select X).thenMap
    ((payload.value.map X).thenMap (Russell.classifyTotal (payload.family.family X)).value) =
      (site.chart X).thenMap (observeMember (jMember original))

section Selected

variable {U : Universe P} {newStart newMotive newMethod newEndpoint newProof : RawTerm}
  {found : Elimination host (lexicalScope earlier) newStart newMotive newMethod newEndpoint newProof}
  {center : Center (openedSite earlier) U found.first}
  {body : Body host (opened center) newMotive} (prepared : Prepared found center body)

private abbrev refinement : Refinement earlier.chosen :=
  Refinement.ofSection earlier.chosen prepared.resolution prepared.supported prepared.select prepared.select_over

private abbrev localValue : LocalPayload (refinement earlier prepared).selection.resolution.arity :=
  LocalPayload.ofResolved prepared.resultDisplay prepared.resultMotion prepared.resolution.toArgument
    prepared.roof.read prepared.roof_over

/-- Compare the scoped kernel result with the original written one at
    the actual earlier selected member. -/
def close
    (pathReads : ∀ X d (point : (earlier.chosen.resolution.arity.space X).At d),
      Prepared.PathObserved prepared X point)
    (methodReads : ∀ X d (point : (earlier.chosen.resolution.arity.space X).At d),
      Prepared.MethodObserved prepared X point)
    (same : ∀ X, (site.chart X).thenMap (earlier.member.term.name.thenMap (observeMember (jMember found))) =
      (site.chart X).thenMap (observeMember (jMember original))) : Result earlier original where
  refinement := refinement earlier prepared
  payload := localValue earlier prepared
  observes X := by
    have folded := LocalPayload.ofResolved_observes prepared.resultDisplay prepared.resultMotion
      prepared.resolution.toArgument prepared.roof.read prepared.roof_over X
    refine (congrArg ((refinement earlier prepared).selection.select X).thenMap folded).trans ?_
    apply Map.equal_of_apply_eq
    intro d point
    let atEarlier := (earlier.chosen.select X).apply point
    have reads := prepared.selected_observes X atEarlier (pathReads X d atEarlier) (methodReads X d atEarlier)
    have lexical := congrArg (fun map => map.apply point) (chart_selected earlier X)
    exact reads.trans ((congrArg (observeMember (jMember found)).apply lexical).trans
      (congrArg (fun map => map.apply point) (same X)))

end Selected

section Call

variable {U : Universe P} {newStart newMethod newEndpoint newProof : RawTerm}
  (found : Elimination host (lexicalScope earlier) newStart (.variable 1) newMethod newEndpoint newProof)
  (center : Center (openedSite earlier) U found.first) (path : CallPath found center)
  (body : Body host (opened center) (.variable 1))

private def atCall : Option (Result earlier original) := by
  classical
  let methodDisplay := reindex body.endpoint (refl center)
  let methodMotion := reindexMotions body.endpoint (refl center) body.motion
  exact (rechartLocal (LocalPayload.ofPayload earlier.chosen.resolution.toArgument earlier.payload) methodDisplay methodMotion).attach.bind
    fun method =>
      let lift := includeTotal body.endpoint body.motion (refl center)
      let methodOver := (congrArg method.val.thenMap (includeTotal_over body.endpoint body.motion (refl center))).trans
        (congrArg (fun map => map.thenMap (refl center)) (rechartLocal_section _ method.property))
      let prepared : Prepared found center body := ⟨⟨path.value, path.starts⟩, method.val.thenMap lift, methodOver⟩
      if observed : ∀ X,
        (prepared.method.map X).thenMap (Russell.classifyTotal (body.endpoint.family X)).value =
          ((openedSite earlier).chart X).thenMap (found.fixed.premises.data.method.thenMap
            (universeRead found.fixed.premises.data.code)) then
        if same : ∀ X, (site.chart X).thenMap (earlier.member.term.name.thenMap (observeMember (jMember found))) =
            (site.chart X).thenMap (observeMember (jMember original)) then
          some (close earlier original prepared (fun X _ point => path.observation X point)
            (fun X _ point => congrArg (fun map => map.apply point) (observed X)) same)
        else none
      else none

end Call

section ReboundReflexivity

variable {source : RawTerm} (occurrence : Occurrence source)
  (earlier : ResolvedMember host site occurrence.argument)
  (original : Elimination host scope source (.variable 1) occurrence.argument source (.codeRefl source))

private def run (accepted : SignatureNativeReboundCodeJStart.Read occurrence earlier) :
    Option (Result earlier original) := by
  classical
  let start := genericSource occurrence
  exact (readCodeJ host (lexicalScope earlier) start (.variable 1) (.variable 0) start (.codeRefl start)).bind fun found =>
    let center := accepted.center found
    let path := reflexivePath accepted found
    let body := Body.upperEndpoint found center accepted.original.display accepted.original.motion
      (fun _ => rfl) accepted.original.matching
    atCall earlier original found center path body

/-- When the later start is a checked application of the earlier
    member, rebind that argument and check the genuine lifted proof. -/
def read (functions : Functions host site) (operands : Operands host site) :
    Option (Result earlier original) :=
  (SignatureNativeReboundCodeJStart.read occurrence earlier functions operands).bind (run occurrence earlier original)

end ReboundReflexivity

section ReboundInstalledPath

variable {source : RawTerm} (occurrence : Occurrence source)
  (earlier : ResolvedMember host site occurrence.argument)
  (original : Elimination host scope start (.variable 1) occurrence.argument endpoint source)

private def rebind (argument source : RawTerm) : RawTerm :=
  ((SignatureNativeCodeJArgumentSpine.occurrences source).findSome? fun located =>
    if located.argument == argument then some (genericSource located) else none).getD (term (· + 1) source)

/-- A later proof can itself be an installed path-valued application of
    the earlier member. Read its entire cylinder in the rebound scope,
    and derive the native starting point from its actual lower face. -/
def readPath (functions : SignatureNativeInstalledCodePathSpines.Functions host site) (operands : Operands host site) :
    Option (Result earlier original) :=
  (parse occurrence.prefix).bind fun (_, before) =>
    (SignatureNativeResolvedInstalledCodePath.readWithCuts earlier.chosen functions operands source
      (argumentCuts occurrence earlier before)).bind fun installed =>
      let written := genericSource occurrence
      (SignatureNativeResolvedInstalledMotiveInputs.readPath (host := host) (openedSite earlier) installed.geometry written).bind
        fun accepted =>
          (readCodeJ host (lexicalScope earlier) (rebind occurrence.argument start) (.variable 1) (.variable 0)
            (rebind occurrence.argument endpoint) written).bind fun found =>
            let center := accepted.center found
            let path := accepted.callPath found
            let body := Body.upperEndpoint found center accepted.geometry.display accepted.geometry.motion
              (fun _ => rfl) accepted.geometry.matching
            atCall earlier original found center path body

end ReboundInstalledPath

end
end NatCubical.Glue.Sections.SignatureNativeReboundCodeJResolution
