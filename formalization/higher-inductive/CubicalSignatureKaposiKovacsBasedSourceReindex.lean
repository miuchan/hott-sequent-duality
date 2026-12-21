import CubicalSignatureKaposiKovacsDisplayedTermIdentity
import CubicalSignatureFormedMotiveReplay
import CubicalSignatureFormedJKernelReplay
import CubicalSignatureFormedBetaReplay

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsBasedSourceReindex

open SignatureIdentityCompiler (Context Binder)
open SignatureSurface (Term Synthesized)
open SignatureSurface.Binding (binderView)
open SignatureLexicalTypeClosure (Value)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedTermIdentity (BasedRead JRead readBased codeJ_replay)
open SignatureBasedSourceReindex (binderOf pointed universeRead)
open SignatureFormedValueReplay (CoreChart)
open SignatureFormedMotiveReplay (motive_replays)
open SignatureFormedJKernelReplay (kernel_recheck)
open SignatureFormedMemberArgumentsReplay (output_chart)
open SignatureFormedBetaReplay (beta_coreChart)
open SignatureBasedJReplay (KernelResult kernel_check_exact)
open SignatureMemberConversionReplay (ConversionReplay)

universe u

noncomputable section

variable {old next : Scope.{u}} (source target : Host.{u})
  (converts : ConversionReplay source.identity target.identity) (change : Map next.total old.total)

/-- An actual successful KK source read exposes all native proper children and
    the kernel result. In particular it exposes the original proof read before reindexing. -/
theorem codeJ_inverts {start motive method endpoint proof : RawTerm} {value : Value old.total}
    (found : RawTerm.elaborate source old (.codeJ start motive method endpoint proof) = some value) :
    ∃ point, RawTerm.code source old start = some point ∧
      ∃ reading : JRead source old (.code point) motive method endpoint proof, value = .core reading.result.output := by
  rw [RawTerm.elaborate] at found
  obtain ⟨point, pointRead, remainder⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨output, computed, result⟩ := Option.map_eq_some_iff.mp remainder
  unfold Host.checkedJ at computed
  obtain ⟨selected, _, remainder⟩ := Option.bind_eq_some_iff.mp computed
  obtain ⟨body, bodyRead, remainder⟩ := Option.bind_eq_some_iff.mp remainder
  obtain ⟨methodValue, methodRead, remainder⟩ := Option.bind_eq_some_iff.mp remainder
  obtain ⟨prepared, preparedRead, remainder⟩ := Option.bind_eq_some_iff.mp remainder
  obtain ⟨reached, reachedRead, remainder⟩ := Option.bind_eq_some_iff.mp remainder
  obtain ⟨path, pathRead, eliminated⟩ := Option.bind_eq_some_iff.mp remainder
  rw [← kernel_check_exact] at eliminated
  obtain ⟨kernel, kernelRead, exactOutput⟩ := Option.map_eq_some_iff.mp eliminated
  let based : BasedRead source old selected.val motive method :=
    ⟨body, bodyRead, methodValue, methodRead, prepared.1, prepared.2.1, prepared.2.2, preparedRead⟩
  let reading : JRead source old (.code point) motive method endpoint proof :=
    ⟨selected.val, selected.property, based, reached, reachedRead, path, pathRead, kernel, kernelRead⟩
  exact ⟨point, pointRead, reading, result.symm.trans (congrArg Value.core exactOutput.symm)⟩

theorem codeBeta_inverts {start motive method : RawTerm} {value : Value old.total}
    (found : RawTerm.elaborate source old (.codeBeta start motive method) = some value) :
    ∃ point, RawTerm.code source old start = some point ∧
      ∃ reading : BasedRead source old (.codes point.name) motive method,
        value = .core (SignatureSurface.Binding.beta reading.data reading.body reading.converted) := by
  rw [RawTerm.elaborate] at found
  obtain ⟨point, pointRead, remainder⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨output, computed, result⟩ := Option.map_eq_some_iff.mp remainder
  obtain ⟨binder, binderAt, body, bodyRead, methodValue, methodRead, prepared, exactMethod, rfl⟩ :=
    (source.checkedBeta_iff _ _ _ _).mp computed
  have selected : Binder.codes point.name = binder := Option.some.inj binderAt
  subst binder
  let reading : BasedRead source old (.codes point.name) motive method :=
    ⟨body, bodyRead, methodValue, methodRead, prepared.1, prepared.2.1, prepared.2.2, exactMethod⟩
  exact ⟨point, pointRead, reading, result.symm⟩

include converts in
/-- Replay method preparation in the two original KK scopes. The two proper native
    reads are sufficient, with the whole body read in the actual reindexed based opening. -/
theorem basedRead_rechecks {binder : Binder old.total} {motive method shiftedMotive shiftedMethod : RawTerm}
    (original : BasedRead source old binder motive method)
    {nextCode : Term (binderOf change binder).scope russellUniverse.{u}}
    {nextMethod : Synthesized next.total}
    (bodyRead : RawTerm.code target (next.underMotive (binderOf change binder)) shiftedMotive = some nextCode)
    (bodyName : nextCode.name = (pointed change binder).basedMap.thenMap original.code.name)
    (methodRead : (RawTerm.elaborate target next shiftedMethod).bind Value.eraseCore = some nextMethod)
    (methodName : CoreChart change original.method nextMethod) :
    ∃ prepared : BasedRead target next (binderOf change binder) shiftedMotive shiftedMethod,
      readBased target next (binderOf change binder) shiftedMotive shiftedMethod = some prepared ∧
      (pointed change binder).basedMap.thenMap original.data.code = prepared.data.code ∧
      prepared.data.method.thenMap (universeRead prepared.data.code) =
        (change.thenMap original.data.method).thenMap (universeRead original.data.code) := by
  obtain ⟨⟨data, body, method⟩, native, codes, methods⟩ := motive_replays source.identity target.identity converts
    (pointed change binder) (.code bodyName) methodName original.prepared
  let prepared : BasedRead target next (binderOf change binder) shiftedMotive shiftedMethod :=
    ⟨nextCode, bodyRead, nextMethod, methodRead, data, body, method, native⟩
  exact ⟨prepared, prepared.replay, codes, methods⟩

include converts in
/-- The β syntax is rechecked from its own proper children and the same based scope law,
    preserving its whole propositional computation member. -/
theorem codeBeta_rechecks {motive method shiftedStart shiftedMotive shiftedMethod : RawTerm}
    {point : Term old.total russellUniverse.{u}} {nextPoint : Term next.total russellUniverse.{u}}
    (original : BasedRead source old (.codes point.name) motive method)
    (pointRead : RawTerm.code target next shiftedStart = some nextPoint)
    (pointName : nextPoint.name = change.thenMap point.name)
    {nextCode : Term (binderOf change (.codes point.name)).scope russellUniverse.{u}}
    {nextMethod : Synthesized next.total}
    (bodyRead : RawTerm.code target (next.underMotive (binderOf change (.codes point.name))) shiftedMotive = some nextCode)
    (bodyName : nextCode.name = (pointed change (.codes point.name)).basedMap.thenMap original.code.name)
    (methodRead : (RawTerm.elaborate target next shiftedMethod).bind Value.eraseCore = some nextMethod)
    (methodName : CoreChart change original.method nextMethod) :
    ∃ later, RawTerm.elaborate target next (.codeBeta shiftedStart shiftedMotive shiftedMethod) = some (.core later) ∧
      CoreChart change (SignatureSurface.Binding.beta original.data original.body original.converted) later := by
  obtain ⟨prepared, _, codes, methods⟩ := basedRead_rechecks source target converts change original
    bodyRead bodyName methodRead methodName
  have chosen : SignatureSurface.Binding.fromPoint (.code nextPoint) = some (binderOf change (.codes point.name)) :=
    congrArg (fun name => some (Binder.codes name)) pointName
  refine ⟨_, ?_, beta_coreChart (pointed change (.codes point.name)) codes methods
    original.body original.converted prepared.body prepared.converted⟩
  rw [RawTerm.elaborate]
  exact Option.bind_eq_some_iff.mpr ⟨nextPoint, pointRead, Option.map_eq_some_iff.mpr
    ⟨_, prepared.checkedBeta_replay chosen, rfl⟩⟩

include converts in
/-- Replay the actual code-level J checker after its proper children were read under the
    source change. The output charts keep the complete simultaneous argument. -/
theorem codeJ_rechecks {motive method endpoint proof shiftedStart shiftedMotive shiftedMethod shiftedEndpoint shiftedProof : RawTerm}
    {point : Term old.total russellUniverse.{u}} {nextPoint : Term next.total russellUniverse.{u}}
    (original : JRead source old (.code point) motive method endpoint proof)
    (pointRead : RawTerm.code target next shiftedStart = some nextPoint)
    (pointName : nextPoint.name = change.thenMap point.name)
    {nextCode : Term (binderOf change original.binder).scope russellUniverse.{u}}
    {nextMethod nextEndpoint nextProof : Synthesized next.total}
    (bodyRead : RawTerm.code target (next.underMotive (binderOf change original.binder)) shiftedMotive = some nextCode)
    (bodyName : nextCode.name = (pointed change original.binder).basedMap.thenMap original.premises.code.name)
    (methodRead : (RawTerm.elaborate target next shiftedMethod).bind Value.eraseCore = some nextMethod)
    (methodName : CoreChart change original.premises.method nextMethod)
    (endpointRead : (RawTerm.elaborate target next shiftedEndpoint).bind Value.eraseCore = some nextEndpoint)
    (endpointName : CoreChart change original.endpoint nextEndpoint)
    (proofRead : (RawTerm.elaborate target next shiftedProof).bind Value.eraseCore = some nextProof)
    (proofName : CoreChart change original.proof nextProof) :
    ∃ moved : JRead target next (.code nextPoint) shiftedMotive shiftedMethod shiftedEndpoint shiftedProof,
      RawTerm.elaborate target next (.codeJ shiftedStart shiftedMotive shiftedMethod shiftedEndpoint shiftedProof) =
        some (.core moved.result.output) ∧
      CoreChart change original.result.output moved.result.output := by
  let startChart : CoreChart change (.code point) (.code nextPoint) := .code pointName
  have bound := (startChart.point_chart original.inferred).binder_exact original.inferred
  obtain ⟨prepared, _, codes, methods⟩ := basedRead_rechecks source target converts change original.premises
    bodyRead bodyName methodRead methodName
  obtain ⟨kernel, kernelRead, args⟩ := kernel_recheck source.identity target.identity converts change
    startChart endpointName proofName original.inferred bound original.premises.data original.premises.body original.premises.converted
    prepared.data prepared.body prepared.converted original.kernelAt
  let moved : JRead target next (.code nextPoint) shiftedMotive shiftedMethod shiftedEndpoint shiftedProof :=
    ⟨binderOf change original.binder, bound, prepared, nextEndpoint, endpointRead, nextProof, proofRead, kernel, kernelRead⟩
  exact ⟨moved, codeJ_replay pointRead moved,
    output_chart (pointed change original.binder) codes methods original.result kernel args⟩

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsBasedSourceReindex
