import CubicalSignatureKaposiKovacsExternalParameterReplay
import CubicalSignatureKaposiKovacsMemberIdentityReplay
import CubicalSignatureNativeCheckedJLineReplay

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsRecursiveBasedReplay

open SignatureIdentityCompiler (Binder)
open SignatureSurface (Synthesized)
open SignatureLexicalTypeClosure (Value)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsExternalParameterReplay (ScopeChange)
open SignatureKaposiKovacsMemberIdentityReplay (CoreReplay CodeReplay codeReplay_of_core checkedMember_rechecks)
open SignatureKaposiKovacsBasedSourceReindex (basedRead_rechecks codeBeta_rechecks codeBeta_inverts)
open SignatureKaposiKovacsDisplayedTermIdentity (JRead)
open SignatureBasedSourceReindex (pointed)
open SignatureFormedValueReplay (CoreChart ValueChart coreReads)
open SignatureFormedBetaReplay (beta_coreChart)
open SignatureLexicalRecheckAssembly (ReadAgrees)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureNativeCheckedJLine
open SignatureNativeCheckedJLineReplay (recheck result_along)
open SignatureNativePrefixMemberJSource (Center memberJ_exact memberBeta_exact)
open SignatureNativePrefixCodeJSource (codeJ_exact)
open SignatureLexicalChartReindex (MemberChart)

universe u

noncomputable section

variable {old next : Scope.{u}} (source target : Host.{u}) (change : ScopeChange old next)

/-- Successful native child checks, retaining the actual historical chart
    for a bound value and the exact chart for a core value. -/
abbrev ValueReplay (written moved : RawTerm) : Prop :=
  ReadAgrees (ValueChart change.rename.change)
    (RawTerm.elaborate source old written) (RawTerm.elaborate target next moved)

namespace ValueReplay

variable {source target change} {written moved : RawTerm}

theorem core (replay : ValueReplay source target change written moved) :
    CoreReplay source target change.rename.change written moved :=
  ReadAgrees.bind replay (fun _ _ chart => coreReads.erase chart)

theorem code (replay : ValueReplay source target change written moved) :
    CodeReplay source target change.rename.change written moved :=
  codeReplay_of_core source target change.rename.change replay.core

end ValueReplay

/-- The recursive motive is checked under the original checker-selected binder
    and the transported native binder, with exactly their bound slots. -/
abbrev MotiveReplay (written moved : RawTerm) : Prop :=
  ∀ binder : Binder old.total,
    CodeReplay source target (change.underMotive binder).rename.change written moved

theorem MotiveReplay.ofValues {written moved : RawTerm}
    (replay : ∀ binder : Binder old.total, ValueReplay source target (change.underMotive binder) written moved) :
    MotiveReplay source target change written moved :=
  fun binder => (replay binder).code

private theorem moveCenter (converts : ConversionReplay source.identity target.identity)
    {domain point shiftedDomain shiftedPoint : RawTerm}
    (original : Center source old domain point)
    (typeRead : ValueReplay source target change domain shiftedDomain)
    (pointRead : ValueReplay source target change point shiftedPoint) :
    ∃ later : Center target next shiftedDomain shiftedPoint,
      MemberChart change.rename.change original.member later.member := by
  obtain ⟨code, codeAt, codeName⟩ := typeRead.code _ original.codeAt
  obtain ⟨center, centerAt, chart⟩ := checkedMember_rechecks source target change.rename.change converts
    pointRead.core codeName original.memberAt
  let later : Center target next shiftedDomain shiftedPoint := ⟨code, codeAt, center, centerAt⟩
  exact ⟨later, chart⟩

private theorem moveJ (converts : ConversionReplay source.identity target.identity)
    {start : Synthesized old.total} {shiftedStart : Synthesized next.total}
    {motive method endpoint proof shiftedMotive shiftedMethod shiftedEndpoint shiftedProof : RawTerm}
    (original : JRead source old start motive method endpoint proof)
    (point : CoreChart change.rename.change start shiftedStart)
    (body : MotiveReplay source target change motive shiftedMotive)
    (branch : ValueReplay source target change method shiftedMethod)
    (endRead : ValueReplay source target change endpoint shiftedEndpoint)
    (path : ValueReplay source target change proof shiftedProof) :
    ∃ later : JRead target next shiftedStart shiftedMotive shiftedMethod shiftedEndpoint shiftedProof,
      Kernel.line later.result = (Kernel.line original.result).substitute change.rename.change := by
  obtain ⟨_, bodyRead, bodyName⟩ := body original.binder _ original.premises.codeAt
  obtain ⟨_, methodRead, methodChart⟩ := branch.core _ original.premises.methodAt
  obtain ⟨_, reached, endChart⟩ := endRead.core _ original.endpointAt
  obtain ⟨_, proofRead, proofChart⟩ := path.core _ original.proofAt
  obtain ⟨later, _, line⟩ := recheck original converts point
    bodyRead (.code bodyName) methodRead methodChart reached endChart proofRead proofChart
  exact ⟨later, line⟩

/-- Both readers are checked at their actual raw roots. The equality
    compares the full Russell line, including all its signed reads. -/
def WholeReplay (written moved : RawTerm) (value : Value old.total) : Prop :=
  ∃ (original : Read source old written) (later : Read target next moved),
    read source old written = some original ∧ read target next moved = some later ∧
    .core original.result.output = value ∧
    later.line = original.line.substitute change.rename.change

theorem WholeReplay.values {written moved : RawTerm} {value : Value old.total}
    (replay : WholeReplay source target change written moved value) :
    ∃ later, RawTerm.elaborate target next moved = some later ∧ ValueChart change.rename.change value later := by
  obtain ⟨original, later, _, _, rfl, whole⟩ := replay
  exact ⟨_, later.accepted, .core (result_along original.result later.result whole)⟩

/-- Recheck the written member elimination from recursive checks of its
    proper children. Starting-point conversion is itself replayed. -/
theorem memberJ_whole (converts : ConversionReplay source.identity target.identity)
    {domain point motive method endpoint proof
    shiftedDomain shiftedPoint shiftedMotive shiftedMethod shiftedEndpoint shiftedProof : RawTerm}
    (typeRead : ValueReplay source target change domain shiftedDomain)
    (pointRead : ValueReplay source target change point shiftedPoint)
    (body : MotiveReplay source target change motive shiftedMotive)
    (branch : ValueReplay source target change method shiftedMethod)
    (endRead : ValueReplay source target change endpoint shiftedEndpoint)
    (path : ValueReplay source target change proof shiftedProof)
    {value : Value old.total}
    (accepted : RawTerm.elaborate source old (.memberJ domain point motive method endpoint proof) = some value) :
    WholeReplay source target change (.memberJ domain point motive method endpoint proof)
      (.memberJ shiftedDomain shiftedPoint shiftedMotive shiftedMethod shiftedEndpoint shiftedProof) value := by
  obtain ⟨original, found, same⟩ := memberJ_exact.mp accepted
  obtain ⟨center, starts⟩ := moveCenter source target change converts original.center typeRead pointRead
  obtain ⟨later, whole⟩ := moveJ source target change converts original.call (.member starts) body branch endRead path
  let lifted : SignatureNativePrefixMemberJSource.Elimination target next shiftedDomain shiftedPoint
      shiftedMotive shiftedMethod shiftedEndpoint shiftedProof := ⟨center, later⟩
  exact ⟨.ofMember original, .ofMember lifted, congrArg (Option.map Read.ofMember) found,
    congrArg (Option.map Read.ofMember) lifted.replays, same, whole⟩

/-- Recheck the written code elimination, including the entire chosen
    code-path argument and its transported decoded result line. -/
theorem codeJ_whole (converts : ConversionReplay source.identity target.identity)
    {start motive method endpoint proof
    shiftedStart shiftedMotive shiftedMethod shiftedEndpoint shiftedProof : RawTerm}
    (point : ValueReplay source target change start shiftedStart)
    (body : MotiveReplay source target change motive shiftedMotive)
    (branch : ValueReplay source target change method shiftedMethod)
    (endRead : ValueReplay source target change endpoint shiftedEndpoint)
    (path : ValueReplay source target change proof shiftedProof)
    {value : Value old.total}
    (accepted : RawTerm.elaborate source old (.codeJ start motive method endpoint proof) = some value) :
    WholeReplay source target change (.codeJ start motive method endpoint proof)
      (.codeJ shiftedStart shiftedMotive shiftedMethod shiftedEndpoint shiftedProof) value := by
  obtain ⟨original, found, same⟩ := codeJ_exact.mp accepted
  obtain ⟨first, firstAt, firstName⟩ := point.code _ original.startAt
  obtain ⟨later, whole⟩ := moveJ source target change converts original.call (.code firstName) body branch endRead path
  let lifted : SignatureNativePrefixCodeJSource.Elimination target next shiftedStart
      shiftedMotive shiftedMethod shiftedEndpoint shiftedProof := ⟨first, firstAt, later⟩
  exact ⟨.ofCode original, .ofCode lifted, congrArg (Option.map Read.ofCode) found,
    congrArg (Option.map Read.ofCode) lifted.replays, same, whole⟩

theorem memberJ (converts : ConversionReplay source.identity target.identity)
    {domain point motive method endpoint proof
    shiftedDomain shiftedPoint shiftedMotive shiftedMethod shiftedEndpoint shiftedProof : RawTerm}
    (typeRead : ValueReplay source target change domain shiftedDomain)
    (pointRead : ValueReplay source target change point shiftedPoint)
    (body : MotiveReplay source target change motive shiftedMotive)
    (branch : ValueReplay source target change method shiftedMethod)
    (endRead : ValueReplay source target change endpoint shiftedEndpoint)
    (path : ValueReplay source target change proof shiftedProof) :
    ValueReplay source target change (.memberJ domain point motive method endpoint proof)
      (.memberJ shiftedDomain shiftedPoint shiftedMotive shiftedMethod shiftedEndpoint shiftedProof) :=
  fun _ accepted => WholeReplay.values source target change
    (memberJ_whole source target change converts typeRead pointRead body branch endRead path accepted)

theorem codeJ (converts : ConversionReplay source.identity target.identity)
    {start motive method endpoint proof
    shiftedStart shiftedMotive shiftedMethod shiftedEndpoint shiftedProof : RawTerm}
    (point : ValueReplay source target change start shiftedStart)
    (body : MotiveReplay source target change motive shiftedMotive)
    (branch : ValueReplay source target change method shiftedMethod)
    (endRead : ValueReplay source target change endpoint shiftedEndpoint)
    (path : ValueReplay source target change proof shiftedProof) :
    ValueReplay source target change (.codeJ start motive method endpoint proof)
      (.codeJ shiftedStart shiftedMotive shiftedMethod shiftedEndpoint shiftedProof) :=
  fun _ accepted => WholeReplay.values source target change
    (codeJ_whole source target change converts point body branch endRead path accepted)

/-- Replay the native propositional computation witness at the actual
    converted starting member and its opened motive. -/
theorem memberBeta (converts : ConversionReplay source.identity target.identity)
    {domain point motive method shiftedDomain shiftedPoint shiftedMotive shiftedMethod : RawTerm}
    (typeRead : ValueReplay source target change domain shiftedDomain)
    (pointRead : ValueReplay source target change point shiftedPoint)
    (body : MotiveReplay source target change motive shiftedMotive)
    (branch : ValueReplay source target change method shiftedMethod) :
    ValueReplay source target change (.memberBeta domain point motive method)
      (.memberBeta shiftedDomain shiftedPoint shiftedMotive shiftedMethod) := by
  intro value accepted
  obtain ⟨original, _, rfl⟩ := memberBeta_exact.mp accepted
  obtain ⟨center, starts⟩ := moveCenter source target change converts original.center typeRead pointRead
  obtain ⟨_, bodyRead, bodyName⟩ := body original.center.binder _ original.data.codeAt
  obtain ⟨_, methodRead, methodChart⟩ := branch.core _ original.data.methodAt
  obtain ⟨prepared, _, codes, methods⟩ := basedRead_rechecks source target converts change.rename.change
    original.data bodyRead bodyName methodRead methodChart
  have startChart : CoreChart change.rename.change original.center.start center.start := .member starts
  have oldChosen : SignatureSurface.Binding.fromPoint original.center.start = some original.center.binder := rfl
  have chosen := (startChart.point_chart oldChosen).binder_exact oldChosen
  refine ⟨_, ?_, .core (beta_coreChart (pointed change.rename.change original.center.binder) codes methods
    original.data.body original.data.converted prepared.body prepared.converted)⟩
  rw [RawTerm.elaborate]
  exact Option.bind_eq_some_iff.mpr ⟨center.code, center.codeAt, Option.bind_eq_some_iff.mpr
    ⟨center.member, center.memberAt, Option.map_eq_some_iff.mpr ⟨_, prepared.checkedBeta_replay chosen, rfl⟩⟩⟩

/-- Replay the full code computation witness using the existing typed
    native beta comparison. -/
theorem codeBeta (converts : ConversionReplay source.identity target.identity)
    {start motive method shiftedStart shiftedMotive shiftedMethod : RawTerm}
    (point : ValueReplay source target change start shiftedStart)
    (body : MotiveReplay source target change motive shiftedMotive)
    (branch : ValueReplay source target change method shiftedMethod) :
    ValueReplay source target change (.codeBeta start motive method)
      (.codeBeta shiftedStart shiftedMotive shiftedMethod) := by
  intro value accepted
  obtain ⟨first, firstAt, original, rfl⟩ := codeBeta_inverts source accepted
  obtain ⟨_, firstRead, firstName⟩ := point.code _ firstAt
  obtain ⟨_, bodyRead, bodyName⟩ := body (.codes first.name) _ original.codeAt
  obtain ⟨_, methodRead, methodChart⟩ := branch.core _ original.methodAt
  obtain ⟨later, found, chart⟩ := codeBeta_rechecks source target converts change.rename.change
    original firstRead firstName bodyRead bodyName methodRead methodChart
  exact ⟨.core later, found, .core chart⟩

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsRecursiveBasedReplay
