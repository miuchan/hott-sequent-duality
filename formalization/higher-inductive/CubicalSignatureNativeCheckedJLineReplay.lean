import CubicalSignatureNativeCheckedJLine
import CubicalSignatureFormedJKernelReplay
import CubicalSignatureFormedMotiveReplay

namespace NatCubical.Glue.Sections.SignatureNativeCheckedJLineReplay

open BoundSides (CubeSub)
open BasedIdentity (PointedMap)
open ConstructorIdentityIntegration (NamedLine)
open SignatureIdentityCompiler (Binder Context MotiveJudgement)
open SignatureSurface (Synthesized Term)
open SignatureLexicalTypeClosure (Value)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedTermIdentity (BasedRead JRead readJ)
open SignatureBasedJReplay (KernelResult)
open SignatureBasedSourceReindex (binderOf pointed motiveMap universeRead values_read kernel_output)
open SignatureFormedValueReplay (CoreChart)
open SignatureFormedMotiveReplay (motive_replays)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureNativeCheckedJLine

universe u

noncomputable section

private theorem line_ext {S T : Context.{u}} {first next : NamedLine S T}
    (whole : ∀ {d} (point : S.At d), first.value point = next.value point) : first = next := by
  have names : @first.value = @next.value := funext fun _ => funext whole
  have ends : first.endpoint = next.endpoint := funext fun side => Map.equal_of_apply_eq fun point =>
    (first.end_at point side).symm.trans
      ((congrArg (fun value => T.restrict value (CubeSub.close side)) (whole point)).trans (next.end_at point side))
  cases first
  cases next
  cases names
  cases ends
  rfl

section KernelComparison

variable {Γ Δ : Context.{u}} {change : Map Δ Γ} {first : Binder Γ} {next : Binder Δ}
  (base : PointedMap next.pointed first.pointed change)
  {old : MotiveJudgement first} {new : MotiveJudgement next}
  (original : KernelResult old) (moved : KernelResult new)

/-- Comparing the five actual input reads determines the whole J line in
    the common Russell total family, at every cube and every restriction. -/
theorem line_along (codes : base.basedMap.thenMap old.code = new.code)
    (methods : new.method.thenMap (universeRead new.code) =
      (change.thenMap old.method).thenMap (universeRead old.code))
    (arguments : moved.arguments.identity.thenMap base.basedMap = change.thenMap original.arguments.identity) :
    Kernel.line moved = (Kernel.line original).substitute change := by
  apply line_ext
  intro d parameter
  let point := moved.arguments.identity.apply parameter
  let comparison := motiveMap base old new codes methods
  have chart := congrArg (fun map => map.apply (new.decoded.motive.filler point)) (values_read base old new codes)
  have same := congrArg (fun map => map.apply parameter) arguments
  exact chart.symm.trans (congrArg (universeRead old.code).apply
    ((comparison.filler point).trans (congrArg old.decoded.motive.filler same)))

theorem code_along (codes : base.basedMap.thenMap old.code = new.code)
    (methods : new.method.thenMap (universeRead new.code) =
      (change.thenMap old.method).thenMap (universeRead old.code))
    (arguments : moved.arguments.identity.thenMap base.basedMap = change.thenMap original.arguments.identity) :
    Kernel.codeLine moved = (Kernel.codeLine original).substitute change :=
  congrArg (fun named => named.map Russell.decoded.projection) (line_along base original moved codes methods arguments)

/-- The exact source-level output comparison is the upper endpoint of the
    whole-line comparison, with the type read in the same universe chart. -/
theorem result_along (whole : Kernel.line moved = (Kernel.line original).substitute change) :
    CoreChart change original.output moved.output := by
  rw [kernel_output original, kernel_output moved]
  apply CoreChart.member
  constructor
  · have ends := congrArg (fun named => (named.map Russell.decoded.projection).endpoint true) whole
    exact (Kernel.upper_code moved).symm.trans (ends.trans (congrArg change.thenMap (Kernel.upper_code original)))
  · exact congrArg (fun named => named.endpoint true) whole

end KernelComparison

section ReadComparison

variable {sourceHost targetHost : Host.{u}} {before after : Scope.{u}} {change : Map after.total before.total}
  {start : Synthesized before.total} {nextStart nextMethod nextEndpoint nextProof : Synthesized after.total}
  {motive method endpoint proof nextMotive nextBranch nextEnd nextPath : RawTerm}
  (original : JRead sourceHost before start motive method endpoint proof)

/-- Re-run the native checker for the original J constructor from independent
    accepted child reads. The opened child uses the actual inferred binder.
    The target method conversion and kernel read are consequences of the
    host conversion law and the individual child charts. -/
theorem recheck (converts : ConversionReplay sourceHost.identity targetHost.identity)
    (startChart : CoreChart change start nextStart)
    {type : Term (binderOf change original.binder).scope russellUniverse.{u}}
    (motiveAt : RawTerm.code targetHost (after.underMotive (binderOf change original.binder)) nextMotive = some type)
    (motiveChart : CoreChart (pointed change original.binder).basedMap (.code original.premises.code) (.code type))
    (methodAt : (RawTerm.elaborate targetHost after nextBranch).bind Value.eraseCore = some nextMethod)
    (methodChart : CoreChart change original.premises.method nextMethod)
    (endpointAt : (RawTerm.elaborate targetHost after nextEnd).bind Value.eraseCore = some nextEndpoint)
    (endpointChart : CoreChart change original.endpoint nextEndpoint)
    (proofAt : (RawTerm.elaborate targetHost after nextPath).bind Value.eraseCore = some nextProof)
    (proofChart : CoreChart change original.proof nextProof) :
    ∃ moved : JRead targetHost after nextStart nextMotive nextBranch nextEnd nextPath,
      readJ targetHost after nextStart nextMotive nextBranch nextEnd nextPath = some moved ∧
      Kernel.line moved.result = (Kernel.line original.result).substitute change := by
  let base := pointed change original.binder
  have binds := (startChart.point_chart original.inferred).binder_exact original.inferred
  obtain ⟨⟨data, body, branch⟩, prepared, codes, methods⟩ :=
    motive_replays sourceHost.identity targetHost.identity converts base motiveChart methodChart original.premises.prepared
  obtain ⟨result, found, arguments⟩ := SignatureFormedJKernelReplay.kernel_recheck sourceHost.identity
    targetHost.identity converts change startChart endpointChart proofChart original.inferred binds
    original.premises.data original.premises.body original.premises.converted data body branch original.kernelAt
  let selected : BasedRead targetHost after (binderOf change original.binder) nextMotive nextBranch :=
    ⟨type, motiveAt, nextMethod, methodAt, data, body, branch, prepared⟩
  let moved : JRead targetHost after nextStart nextMotive nextBranch nextEnd nextPath :=
    ⟨_, binds, selected, nextEndpoint, endpointAt, nextProof, proofAt, result, found⟩
  exact ⟨moved, moved.replay, line_along base original.result result codes methods arguments⟩

end ReadComparison

end
end NatCubical.Glue.Sections.SignatureNativeCheckedJLineReplay
