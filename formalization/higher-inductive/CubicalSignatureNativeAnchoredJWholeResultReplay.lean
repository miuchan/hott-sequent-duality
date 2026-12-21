import CubicalSignatureNativeAnchoredJRequestReplay

namespace NatCubical.Glue.Sections.SignatureNativeAnchoredJWholeResultReplay

open ConstructorIdentityIntegration (NamedLine)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawSignature RawTerm)
open SignatureKaposiKovacsRawRenaming (term)
open SignatureKaposiKovacsScopedVariableReplay (Renaming)
open SignatureKaposiKovacsExternalParameterReplay (ScopeChange)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsRecursiveTermReplay (ApplicationReads rechecks)
open SignatureKaposiKovacsRecursiveBasedReplay (MotiveReplay codeJ_whole)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureNativeAnchoredJCheckedRequests (Written Checked CoveredChart)
open SignatureNativeAnchoredJRequestReplay (Replayed rename)
open SignatureNativeCheckedJLine (Read read)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Morphism external)
open SignatureNativePrefixExternalBindings (externalMap)
open SignatureNativePrefixRawCodeElimination (FixedChart)
open SignatureNativePrefixSharedResolutions (Resolution)
open SignatureNativeRawTapeCompiler (Tape)
open SignatureNativeUniformArityDescent (ConstantOnFibres descend descend_reads)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths endpoint)

universe u

noncomputable section
set_option maxHeartbeats 1000000

private abbrev writtenJ (written : Written) : RawTerm :=
  .codeJ written.start written.motive written.method written.reached written.proof

/-- The result track is the original native kernel line of the actually accepted call. -/
def line {host : Host.{u}} {scope : Scope.{u}} {written : Written} (found : Checked host scope written) :
    NamedLine scope.total Russell.decoded.{u}.total :=
  (Read.ofCode found.call).line

private def lineMap {host : Host.{u}} {scope : Scope.{u}} {written : Written} (found : Checked host scope written) :
    Map scope.total (paths Russell.decoded.{u}.total) := ⟨(line found).value, (line found).natural⟩

private theorem lineMap_end {host : Host.{u}} {scope : Scope.{u}} {written : Written} (found : Checked host scope written)
    (side : Bool) : (lineMap found).thenMap (endpoint Russell.decoded.{u}.total side) = (line found).endpoint side :=
  Map.equal_of_apply_eq fun p => (line found).end_at p side

theorem line_rechecks {source target : Host.{u}} {first later : Scope.{u}} (move : ScopeChange first later)
    {written : Written} (before : Checked source first written) (after : Replayed (target := target) move before)
    {Admits : ∀ {next old : Context.{u}}, Map next old → Prop}
    (converts : ConversionReplay source.identity target.identity) (kernel : Kernel source target Admits)
    (applications : ApplicationReads source target Admits) (admitted : Admits move.base) :
    line after.checked = (line before).substitute move.rename.change := by
  have motives : MotiveReplay source target move written.motive (term (Renaming.underIndex move.rename.index) written.motive) :=
    fun binder => (rechecks converts kernel applications written.motive (move.underMotive binder) admitted).code
  obtain ⟨beforeTrace, afterTrace, beforeAt, afterAt, _, whole⟩ := codeJ_whole source target move converts
    (rechecks converts kernel applications written.start move admitted)
    motives
    (rechecks converts kernel applications written.method move admitted)
    (rechecks converts kernel applications written.reached move admitted)
    (rechecks converts kernel applications written.proof move admitted) before.call.checks
  have old : read source first (writtenJ written) = some (.ofCode before.call) :=
    congrArg (Option.map Read.ofCode) before.call.replays
  have later : read target _ (writtenJ (rename move.rename.index written)) = some (.ofCode after.checked.call) :=
    congrArg (Option.map Read.ofCode) after.checked.call.replays
  have firstEq := Option.some.inj (beforeAt.symm.trans old)
  have nextEq := Option.some.inj (afterAt.symm.trans later)
  rw [firstEq, nextEq] at whole
  exact whole

section ExactCover

variable {B : Context.{u}} {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope}
  (cover : Resolution site.input) (chart : CoveredChart cover)

private theorem chart_constant : ConstantOnFibres cover.toArgument chart.lexical := by
  intro X d a b same
  rw [chart.reads X]
  exact congrArg (site.chart X).apply same

/-- Descend the actual earlier lexical chart once and reuse it for the entire result line. -/
def fixedOfCover : FixedChart site where
  lexical := descend cover chart.lexical (chart_constant cover chart)
  names X := by
    let choice := (cover.uniform X).contractedFibres
    exact (descend_reads cover chart.lexical (chart_constant cover chart) X choice.centre
      (Map.equal_of_apply_eq choice.sectionAt)).trans
      ((congrArg choice.centre.thenMap (chart.reads X)).trans
        (Map.equal_of_apply_eq fun p => congrArg (site.chart X).apply (choice.sectionAt p)))

end ExactCover

section Tape

variable {B : Context.{u}} {P Q : Prefix B} {host : Host.{u}} {first later : Scope.{u}}
  {site : Site P.paths first} {finish : Site Q.paths later} {suffix : RawSignature}
  (tape : Tape host site suffix finish) {written : Written} (before : Checked host first written) (fixed : FixedChart site)

private abbrev earlierTrack := fixed.lexical.thenMap (externalMap (lineMap before))

/-- The actual suffix transports the whole selected result line as a strict arity morphism. -/
def tapeTrack : Morphism finish.input (external Q.paths (paths Russell.decoded.{u}.total)) :=
  tape.replay.comparison.arity.thenMap (tape.replay.restriction.morphism (earlierTrack before fixed))

variable (after : Replayed (target := host) tape.replay.move before)
  {Admits : ∀ {next old : Context.{u}}, Map next old → Prop}
  (converts : ConversionReplay host.identity host.identity) (kernel : Kernel host host Admits)
  (applications : ApplicationReads host host Admits) (identity : Admits (Map.identityMap first.base))

include converts kernel applications identity in
theorem tapeTrack_reads (X : Q.models.Obj) : (tapeTrack tape before fixed).map X =
    (finish.chart X).thenMap (lineMap after.checked) := by
  let chart := tape.replay.comparison
  have lexical := chart.lexical X
  have whole := line_rechecks tape.replay.move before after converts kernel applications (tape.replay_admitted identity)
  have wholeMap : lineMap after.checked = tape.replay.move.rename.change.thenMap (lineMap before) :=
    Map.equal_of_apply_eq fun p => congrArg (fun l => l.value p) whole
  change (chart.arity.map X).thenMap ((fixed.lexical.map (tape.replay.restriction.functor.obj X)).thenMap (lineMap before)) = _
  rw [fixed.names]
  exact (congrArg (fun m => m.thenMap (lineMap before)) lexical.symm).trans
    (congrArg (finish.chart X).thenMap wholeMap.symm)

include converts kernel applications identity in
theorem tapeTrack_end (X : Q.models.Obj) (side : Bool) :
    ((tapeTrack tape before fixed).map X).thenMap (endpoint Russell.decoded.{u}.total side) =
      (finish.chart X).thenMap ((line after.checked).endpoint side) :=
  (congrArg (fun m => m.thenMap (endpoint Russell.decoded.{u}.total side))
    (tapeTrack_reads tape before fixed after converts kernel applications identity X)).trans
    (congrArg (finish.chart X).thenMap (lineMap_end after.checked side))

end Tape

end
end NatCubical.Glue.Sections.SignatureNativeAnchoredJWholeResultReplay
