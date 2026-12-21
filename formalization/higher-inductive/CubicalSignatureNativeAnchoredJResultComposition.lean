import CubicalSignatureNativeAnchoredJWholeResultReplay
import CubicalSignatureNativeWrittenProofGraphComposition

namespace NatCubical.Glue.Sections.SignatureNativeAnchoredJResultComposition

open ConstructorIdentityIntegration (NamedLine)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawSignature)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsRecursiveTermReplay (ApplicationReads)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureNativeAnchoredJCheckedRequests (Written Checked)
open SignatureNativeAnchoredJRequestReplay (Replayed)
open SignatureNativeAnchoredJWholeResultReplay (line line_rechecks tapeTrack tapeTrack_reads tapeTrack_end)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Morphism external)
open SignatureNativePrefixExternalBindings (externalMap)
open SignatureNativePrefixRawCodeElimination (FixedChart)
open SignatureNativeRawTapeCompiler (Tape)
open SignatureNativeWrittenProofGraphComposition (lexical_append)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths endpoint)

universe u

noncomputable section
set_option maxHeartbeats 1000000

private def readLine {host : Host.{u}} {scope : Scope.{u}} {written : Written} (checked : Checked host scope written) :
    Map scope.total (paths Russell.decoded.{u}.total) :=
  ⟨(line checked).value, (line checked).natural⟩

variable {B : Context.{u}} {P Q R : Prefix B} {host : Host.{u}} {first mid last : Scope.{u}}
  {origin : Site P.paths first} {middle : Site Q.paths mid} {finish : Site R.paths last}
  {leading suffix : RawSignature} (initial : Tape host origin leading middle) (later : Tape host middle suffix finish)
  {written : Written} (checked : Checked host first written)
  (onePass : Replayed (target := host) (initial.append later).replay.move checked)
  (firstRead : Replayed (target := host) initial.replay.move checked)
  (secondRead : Replayed (target := host) later.replay.move firstRead.checked)
  {Admits : ∀ {next old : Context.{u}}, Map next old → Prop}
  (converts : ConversionReplay host.identity host.identity) (kernel : Kernel host host Admits)
  (applications : ApplicationReads host host Admits)
  (firstIdentity : Admits (Map.identityMap first.base)) (midIdentity : Admits (Map.identityMap mid.base))

include converts kernel applications firstIdentity midIdentity in
/-- Independently rechecked one-pass and split suffixes have the same entire result line after lexical composition. -/
theorem line_append : line onePass.checked = line secondRead.checked := by
  calc
    _ = (line checked).substitute (initial.append later).replay.move.rename.change :=
      line_rechecks _ checked onePass converts kernel applications ((initial.append later).replay_admitted firstIdentity)
    _ = (line checked).substitute (later.replay.move.rename.change.thenMap initial.replay.move.rename.change) :=
      congrArg (line checked).substitute (lexical_append initial later)
    _ = ((line checked).substitute initial.replay.move.rename.change).substitute later.replay.move.rename.change := rfl
    _ = (line firstRead.checked).substitute later.replay.move.rename.change :=
      congrArg (·.substitute later.replay.move.rename.change)
        (line_rechecks _ checked firstRead converts kernel applications (initial.replay_admitted firstIdentity)).symm
    _ = line secondRead.checked :=
      (line_rechecks _ firstRead.checked secondRead converts kernel applications (later.replay_admitted midIdentity)).symm

variable (fixed : FixedChart origin)

/-- Transport the already strict whole-result track through the second actual arity map. -/
def splitTrack : Morphism finish.input (external R.paths (paths Russell.decoded.{u}.total)) :=
  later.replay.comparison.arity.thenMap (later.replay.restriction.morphism (tapeTrack initial checked fixed))

include converts kernel applications firstIdentity midIdentity in
theorem splitTrack_reads (X : R.models.Obj) : (splitTrack initial later checked fixed).map X =
    (finish.chart X).thenMap (readLine secondRead.checked) := by
  let restriction := later.replay.restriction
  let actual := later.replay.comparison
  change (actual.arity.map X).thenMap ((tapeTrack initial checked fixed).map (restriction.functor.obj X)) = _
  rw [tapeTrack_reads initial checked fixed firstRead converts kernel applications firstIdentity]
  have whole := line_rechecks later.replay.move firstRead.checked secondRead converts kernel applications
    (later.replay_admitted midIdentity)
  have moves : readLine secondRead.checked = later.replay.move.rename.change.thenMap (readLine firstRead.checked) :=
    Map.equal_of_apply_eq fun p => congrArg (fun l => l.value p) whole
  exact (congrArg (fun m => m.thenMap (readLine firstRead.checked)) (actual.lexical X).symm).trans
    (congrArg (finish.chart X).thenMap moves.symm)

include onePass firstRead secondRead converts kernel applications firstIdentity midIdentity in
/-- The two strict whole-result arity morphisms agree, including their action on entire native trajectories. -/
theorem tapeTrack_append : tapeTrack (initial.append later) checked fixed = splitTrack initial later checked fixed := by
  apply Morphism.ext
  funext X
  exact (tapeTrack_reads (initial.append later) checked fixed onePass converts kernel applications firstIdentity X).trans
    ((congrArg (fun (l : NamedLine last.total Russell.decoded.{u}.total) =>
        (finish.chart X).thenMap (⟨l.value, l.natural⟩ : Map last.total (paths Russell.decoded.{u}.total)))
      (line_append initial later checked onePass firstRead secondRead converts kernel applications firstIdentity midIdentity)).trans
      (splitTrack_reads initial later checked firstRead secondRead converts kernel applications firstIdentity midIdentity fixed X).symm)

end
end NatCubical.Glue.Sections.SignatureNativeAnchoredJResultComposition
