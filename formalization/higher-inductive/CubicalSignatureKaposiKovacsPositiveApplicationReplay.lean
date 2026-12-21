import CubicalSignatureKaposiKovacsMemberIdentityReplay
import CubicalSignatureMovingPositiveApplicationReplay

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsPositiveApplicationReplay

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureLexicalTypeClosure (Value TypeForm)
open SignatureFormedValueReplay (ValueChart coreReads)
open SignatureLexicalRecheckAssembly (ReadAgrees)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureKaposiKovacsMemberIdentityReplay (CoreReplay CodeReplay codeReplay_of_core)
open SignatureMovingPositiveApplicationReplay (positiveApply_replay)

universe u

noncomputable section

variable {old next : Scope.{u}} (source target : Host.{u})
  (change : Map next.total old.total) (converts : ConversionReplay source.identity target.identity)
  {function argument movedFunction movedArgument : RawTerm}
  (functionReplay : ReadAgrees (ValueChart change) (RawTerm.elaborate source old function)
    (RawTerm.elaborate target next movedFunction))
  (argumentReplay : ReadAgrees (ValueChart change) (RawTerm.elaborate source old argument)
    (RawTerm.elaborate target next movedArgument))

include converts functionReplay argumentReplay in
/-- Replay the actual positive application from its two proper child
    rechecks. The function chart carries its historical dependent
    product and the argument is converted at the actual selected domain. -/
theorem positiveApply_rechecks :
    ReadAgrees (ValueChart change) (RawTerm.elaborate source old (.positiveApply function argument))
      (RawTerm.elaborate target next (.positiveApply movedFunction movedArgument)) := by
  intro result checked
  obtain ⟨fn, input, fnAt, inputAt, run⟩ := (RawTerm.positive_apply_iff source old function argument result).mp checked
  obtain ⟨nextFn, nextFnAt, fnChart⟩ := functionReplay fn fnAt
  obtain ⟨nextInput, nextInputAt, inputChart⟩ := argumentReplay input inputAt
  obtain ⟨nextResult, cutAt, chart⟩ := positiveApply_replay source.identity target.identity converts change fnChart inputChart result run
  exact ⟨nextResult, (RawTerm.positive_apply_iff target next movedFunction movedArgument nextResult).mpr
    ⟨nextFn, nextInput, nextFnAt, nextInputAt, cutAt⟩, chart⟩

include converts functionReplay argumentReplay in
theorem positiveApply_core_rechecks :
    CoreReplay source target change (.positiveApply function argument) (.positiveApply movedFunction movedArgument) :=
  ReadAgrees.bind (positiveApply_rechecks source target change converts functionReplay argumentReplay)
    (fun _ _ chart => coreReads.erase chart)

include converts functionReplay argumentReplay in
theorem positiveApply_code_rechecks :
    CodeReplay source target change (.positiveApply function argument) (.positiveApply movedFunction movedArgument) :=
  codeReplay_of_core source target change
    (positiveApply_core_rechecks source target change converts functionReplay argumentReplay)

/-- Every successful native positive cut selects a historical large
    function. The erased core reader cannot supply its replay premise. -/
theorem function_erases_none {host : Host.{u}} {scope : Scope.{u}}
    {fn input result : Value scope.total} (cut : Value.positiveApply host.identity fn input = some result) :
    fn.eraseCore = none := by
  cases fn with
  | core _ => cases cut
  | bound type term over =>
    rcases type with ⟨base, formation, change⟩
    cases formation with
    | inductiveProduct _ _ => rfl
    | universeType | decoded _ | codeIdentity _ _ | externalProduct _ _ => cases cut

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsPositiveApplicationReplay
