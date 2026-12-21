import CubicalSignatureNativeRawLocalizedTelescopeInitiality
import CubicalSignatureNativeExpandedPointLoopInitiality

namespace NatCubical.Glue.Sections.SignatureNativeLocalizedLoopUniverseExample

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host RawSignature checkSignature)
open SignatureNativeCheckedGuardedTelescope (Stage)
open SignatureNativeEmptySeedContinuationExample (head)
open SignatureNativeExpandedAttachmentDownstream (Reflexive identitySource)
open SignatureNativeExpandedAttachmentSite (memberSite)
open SignatureNativeExpandedAttachmentIdentity (rawHead continuation resolver start)
open SignatureNativeRawTapeCompiler (Tape Result compile readHead)
open SignatureNativeRawLocalizedTelescopeInitiality (Model InitialCompilation appendUniverses)

universe u

noncomputable section

variable {B : Context.{u}} (stage : Stage (B := B)) (host : Host.{u}) (reflexive : Reflexive host)

private abbrev pointHead := head stage.old host
private abbrev supported : stage.old.Supported (pointHead stage host).result :=
  SignatureNativeExpandedPointLoopWrite.support stage.old host
private abbrev driver := resolver (pointHead stage host) reflexive (supported stage host)
private abbrev pointSite := memberSite (pointHead stage host)
private abbrev initialState := start (pointHead stage host) reflexive (supported stage host)
private abbrev identityHead := rawHead (pointHead stage host) reflexive (supported stage host)
private abbrev afterLoop := continuation (pointHead stage host) reflexive (supported stage host)
private abbrev written : RawSignature := [.decode identitySource]

private def loopTape : Tape host (pointSite stage host) written (afterLoop stage host reflexive) :=
  .cons (identityHead stage host reflexive) (.nil (afterLoop stage host reflexive))

private def loopResult : Result (driver stage host reflexive) (pointSite stage host) written :=
  ⟨_, _, afterLoop stage host reflexive, loopTape stage host reflexive,
    (loopTape stage host reflexive).finalState (driver stage host reflexive) (initialState stage host reflexive)⟩

private theorem compilesLoop :
    compile (driver stage host reflexive) (pointSite stage host) (initialState stage host reflexive) written =
      some (loopResult stage host reflexive) :=
  (loopTape stage host reflexive).compile_replays (driver stage host reflexive) (initialState stage host reflexive)
    ⟨by rfl, True.intro⟩

private def loopModel : Model (loopResult stage host reflexive).finalPrefix :=
  ⟨SignatureNativeExpandedPointLoopInitiality.model stage host reflexive,
    SignatureNativeExpandedPointLoopInitiality.initial stage host reflexive⟩

/-- The written identity at the selected point can be followed by any
    number of universe declarations. The certificate uses the completed
    inhabited loop model and the final category returned by the compiler. -/
def run (length : Nat) :
    InitialCompilation (driver stage host reflexive) (pointSite stage host) (initialState stage host reflexive)
      (written ++ List.replicate length .typeUniverse) :=
  appendUniverses (driver stage host reflexive) (initialState stage host reflexive)
    (compilesLoop stage host reflexive) (loopModel stage host reflexive) length

theorem checks (length : Nat) :
    checkSignature host (SignatureNativeExpandedAttachmentSite.memberScope (pointHead stage host))
      (written ++ List.replicate length .typeUniverse) = some (run stage host reflexive length).result.finalScope :=
  (run stage host reflexive length).result.tape.checks

theorem retainsLoop :
    (run stage host reflexive 1).model.object.old = SignatureNativeExpandedPointLoopInitiality.model stage host reflexive :=
  rfl

end
end NatCubical.Glue.Sections.SignatureNativeLocalizedLoopUniverseExample
