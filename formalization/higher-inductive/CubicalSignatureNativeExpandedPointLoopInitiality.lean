import CubicalSignatureNativeExpandedPointLoopEquivalence
import CubicalSignatureNativeExpandedPointCircleModel

namespace NatCubical.Glue.Sections.SignatureNativeExpandedPointLoopInitiality

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host)
open SignatureNativeCheckedGuardedTelescope (Stage)
open SignatureNativeExpandedAttachmentDownstream (Reflexive)
open SignatureNativeExpandedPointLoopWrite (native)
open SignatureNativeExpandedPointLoopRead (read read_write)
open SignatureNativeExpandedPointLoopEquivalence (localized)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open GuardedCarrierReflection
open GuardedDerivedInitiality (Initial)

universe u

noncomputable section

variable {B : Context.{u}} (stage : Stage (B := B)) (host : Host.{u}) (reflexive : Reflexive host)

private abbrev raw := SignatureNativeExpandedRawCircleInitiality.model stage.old stage.center

/-- Complete the actual circle and write its entire loop into the
    unannotated identity continuation after the empty-code point. -/
def model : (native stage.old host reflexive).models.Obj :=
  (localized stage.old host reflexive).forward.obj (raw stage)

theorem model_exact : model stage host reflexive =
    SignatureNativeExpandedPointCircleModel.model stage host reflexive := rfl

theorem earlier_model : (model stage host reflexive).old.old = stage.center := rfl

theorem reads :
    read stage.old host reflexive (model stage host reflexive) = raw stage :=
  read_write stage.old host reflexive (raw stage)

/-- The written point-and-loop continuation has an initial object in
    the original marked localization over the given earlier prefix. -/
def initial :
    Initial (D := Localization.category (D := (native stage.old host reflexive).models)
      (native stage.old host reflexive).Marked) (model stage host reflexive) :=
  (localized stage.old host reflexive).initialForward
    (SignatureNativeExpandedRawCircleInitiality.initial stage.old stage.initial)

end
end NatCubical.Glue.Sections.SignatureNativeExpandedPointLoopInitiality
