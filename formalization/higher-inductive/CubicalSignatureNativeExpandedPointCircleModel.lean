import CubicalSignatureNativeExpandedPointLoopWrite
import CubicalSignatureNativeExpandedRawCircleInitiality

namespace NatCubical.Glue.Sections.SignatureNativeExpandedPointCircleModel

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host RawTerm)
open SignatureSurface (Term)
open SignatureNativeEmptySeedContinuationExample (head site)
open SignatureNativeExpandedAttachmentSite (memberScope memberSite previousEntry previous_code_reads)
open SignatureNativeExpandedAttachmentIdentity (rawHead declaration identity continuation)
open SignatureNativePrefixGuardedEndpointSource (bind_old formed)
open SignatureNativeAlgebraFieldMaps (CodeEntry)
open SignatureKaposiKovacsDisplayedTelescope (baseProjection)
open SignatureNativeGuardedCellCorners (onePoint)
open SignatureNativeCodeLineInitiality (emptyFamily)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open SignatureNativeCheckedGuardedTelescope (Stage)
open SignatureNativeExpandedAttachmentDownstream (Reflexive)
open SignatureNativeExpandedPointLoopWrite (native write)

universe u

noncomputable section

variable {B : Context.{u}} (stage : Stage (B := B)) (host : Host.{u}) (reflexive : Reflexive host)

private abbrev completed := SignatureNativeExpandedRawCircleInitiality.model stage.old stage.center

/-- The interpreted identity continuation supports an arbitrary raw
    circle, in particular the actual free relative Kan completion. -/
def model : (native stage.old host reflexive).models.Obj :=
  write stage.old host reflexive (completed stage)

theorem earlier_model : (model stage host reflexive).old.old = stage.center := rfl

private abbrev first := head stage.old host
private def support : stage.old.Supported (first stage host).result :=
  stage.old.generated_supported (site stage.old).generated

private def seedEntry : CodeEntry (first stage host).terminalScope 0 where
  code := Term.named (emptyFamily onePoint.{u+1}).classify
  value := .core (.code (Term.named (emptyFamily onePoint.{u+1}).classify))
  lookup := rfl
  erased := rfl

private abbrev prior := previousEntry (first stage host) (seedEntry stage host)
private abbrev terminal := rawHead (first stage host) reflexive (support stage host)

private def oldCode : CodeEntry ((memberScope (first stage host)).bind (terminal stage host reflexive).formation) 3 :=
  (prior stage host).weaken (terminal stage host reflexive).formation

/-- The original seed code can still be checked at its actual shifted
    address beyond the circle's new lexical proof. -/
theorem old_code_checked :
    RawTerm.code host ((memberScope (first stage host)).bind (terminal stage host reflexive).formation)
      (.variable 3) = some (oldCode stage host reflexive).code :=
  (oldCode stage host reflexive).read host

/-- The complete continued chart at the circle model still interprets
    the original lexical code by the exact empty family. -/
theorem old_code_empty :
    Russell.decodeFibrant (((continuation (first stage host) reflexive (support stage host)).chart (model stage host reflexive)).thenMap
      (oldCode stage host reflexive).code.name) = emptyFamily onePoint.{u+1} := by
  let n := model stage host reflexive
  let decl := declaration (first stage host) reflexive (support stage host)
  let finishSite := continuation (first stage host) reflexive (support stage host)
  have shift := (prior stage host).weaken_name (terminal stage host reflexive).formation
  have forgot := bind_old decl.declaration n
  have read : ((finishSite.chart n).thenMap (oldCode stage host reflexive).code.name) =
      (emptyFamily onePoint.{u+1}).classify :=
    (congrArg (finishSite.chart n).thenMap shift).trans
      ((congrArg (fun map => map.thenMap (prior stage host).code.name) forgot).trans
        (previous_code_reads (first stage host) (seedEntry stage host) n.old))
  exact (congrArg Russell.decodeFibrant read).trans (Russell.decodeFibrant_classify (emptyFamily onePoint.{u+1}))

end
end NatCubical.Glue.Sections.SignatureNativeExpandedPointCircleModel
