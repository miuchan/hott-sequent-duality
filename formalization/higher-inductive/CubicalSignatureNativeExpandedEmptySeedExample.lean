import CubicalSignatureNativeExpandedAttachmentDownstream
import CubicalSignatureNativeEmptySeedContinuationExample

namespace NatCubical.Glue.Sections.SignatureNativeExpandedEmptySeedExample

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host RawTerm checkSignature)
open SignatureSurface (Term)
open SignatureNativeCheckedGuardedTelescope (Stage)
open SignatureNativeEmptySeedContinuationExample (head reachedModel freshPoint)
open SignatureNativeExpandedAttachmentSite
open SignatureNativeExpandedAttachmentDownstream (Reflexive identitySource identityForm expanded_signature_checked reflexivityValue reflexivity_checked)
open SignatureNativeAlgebraFieldMaps (CodeEntry)
open SignatureNativeGuardedCellCorners (onePoint)
open SignatureNativeCodeLineInitiality (emptyFamily)
open SignatureNativePrefixCodeLineEndpointPaths (readSame)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels

universe u

noncomputable section

variable {B : Context.{u}} (stage : Stage (B := B)) (host : Host.{u}) (reflexive : Reflexive host)

private abbrev original := head stage.old host
private abbrev free := reachedModel host stage

private def oldEntry : CodeEntry (original stage host).terminalScope 0 where
  code := Term.named (emptyFamily onePoint.{u+1}).classify
  value := .core (.code (Term.named (emptyFamily onePoint.{u+1}).classify))
  lookup := rfl
  erased := rfl

/-- The previous code remains empty at the very same reached free
    model. It lives at its exact shifted original address two. -/
theorem old_code_still_empty :
    Russell.decodeFibrant (((memberSite (original stage host)).chart (free stage host)).thenMap
      (previousEntry (original stage host) (oldEntry stage host)).code.name) = emptyFamily onePoint.{u+1} :=
  (congrArg Russell.decodeFibrant (previous_code_reads (original stage host) (oldEntry stage host) (free stage host))).trans
    (Russell.decodeFibrant_classify (emptyFamily onePoint.{u+1}))

theorem old_code_checked : RawTerm.code host (memberScope (original stage host)) (.variable 2) =
    some (previousEntry (original stage host) (oldEntry stage host)).code :=
  (previousEntry (original stage host) (oldEntry stage host)).read host

/-- The new lexical point decodes to the exact chosen constructor
    proved to exist in the original empty-seed obstruction. -/
theorem selected_point :
    ((SignatureNativePrefixDecodedMemberSites.includeTotal (chosen (original stage host))
      (chosenMotion (original stage host))
      (SignatureNativeSmallAttachmentPrefix.weakenMap
        (SignatureNativeGuardedAttachmentCandidates.attachment (SignatureNativeCheckedGuardedTelescope.rule (original stage host)))
        (SignatureNativeSmallAttachmentPrefix.guardedMotion (SignatureNativeCheckedGuardedTelescope.rule (original stage host)))
        (SignatureNativeCheckedGuardedTelescope.rule (original stage host)).result)).map (free stage host)).apply
          (((actualMember (original stage host)).map (free stage host)).apply PUnit.unit) =
    freshPoint host stage :=
  congrArg (fun map => (map.map (free stage host)).apply (d := 0) PUnit.unit) (actualMember_reads (original stage host))

private theorem expanded_decoded :
    Russell.decodeFibrant (((memberSite (original stage host)).chart (free stage host)).thenMap
      (expandedEntry (original stage host)).code.name) = ((expanded (original stage host)).family (free stage host)) :=
  (congrArg Russell.decodeFibrant (expanded_code_reads (original stage host) (free stage host))).trans
    (Russell.decodeFibrant_classify ((expanded (original stage host)).family (free stage host)))

/-- The expanded variable one decodes to an inhabited family at the
    same free model whose previous variable two remains empty. -/
def new_inhabitant :
    (Russell.decodeFibrant (((memberSite (original stage host)).chart (free stage host)).thenMap
      (expandedEntry (original stage host)).code.name)).family.total.At 0 :=
  (readSame (expanded_decoded stage host)).apply (((actualMember (original stage host)).map (free stage host)).apply PUnit.unit)

/-- On the original empty-seed example the expanded profile accepts
    the actual new point and its downstream dependent identity. -/
theorem accepted_expansion :
    checkSignature host (original stage host).terminalScope
      [.typeUniverse, .decode (.variable 0), .decode identitySource] =
      some ((memberScope (original stage host)).bind (identityForm (original stage host) reflexive)) :=
  expanded_signature_checked (original stage host) reflexive

def downstreamProof := reflexivityValue (original stage host) reflexive

theorem checks_downstream_proof :
    RawTerm.elaborate host (memberScope (original stage host)) (.memberRefl (.variable 1) (.variable 0)) =
      some (downstreamProof stage host reflexive).value.lexical :=
  reflexivity_checked (original stage host) reflexive

end
end NatCubical.Glue.Sections.SignatureNativeExpandedEmptySeedExample
