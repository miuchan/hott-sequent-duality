import CubicalSignatureNativeExpandedAttachmentIdentity
import CubicalSignatureNativeExpandedEmptySeedExample

namespace NatCubical.Glue.Sections.SignatureNativeExpandedFreeSeedIdentity

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host RawTerm)
open SignatureLexicalChartReindex (observeMember)
open SignatureNativeCheckedGuardedTelescope (Stage)
open SignatureNativeEmptySeedContinuationExample (head reachedModel site)
open SignatureNativeExpandedAttachmentSite (memberScope memberSite)
open SignatureNativeExpandedAttachmentDownstream (Reflexive identitySource reflexivityValue)
open SignatureNativeExpandedAttachmentIdentity
open SignatureNativePrefixGuardedEndpointSource (fresh fresh_checks)
open SignatureNativeRawTapeCompiler (compile)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels

universe u

noncomputable section

variable {B : Context.{u}} (stage : Stage (B := B)) (host : Host.{u}) (reflexive : Reflexive host)

private abbrev point := head stage.old host
private def support : stage.old.Supported (point stage host).result :=
  stage.old.generated_supported (site stage.old).generated

/-- The raw identity declaration compiles on the actual opened result
    of the point attachment whose original seed code was empty. -/
theorem raw_compiles :
    (compile (resolver (point stage host) reflexive (support stage host)) (memberSite (point stage host))
      (start (point stage host) reflexive (support stage host)) [.decode identitySource]).isSome :=
  compiles (point stage host) reflexive (support stage host)

/-- The earlier canonical free model carries an actual next-prefix
    model with the new checked proof chosen by its original reflexivity. -/
def model : (next (point stage host) reflexive (support stage host)).models.Obj :=
  atReflexivity (point stage host) reflexive (support stage host) (reachedModel host stage)

theorem retains_free_seed : (model stage host reflexive).old = reachedModel host stage := rfl

theorem fresh_checks_exact :
    (RawTerm.elaborate host ((memberScope (point stage host)).bind (rawHead (point stage host) reflexive (support stage host)).formation)
      (.variable 0)).bind SignatureLexicalTypeClosure.Value.eraseCore =
      some (.member _ (fresh (identity (point stage host) reflexive))) :=
  fresh_checks (identity (point stage host) reflexive)

/-- The fresh field in the actual continued checker reflects the
    entire proof at the earlier free seed, in every cubical degree. -/
theorem fresh_reads_exact :
    ((continuation (point stage host) reflexive (support stage host)).chart (model stage host reflexive)).thenMap
      (observeMember (fresh (identity (point stage host) reflexive))) =
      ((memberSite (point stage host)).chart (reachedModel host stage)).thenMap
        (observeMember (reflexivityValue (point stage host) reflexive).value.member) :=
  reads_reflexivity (point stage host) reflexive (support stage host) (reachedModel host stage)

end
end NatCubical.Glue.Sections.SignatureNativeExpandedFreeSeedIdentity
