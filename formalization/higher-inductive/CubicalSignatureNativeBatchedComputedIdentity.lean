import CubicalSignatureNativeInstalledCodeArityDescent
import CubicalSignatureNativeRawInstalledLocalizedCodeJ
import CubicalSignatureNativeCodeJIdentityMotive
import CubicalSignatureNativeMotiveUniverseSpines
import CubicalSignatureNativeMotiveDecodedSpines

namespace NatCubical.Glue.Sections.SignatureNativeBatchedComputedIdentity

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsRecursiveTermReplay (ApplicationReads)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeCodeSlotResolver (Choices)
open SignatureNativeRawMemberSlotIdentityCompiler (State readAtState readMemberAtState)
open SignatureNativeRawComputedJInstallation (Checked)
open SignatureNativeInstalledCodeArityDescent (readBatched)
open SignatureNativeBatchedCodeJApplication (Prepare)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {Admits : ∀ {next old : Context.{u}}, Map next old → Prop}
  (choices : Choices B host)
  (converts : ConversionReplay host.identity host.identity) (external : Kernel host host Admits)
  (applications : ApplicationReads host host Admits) (identity : ∀ base : Context.{u}, Admits (Map.identityMap base))
  (state : State host site)

private abbrev readMember := readMemberAtState choices converts external applications state

/-- Prepare actual code-J arguments using the same installed proof,
    motive, and reached function tables as the ordinary localized reader. -/
def prepare : Prepare host site := fun {_ _ _ _ _} found =>
  SignatureNativeRawInstalledLocalizedCodeJ.prepareProof choices state.codes state.certificates
    state.codePathSpines (readMember choices converts external applications state) (readMember choices converts external applications state)
    (fun {_ _ _ _ _ _} call center openedCodes =>
      SignatureNativeCodeJIdentityMotive.readAtWithTables converts external applications call center openedCodes
        (readMember choices converts external applications state) (identity scope.base)
        (SignatureNativeMotiveUniverseSpines.openedFunctions center state.universeSpines)
        (SignatureNativeMotiveDecodedSpines.openedFunctions center state.decodedSpines))
    (readAtState choices converts external applications state) found

/-- Read a computed batched-J endpoint directly from a reached native
    compiler state, whenever its installed terminal argument descends. -/
def readOperand (source : RawTerm) : Option (Checked host site source) :=
  readBatched (prepare choices converts external applications identity state) state.universeSpines
    (readMember choices converts external applications state) source

/-- Combine two independent original-arity endpoint reads without an
    intermediate carrier-index annotation or new native prefix. -/
def readLine (first last : RawTerm) : Option (SignatureNativeRawNamedCodeIdentity.Checked host site first last) := do
  let lower ← readOperand choices converts external applications identity state first
  let upper ← readOperand choices converts external applications identity state last
  return SignatureNativeComputedEndpointIdentityReads.line lower upper

theorem readLine_replays {first last : RawTerm} {lower : Checked host site first} {upper : Checked host site last}
    (firstAt : readOperand choices converts external applications identity state first = some lower)
    (lastAt : readOperand choices converts external applications identity state last = some upper) :
    readLine choices converts external applications identity state first last =
      some (SignatureNativeComputedEndpointIdentityReads.line lower upper) := by
  simp only [readLine, firstAt, lastAt, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

end
end NatCubical.Glue.Sections.SignatureNativeBatchedComputedIdentity
