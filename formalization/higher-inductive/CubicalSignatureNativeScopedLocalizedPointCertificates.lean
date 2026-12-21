import CubicalSignatureNativeAutomaticPointQueries
import CubicalSignatureNativeRawAutomaticLocalizedPointQuery

namespace NatCubical.Glue.Sections.SignatureNativeScopedLocalizedPointCertificates

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsRecursiveTermReplay (ApplicationReads)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeAutomaticPointQueries (choices native)
open SignatureNativeRawMemberSlotIdentityCompiler (readMemberAtState)
open SignatureNativeRawTapeCompiler (Resolver ResolvedEndpoint readHead readHead_resolvedEndpoint)

export SignatureNativeRawAutomaticLocalizedPointQuery
  (positiveBody positiveBody_available matchingAt matchingMotive matchingMotive_ambient pointAt pointAt_complete query query_automatic)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}}
  {site : Site P.paths scope}

section Ordinary

variable {Admits : ∀ {next old : Context.{u}}, Map next old → Prop}
  (converts : ConversionReplay host.identity host.identity) (external : Kernel host host Admits)
  (applications : ApplicationReads host host Admits) (identity : ∀ base : Context.{u}, Admits (Map.identityMap base))

/-- Add localized points to the ordinary scoped compiler without a
caller-supplied motive reader, body certificate, or face table. -/
def resolver : Resolver B host :=
  SignatureNativeRawLocalizedPositivePointResolver.resolver (native converts external applications identity)
    fun {_ scope _} state source => query (choices B host) state.codes state.certificates state.members converts external applications
      (identity scope.base) (some (readMemberAtState (choices B host) converts external applications state)) source

theorem readHead_replays (state : (native converts external applications identity).State site)
    {source : RawTerm} {point : ResolvedEndpoint host site source}
    (ordinary : (native converts external applications identity).represented state source = none)
    (missing : (native converts external applications identity).resolvedEndpoint state source = none)
    (found : query (choices B host) state.codes state.certificates state.members converts external applications
      (identity scope.base) (some (readMemberAtState (choices B host) converts external applications state)) source = some point) :
    readHead (resolver converts external applications identity) state (.decode source) = some (.resolvedEndpoint point) :=
  readHead_resolvedEndpoint (resolver converts external applications identity) state ordinary (by
    change ((native converts external applications identity).resolvedEndpoint state source).orElse (fun _ =>
      query (choices B host) state.codes state.certificates state.members converts external applications (identity scope.base)
        (some (readMemberAtState (choices B host) converts external applications state)) source) = some point
    rw [missing, Option.orElse_none, found])

end Ordinary

section FixedCodeExample

open SignatureNativeRecursiveReplayExample (finish result resultCode sourceResult motive method proof call)
open SignatureNativePrefixRawCodeElimination (fixedSite fixedChart)

private abbrev examplePrefix := Prefix.native finish.base
private abbrev exampleSite := fixedSite examplePrefix finish
private abbrev exampleHost := SignatureNativeRecursiveReplayExample.host

private def exampleCall : SignatureNativePrefixCodeJSource.Elimination exampleHost finish result motive method result proof :=
  ⟨resultCode, sourceResult, call⟩

/-- The original kernel example prepares its motive through the fixed
    lexical chart when the optional retained tables are empty. -/
theorem fixed_code_prepare_replays :
    SignatureNativeRawInstalledLocalizedCodeJ.prepareProof (choices finish.base exampleHost)
      (site := exampleSite) ⟨fun _ => none⟩ none (SignatureNativeInstalledCodePathSpines.Functions.empty exampleHost exampleSite)
      (fun _ => none) (fun _ => none) (fun {_ _ _ _ _ _} _ _ _ => none) (fun _ => none) exampleCall =
    some (SignatureNativeFixedCodeMotive.prepareAt exampleCall (fixedChart examplePrefix finish)) := by
  exact SignatureNativeFixedCodeMotive.prepare_replays exampleCall (fixedChart examplePrefix finish)

end FixedCodeExample

end
end NatCubical.Glue.Sections.SignatureNativeScopedLocalizedPointCertificates
