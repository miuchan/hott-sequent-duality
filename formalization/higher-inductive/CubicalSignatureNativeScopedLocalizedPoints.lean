import CubicalSignatureNativeAutomaticPointQueries
import CubicalSignatureNativeRawLocalizedPositivePointResolver

namespace NatCubical.Glue.Sections.SignatureNativeScopedLocalizedPoints

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host RawTerm)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsRecursiveTermReplay (ApplicationReads)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureNativeRawTapeCompiler (Resolver)
open SignatureNativeAutomaticPointQueries (choices native)
open SignatureNativeRawMemberSlotIdentityCompiler (readMemberAtState guardCertificate)
open SignatureNativeRawLocalizedPositivePointResolver (Certificates Matching)

universe u

noncomputable section

variable {B : Context.{u}} {host : Host.{u}} {Admits : ∀ {next old : Context.{u}}, Map next old → Prop}
  (converts : ConversionReplay host.identity host.identity) (external : Kernel host host Admits)
  (applications : ApplicationReads host host Admits) (identity : ∀ base : Context.{u}, Admits (Map.identityMap base))

/-- The normal native solver can install a localized positive `J` point
    using the actual reached argument tables and the typed support reads
    at the opened motive and body. Strict declarations retain precedence. -/
def resolver (matching : Matching B host) (certificates : Certificates B host) : Resolver B host :=
  SignatureNativeRawLocalizedPositivePointResolver.resolver
    (native converts external applications identity) fun {_ scope _} state source =>
      SignatureNativeRawLocalizedPositivePointResolver.query state.codes state.members matching
        (fun read => (guardCertificate (choices B host) read).orElse fun _ => certificates read)
        (choices B host) converts external applications (identity scope.base)
        (some (readMemberAtState (choices B host) converts external applications state)) source

end
end NatCubical.Glue.Sections.SignatureNativeScopedLocalizedPoints
