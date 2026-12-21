import CubicalSignatureNativeIntrinsicTapeCoverage
import CubicalSignatureNativeRawLocalizedTelescopeInitiality

namespace NatCubical.Glue.Sections.SignatureNativeCertifiedLocalizedCompilation

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host RawSignature RawType Scope SignatureDerives)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsRecursiveTermReplay (ApplicationReads)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeRawTapeCompiler (Head Tape Resolver compile readHead compile_exact)
open SignatureNativeRawMemberSlotIdentityCompiler (State)
open SignatureNativeAutomaticPointQueries (native)
open SignatureNativeIntrinsicTapeCoverage (StateReady CertifiedTape compile_complete)
open SignatureNativeRawLocalizedTelescopeInitiality (Model FreeStep Admits InitialCompilation)

universe u

noncomputable section

variable {B : Context.{u}} {host : Host.{u}}

/-- Semantic evidence is supplied after the actual reached head has
    been selected. Universe heads have their canonical free extension. -/
inductive FreePlan (resolver : Resolver B host) :
    {P : Prefix B} → {scope : Scope.{u}} → {site : Site P.paths scope} →
      resolver.State site → RawSignature → Type (u+3) where
  | finish {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope} (state : resolver.State site) :
    FreePlan resolver state []
  | sort {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope} {state : resolver.State site} {tail : RawSignature} :
    FreePlan resolver (resolver.advance state (.universe : Head host site .typeUniverse)) tail →
    FreePlan resolver state (.typeUniverse :: tail)
  | free {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope} {state : resolver.State site}
      {written : RawType} {tail : RawSignature}
      (step : ∀ head : Head host site written, readHead resolver state written = some head → FreeStep P head.next)
      (later : ∀ head : Head host site written, readHead resolver state written = some head →
        FreePlan resolver (resolver.advance state head) tail) : FreePlan resolver state (written :: tail)

variable {P Q : Prefix B} {scope final : Scope.{u}} {site : Site P.paths scope} {finish : Site Q.paths final}
  {written : RawSignature} {resolver : Resolver B host}

def FreePlan.admits (tape : Tape host site written finish) :
    (state : resolver.State site) → FreePlan resolver state written → tape.Fits resolver state → Admits host tape := by
  induction tape with
  | nil site => exact fun _ _ _ => .nil site
  | cons head tail recurse =>
    intro state plan reached
    cases plan with
    | sort next =>
      have exactHead : head = .universe := Option.some.inj reached.1.symm
      cases exactHead
      exact .sort (recurse _ next reached.2)
    | free step later =>
      exact .free (step head reached.1) (recurse _ (later head reached.1) reached.2)

section Native

variable {Allowed : ∀ {target previous : Context.{u}}, Map target previous → Prop}
  (conversion : ConversionReplay host.identity host.identity) (external : Kernel host host Allowed)
  (applications : ApplicationReads host host Allowed) (identity : ∀ base : Context.{u}, Allowed (Map.identityMap base))

private abbrev driver : Resolver B host := native conversion external applications identity

/-- Original derivation and geometric coverage produce an ordinary
    successful compilation. The free steps then give initiality in that
    exact returned model category, at the same final lexical scope. -/
theorem compile_initial (state : State host site) (ready : StateReady state)
    (derivation : SignatureDerives host scope written final)
    (covered : CertifiedTape (driver conversion external applications identity) state written)
    (semantics : FreePlan (driver conversion external applications identity) state written)
    (prior : Model P) :
    ∃ run : InitialCompilation (driver conversion external applications identity) site state written,
      run.result.finalScope = final := by
  obtain ⟨result, compiled, sameScope⟩ := compile_complete conversion external applications identity state ready derivation covered
  have followed := ((compile_exact (driver conversion external applications identity) state result).mp compiled).1
  let admitted : Admits host result.tape := FreePlan.admits
    (resolver := driver conversion external applications identity) result.tape state semantics followed
  exact ⟨⟨result, compiled, admitted.apply prior⟩, sameScope⟩

end Native
end
end NatCubical.Glue.Sections.SignatureNativeCertifiedLocalizedCompilation
