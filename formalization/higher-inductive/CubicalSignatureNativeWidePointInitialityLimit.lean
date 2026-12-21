import CubicalSignatureNativeCompiledWidePointObstruction
import CubicalSignatureNativeCertifiedLocalizedCompilation
import CubicalSignatureNativeDependentSortInitiality

namespace NatCubical.Glue.Sections.SignatureNativeWidePointInitialityLimit

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsRecursiveTermReplay (ApplicationReads)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativeWidePointObstruction (earlier declarationArity openedSite)
open SignatureNativeCompiledWidePointObstruction (written state compiled compiles compiled_no_weakly_initial)
open SignatureNativeAutomaticPointQueries (native)
open SignatureNativeRawTapeCompiler (compile_exact)
open SignatureNativeRawLocalizedTelescopeInitiality (Model universeStep)
open SignatureNativeCertifiedLocalizedCompilation (FreePlan)

universe u

noncomputable section

variable {B : Context.{u}} (before : Prefix B) (host : Host.{u})
  {Allowed : ∀ {target source : Context.{u}}, Map target source → Prop}
  (conversion : ConversionReplay host.identity host.identity) (external : Kernel host host Allowed)
  (applications : ApplicationReads host host Allowed) (identity : ∀ base : Context.{u}, Allowed (Map.identityMap base))

/-- A localized initial model of the earlier prefix extends through the
    opened universe. The next checked point declaration nonetheless
    rules out a free marked plan for this actual compiled tape. -/
theorem no_free_plan (prior : Model before) :
    ¬ Nonempty (FreePlan (native (B := B) (host := host) conversion external applications identity) (state before host) written) := by
  rintro ⟨plan⟩
  let driver := native (B := B) (host := host) conversion external applications identity
  let result := compiled before host conversion external applications identity
  have followed := ((compile_exact driver (state before host) result).mp
    (compiles before host conversion external applications identity)).1
  let admitted := FreePlan.admits (resolver := driver) result.tape (state before host) plan followed
  let opened : Model (earlier before) := (universeStep (declarationArity before)).apply prior
  let target := admitted.apply opened
  exact compiled_no_weakly_initial before host conversion external applications identity target.object
    (fun model => ⟨target.initial.arrow model⟩)

section Concrete

private abbrev parameters := SignatureNativeWidePointObstruction.parameters.{0}
private abbrev initialPrefix := Prefix.native parameters
private abbrev checkedHost := SignatureNativeRecursiveReplayExample.host
private abbrev converts : ConversionReplay checkedHost.identity checkedHost.identity :=
  SignatureNativeRecursiveReplayExample.conversions
private abbrev kernel := SignatureNativeRecursiveReplayExample.kernel
private abbrev apply := SignatureNativeRecursiveReplayExample.applications
private abbrev identityAt (_ : Context.{0}) := True.intro
private abbrev resolver := native (B := parameters) (host := checkedHost) converts kernel apply identityAt

/-- In the concrete counterexample even the earlier prefix's initial
    model is supplied by the native free construction. -/
theorem concrete_no_free_plan : ¬ Nonempty (FreePlan resolver (state initialPrefix checkedHost) written) :=
  no_free_plan initialPrefix checkedHost converts kernel apply identityAt
    (Model.ofStrict (SignatureNativeDependentSortInitiality.emptyInitial parameters))

end Concrete

end
end NatCubical.Glue.Sections.SignatureNativeWidePointInitialityLimit
