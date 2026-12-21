import CubicalSignatureNativeCheckedLoopTape
import CubicalSignatureNativeFreeBlockCompilation

namespace NatCubical.Glue.Sections.SignatureNativeFreeBlocksThenLoop

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Scope RawSignature checkSignature)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsRecursiveTermReplay (ApplicationReads)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeRawTapeCompiler (Tape Result compile compile_exact compile_append)
open SignatureNativeRawMemberSlotIdentityCompiler (State)
open SignatureNativeAutomaticPointQueries (native)
open SignatureNativeIntrinsicTapeCoverage (StateReady)
open SignatureNativeExternalSortRestriction.FreeRestriction (Compiled)
open SignatureNativeFreeBlockCompilation (initialModelOfCompiled)
open SignatureNativeCheckedLoopRoofContinuation (ArityIso extendModel extendModel_retains)
open SignatureNativeCheckedLoopDisplays (underlying)
open SignatureNativeCheckedPointedLoop (written installed)
open SignatureNativeCheckedTorus (equalityHost)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeRawRoofInitiality (Model)

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {B : Context.{u}} {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope}
variable {Allowed : ∀ {next old : Context.{u}}, Map next old → Prop}
variable (converts : ConversionReplay equalityHost.{u}.identity equalityHost.{u}.identity)
variable (external : Kernel equalityHost.{u} equalityHost.{u} Allowed)
variable (applications : ApplicationReads equalityHost.{u} equalityHost.{u} Allowed)
variable (identity : ∀ base : Context.{u}, Allowed (Map.identityMap base))

local notation "Driver" => native (B := B) converts external applications identity

private theorem readyOfTape {Q : Prefix B} {endScope : Scope.{u}} {finish : Site Q.paths endScope}
    {source : RawSignature} (tape : Tape equalityHost.{u} site source finish) (state : State equalityHost.{u} site)
    (ready : StateReady state) (reads : tape.Fits Driver state) : StateReady (tape.finalState Driver state) := by
  induction tape with
  | nil => exact ready
  | cons head _ recurse =>
    exact recurse ((Driver).advance state head)
      (StateReady.advance converts external applications identity state ready reads.1) reads.2

variable {before : RawSignature} {state : State equalityHost.{u} site}

private theorem readyAfterPrefix (leading : Compiled Driver state before) (ready : StateReady state) :
    StateReady leading.result.state :=
  let replay := (compile_exact Driver state leading.result).mp leading.accepted
  replay.2 ▸ readyOfTape converts external applications identity leading.result.tape state ready replay.1

private abbrev suffix (leading : Compiled Driver state before) : Result Driver leading.result.finalSite written :=
  SignatureNativeCheckedLoopTape.nativeResult leading.result.finalSite converts external applications identity leading.result.state

/-- Concatenating a native free compilation with the original circle
retains the exact source tape and the state left by the loop. -/
def result (leading : Compiled Driver state before) : Result Driver site (before ++ written) :=
  let circle := suffix converts external applications identity leading
  ⟨circle.finalPrefix, circle.finalScope, circle.finalSite, leading.result.tape.append circle.tape, circle.state⟩

theorem compiles (leading : Compiled Driver state before) (ready : StateReady state) :
    compile Driver site state (before ++ written) = some (result converts external applications identity leading) :=
  compile_append Driver state leading.accepted
    (SignatureNativeCheckedLoopTape.compile_block leading.result.finalSite converts external applications identity leading.result.state
      (readyAfterPrefix converts external applications identity leading ready))

theorem checks (leading : Compiled Driver state before) : checkSignature equalityHost.{u} scope (before ++ written) =
    some (result converts external applications identity leading).finalScope :=
  SignatureNativeRawTapeCompiler.accepted Driver _

theorem finalReady (leading : Compiled Driver state before) (ready : StateReady state) :
    StateReady (result converts external applications identity leading).state :=
  SignatureNativeCheckedLoopTape.compiled_ready leading.result.finalSite converts external applications identity leading.result.state
    (readyAfterPrefix converts external applications identity leading ready)

/-- The exact compiled circle freely completed over the earlier free
block model has contracted outgoing native marked roofs in every degree.
The matching condition is imposed at the actual reached arity. -/
def initialModel (leading : Compiled Driver state before)
    (small : ∀ X : leading.result.finalPrefix.models.Obj, Small.{u} (leading.result.finalSite.input.space X))
    (isomorphic : ArityIso leading.result.finalSite) (prior : Model P) :
    Model (result converts external applications identity leading).finalPrefix :=
  let earlier := @initialModelOfCompiled B P equalityHost.{u} scope site (@Allowed) converts external applications identity before state leading prior
  @SignatureNativeCheckedLoopTape.compiledModel B leading.result.finalPrefix leading.result.finalScope
    leading.result.finalSite (@Allowed) converts external applications identity leading.result.state small isomorphic earlier

end
end NatCubical.Glue.Sections.SignatureNativeFreeBlocksThenLoop
