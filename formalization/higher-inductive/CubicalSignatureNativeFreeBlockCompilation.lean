import CubicalSignatureNativeFreeCodeLineBlock
import CubicalSignatureNativePointedUniverseFreeTape
import CubicalSignatureNativeTapeArityGeometry
import CubicalSignatureKaposiKovacsDisplayedDeclarativeTelescope

namespace NatCubical.Glue.Sections.SignatureNativeFreeBlockCompilation

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawType RawSignature SignatureDerives checkSignature checkSignature_iff)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsRecursiveTermReplay (ApplicationReads)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeRawTapeCompiler (Tape Result compile compile_exact)
open SignatureNativeRawMemberSlotIdentityCompiler (State initial)
open SignatureNativeAutomaticPointQueries (native)
open SignatureNativeIntrinsicTapeCoverage (StateReady)
open SignatureNativeExternalSortFreeTapes (ExternalSort)
open SignatureNativeExternalSortRestriction (FreeRestriction compile_freeRestriction)
open SignatureNativeExternalSortRestriction.FreeRestriction (Compiled)
open SignatureNativePrefixRestrictions (ofTelescope)
open SignatureNativeMixedTelescopeInitiality (lineSignature)
open SignatureNativeRawRoofInitiality (Step Model)
open SignatureNativeTapeArityGeometry (DirectTape direct_append)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves

universe u
noncomputable section

/-- A recognized free block introduces its own endpoint declarations.
    In particular the point and the code identification retain their
    original variable addresses in the unannotated source. -/
inductive FreeBlocks : RawSignature → Prop where
  | nil : FreeBlocks []
  | externalSort {declaration : RawType} {suffix : RawSignature} :
      ExternalSort declaration → FreeBlocks suffix → FreeBlocks (declaration :: suffix)
  | point {suffix : RawSignature} :
      FreeBlocks suffix → FreeBlocks (SignatureNativePointedUniverseFreeTape.written ++ suffix)
  | line {suffix : RawSignature} :
      FreeBlocks suffix → FreeBlocks (lineSignature ++ suffix)

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {Allowed : ∀ {next old : Context.{u}}, Map next old → Prop}
  (converts : ConversionReplay host.identity host.identity) (external : Kernel host host Allowed)
  (applications : ApplicationReads host host Allowed) (identity : ∀ base : Context.{u}, Allowed (Map.identityMap base))

local notation "Driver" => native (B := B) converts external applications identity

private theorem tapeReady {Q : Prefix B} {final : Scope.{u}} {stop : Site Q.paths final} {source : RawSignature}
    (tape : Tape host site source stop) (state : State host site) (ready : StateReady state)
    (fits : tape.Fits Driver state) :
    StateReady (tape.finalState Driver state) := by
  induction tape with
  | nil => exact ready
  | cons head tail recurse =>
    exact recurse ((Driver).advance state head)
      (StateReady.advance converts external applications identity state ready fits.1) fits.2

theorem compiledReady {source : RawSignature} {state : State host site}
    (compiled : Compiled Driver state source) (ready : StateReady state) :
    StateReady compiled.result.state :=
  let exact := (compile_exact Driver state compiled.result).mp compiled.accepted
  exact.2 ▸ tapeReady converts external applications identity compiled.result.tape state ready exact.1

private theorem remainingChecked {before after : RawSignature} {state : State host site}
    (leading : Compiled Driver state before) {final : Scope.{u}}
    (whole : checkSignature host scope (before ++ after) = some final) :
    checkSignature host leading.result.finalScope after = some final := by
  rw [SignatureKaposiKovacsDisplayedDeclarativeTelescope.checkSignature_append, leading.result.tape.checks] at whole
  exact whole

private def compiledNil (state : State host site) : Compiled Driver state [] :=
  ⟨⟨P, scope, site, .nil site, state⟩, rfl,
    ⟨Nerve.identity P.models, ⟨id, id, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩,
      fun mark => mark, fun mark => mark⟩⟩

private theorem externalDirect {raw : RawType} (sort : ExternalSort raw)
    {Q : Prefix B} {scope' : Scope.{u}} {stop : Site Q.paths scope'}
    (tape : Tape host site [raw] stop) : DirectTape tape := by
  cases sort
  all_goals
    cases tape with
    | cons head tail =>
      cases head <;> cases tail <;> exact ⟨True.intro, True.intro⟩

/-- The unannotated checked signature compiles with a marked free
    extension along its literal prefix restriction. The actual tape keeps
    the earlier arity at every declaration. -/
theorem compileFreeBlocksDirect {source : RawSignature} (grammar : FreeBlocks source) :
    ∀ {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope}
      (state : State host site), StateReady state → ∀ {final : Scope.{u}},
      checkSignature host scope source = some final →
      ∃ compiled : Compiled Driver state source,
        compiled.result.finalScope = final ∧ DirectTape compiled.result.tape := by
  induction grammar with
  | nil =>
    intro P scope site state _ final checked
    change some scope = some final at checked
    exact ⟨compiledNil converts external applications identity state, Option.some.inj checked, trivial⟩
  | @externalSort declaration suffix isSort hadRest recurse =>
    intro P scope site state ready final checked
    have whole : checkSignature host scope ([declaration] ++ suffix) = some final := checked
    have first : ∃ middle, checkSignature host scope [declaration] = some middle := by
      rw [SignatureKaposiKovacsDisplayedDeclarativeTelescope.checkSignature_append] at whole
      obtain ⟨middle, accepted, _⟩ := Option.bind_eq_some_iff.mp whole
      exact ⟨middle, accepted⟩
    obtain ⟨middle, selected⟩ := first
    obtain ⟨result, accepted, _, ⟨free⟩⟩ :=
      compile_freeRestriction converts external applications identity state ready
        ((checkSignature_iff host).mp selected)
        (fun item found => (List.mem_singleton.mp found).symm ▸ isSort)
    let leading : Compiled Driver state [declaration] := ⟨result, accepted, free⟩
    obtain ⟨tail, reads, direct⟩ := recurse leading.result.state
      (compiledReady converts external applications identity leading ready)
      (remainingChecked converts external applications identity leading whole)
    exact ⟨leading.append tail, reads, direct_append leading.result.tape tail.result.tape (externalDirect isSort _) direct⟩
  | point hadRest recurse =>
    intro P scope site state ready final checked
    let leading := SignatureNativePointedUniverseFreeTape.compiled site converts external applications identity state
    obtain ⟨tail, reads, direct⟩ := recurse leading.result.state
      (compiledReady converts external applications identity leading ready)
      (remainingChecked converts external applications identity leading checked)
    exact ⟨leading.append tail, reads, direct_append leading.result.tape tail.result.tape ⟨trivial, trivial, trivial⟩ direct⟩
  | line hadRest recurse =>
    intro P scope site state ready final checked
    let leading : Compiled Driver state lineSignature :=
      ⟨SignatureNativeFreeCodeLineBlock.nativeResult site host converts external applications identity state,
        SignatureNativeFreeCodeLineBlock.compile_block site host converts external applications identity state,
        SignatureNativeFreeCodeLineBlock.lineFreeRestriction site host⟩
    obtain ⟨tail, reads, direct⟩ := recurse leading.result.state
      (compiledReady converts external applications identity leading ready)
      (remainingChecked converts external applications identity leading checked)
    exact ⟨leading.append tail, reads, direct_append leading.result.tape tail.result.tape
      ⟨trivial, trivial, trivial, trivial⟩ direct⟩

theorem compileFreeBlocks {source : RawSignature} (grammar : FreeBlocks source)
    (state : State host site) (ready : StateReady state) {final : Scope.{u}}
    (checked : checkSignature host scope source = some final) :
    ∃ compiled : Compiled Driver state source, compiled.result.finalScope = final := by
  obtain ⟨compiled, reads, _⟩ := compileFreeBlocksDirect converts external applications identity grammar state ready checked
  exact ⟨compiled, reads⟩

/-- A strictly free compiled tape sends any earlier roof-initial model
    to an actual roof-initial model of the original compiled prefix. -/
def initialModelOfCompiled {source : RawSignature} {state : State host site}
    (compiled : Compiled Driver state source) (prior : Model P) : Model compiled.result.finalPrefix :=
  let step : Step P compiled.result.finalPrefix :=
    ⟨⟨compiled.free.extend, (ofTelescope compiled.result.tape.models).functor,
      compiled.free.adjunction, fun _ mark => compiled.free.extendMarked mark⟩,
      fun _ mark => compiled.free.restrictMarked mark⟩
  step.apply prior

/-- From the original empty dependent-sort prefix, the compiled
    mixed free-block signature has an actual model whose marked
    outgoing roof nerves contract in all degrees. -/
theorem compileInitialBlocks {A : Context.{u}} (site : Site (Prefix.native B).paths (Scope.empty A))
    {source : RawSignature} {final : Scope.{u}} (grammar : FreeBlocks source)
    (checked : checkSignature host (Scope.empty A) source = some final) :
    ∃ compiled : Compiled Driver (initial site) source,
      compiled.result.finalScope = final ∧ Nonempty (Model compiled.result.finalPrefix) := by
  obtain ⟨compiled, reads⟩ := compileFreeBlocks converts external applications identity grammar
    (initial site) (StateReady.initial site) checked
  let prior := Model.ofInitial (SignatureNativeMixedTelescopeInitiality.native B).initial
  exact ⟨compiled, reads, ⟨initialModelOfCompiled converts external applications identity compiled prior⟩⟩

end
end NatCubical.Glue.Sections.SignatureNativeFreeBlockCompilation
