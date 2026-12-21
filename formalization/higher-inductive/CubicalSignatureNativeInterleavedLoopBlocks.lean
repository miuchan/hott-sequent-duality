import CubicalSignatureNativeCheckedLoopTape
import CubicalSignatureNativeFreeBlockCompilation
import CubicalSignatureKaposiKovacsDisplayedDeclarativeTelescope

namespace NatCubical.Glue.Sections.SignatureNativeInterleavedLoopBlocks

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Scope RawSignature checkSignature)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsRecursiveTermReplay (ApplicationReads)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeRawTapeCompiler (Result compile compile_append)
open SignatureNativeRawMemberSlotIdentityCompiler (State initial)
open SignatureNativeAutomaticPointQueries (native)
open SignatureNativeIntrinsicTapeCoverage (StateReady)
open SignatureNativeFreeBlockCompilation (FreeBlocks initialModelOfCompiled compileFreeBlocksDirect compiledReady)
open SignatureNativeTapeArityGeometry (Constant DirectTape direct_append)
open SignatureNativeCheckedPointedLoop (written)
open SignatureNativeCheckedTorus (equalityHost)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeRawRoofInitiality (Model)

universe u
noncomputable section

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

/-- The original surface declarations may alternate finite free blocks
    and checked circle blocks in an arbitrary finite order. -/
inductive Blocks : RawSignature → Prop where
  | nil : Blocks []
  | free {leading rest : RawSignature} : FreeBlocks leading → Blocks rest → Blocks (leading ++ rest)
  | loop {rest : RawSignature} : Blocks rest → Blocks (written ++ rest)

variable {B : Context.{u}} {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope}
  {Allowed : ∀ {next old : Context.{u}}, Map next old → Prop}
  (converts : ConversionReplay equalityHost.{u}.identity equalityHost.{u}.identity)
  (external : Kernel equalityHost.{u} equalityHost.{u} Allowed)
  (applications : ApplicationReads equalityHost.{u} equalityHost.{u} Allowed)
  (identity : ∀ base : Context.{u}, Allowed (Map.identityMap base))

local notation "Driver" => native (B := B) converts external applications identity

private def join {first last : RawSignature} (before : Result Driver site first)
    (after : Result Driver before.finalSite last) : Result Driver site (first ++ last) :=
  ⟨after.finalPrefix, after.finalScope, after.finalSite, before.tape.append after.tape, after.state⟩

private theorem tailChecks {first rest : RawSignature} (before : Result Driver site first)
    {final : Scope.{u}} (accepted : checkSignature equalityHost.{u} scope (first ++ rest) = some final) :
    checkSignature equalityHost.{u} before.finalScope rest = some final := by
  rw [SignatureKaposiKovacsDisplayedDeclarativeTelescope.checkSignature_append, before.tape.checks] at accepted
  exact accepted

private theorem loopKeeps (state : State equalityHost.{u} site) :
    DirectTape (SignatureNativeCheckedLoopTape.nativeResult site converts external applications identity state).tape :=
  ⟨trivial, trivial, trivial, trivial⟩

/-- Both initiality and the arity geometry use the actual output of the
    raw compiler. The arity isomorphisms for each later loop follow from
    the same external input, before and after every preceding block. -/
theorem compileBlocks {source : RawSignature} (grammar : Blocks source) {A : Context.{u}} (small : Small.{u} A) :
    ∀ {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope}
      (state : State equalityHost.{u} site), StateReady state → Constant site A → Model P →
      ∀ {final : Scope.{u}}, checkSignature equalityHost.{u} scope source = some final →
      ∃ result, compile Driver site state source = some result ∧ result.finalScope = final ∧
        StateReady result.state ∧ DirectTape result.tape ∧ Nonempty (Model result.finalPrefix) := by
  induction grammar with
  | nil =>
    intro P scope site state ready _ prior final reads
    change some scope = some final at reads
    exact ⟨⟨P, scope, site, .nil site, state⟩, rfl, Option.some.inj reads, ready, trivial, ⟨prior⟩⟩
  | @free leading rest grammar _ recurse =>
    intro P scope site state ready fixed prior final accepted
    have beginChecked : ∃ reached, checkSignature equalityHost.{u} scope leading = some reached := by
      rw [SignatureKaposiKovacsDisplayedDeclarativeTelescope.checkSignature_append] at accepted
      let ⟨reached, before, _⟩ := Option.bind_eq_some_iff.mp accepted
      exact ⟨reached, before⟩
    obtain ⟨reached, before⟩ := beginChecked
    obtain ⟨beginning, _, direct⟩ := compileFreeBlocksDirect converts external applications identity grammar state ready before
    obtain ⟨tail, compiled, reads, staysReady, keeps, model⟩ :=
      recurse beginning.result.state (compiledReady converts external applications identity beginning ready)
        (fixed.alongDirect beginning.result.tape direct) (initialModelOfCompiled converts external applications identity beginning prior)
        (tailChecks converts external applications identity beginning.result accepted)
    exact ⟨join converts external applications identity beginning.result tail,
      compile_append Driver state beginning.accepted compiled, reads, staysReady,
      direct_append beginning.result.tape tail.tape direct keeps, model⟩
  | loop _ recurse =>
    intro P scope site state ready fixed prior final accepted
    let beginning := SignatureNativeCheckedLoopTape.nativeResult site converts external applications identity state
    have compiled := SignatureNativeCheckedLoopTape.compile_block site converts external applications identity state ready
    have nextReady := SignatureNativeCheckedLoopTape.compiled_ready site converts external applications identity state ready
    let model := SignatureNativeCheckedLoopTape.compiledModel site converts external applications identity state
      (fixed.small small) fixed.arityIso prior
    let direct := loopKeeps converts external applications identity state
    obtain ⟨tail, next, reads, staysReady, keeps, finalModel⟩ :=
      recurse beginning.state nextReady (fixed.alongDirect beginning.tape direct) model
        (tailChecks converts external applications identity beginning accepted)
    exact ⟨join converts external applications identity beginning tail, compile_append Driver state compiled next,
      reads, staysReady, direct_append beginning.tape tail.tape direct keeps, finalModel⟩

/-- At a fixed small external input, the exact compiled result of any
    checked interleaving has contractible outgoing native marked roofs. -/
theorem compileFromEmpty {source : RawSignature} (grammar : Blocks source) {A : Context.{u}}
    (small : Small.{u} A) {final : Scope.{u}}
    (accepted : checkSignature equalityHost.{u} (Scope.empty A) source = some final) :
    let site := SignatureNativeCheckedLoopRoofContinuation.externalSite (Prefix.native B) A
    ∃ result, compile Driver site (initial site) source = some result ∧
      result.finalScope = final ∧ Nonempty (Model result.finalPrefix) := by
  let site := SignatureNativeCheckedLoopRoofContinuation.externalSite (Prefix.native B) A
  let prior := Model.ofInitial (SignatureNativeMixedTelescopeInitiality.native B).initial
  obtain ⟨result, compiled, reads, _, _, model⟩ := compileBlocks converts external applications identity grammar small
    (initial site) (StateReady.initial site) (Constant.external (Prefix.native B) A) prior accepted
  exact ⟨result, compiled, reads, model⟩

end
end NatCubical.Glue.Sections.SignatureNativeInterleavedLoopBlocks
