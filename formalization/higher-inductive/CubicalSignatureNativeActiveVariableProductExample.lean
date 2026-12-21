import CubicalSignatureNativeActiveVariableProductCoverage
import CubicalSignatureNativeUnannotatedSignedRecursiveExample
import CubicalSignatureNativeRecursiveReplayExample
import CubicalSignatureNativeMixedTelescopeInitiality

namespace NatCubical.Glue.Sections.SignatureNativeActiveVariableProductExample

open SignatureKaposiKovacsSyntax (RawType checkSignature)
open SignatureNativeRecursiveReplayExample (host conversions kernel applications Admitted)
open SignatureNativeUnannotatedSignedRecursiveExample (originalScope originalUniverse)
open SignatureKaposiKovacsDisplayedComputedPositiveCodeExample (units)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Shape Morphism indices external)
open SignatureNativePrefixArityLimits (product productProjection)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativePrefixExactExpressions (Generated)
open SignatureNativeRawAutomaticDomains (indexCandidates product_index)
open SignatureNativeActiveVariableProductCoverage
  (Spine Reference ExternalReads compile_then_universe compile_universe_model)
open SignatureNativePathInputRule (Clock)
open SignatureNativeRawTapeCompiler (compile)
open SignatureNativeRawMemberSlotIdentityCompiler (State)
open SignatureNativeAutomaticPointQueries (native)
open SignatureNativeRawRoofInitiality (Model)

noncomputable section

private abbrev before := Prefix.native Clock.{0}

private def sourceSite {other : SignatureKaposiKovacsSyntax.Host.{0}} {site : Site before.paths originalScope}
    {written : SignatureKaposiKovacsSyntax.RawTerm} (_ : CodeRead other site written) : Site before.paths originalScope :=
  site

/-- The original two-coordinate recursive site, rather than a new
    lexical chart constructed for this compilation. -/
abbrev reached := sourceSite originalUniverse

private def components : Bool → Shape before.paths
  | false => indices before.paths
  | true => external before.paths Clock.{0}

private def generated : ∀ side, Generated before.paths (components side)
  | false => .index
  | true => .fixed Clock.{0}

private theorem original_index :
    originalUniverse.index ∈ indexCandidates reached.generated := by
  change productProjection components false ∈ indexCandidates (.products components generated)
  have found := product_index generated [false, true] (by intro side; cases side <;> simp) false
    (index := Morphism.id (indices before.paths)) (by exact List.mem_cons_self ..)
  have same : (productProjection components false).thenMap (Morphism.id _) = productProjection components false :=
    Morphism.ext (funext fun _ => Map.equal_of_apply_eq fun _ => rfl)
  exact same ▸ found

/-- The active code is the same written slot for the unit-token host:
    variable checking makes no external term query. -/
def reference : Reference host reached 0 :=
  ⟨⟨originalUniverse.code, originalUniverse.checked, originalUniverse.index, originalUniverse.agrees⟩, original_index⟩

private theorem all_tokens (spine : Spine) {scope : SignatureKaposiKovacsSyntax.Scope.{0}}
    {site : Site before.paths scope} {slot : Nat} (original : Reference host site slot) : ExternalReads spine original := by
  induction spine generalizing scope slot with
  | «universe» => exact True.intro
  | point => exact True.intro
  | external token rest recurse =>
    exact ⟨units scope.base, rfl, recurse (original.externalBinder (units scope.base))⟩
  | positive rest recurse => exact recurse (original.positiveBinder original.read)

/-- No auxiliary code, matching, or positive-function entries are
    used: the active index is recovered from the generated site. -/
def reachedState : State host reached where
  codes := ⟨fun _ => none⟩
  members := ⟨fun _ => none⟩
  certificates := none
  externalCodes := SignatureNativeFreshExternalUniverseTape.CertifiedExternalFunctions.empty host reached
  positiveCodes := SignatureNativeFreshPositiveUniverseTape.Functions.empty host reached
  universeSpines := SignatureNativeInstalledUniverseSpines.Functions.empty host reached
  decodedSpines := SignatureNativeInstalledDecodedSpines.Functions.empty host reached
  codePathSpines := SignatureNativeInstalledCodePathSpines.Functions.empty host reached

private abbrev driver := native (B := Clock.{0}) conversions kernel applications (fun _ => True.intro)

/-- All these original mixed spines compile from the reached active
    index, including repeated recursive openings and decoded outputs. -/
theorem compiles (spine : Spine) :
    ∃ result, compile driver reached reachedState [spine.written 0, .typeUniverse] = some result ∧
      checkSignature host originalScope [spine.written 0, .typeUniverse] = some result.finalScope :=
  compile_then_universe conversions kernel applications (fun _ => True.intro)
    reachedState spine reference (all_tokens spine reference)

/-- Two recursive arguments interleave with two actual external pulls;
    the last declaration is the original universe, opened over all four. -/
def universeSpine : Spine := .external 7 (.positive (.external 8 (.positive .universe)))

/-- The original written positive spine has a homotopy-initial compiled
    model, with no geometric certificate added after the initial seed. -/
theorem universe_compiles_initial :
    ∃ result, compile driver reached reachedState [universeSpine.written 0, .typeUniverse] = some result ∧
      checkSignature host originalScope [universeSpine.written 0, .typeUniverse] = some result.finalScope ∧
      Nonempty (Model result.finalPrefix) :=
  compile_universe_model conversions kernel applications (fun _ => True.intro) reachedState
    universeSpine reference (all_tokens universeSpine reference) rfl
    (Model.ofInitial (SignatureNativeMixedTelescopeInitiality.native Clock.{0}).initial)

end
end NatCubical.Glue.Sections.SignatureNativeActiveVariableProductExample
