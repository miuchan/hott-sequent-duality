import CubicalSignatureNativeCodeSlotResolver

namespace NatCubical.Glue.Sections.SignatureNativeCodeSlotCompleteness

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType RawSignature)
open SignatureKaposiKovacsDisplayedLocalCodes (ScopeWeakening)
open SignatureKaposiKovacsExternalParameterReplay (ExternalCode)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureSurface (Term)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeMixedRecipeCompiler (Checked)
open SignatureNativeRawTapeCompiler (Head Tape Result readHead compile compile_exact)
open SignatureNativeRawCodeFrontend (CodeSlots elaborateWithMotions)
open SignatureNativeCodeSlotResolver (Choices resolver underLowered underResolvedEndpoint_complete)

universe u

noncomputable section
set_option maxHeartbeats 1100000

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  (slots : CodeSlots host site)

private theorem fresh_noncode {raw : RawType} {formed : TypeForm scope.total}
    (derives : RawType.Derives host scope raw formed) (ordinary : raw ≠ .typeUniverse)
    {code : Term (scope.bind formed).total russellUniverse.{u}}
    (accepted : RawTerm.code host (scope.bind formed) (.variable 0) = some code) : False := by
  cases derives with
  | typeUniverse => exact ordinary rfl
  | decode | codeIdentity | positiveProduct | externalProduct => cases accepted

/-- Every older code remains discoverable after a lowered declaration.
    Its fresh field can be a code only for the universe declaration,
    whose own transition installs the fresh code separately. -/
theorem lower_complete {written : RawType} (head : Checked (host := host) site written)
    (ordinary : written ≠ .typeUniverse) (covers : slots.Complete) :
    (underLowered head.result slots).Complete := by
  intro index code accepted
  cases index with
  | zero => exact (fresh_noncode head.recipe.derives ordinary accepted).elim
  | succ slot =>
    obtain ⟨_, recognized⟩ := CodeSlots.code_before (ScopeWeakening.bind scope head.formed) accepted
    obtain ⟨previous, present⟩ := covers recognized
    have existsRead : ((underLowered head.result slots).variableAt (slot + 1)).isSome := by
      simp only [underLowered, present]
      rfl
    exact Option.isSome_iff_exists.mp existsRead

variable (choices : Choices B host)

/-- Completeness is maintained by every actual dispatch arm of the
    unannotated compiler, including product heads and signed heads. -/
theorem advance_complete {written : RawType} {head : Head host site written}
    (read : readHead (resolver choices) slots written = some head) (covers : slots.Complete) :
    ((resolver choices).advance slots head).Complete := by
  cases head with
  | «universe» => exact CodeSlots.Complete.underUniverse slots covers
  | lowered installed =>
    have ordinary : written ≠ .typeUniverse := by
      intro universeSyntax
      subst written
      cases read
    intro slot code accepted
    exact lower_complete slots installed ordinary covers accepted
  | represented installed =>
    exact CodeSlots.Complete.guardedAppend slots installed.declaration covers
  | resolvedEndpoint installed =>
    exact underResolvedEndpoint_complete installed slots covers
  | codeLine installed =>
    exact CodeSlots.Complete.codeLineAppend slots installed.conditions covers
  | namedCodeLine installed =>
    exact SignatureNativeNamedCodeSlotRetention.complete installed slots covers
  | resolvedCodeLine lower upper =>
    exact SignatureNativeCodeSlotResolver.underResolvedLine_complete lower upper slots covers

section WholeTape

variable {Q : Prefix B} {finishScope : Scope.{u}} {finish : Site Q.paths finishScope}
  {written : RawSignature} (tape : Tape host site written finish)

/-- A complete slot table stays complete under the actual transitions
    along any accepted declaration tape. -/
theorem tape_complete (ready : tape.Fits (resolver choices) slots) (covers : slots.Complete) :
    (tape.finalState (resolver choices) slots).Complete := by
  induction tape with
  | nil => exact covers
  | cons head _ later =>
    exact later ((resolver choices).advance slots head) ready.2
      (advance_complete slots choices ready.1 covers)

end WholeTape

/-- Every actual successful raw run returns a complete code-slot table
    at its installed terminal scope. The list may contain any mixture
    of the supported head forms. -/
theorem complete {written : RawSignature} {result : Result (resolver choices) site written}
    (found : compile (resolver choices) site slots written = some result) (covers : slots.Complete) :
    result.state.Complete := by
  obtain ⟨ready, state⟩ := (compile_exact (resolver choices) slots result).mp found
  rw [← state]
  exact tape_complete slots choices result.tape ready covers

/-- Read any checked lexical/external product code using the table
    already returned by the ordinary native compiler. No new lookup
    witness is required for any terminal or externally opened slot. -/
theorem terminal_code {written : RawSignature} {result : Result (resolver choices) site written}
    (found : compile (resolver choices) site slots written = some result) (covers : slots.Complete)
    {source : RawTerm} (shape : ExternalCode source)
    {code : Term result.finalScope.total russellUniverse.{u}}
    (checked : RawTerm.code host result.finalScope source = some code) :
    ∃ read, elaborateWithMotions result.state source = some read ∧ read.tree.evaluate.code = code :=
  SignatureNativeRawCodeFrontend.complete shape result.state (complete slots choices found covers) checked

variable {base : Context.{u}} (emptySite : Site P.paths (Scope.empty base))

/-- From an empty signature there is no coverage premise: all readable
    terminal codes of the structural external grammar come from the run. -/
theorem from_empty {written : RawSignature}
    {result : Result (resolver choices) emptySite written}
    (found : compile (resolver choices) emptySite (CodeSlots.empty (host := host) emptySite) written = some result)
    {source : RawTerm} (shape : ExternalCode source)
    {code : Term result.finalScope.total russellUniverse.{u}}
    (checked : RawTerm.code host result.finalScope source = some code) :
    ∃ read, elaborateWithMotions result.state source = some read ∧ read.tree.evaluate.code = code :=
  terminal_code (CodeSlots.empty emptySite) choices found (CodeSlots.empty_complete emptySite) shape checked

end
end NatCubical.Glue.Sections.SignatureNativeCodeSlotCompleteness
