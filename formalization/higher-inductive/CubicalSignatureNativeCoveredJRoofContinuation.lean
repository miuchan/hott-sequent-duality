import CubicalSignatureNativeFreeFragmentCompilation
import CubicalSignatureNativeFullGuardedJTape

namespace NatCubical.Glue.Sections.SignatureNativeCoveredJRoofContinuation

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm checkSignature)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativeRawLocalizedElaboration (Checked)
open SignatureNativeLocalizedJReflexivity (CheckedRefl)
open SignatureNativePrefixResolutionDescent (Guard)
open SignatureNativeFullGuardedJReflexivity (argument)
open SignatureNativeFullGuardedJTape (rawSignature compiler_runs compiledHead continuation resolved)
open SignatureNativeCodeSlotResolver (Choices resolver)
open SignatureNativeRawCodeFrontend (CodeSlots)
open SignatureNativeRawTapeCompiler (compile readHead readHead_resolvedEndpoint)
open SignatureNativeRawRoofInitiality (Model)
open SignatureNativeFreeFragmentCompilation (Coverage compiled_model)
open SignatureNativeGuardedFieldAdjunction (FullGuard)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {domain first motive method last proof : RawTerm} {type : CodeRead host site domain}
  (earlier : Checked (first := first) (motive := motive) (method := method) (last := last) (proof := proof) type)
  (face : Guard scope.base) {annotation : RawTerm} (written : CheckedRefl earlier annotation)
  (choices : Choices B host) (slots : CodeSlots host site)

local notation "Written" => rawSignature
  (domain := domain) (first := first) (motive := motive) (method := method)
  (last := last) (proof := proof) (annotation := annotation)

private theorem resolved_guard
    (covered : ∀ (X : P.models.Obj) {d : Nat} (point : (site.input.space X).At d),
      face.Holds ((site.parameter.map X).apply point)) :
    FullGuard (resolved earlier face written).rule := by
  intro X _ point
  exact covered X (((argument earlier face).map X).apply point)

private abbrev jIdentity (domain first motive method last proof annotation : RawTerm) :=
  SignatureNativeGuardedLocalizedJReflexivity.identitySource
    (domain := domain) (first := first) (motive := motive) (method := method) (last := last) (proof := proof) annotation

local notation "Source" => jIdentity domain first motive method last proof annotation

private theorem covered_tape
    (chosen : readHead (resolver choices) slots (.decode Source) = some (compiledHead earlier face written))
    (covered : ∀ (X : P.models.Obj) {d : Nat} (point : (site.input.space X).At d),
      face.Holds ((site.parameter.map X).apply point)) :
    Coverage (resolver choices) slots Written := by
  intro head atHead
  have exactHead := Option.some.inj (chosen.symm.trans atHead)
  subst head
  exact ⟨.resolved (.covered (resolved_guard earlier face written covered)),
    SignatureNativeFreeFragmentCompilation.coverage_universe_tape (resolver choices) _ [.typeUniverse] (by
      intro source present
      simp only [List.mem_singleton] at present
      subst source
      exact SignatureNativeFreeFragmentCompilation.universe_terminal)⟩

/-- The original resolved J-reflexivity head and universe suffix
    transport the actual roof contractions of an earlier model. The
    original guard already determines the full field, so no singleton
    assertion about the result family is used. -/
def model
    (ordinary : SignatureNativeCodeSlotResolver.represented choices slots Source = none)
    (reads : choices.resolvedEndpoint slots Source = some (resolved earlier face written))
    (covered : ∀ (X : P.models.Obj) {d : Nat} (point : (site.input.space X).At d),
      face.Holds ((site.parameter.map X).apply point)) (prior : Model P) :
    Model (continuation earlier face written choices slots).finalPrefix :=
  compiled_model (resolver choices)
    (compiler_runs earlier face written choices slots ordinary reads)
    (covered_tape earlier face written choices slots
      (readHead_resolvedEndpoint (resolver choices) slots ordinary reads) covered) prior

theorem checks :
    checkSignature host scope Written = some (continuation earlier face written choices slots).finalScope :=
  (continuation earlier face written choices slots).tape.checks

end
end NatCubical.Glue.Sections.SignatureNativeCoveredJRoofContinuation
