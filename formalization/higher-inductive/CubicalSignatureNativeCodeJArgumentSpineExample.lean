import CubicalSignatureNativeCodeJArgumentSpine
import CubicalSignatureNativeCodeJSpineArguments
import CubicalSignatureNativeComputedOperandSpineExample
import CubicalSignatureNativeBatchedCodeJApplication
import CubicalSignatureNativeFixedCodeMotive

namespace NatCubical.Glue.Sections.SignatureNativeCodeJArgumentSpineExample

open SignatureKaposiKovacsSyntax (Host RawTerm RawType)
open SignatureLexicalTypeClosure (Value)
open SignatureKaposiKovacsDisplayedComputedPositiveCodeExample (host chosenMethod operandMotive inherited_A_reads)
open SignatureNativeComputedOperandSpineExample
  (scope retainedProducer operandCall firstSource first_reads literalOuter literal_replays computedOuter computed_replays)
open SignatureNativeCodeJArgumentSpine
  (Occurrence occurrences evaluateSuffix elaborate_selected decode_selected)
open SignatureNativeCodeJSpineArguments (CheckedArgument CheckedArguments Spine readOriginal)
open SignatureNativeInstalledUniverseSpines (Operand)
open SignatureNativePrefixCodeJSource (Elimination readCodeJ)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixRawCodeElimination (fixedSite fixedChart)
open SignatureNativeBatchedCodeJApplication (Prepare plan plan_prepared plan_ordinary)
open SignatureNativeBatchedCodeJResolution (Call)

noncomputable section

def occurrence : Occurrence literalOuter :=
  ⟨.variable 7, .variable 5, operandMotive, .variable 6, .variable 5, .codeRefl (.variable 5),
    [.external 4, .positive (.variable 6)], rfl⟩

def original : Elimination host scope occurrence.start occurrence.motive occurrence.method occurrence.endpoint occurrence.proof :=
  ⟨_, inherited_A_reads chosenMethod retainedProducer, operandCall⟩

theorem located : occurrences literalOuter = [occurrence] := rfl

/-- The original J kernel supplies the first argument of a written
    positive, external, positive spine. The original checker consumes
    both later cuts and forms the same final decoded type. -/
theorem suffix_checks : ∃ code, RawType.elaborate host scope (.decode literalOuter) = some (.decoded code) := by
  have available : (RawTerm.elaborate host scope occurrence.cut).isSome := by
    change (RawTerm.elaborate host scope firstSource).isSome
    rw [first_reads] <;> rfl
  obtain ⟨reached, checked⟩ := Option.isSome_iff_exists.mp available
  obtain ⟨function, value, atFunction, atValue, applied⟩ :=
    (RawTerm.positive_apply_iff host scope occurrence.prefix occurrence.argument reached).mp checked
  have same : value = original.output := Option.some.inj (atValue.symm.trans original.checks)
  subst value
  obtain ⟨code, accepted, _⟩ := literal_replays
  have suffix : (evaluateSuffix host scope (some reached) occurrence.suffix).bind Host.asCode = some code :=
    (congrArg (fun result : Option (Value scope.total) => result.bind Host.asCode)
      (elaborate_selected host scope occurrence original atFunction applied)).symm.trans accepted
  exact ⟨code, decode_selected host scope occurrence original atFunction applied suffix⟩

private def repeatedOperands : List Operand :=
  [.positive occurrence.argument, .external 4, .positive occurrence.argument]

private def repeatedPlan : CheckedArguments host scope repeatedOperands :=
  .cons (.codeJ original) (.cons (.ordinary (.external 4)) (.cons (.codeJ original) .nil))

def repeatedSpine : Spine host scope computedOuter := ⟨7, repeatedOperands, rfl, repeatedPlan⟩

/-- The same literal J occupies two separate positions around the intervening external cut. -/
theorem repeated_positions : repeatedSpine.locations.map (fun location => (location.position, location.argument)) =
    [(0, occurrence.argument), (2, occurrence.argument)] := rfl

theorem repeated_reads : readOriginal host scope computedOuter = some repeatedSpine := by
  have both : CheckedArgument.read (readCodeJ host scope) (.positive occurrence.argument) = some (.codeJ original) := by
    change (readCodeJ host scope occurrence.start occurrence.motive occurrence.method occurrence.endpoint occurrence.proof).map
      CheckedArgument.codeJ = _
    rw [original.replays, Option.map_some]
  have planAt : CheckedArguments.read (readCodeJ host scope) repeatedOperands = some repeatedPlan := by
    simp only [repeatedOperands, CheckedArguments.read, both, Option.bind_some, Option.bind_eq_bind, Option.pure_def]
    rfl
  unfold readOriginal SignatureNativeCodeJSpineArguments.read
  rw [Option.attach_eq_some _ ⟨(7, repeatedOperands), repeatedSpine.parsed⟩, Option.bind_some, planAt, Option.map_some]
  rfl

/-- Replaying both checked eliminations emits the same code used by the original decoded formation. -/
theorem repeated_formation : ∃ code, RawTerm.code host scope computedOuter = some code ∧
    (repeatedSpine.evaluate.bind Host.asCode) = some code ∧
    RawType.elaborate host scope (.decode computedOuter) = some (.decoded code) := by
  obtain ⟨code, originalCode, _⟩ := computed_replays
  have actual : repeatedSpine.evaluate.bind Host.asCode = some code :=
    (congrArg (fun result => result.bind Host.asCode) repeatedSpine.elaborates).symm.trans originalCode
  refine ⟨code, originalCode, actual, ?_⟩
  rw [repeatedSpine.formation, actual]
  rfl

private abbrev examplePrefix := Prefix.native scope.base
private abbrev exampleSite := fixedSite examplePrefix scope
private abbrev exampleChart := fixedChart examplePrefix scope

private def prepare : Prepare host exampleSite :=
  fun {_ _ _ _ _} found => SignatureNativeFixedCodeMotive.prepare found

private def repeatedCall : Call host exampleSite :=
  let chosen := SignatureNativeFixedCodeMotive.prepareAt original exampleChart
  ⟨occurrence.start, occurrence.motive, occurrence.method, occurrence.endpoint, occurrence.proof,
    original, chosen.1, chosen.2⟩

/-- Both positions of the checked example reach the joint semantic
    preparation, using the actual kernel read at each position. -/
theorem repeated_joint_prepared :
    (plan prepare repeatedSpine.plan).components = [repeatedCall, repeatedCall] := by
  have prepared := SignatureNativeFixedCodeMotive.prepare_replays original exampleChart
  change (plan prepare (.cons (.codeJ original) (.cons (.ordinary (.external 4)) (.cons (.codeJ original) .nil)))).components = _
  rw [plan_prepared prepare original prepared, plan_ordinary, plan_prepared prepare original prepared]
  rfl

end
end NatCubical.Glue.Sections.SignatureNativeCodeJArgumentSpineExample
