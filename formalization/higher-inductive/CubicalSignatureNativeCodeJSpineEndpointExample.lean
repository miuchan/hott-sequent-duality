import CubicalSignatureNativeCodeJArgumentSpineExample
import CubicalSignatureNativeNestedCodeJLexicalReplay

namespace NatCubical.Glue.Sections.SignatureNativeCodeJSpineEndpointExample

open SignatureIdentityCompiler (Binder CodeIdentity)
open SignatureSurface (Term Synthesized)
open SignatureKaposiKovacsSyntax (Host RawTerm)
open SignatureLexicalTypeClosure (Value)
open SignatureKaposiKovacsDisplayedTermIdentity (BasedRead)
open SignatureKaposiKovacsScopedVariableReplay (code_iff_erase)
open SignatureKaposiKovacsOrderedOperandReplay (selected_code)
open SignatureKaposiKovacsDisplayedComputedPositiveCodeExample (host chosenMethod operandSource operandMethodCode operand_reads operand_code)
open SignatureNativeComputedOperandSpineExample (scope retainedProducer literalOuter literal_replays operand_exact actualOperand)
open SignatureNativeCodeJArgumentSpineExample (original)
open SignatureNativePrefixCodeJSource (Elimination readCodeJ)
open SignatureNativePrefixCodeJOperandReplay (PathRead readOnProof_available readOnProof_eq_readCodeJ selected_line)
open SignatureNativePrefixRawCodeElimination (jCode jMember)
open SignatureNativeNestedCodeJLexicalReplay (MethodSelection nestedMethod outputAt)

noncomputable section

def written : RawTerm := .codeJ literalOuter (.variable 1) operandSource literalOuter (.codeRefl literalOuter)

private def memberCode : Synthesized scope.total → Option (Map scope.total russellUniverse.{0})
  | .member code _ => some code
  | _ => none

private theorem inner_name : jCode original = operandMethodCode := by
  have actual : (RawTerm.elaborate host scope operandSource).bind Value.eraseCore =
      some (.member actualOperand.code actualOperand.member) := by
    rw [operand_reads chosenMethod retainedProducer, Option.bind_some]
    rfl
  have same := Option.some.inj ((outputAt original).symm.trans actual)
  exact (Option.some.inj (congrArg memberCode same)).trans (operand_code chosenMethod retainedProducer)

variable (code : Term scope.total russellUniverse.{0})

private abbrev current := Binder.codes code.name

private abbrev motiveCode : Term (current code).scope russellUniverse.{0} :=
  Term.named ((SignatureLexical.boundCodeLine code.name).endpoint true)

private theorem motiveAt : RawTerm.code host (scope.underMotive (current code)) (.variable 1) = some (motiveCode code) := rfl

private theorem reflexive_name : (current code).refl.thenMap (motiveCode code).name = code.name := by
  apply Map.equal_of_apply_eq
  intro d point
  exact congrArg (fun value : (current code).pointed.total.At d => value.2) ((current code).refl_endpoint point)

private theorem prepares (name : code.name = operandMethodCode) :
    Nonempty (BasedRead host scope (current code) (.variable 1) operandSource) := by
  have converts : host.identity.converts (jCode original) ((current code).refl.thenMap (motiveCode code).name) :=
    inner_name.trans (name.symm.trans (reflexive_name code).symm)
  obtain ⟨⟨data, body, method⟩, checked⟩ := (SignatureSurface.Binding.motive_succeeds host.identity
    (current code) (motiveCode code) (.member (jCode original) (jMember original))).mpr converts
  exact ⟨⟨motiveCode code, motiveAt code, _, outputAt original, data, body, method, checked⟩⟩

private def proofRead (codeAt : RawTerm.code host scope literalOuter = some code) :
    PathRead host scope (.codeRefl literalOuter) where
  type := CodeIdentity.reflexive code.name
  path := ⟨Term.named (CodeIdentity.refl code.name), fun _ => rfl⟩
  checked := by
    change ((RawTerm.code host scope literalOuter).bind fun start =>
      (SignatureSurface.Binding.reflectReflexivity (.code start)).map Value.core).bind Value.eraseCore = _
    rw [codeAt, Option.bind_some]
    rfl

/-- The later code J reads the same actual universe-valued mixed cut
    at both endpoints. Each written occurrence is checked in the original scope. -/
theorem checks : ∃ (emitted : Term scope.total russellUniverse.{0})
    (found : Elimination host scope literalOuter (.variable 1) operandSource literalOuter (.codeRefl literalOuter)),
    RawTerm.code host scope literalOuter = some emitted ∧
      readCodeJ host scope literalOuter (.variable 1) operandSource literalOuter (.codeRefl literalOuter) = some found ∧
      RawTerm.elaborate host scope written = some found.output ∧
      found.first = emitted ∧ found.selected.reached = emitted ∧
      MethodSelection found.fixed.premises (jMember original) := by
  obtain ⟨emitted, codeAt, provenance⟩ := literal_replays
  let path := proofRead emitted codeAt
  have name : emitted.name = operandMethodCode := (selected_code provenance).symm.trans operand_exact
  obtain ⟨ready⟩ := prepares emitted name
  have accepted := readOnProof_available path codeAt (code_iff_erase.mp codeAt) ready rfl rfl
  rw [readOnProof_eq_readCodeJ] at accepted
  obtain ⟨found, chosen⟩ := Option.isSome_iff_exists.mp accepted
  have reached : found.selected.reached = emitted :=
    Synthesized.code.inj (Option.some.inj (found.selected_endpoint_checked.symm.trans (code_iff_erase.mp codeAt)))
  exact ⟨emitted, found, codeAt, chosen, found.checks, Option.some.inj (found.startAt.symm.trans codeAt),
    reached, nestedMethod original found⟩

/-- In the selected kernel call the whole proof comes from reflexivity
    of the actual emitted application, with the original two names. -/
theorem proof_line {found : Elimination host scope literalOuter (.variable 1) operandSource literalOuter (.codeRefl literalOuter)}
    (codeAt : RawTerm.code host scope literalOuter = some code) : found.selected.line = (proofRead code codeAt).line :=
  selected_line (proofRead code codeAt) found

end
end NatCubical.Glue.Sections.SignatureNativeCodeJSpineEndpointExample
