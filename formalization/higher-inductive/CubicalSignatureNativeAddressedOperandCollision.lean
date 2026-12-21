import CubicalSignatureNativeProductOperandCutFailure
import CubicalSignatureKaposiKovacsAddressedOperandReplay
import CubicalSignatureKaposiKovacsAddressedProductCuts
import CubicalSignatureKaposiKovacsAddressedJReplay
import CubicalSignatureKaposiKovacsDisplayedComputedPositiveCodeNativeExample

namespace NatCubical.Glue.Sections.SignatureNativeAddressedOperandCollision

open SignatureSurface (MemberAt)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsRawRenaming (term term_id)
open SignatureKaposiKovacsProductOperandCatalogue (operandCode related_code)
open SignatureKaposiKovacsOrderedOperandReplay (operandSources hit_iff)
open SignatureKaposiKovacsAddressedOperandReplay (readAt readAt_iff readAt_rechecks)
open SignatureKaposiKovacsAddressedProductCuts (State step run step_native)
open SignatureLexicalTypeClosure (Value)
open SignatureKaposiKovacsPairedProductTails (Related Replays)
open SignatureKaposiKovacsDisplayedComputedDoubleProductApplyExample
open SignatureNativeProductOperandCollision
open SignatureNativeProductOperandCutFailure

noncomputable section

private theorem candidates_list : operandSources candidates = [aliasOperand, functionSource] := rfl

abbrev expected := operandCode initialProvenance
abbrev expectedMoved := extensionChange.rename.change.thenMap expected

theorem original_address :
    readAt host scope expected candidates 1 = some initialProvenance :=
  readAt_iff.mpr ⟨functionSource, rfl, initial_native_provenance, rfl⟩

private theorem candidates_recheck (candidate : RawTerm) (present : candidate ∈ operandSources candidates) :
    Replays host host extensionChange candidate (term extensionChange.rename.index candidate) := by
  rw [candidates_list] at present
  have spelling : term extensionChange.rename.index candidate = candidate := term_id candidate
  rw [spelling]
  rcases (show candidate = aliasOperand ∨ candidate = functionSource from by simpa using present) with rfl | rfl
  · intro original accepted
    rw [original_alias_misses] at accepted
    cases accepted
  · intro original accepted
    have same := Option.some.inj (initial_native_provenance.symm.trans accepted)
    subst original
    exact ⟨retaining, retains, original_related⟩

/-- Recording the original operand position bypasses the new earlier
    cut candidate whose equal code carries a different tail. -/
theorem rechecked_address :
    readAt host extended expectedMoved candidates 1 = some retaining ∧
      Related extensionChange.rename.change initialProvenance retaining := by
  obtain ⟨selected, selectedAt, compared⟩ := readAt_rechecks host host extensionChange rfl candidates_recheck original_address
  have spelling : term extensionChange.rename.index candidates = candidates := term_id candidates
  rw [spelling] at selectedAt
  obtain ⟨candidate, raw, native, _⟩ := readAt_iff.mp selectedAt
  have address : functionSource = candidate := Option.some.inj raw
  subst candidate
  have same := Option.some.inj (retains.symm.trans native)
  subst selected
  exact ⟨selectedAt, compared⟩

theorem earlier_address :
    readAt host extended expectedMoved candidates 0 = some stopping :=
  readAt_iff.mpr ⟨aliasOperand, rfl, stops, same_code.symm.trans (related_code original_related)⟩

/-- The addressed read preserves the original function's actual second
    cut. The ordinary auxiliary search picks the other address whose
    original written function admits just its first cut. -/
theorem addressed_cut :
    RawTerm.readCodeProductOperand host extended expectedMoved candidates = some stopping ∧
    readAt host extended expectedMoved candidates 1 = some retaining ∧
    RawTerm.elaborate host extended aliasSecond = none ∧
    ∃ (code : Map extended.total russellUniverse.{0}) (result : MemberAt code),
      RawTerm.elaborate host extended applicationSource = some (.core (.member code result)) :=
  ⟨changed_chooses_alias, rechecked_address.1, written_cut_difference⟩

private theorem no_head {code : Map extended.total russellUniverse.{0}} (member : MemberAt code) (token : Nat) :
    host.smallApplyWithOrigin extended (.core (.member code member)) token = none :=
  (host.smallApplyWithOrigin_eq_none_iff extended (.core (.member code member)) token).mpr
    ⟨rfl, host.smallApplyAtOrigin_core extended _ token⟩

/-- Starting with the same actually checked J value, using the recorded
    address recovers both native cuts with the same whole final output. -/
theorem addressed_run :
    ∃ (member : MemberAt (operandCode retaining)) (finished : State extended),
      RawTerm.elaborate host extended functionSource = some (.core (.member _ member)) ∧
      run host extended ⟨.core (.member _ member), some retaining⟩ [4, 6] = some finished ∧
      RawTerm.elaborate host extended applicationSource = some finished.value ∧
      run host extended ⟨.core (.member _ member), some stopping⟩ [4, 6] = none := by
  obtain ⟨member, initial⟩ := retained_member
  obtain ⟨first, atFirst⟩ := retained_first_accepts
  obtain ⟨_, result, atResult⟩ := retained_second_accepts
  have firstStep := step_native initial retains (no_head member 4) atFirst
  have secondStep := step_native atFirst retained_first_provenance (no_head first 6) atResult
  have actualTail : host.advanceProduct extended retaining 4 (.core (.member retainedCutCode first)) =
      some ⟨retainedInner, .last⟩ :=
    (RawTerm.readComputedProductProvenance_of_apply host extended initial retains atFirst).symm.trans retained_first_provenance
  let output : Value extended.total := .core (.member _ result)
  refine ⟨member, ⟨output, host.advanceProduct extended ⟨retainedInner, .last⟩ 6 output⟩, initial, ?_, atResult, ?_⟩
  · rw [run, firstStep, Option.bind_some, actualTail, run, secondStep]
    rfl
  · rw [run, step, Option.bind_some]
    cases firstAt : host.smallApplyComputed extended (.core (.member (operandCode retaining) member)) 4
      (fun _ => some stopping.head) with
    | none => rfl
    | some value =>
      change run host extended ⟨value, host.advanceProduct extended stopping 4 value⟩ [6] = none
      rw [alias_cannot_advance 4 value]
      rfl

end
end NatCubical.Glue.Sections.SignatureNativeAddressedOperandCollision

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedComputedPositiveCodeExample

open SignatureKaposiKovacsSyntax (Host RawTerm)
open SignatureLexicalTypeClosure (Value)
open SignatureKaposiKovacsAddressedOperandReplay (readAt readAt_iff)
open SignatureKaposiKovacsAddressedProductFormation (readFormationAt_replays)
open SignatureKaposiKovacsAddressedJReplay (withFormation readMemberAt)
open SignatureKaposiKovacsAddressedProductCuts (State run step_native)
open SignatureNativePrefixMemberJSource (Center Elimination)

noncomputable section

def addressedStart : State scope := ⟨.core (.member outerComputed.code outerComputed.member), some outerProvenance⟩

/-- The recorded operand passes the actual computed motive check and
    gives the original checked member-J value and retained product. -/
theorem addressed_native_start :
    readMemberAt host scope (.variable 1) (.variable 2) 7 codeSource (.variable 0) (.variable 2)
      (.memberRefl (.variable 1) (.variable 2)) 0 = some addressedStart := by
  have operand : readAt host (actualBody chosenMethod) (computedCodomain chosenMethod).name codeSource 0 =
      some (extractedOperand chosenMethod) :=
    readAt_iff.mpr ⟨operandSource, rfl, operand_origin_reads chosenMethod, computed_origin_name chosenMethod⟩
  have formed := readFormationAt_replays (token := 7) (scope := scope.underMotive outerBinder)
    (domain := outerExternal) rfl (computed_codomain_reads chosenMethod) rfl operand
  let found : Elimination host scope (.variable 1) (.variable 2) (.infinitaryProduct 7 codeSource) (.variable 0)
      (.variable 2) (.memberRefl (.variable 1) (.variable 2)) :=
    ⟨⟨unitCode, outer_code_reads, unitMember, outer_point_reads⟩, outerJ⟩
  unfold readMemberAt
  rw [found.replays]
  change withFormation outerJ 0 = some addressedStart
  unfold withFormation
  have formedAtBinder : SignatureKaposiKovacsAddressedProductFormation.readFormationAt host
      (scope.underMotive outerJ.binder) 7 codeSource 0 = _ := formed
  rw [formedAtBinder]
  have output := Option.some.inj (found.checks.symm.trans outer_function_reads)
  unfold addressedStart
  rw [← output]
  rfl

/-- The same native member and its recorded continuation execute both
    original cuts, with the exact original final result. -/
theorem addressed_native_run :
    ∃ finish, run host scope addressedStart [4, 6] = some finish ∧
      RawTerm.elaborate host scope applicationSource = some finish.value := by
  have noHead {code : Map scope.total russellUniverse.{0}} (member : SignatureSurface.MemberAt code) (token : Nat) :
      host.smallApplyWithOrigin scope (.core (.member code member)) token = none := by
    refine (host.smallApplyWithOrigin_eq_none_iff scope _ token).mpr ⟨?_, host.smallApplyAtOrigin_core scope _ token⟩
    unfold Host.smallApply
    cases host.external.term scope.base token with
    | none => rfl
    | some value => cases value; rfl
  have first := step_native outer_function_reads outer_origin_reads (noHead outerComputed.member 4) first_cut_reads
  have second := step_native first_cut_reads first_native_provenance (noHead firstMember 6) second_cut_reads
  have actualTail : host.advanceProduct scope outerProvenance 4 firstValue = some ⟨actualInnerHead, .last⟩ :=
    (RawTerm.readComputedProductProvenance_of_apply host scope outer_function_reads outer_origin_reads first_cut_reads).symm.trans
      first_native_provenance
  refine ⟨⟨.core (.member finalCode finalMember), host.advanceProduct scope ⟨actualInnerHead, .last⟩ 6
    (.core (.member finalCode finalMember))⟩, ?_, second_cut_reads⟩
  rw [run, addressedStart, first, Option.bind_some, actualTail, run, second]
  rfl

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedComputedPositiveCodeExample
