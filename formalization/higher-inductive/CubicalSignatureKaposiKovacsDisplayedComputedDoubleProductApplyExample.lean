import CubicalSignatureKaposiKovacsDisplayedComputedDoubleProductResult
import CubicalSignatureKaposiKovacsDisplayedRecoveredApplicationSpine

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedComputedDoubleProductApplyExample

open SignatureKaposiKovacsSyntax (RawTerm)
open SignatureKaposiKovacsDisplayedScopedEvaluation
  (Reader ScopeReader ComputedProduct evaluateRecovered readMember readMember_infinitaryApply_computed
    evaluateRecovered_infinitaryProduct_succ evaluateRecovered_codeJ_succ)
open SignatureKaposiKovacsDisplayedRecursiveAtoms (Readback)
open SignatureKaposiKovacsDisplayedCodeMotiveScope (readReflexivePath read_reflexive_path_replays)

noncomputable section

private abbrev recoveredRead (depth : Nat) : ScopeReader host :=
  fun reader source => evaluateRecovered depth reader source

private theorem recovered_start (depth : Nat) :
    (recoveredRead depth reader (.variable 1)).bind Readback.asCode = some startCode := by
  cases depth <;> rfl

private theorem recovered_method (depth : Nat) :
    (recoveredRead depth reader (.variable 0)).bind Readback.asMember = some displayedMethod := by
  cases depth <;> rfl

private theorem recovered_terminal (depth : Nat) :
    (recoveredRead depth twice (.variable 3)).bind Readback.asCode = some checkedTerminal := by
  cases depth <;>
    change ((((twice.codes (.variable 3)).map Readback.code).orElse (fun _ =>
      (twice.members (.variable 3)).map Readback.member)).orElse (fun _ =>
      (twice.roots 3).map Readback.stage)).bind Readback.asCode = _ <;>
    rw [terminal_source] <;> rfl

private theorem recovered_inner_motive (depth : Nat) :
    (recoveredRead (depth+1) pulled innerSource).bind Readback.asCode = some checkedLeaf :=
  congrArg (fun read => read.bind Readback.asCode)
    (evaluateRecovered_infinitaryProduct_succ pulled depth inner_domain_reads (recovered_terminal depth))

private theorem recovered_motive (depth : Nat) :
    (recoveredRead (depth+1+1) opened motiveSource).bind Readback.asCode = some checkedMotive :=
  congrArg (fun read => read.bind Readback.asCode)
    (evaluateRecovered_infinitaryProduct_succ opened (depth+1) product_domain_reads (recovered_inner_motive depth))

private theorem direct_path :
    readReflexivePath startCode startCode (.codeRefl (.variable 1)) = some nativePath :=
  read_reflexive_path_replays (domain := startCode) rfl

private theorem recovered_function (depth : Nat) :
    (recoveredRead (depth+1+1+1) reader functionSource).bind Readback.asMember = some call.reading := by
  have result := evaluateRecovered_codeJ_succ reader (depth+1+1)
    (recovered_start (depth+1+1+1)) (recovered_method (depth+1+1+1)) (recovered_start (depth+1+1+1))
    (recovered_motive depth) (by rw [direct_path]; rfl) exact_displayed_function
  exact congrArg (fun read => read.bind Readback.asMember) result

private abbrev outerSelected : ComputedProduct call.reading :=
  ⟨originalProduct, opened, call.reading, rfl, displayResidual⟩

private theorem recover_outer (depth : Nat) :
    reader.readComputedProduct (recoveredRead (depth+1)) functionSource call.reading = some outerSelected :=
  reader.readComputedCodeProduct_replays (recoveredRead (depth+1))
    (recovered_start (depth+1)) (recovered_method (depth+1)) (recovered_start (depth+1))
    (by rw [direct_path]; rfl) product_domain_reads (recovered_inner_motive depth) checked call exact_call

private theorem first_computed_cut :
    reader.readComputedApplication (recoveredRead (sizeOf functionSource)) call.reading 4 = some displayedApplication := by
  let depth := sizeOf functionSource
  have budget : depth - 1 + 1 = depth := by decide
  have leafRead := budget ▸ recovered_inner_motive (depth - 1)
  have replay := reader.readComputedCodeApplication_replays (recoveredRead depth)
    (argument := 4) (recovered_start depth) (recovered_method depth) (recovered_start depth)
    (by rw [direct_path]; rfl) product_domain_reads leafRead checked call exact_call
  exact replay.trans displayed_application_reads

/-- The first cut is accepted by the ordinary scoped source reader. -/
theorem first_scoped_application_reads (depth : Nat) :
    readMember (depth+1+1+1) reader firstApplication = some displayedApplication :=
  readMember_infinitaryApply_computed reader _ (scoped_function_reads depth) rfl rfl rfl first_computed_cut

private abbrev innerSelected : ComputedProduct displayedApplication :=
  ⟨innerOrigin, pulled, displayedApplication, rfl, innerResidual⟩

private abbrev advanceReads (depth : Nat) :=
  ComputedProduct.advance_replays (host := host) (scope := scope) (P := base) (over := erase)
    (function := functionSource) (first := call.reading)
    outerSelected (recoveredRead depth) 4 displayedApplication
    (innerToken := 8) (body := .variable 3) rfl (external := innerExternal)
    inner_domain_reads (codomain := checkedTerminal) (recovered_terminal depth) sourceArgumentValue
    rfl (currentExternal := external) (numeral base 4) rfl frame_domain_aligned

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
private theorem advance_inner (depth : Nat) :
    outerSelected.advance (recoveredRead depth) 4 displayedApplication = some innerSelected := by
  have replay := advanceReads depth
  dsimp only at replay
  have commuted := replay (by
    change (selection.bodyParameter sourceArgumentValue).thenMap
      (SignatureKaposiKovacsDisplayedExternal.retain shownScope external shownErase).value =
        erase.thenMap (original.originalArgument displayResidual.native actualArgument)
    exact selected_argument_read)
  have coded := commuted (by
    change displayedApplication.ordinaryCode = innerChange.thenMap innerOrigin.code.code.name
    exact innerResidual.code_exact)
  have determined := coded (by
    change SignatureKaposiKovacsDisplayedInfinitaryCodes.selectedPredicate displayedApplication =
      (selection.bodyParameter sourceArgumentValue).thenMap
        (SignatureKaposiKovacsDisplayedVaryingJ.promoteWitness innerOrigin.code.witness)
    exact innerResidual.predicate_exact)
  exact determined

private theorem recover_inner (depth : Nat) :
    reader.readComputedProduct (recoveredRead (depth+1+1+1)) firstApplication displayedApplication = some innerSelected := by
  have step := reader.readComputedApplyProduct_replays (recoveredRead (depth+1+1+1)) displayedApplication
    (recovered_function depth) (recover_outer (depth+1+1))
  exact step.trans (advance_inner (depth+1+1+1))

private theorem second_computed_cut :
    reader.readComputedApplication (recoveredRead (sizeOf firstApplication)) displayedApplication 6 = some finalDisplayed := by
  have budget : sizeOf firstApplication - 3 + 1 + 1 + 1 = sizeOf firstApplication := by decide
  have source := budget ▸ recover_inner (sizeOf firstApplication - 3)
  rw [reader.readComputedApplication_of_product (recoveredRead (sizeOf firstApplication)) displayedApplication 6 source]
  exact second_display_cut

/-- The ordinary scoped reader rechecks the computed double product,
    retains its first body after the cut at four, and applies it at six. -/
theorem scoped_double_application_reads (depth : Nat) :
    readMember (depth+1+1+1) reader applicationSource = some finalDisplayed :=
  readMember_infinitaryApply_computed reader _ (first_scoped_application_reads depth) rfl rfl rfl second_computed_cut

/-- Both source cuts fit in the default size-of-source budget. -/
theorem double_application_at_source_size :
    readMember (sizeOf applicationSource) reader applicationSource = some finalDisplayed := by
  have budget : sizeOf applicationSource - 3 + 1 + 1 + 1 = sizeOf applicationSource := by decide
  exact budget ▸ scoped_double_application_reads (sizeOf applicationSource - 3)
end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedComputedDoubleProductApplyExample
