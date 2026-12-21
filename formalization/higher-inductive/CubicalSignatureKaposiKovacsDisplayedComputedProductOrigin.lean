import CubicalSignatureKaposiKovacsDisplayedProductOrigin
import CubicalSignatureKaposiKovacsDisplayedGeneralCodeMotiveJ
import CubicalSignatureKaposiKovacsDisplayedGeneralMotiveJ

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedInfinitaryCodes

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term MemberAt)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading CoreRead)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode CodeWitness)
open SignatureKaposiKovacsDisplayedVaryingJ (universalPredicates promoteWitness evaluateUniversal evaluateUniversal_promote evaluate_universal_agrees)
open SignatureKaposiKovacsDisplayedDerivedJ (realizedMember_universal)
open SignatureKaposiKovacsDisplayedExternal (retain local_argument sourceArgument smallProduct)
open SignatureKaposiKovacsDisplayedMixedArgument (Domain)
open SignatureKaposiKovacsDisplayedProductRecursion (ValueOver)
open SignatureLargeApplication (decodedArgument decodedArgument_at)
open SignatureExternalProducts (Argument)
open SignatureKaposiKovacsDisplayedCodePathField (promote_abstractUniversal)

universe u

noncomputable section

section Residual

variable {host : Host.{u}} {current : Scope.{u}} {E : Context.{u}} {erase : Map E current.total} {source : RawTerm}
  (reading : Reading host erase source)

/-- Read the actual predicate selected by a member, in the universal predicate representation. -/
abbrev selectedPredicate : Map E (universalPredicates.{u}).family.total :=
  (reading.parameter.thenMap reading.domain.parameters).thenMap (promoteWitness reading.domain.witness)

private theorem selected_fits : reading.universal.thenMap Russell.decoded.projection =
    (selectedPredicate reading).thenMap (universalPredicates.{u}).family.projection :=
  (congrArg reading.parameter.thenMap reading.domain.universal_over).trans
    (congrArg (reading.parameter.thenMap reading.domain.parameters).thenMap reading.domain.witness.over.symm)

theorem selectedPredicate_evaluates : reading.displayedCode =
    evaluateUniversal (selectedPredicate reading) reading.universal (selected_fits reading) :=
  (reading.domain.witness.apply_substitute reading.parameter reading.domain.parameters reading.domain.universal
    reading.domain.universal_over).symm.trans
    (evaluateUniversal_promote reading.domain.witness (reading.parameter.thenMap reading.domain.parameters) reading.universal
      (congrArg reading.parameter.thenMap reading.domain.universal_over)).symm

/-- Exact selected substitutions carry a computed result back to the actual checked product.
    The only witness compared is the one already selected by the result reading. -/
structure CoreProductResidual (origin : ProductOrigin host) where
  native : Map current.total origin.scope.total
  shown : Map E origin.context
  commutes : shown.thenMap origin.over = erase.thenMap native
  code_exact : reading.ordinaryCode = native.thenMap origin.code.code.name
  predicate_exact : selectedPredicate reading = shown.thenMap (promoteWitness origin.code.witness)

variable {reading} {origin : ProductOrigin host} (residual : CoreProductResidual reading origin)

/-- Carry the original body witness to the actual ordinary code of the computed member. -/
def CoreProductResidual.witness : CodeWitness (erase.thenMap reading.ordinaryCode) :=
  let witness := origin.code.witness.reindex residual.shown
  ⟨witness.context, witness.code, witness.predicate, witness.over.trans
    ((congrArg (fun map => map.thenMap origin.code.code.name) residual.commutes).trans
      (congrArg erase.thenMap residual.code_exact.symm))⟩

theorem CoreProductResidual.witness_exact : promoteWitness residual.witness = selectedPredicate reading :=
  residual.predicate_exact.symm

private theorem core_universal (code : Term current.total russellUniverse.{u})
    (witness : CodeWitness (erase.thenMap code.name)) (member : MemberAt code.name) :
    (Reading.coreDomain code witness member).universal =
      erase.thenMap (member.term.name.thenMap (Russell.decoded.reindexFamilyMap code.name).value) :=
  congrArg (fun map => erase.thenMap (member.term.name.thenMap map)) (realizedMember_universal (Map.identityMap current.total) code.name)

private theorem reading_universal : reading.universal =
    erase.thenMap (reading.ordinaryMember.term.name.thenMap (Russell.decoded.reindexFamilyMap reading.ordinaryCode).value) := by
  let decode := (Russell.decoded.reindexFamilyMap reading.code.name).value
  let realization := (SignatureLexical.decodedMap reading.change reading.code.name).value
  calc
    _ = erase.thenMap (reading.term.name.thenMap decode) := reading.universal_reads
    _ = erase.thenMap ((reading.ordinaryMember.term.name.thenMap realization).thenMap decode) :=
      congrArg (fun value : Map current.total (Russell.decodeFibrant reading.code.name).family.total =>
        erase.thenMap (value.thenMap decode)) reading.ordinary_reads.symm
    _ = _ := congrArg (fun map => erase.thenMap (reading.ordinaryMember.term.name.thenMap map))
      (realizedMember_universal reading.change reading.code.name)

private abbrev restored := Reading.coreDomain (Term.named reading.ordinaryCode) residual.witness reading.ordinaryMember

private theorem restored_code : reading.displayedCode = (restored residual).codeAt := by
  let witness := residual.witness
  let restored := restored residual
  have sameValue : reading.universal = restored.universal :=
    reading_universal.trans (core_universal (Term.named reading.ordinaryCode) witness reading.ordinaryMember).symm
  have samePredicate : selectedPredicate reading = (Map.identityMap E).thenMap (promoteWitness witness) :=
    residual.witness_exact.symm
  have reads := evaluate_universal_agrees samePredicate sameValue (selected_fits reading)
    (restored.universal_over.trans (congrArg (Map.identityMap E).thenMap witness.over.symm))
  exact (selectedPredicate_evaluates reading).trans
    (reads.trans (evaluateUniversal_promote witness (Map.identityMap E) restored.universal restored.universal_over))

/-- Rebase the actual checked core member over the retained original product witness. -/
def CoreProductResidual.restoreCore
    (checked : RawTerm.elaborate host current source = some (.core (.member reading.ordinaryCode reading.ordinaryMember))) :
    Reading host erase source :=
  let atResult : MemberAt (restored residual).codeAt := restored_code residual ▸ reading.displayedMember
  Reading.ofCoreSection (Term.named reading.ordinaryCode) residual.witness reading.ordinaryMember checked
    atResult.term.name (Map.equal_of_apply_eq atResult.atParameter)

theorem CoreProductResidual.restoreCore_displayed
    (checked : RawTerm.elaborate host current source = some (.core (.member reading.ordinaryCode reading.ordinaryMember))) :
    (residual.restoreCore checked).displayedCode = reading.displayedCode := by
  let domain := restored residual
  let atResult : MemberAt domain.codeAt := restored_code residual ▸ reading.displayedMember
  have projects : atResult.term.name.thenMap domain.family.projection = Map.identityMap E :=
    Map.equal_of_apply_eq atResult.atParameter
  exact (congrArg (fun map => map.thenMap domain.codeAt) projects).trans (restored_code residual).symm

private theorem transported_member_universal {X : Context.{u}} {first next : Map X russellUniverse.{u}}
    (same : first = next) (member : MemberAt first) :
    (show MemberAt next from same ▸ member).term.name.thenMap (Russell.decoded.reindexFamilyMap next).value =
      member.term.name.thenMap (Russell.decoded.reindexFamilyMap first).value := by
  cases same
  rfl

private theorem displayed_member_universal (result : Reading host erase source) :
    result.displayedMember.term.name.thenMap (Russell.decoded.reindexFamilyMap result.displayedCode).value =
      result.displayed.thenMap (Russell.decoded.reindexFamilyMap result.domain.codeAt).value := by
  have reads : result.displayedMember.term.name.thenMap
      (SignatureLexical.decodedMap result.parameter result.domain.codeAt).value = result.displayed :=
    Map.equal_of_apply_eq fun point => SignatureLexical.member_reads result.parameter result.domain.codeAt result.displayed (fun _ => rfl) point
  exact (congrArg result.displayedMember.term.name.thenMap
    (realizedMember_universal result.parameter result.domain.codeAt).symm).trans
      (congrArg (fun map => map.thenMap (Russell.decoded.reindexFamilyMap result.domain.codeAt).value) reads)

/-- Witness restoration retains the original displayed section as an actual universal decoded member. -/
theorem CoreProductResidual.restoreCore_displayed_value
    (checked : RawTerm.elaborate host current source = some (.core (.member reading.ordinaryCode reading.ordinaryMember))) :
    (residual.restoreCore checked).displayedMember.term.name.thenMap
        (Russell.decoded.reindexFamilyMap (residual.restoreCore checked).displayedCode).value =
      reading.displayedMember.term.name.thenMap (Russell.decoded.reindexFamilyMap reading.displayedCode).value :=
  (displayed_member_universal (residual.restoreCore checked)).trans
    (transported_member_universal (restored_code residual) reading.displayedMember)

/-- The actual computed native function in the original product chart. -/
def CoreProductResidual.originalMember : MemberAt (residual.native.thenMap origin.code.code.name) :=
  residual.code_exact ▸ reading.ordinaryMember

private def originalValue : ValueOver (.decoded origin.code.code) origin.over E := by
  let selected := decodedArgument residual.native origin.code.code residual.originalMember
  have projects : selected.name.thenMap (Russell.decodeFibrant origin.code.code.name).family.projection =
      residual.native := Map.equal_of_apply_eq fun point =>
    decodedArgument_at residual.native origin.code.code residual.originalMember point
  exact ⟨residual.shown, erase.thenMap selected.name, (congrArg erase.thenMap projects).trans residual.commutes.symm⟩

private abbrev originalDomain := Domain.ofValue (originalValue residual) origin.code.witness

private theorem original_universal : (originalDomain residual).universal = reading.universal := by
  have selected :=
    congrArg (fun map => (erase.thenMap residual.originalMember.term.name).thenMap map)
      (realizedMember_universal residual.native origin.code.code.name)
  have values := transported_member_universal residual.code_exact reading.ordinaryMember
  exact selected.trans ((congrArg erase.thenMap values).trans reading_universal.symm)

private theorem original_display_code : reading.displayedCode = (originalDomain residual).codeAt := by
  let old := originalDomain residual
  let same := evaluate_universal_agrees residual.predicate_exact (original_universal residual).symm
    (selected_fits reading) (old.universal_over.trans
      (congrArg residual.shown.thenMap origin.code.witness.over.symm))
  exact (selectedPredicate_evaluates reading).trans
    (same.trans (evaluateUniversal_promote origin.code.witness residual.shown old.universal old.universal_over))

private def selectedOriginal : MemberAt (originalDomain residual).codeAt :=
  original_display_code residual ▸ reading.displayedMember

/-- Interpret the selected displayed function over its original product witness. -/
def CoreProductResidual.selection : ProductOrigin.Selection origin erase source :=
  ⟨E, originalValue residual, (selectedOriginal residual).term.name⟩

theorem CoreProductResidual.selection_code :
    (residual.selection.displayed.thenMap (originalDomain residual).family.projection).thenMap
      (originalDomain residual).codeAt = reading.displayedCode := by
  have atBase : (selectedOriginal residual).term.name.thenMap (originalDomain residual).family.projection =
      Map.identityMap E := Map.equal_of_apply_eq (selectedOriginal residual).atParameter
  exact (congrArg (fun map => map.thenMap (originalDomain residual).codeAt) atBase).trans
    (original_display_code residual).symm

theorem CoreProductResidual.function_reads :
    (retainedFunction origin.over origin.domain origin.body.code origin.body.witness residual.selection.value
      residual.selection.displayed).thenMap (SignatureLexical.decodedMap origin.over origin.code.code.name).value =
      (erase.thenMap residual.originalMember.term.name).thenMap
        (SignatureLexical.decodedMap residual.native origin.code.code.name).value := by
  have atBase : (selectedOriginal residual).term.name.thenMap (originalDomain residual).family.projection =
      Map.identityMap E := Map.equal_of_apply_eq (selectedOriginal residual).atParameter
  exact (retainedFunction_value origin.over origin.domain origin.body.code origin.body.witness
    residual.selection.value residual.selection.displayed).trans
      (congrArg (fun map => map.thenMap (originalValue residual).value) atBase)

theorem CoreProductResidual.argument_reads (argument : Argument origin.domain) :
    (residual.selection.bodyParameter argument).thenMap (retain origin.scope origin.domain origin.over).value =
      (erase.thenMap residual.native).thenMap (sourceArgument origin.scope origin.domain argument).term.name := by
  have atBase : (selectedOriginal residual).term.name.thenMap (originalDomain residual).family.projection =
      Map.identityMap E := Map.equal_of_apply_eq (selectedOriginal residual).atParameter
  have reading := congrArg (fun map =>
    ((map.thenMap residual.shown).thenMap
      (SignatureKaposiKovacsDisplayedExternal.localArgument origin.scope origin.domain origin.over argument).term.name).thenMap
        (retain origin.scope origin.domain origin.over).value) atBase
  exact reading.trans ((congrArg residual.shown.thenMap (local_argument origin.scope origin.domain origin.over argument)).trans
    (congrArg (fun map => map.thenMap (sourceArgument origin.scope origin.domain argument).term.name) residual.commutes))

/-- The bound-origin branch uses the current head for a core value. -/
theorem coreInfinitary_uses_current_head (token : Nat)
    (checked : RawTerm.elaborate host current source = some (.core (.member reading.ordinaryCode reading.ordinaryMember))) :
    host.smallApplyWithOrigin current reading.lexical token =
      host.smallApply current (.core (.member reading.ordinaryCode reading.ordinaryMember)) token := by
  have actual := Option.some.inj (reading.checked.symm.trans checked)
  rw [actual]
  unfold Host.smallApplyWithOrigin
  rw [host.smallApplyAtOrigin_core current (.member reading.ordinaryCode reading.ordinaryMember) token]
  cases host.smallApply current (.core (.member reading.ordinaryCode reading.ordinaryMember)) token <;> rfl

/-- The current-head lookup can decline before computed recovery runs. -/
theorem coreInfinitary_missing_head {token : Nat}
    (checked : RawTerm.elaborate host current source = some (.core (.member reading.ordinaryCode reading.ordinaryMember)))
    (missing : host.smallProduct current.total reading.ordinaryCode = none) :
    host.smallApplyWithOrigin current reading.lexical token = none := by
  rw [coreInfinitary_uses_current_head (reading := reading) token checked]
  unfold Host.smallApply
  cases host.external.term current.base token with
  | none => rfl
  | some selected =>
    cases selected
    simp only [Option.bind_eq_bind, Option.bind_some, SignatureLexicalTypeClosure.Value.eraseCore_core, missing, Option.bind_none]

end Residual

section SelectedCut

variable {host : Host.{u}} {current : Scope.{u}} {E : Context.{u}} {over : Map E current.total}
  {source : RawTerm} {origin : ProductOrigin host}
  (selection : ProductOrigin.Selection origin over source) (argument : Argument origin.domain)
  {code : Map current.total russellUniverse.{u}} (member : MemberAt code)
  (aligned : selection.resultName argument = over.thenMap code)

/-- The selected cut retains the original codomain predicate at the actual
displayed argument, including when that codomain is another product. -/
theorem Selection.result_selectedPredicate {token : Nat}
    (accepted : RawTerm.elaborate host current (.infinitaryApply source token) = some (.core (.member code member)))
    (agrees : selection.bodyValue argument = (selection.resultDomain argument member aligned).universal) :
    selectedPredicate (selection.result argument member aligned accepted agrees) =
      (selection.bodyParameter argument).thenMap (promoteWitness origin.body.witness) := by
  unfold selectedPredicate
  rw [selection.result_parameter argument member aligned accepted agrees]
  rfl

end SelectedCut

section CoreProducer

variable {host : Host.{u}} {scope : Scope.{u}} {E : Context.{u}} {over : Map E scope.total} {source : RawTerm}
  (native : CoreRead host scope source) (witness : CodeWitness (over.thenMap native.code))
  (shown : Map E (native.domain witness).family.total)
  (projects : shown.thenMap (native.domain witness).family.projection = Map.identityMap E)

theorem core_selectedPredicate : selectedPredicate (native.withDisplay witness shown projects) = promoteWitness witness :=
  congrArg (fun map => map.thenMap (promoteWitness witness)) projects

end CoreProducer

section CodeJ

open SignatureKaposiKovacsDisplayedGeneralCodeMotive
  (openedScope openedDisplay openedErase PathInput Checked original_code)

variable {host : Host.{u}} {scope : Scope.{u}} {E : Context.{u}} {over : Map E scope.total}
  {domainSource methodSource endpointSource proofSource bodySource : RawTerm}
  (domain : CheckedCode host over domainSource) (method : Reading host over methodSource)
  {token : Nat} {external : Fibrant.{u+1,u} (openedScope domain).base}
  (checkedDomain : host.external.type (openedScope domain).base token = some external)
  (body : CheckedCode host (scope := (openedScope domain).underExternal external)
    (retain (openedScope domain) external (openedErase domain)).value bodySource)

/-- The exact small product compiled in the actual opened universe motive. -/
def openedCodeProduct : ProductOrigin host :=
  ⟨openedScope domain, openedDisplay domain, openedErase domain, token, bodySource, external, checkedDomain, body⟩

variable (selected : Checked domain (openedCodeProduct domain checkedDomain body).code method)
  (endpoint : CheckedCode host over endpointSource) (input : PathInput domain endpoint proofSource)
  (call : Checked.JCall selected endpoint input)

/-- A universe J whose actual checked motive is a small product carries the whole native and
    displayed substitutions to that original product. -/
def codeJ_productResidual : CoreProductResidual call.reading (openedCodeProduct domain checkedDomain body) where
  native := call.result.arguments.identity
  shown := call.argument
  commutes := call.argument_projects
  code_exact := by
    change call.result.arguments.identity.thenMap selected.native.data.code = _
    exact congrArg call.result.arguments.identity.thenMap (original_code domain (openedCodeProduct domain checkedDomain body).code selected.native)
  predicate_exact := by
    have actual : selectedPredicate call.reading = promoteWitness call.witness :=
      core_selectedPredicate call.core call.witness _ _
    exact actual.trans (promote_abstractUniversal (over.thenMap call.core.code) call.atResult call.result_code)

/-- The checked J result can reuse the original product predicate at its actual simultaneous substitution. -/
theorem codeJ_restore_product_display :
    ((codeJ_productResidual domain method checkedDomain body selected endpoint input call).restoreCore call.core.checked).displayedCode =
      call.reading.displayedCode :=
  (codeJ_productResidual domain method checkedDomain body selected endpoint input call).restoreCore_displayed call.core.checked

/-- The earlier raw branch can skip the actual computed result. -/
theorem codeJ_product_missing_head {argumentToken : Nat}
    (missing : host.smallProduct scope.total call.core.code = none) :
    host.smallApplyWithOrigin scope call.reading.lexical argumentToken = none :=
  coreInfinitary_missing_head (reading := call.reading) call.core.checked missing

end CodeJ

section MemberJ

open SignatureKaposiKovacsDisplayedProofMotive (opened displayedOpening eraseOpening)
open SignatureKaposiKovacsDisplayedGeneralMotive (Checked original_code)
open SignatureKaposiKovacsDisplayedSmallIdentity (LiftedMember)

variable {host : Host.{u}} {scope : Scope.{u}} {E : Context.{u}} {over : Map E scope.total}
  {domainSource pointSource methodSource endpointSource proofSource bodySource : RawTerm}
  (domain : CheckedCode host over domainSource)
  (point : LiftedMember over domain.code domain.witness host pointSource) (method : Reading host over methodSource)
  {token : Nat} {external : Fibrant.{u+1,u} (opened domain point).base}
  (checkedDomain : host.external.type (opened domain point).base token = some external)
  (body : CheckedCode host (scope := (opened domain point).underExternal external)
    (retain (opened domain point) external (eraseOpening domain point)).value bodySource)

/-- The exact small product compiled in the actual opened member motive. -/
def openedMemberProduct : ProductOrigin host :=
  ⟨opened domain point, displayedOpening domain point, eraseOpening domain point, token, bodySource, external, checkedDomain, body⟩

variable (selected : Checked domain point (openedMemberProduct domain point checkedDomain body).code method)
  (call : Checked.JCall selected endpointSource proofSource)

/-- A member J whose actual motive is a small product retains the exact selected endpoint-and-proof substitution. -/
def memberJ_productResidual : CoreProductResidual call.reading (openedMemberProduct domain point checkedDomain body) where
  native := call.result.arguments.identity
  shown := call.argument
  commutes := call.reads
  code_exact := by
    change call.result.arguments.identity.thenMap selected.native.data.code = _
    exact congrArg call.result.arguments.identity.thenMap
      (original_code domain point (openedMemberProduct domain point checkedDomain body).code selected.native)
  predicate_exact := by
    have actual : selectedPredicate call.reading = promoteWitness call.witness :=
      core_selectedPredicate call.core call.witness _ _
    exact actual.trans (promote_abstractUniversal (over.thenMap call.core.code) call.atResult call.result_code)

theorem memberJ_restore_product_display :
    ((memberJ_productResidual domain point method checkedDomain body selected call).restoreCore call.core.checked).displayedCode =
      call.reading.displayedCode :=
  (memberJ_productResidual domain point method checkedDomain body selected call).restoreCore_displayed call.core.checked

theorem memberJ_product_missing_head {argumentToken : Nat}
    (missing : host.smallProduct scope.total call.core.code = none) :
    host.smallApplyWithOrigin scope call.reading.lexical argumentToken = none :=
  coreInfinitary_missing_head (reading := call.reading) call.core.checked missing

end MemberJ

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedInfinitaryCodes
