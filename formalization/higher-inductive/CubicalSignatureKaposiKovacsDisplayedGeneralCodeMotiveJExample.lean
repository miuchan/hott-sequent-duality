import CubicalSignatureKaposiKovacsDisplayedGeneralCodeMotiveJ
import CubicalSignatureKaposiKovacsDisplayedRecursiveJExample
import CubicalSignatureKaposiKovacsDisplayedProgressiveRecursive

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedGeneralCodeMotive.Example

open SignatureKaposiKovacsDisplayedRecursiveJ.Example (host previous erase domain observedPoint point_lift_exists state
   code_available point_available)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode ScopeWeakening Locals)
open SignatureKaposiKovacsDisplayedOlderPositive (PredicateAt)
open SignatureKaposiKovacsDisplayedRecursiveArgument (predicate_agreement)
open SignatureKaposiKovacsDisplayedTermIdentity (BasedRead)
open SignatureKaposiKovacsDisplayedVaryingJ
  (binder displayedPointed universalPredicates promoteWitness evaluateUniversal_promote evaluate_universal_agrees)
open SignatureKaposiKovacsSyntax (RawTerm Host)
open SignatureLexicalTypeClosure (Value)

open SignatureKaposiKovacsDisplayedCodeScopes (Environment)
open SignatureKaposiKovacsDisplayedCodeMotiveScope
  (motiveParameter opening_square opening openedCodeReads readOpened read_reflexive_path_replays)
open SignatureKaposiKovacsDisplayedRecursiveAtoms
  (MemberBetas MemberJs CodeRules Readback readCode readMember readCodeWith readMemberWith evaluate evaluateWith)

noncomputable section

/-- The inherited universe code is shifted beneath both ordinary
motive bindings. Its original displayed predicate is retained. -/
def inheritedBody : CheckedCode host (openedErase domain) (.variable 3) :=
  domain.weaken (ScopeWeakening.motive previous (binder domain)) (motiveParameter domain) (opening_square domain)

private theorem inherited_name :
    inheritedBody.code.name = (binder domain).forget.thenMap domain.code.name :=
  (Classical.choose_spec ((ScopeWeakening.motive previous (binder domain)).variable_code domain.checked)).2

private theorem specialized_name :
    (binder domain).refl.thenMap inheritedBody.code.name = domain.code.name :=
  (congrArg (binder domain).refl.thenMap inherited_name).trans
    (Map.equal_of_apply_eq fun value => congrArg domain.code.name.apply ((binder domain).refl_over value))

private theorem method_converts :
    host.identity.converts observedPoint.ordinaryCode ((binder domain).refl.thenMap inheritedBody.code.name) := by
  obtain ⟨lifted, _⟩ := point_lift_exists
  have read := lifted.reads
  unfold Host.atMember at read
  rw [observedPoint.checked, Option.bind_some, observedPoint.erases] at read
  have native := (host.identity.member_exists observedPoint.ordinaryMember).mp ⟨lifted.member, read⟩
  exact native.trans specialized_name.symm

private theorem native_exists : Nonempty (BasedRead host previous (binder domain) (.variable 3) (.variable 0)) := by
  let input := SignatureSurface.Synthesized.member observedPoint.ordinaryCode observedPoint.ordinaryMember
  obtain ⟨⟨data, body, method⟩, found⟩ := (SignatureSurface.Binding.motive_succeeds host.identity
    (binder domain) inheritedBody.code input).mpr method_converts
  exact ⟨⟨inheritedBody.code, inheritedBody.checked, input,
    Option.bind_eq_some_iff.mpr ⟨_, observedPoint.checked, observedPoint.erases⟩, data, body, method, found⟩⟩

private def native := Classical.choice native_exists

private theorem promoted_reflexivity :
    (displayedPointed domain).reflexivity.thenMap (shownCode domain inheritedBody) = promoteWitness domain.witness :=
  rfl

private theorem normalized_method :
    methodCode domain inheritedBody native = observedPoint.displayedCode := by
  let ref := atReflexivity domain native
  let member := observedPoint.universal
  have fits : member.thenMap Russell.decoded.projection = (Map.identityMap _).thenMap (erase.thenMap domain.code.name) :=
    (congrArg (fun name => name.thenMap Russell.decoded.projection) (method_native_read domain observedPoint native).symm).trans
      ((congrArg ref.thenMap (evaluation_fits domain inheritedBody native)).trans
        ((congrArg (fun name => name.thenMap (universalPredicates.{0}).family.projection)
          ((at_reflexivity_predicate domain inheritedBody native).trans promoted_reflexivity)).trans domain.witness.over))
  have specialize := (method_code_evaluates domain inheritedBody observedPoint native).trans
    ((evaluate_universal_agrees promoted_reflexivity rfl _
      (fits.trans domain.witness.over.symm)).trans
      (evaluateUniversal_promote domain.witness (Map.identityMap _) member fits))
  have same : PredicateAt.ofWitness domain.witness (Map.identityMap _) = observedPoint.predicateAt := rfl
  have selected := predicate_agreement domain.witness observedPoint.domain.witness (Map.identityMap _)
    (observedPoint.parameter.thenMap observedPoint.domain.parameters) member member same rfl fits
    (congrArg observedPoint.parameter.thenMap observedPoint.domain.universal_over)
  exact specialize.trans (selected.trans
    (observedPoint.domain.witness.apply_substitute observedPoint.parameter observedPoint.domain.parameters
      observedPoint.domain.universal observedPoint.domain.universal_over))

private def checked : Checked domain inheritedBody observedPoint := ⟨native, normalized_method.symm⟩

def written : RawTerm := .codeJ (.variable 1) (.variable 3) (.variable 0) (.variable 1) (.codeRefl (.variable 1))

/-- The actual existing universe and point accept the inherited
motive and the complete native universe reflexivity proof. -/
theorem actual_code_j :
    ∃ result : Reading host erase written,
      readJ domain inheritedBody observedPoint domain (PathInput.reflexive domain rfl) = some result ∧
        RawTerm.elaborate host previous written = some result.lexical := by
  obtain ⟨result, found⟩ := Option.isSome_iff_exists.mp
    (read_reflexive_j_accepts domain inheritedBody observedPoint checked rfl)
  exact ⟨result, found, read_j_checks domain inheritedBody observedPoint domain (PathInput.reflexive domain rfl) found⟩


private abbrev history := state.accepted

private def priorEnvironment : Environment host erase :=
  ⟨state.compiled.locals, readCode history.roots history.atomCodes history.members⟩

private theorem opened_local :
    openedCodeReads domain priorEnvironment (.variable 3) = some inheritedBody := by
  have inherited : priorEnvironment.locals 1 = some domain := rfl
  change priorEnvironment.locals.weaken (ScopeWeakening.motive previous (binder domain))
    (motiveParameter domain) (opening_square domain) (1 + (ScopeWeakening.motive previous (binder domain)).offset) = _
  have selected := Locals.weaken_lookup priorEnvironment.locals (ScopeWeakening.motive previous (binder domain))
    (motiveParameter domain) (opening_square domain) 1
  rw [selected, inherited]
  rfl

theorem inherited_body_reads :
    readOpened domain priorEnvironment history.roots history.members (.variable 3) = some inheritedBody := by
  change ((((openedCodeReads domain priorEnvironment (.variable 3)).map Readback.code).orElse
    (fun _ => (((opening domain).members history.members) (.variable 3)).map Readback.member)).orElse
      (fun _ => (((opening domain).roots history.roots) 3).map Readback.stage)).bind Readback.asCode = _
  rw [opened_local]
  rfl

theorem history_opened_body :
    history.readCodeMotiveBody domain (.variable 3) = some inheritedBody :=
  inherited_body_reads

private theorem ordinary_declines :
    readMember history.roots history.atomCodes history.members written = none := by
  have annotation := code_available
  have member := point_available
  unfold readCode evaluate at annotation
  unfold readMember evaluate at member ⊢
  rw [written, evaluateWith]
  simp only [Option.bind_eq_bind, annotation, member]
  rfl

private theorem code_operand (betas : MemberBetas host erase) (calls : MemberJs host erase) (rules : CodeRules host erase) :
    readCodeWith history.roots history.atomCodes history.members betas (.variable 1) calls rules = some domain :=
  code_available

private theorem method_operand (betas : MemberBetas host erase) (calls : MemberJs host erase) (rules : CodeRules host erase) :
    readMemberWith history.roots history.atomCodes history.members betas (.variable 0) calls rules = some observedPoint :=
  point_available

/-- The default recursive reader uses the actual inherited motive
and native reflexivity proof in the accepted two-field signature. -/
theorem actual_history_code_j :
    ∃ result : Reading host erase written,
      history.memberExpression written = some result ∧
        RawTerm.elaborate host previous written = some result.lexical := by
  obtain ⟨result, computed, checkedNative⟩ := actual_code_j
  have start := code_operand history.proofMotiveReads history.proofMotiveCalls history.codeMotiveRules
  have method := method_operand history.proofMotiveReads history.proofMotiveCalls history.codeMotiveRules
  have path := read_reflexive_path_replays (domain := domain) rfl
  have replay := history.codeMotiveCalls_ofOpened domain observedPoint domain history_opened_body path computed
  exact ⟨result, history.memberExpression_ofCodeJ ordinary_declines start method start replay, checkedNative⟩

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedGeneralCodeMotive.Example
