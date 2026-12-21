import CubicalSignatureKaposiKovacsDisplayedProgressiveRecursive
import CubicalSignatureKaposiKovacsDisplayedMemberCompatibility
import CubicalSignatureKaposiKovacsDisplayedComputedDoubleProductDisplayGeometry
import CubicalSignatureKaposiKovacsDisplayedComputedPositiveCodeGeometry

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedSeedObstruction

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term MemberAt Synthesized)
open SignatureKaposiKovacsSyntax (Scope RawType RawTerm)
open SignatureKaposiKovacsDisplayedComputedPositiveCodeExample (host units unitCode unitMember units_reindex)
open SignatureKaposiKovacsDisplayedComputedDoubleProductApplyExample
  (base naturals plainWitness plain_witness_values)
open SignatureKaposiKovacsDisplayedInfinitaryCodes (abstractWitness abstractWitness_apply)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode CodeWitness Locals ScopeWeakening decodedField memberParameter memberValue)
open SignatureKaposiKovacsDisplayedLocalCompiler (evaluatedCode compileField)
open SignatureKaposiKovacsDisplayedDerivedMember (canonicalStep compileField_expected weakenedDomain_name)
open SignatureKaposiKovacsDisplayedCompilationTrace (State Trace History FieldSuffix)
open SignatureKaposiKovacsDisplayedOlderPositive (Point PredicateAt)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading)
open SignatureKaposiKovacsDisplayedRecursiveArgument
  (Source tryLiftAt tryLiftAtCompatible tryLiftAtByCode expectedDisplayedCode
    tryLiftAt_eq_byCode tryLiftAtCompatible_eq_byCode identityDomain predicate_agreement)
open SignatureKaposiKovacsDisplayedSmallIdentity (memberInPrefix)
open SignatureKaposiKovacsDisplayedExternal (liftMap)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureKaposiKovacsDisplayedTelescope
  (DisplayedFields FieldContext baseProjection fieldErase fieldPrefix field_commutes)
open SignatureKaposiKovacsBinding (Fields)
open SignatureLexicalTypeClosure (Value TypeForm)
open SignatureLargeFormations (Formed)
open SignatureKaposiKovacsDisplayedRecursiveArgument (Roots Members)
open SignatureKaposiKovacsDisplayedRecursiveAtoms
  (Codes MemberBetas MemberJs CodeRules Readback evaluateWith noMemberBetas noMemberJs noCodeRules)
open SignatureKaposiKovacsDisplayedScopedEvaluation (Reader)

noncomputable section

/-- The lexical aliases agree as native codes. The two seed values carry
independently chosen, well-typed displayed predicates. -/
def scope : Scope.{0} :=
  ⟨base, base, Map.identityMap _, [.core (.code unitCode), .core (.code unitCode)]⟩

abbrev erase : Map base scope.total := Map.identityMap base

def unitWitness : CodeWitness unitCode.name :=
  abstractWitness unitCode.name (units (Russell.decodeFibrant unitCode.name).family.total).classify

def unitSeed : CheckedCode host erase (.variable 1) := ⟨unitCode, rfl, unitWitness⟩

def natSeed : CheckedCode host erase (.variable 0) := ⟨unitCode, rfl, plainWitness unitCode.name⟩

def locals : Locals host erase
  | 0 => some natSeed
  | 1 => some unitSeed
  | _ => none

def start : State locals := State.empty locals

abbrev annotation : RawType := .decode (.variable 0)
abbrev field := canonicalStep natSeed locals
abbrev finish := scope.bind (.decoded unitCode)
abbrev showField := decodedField erase unitCode natSeed.witness
abbrev display := showField.total
abbrev finishErase : Map display finish.total := fieldErase showField

private theorem compiles : compileField (start.reader (fun _ _ => none)) (start.identities (fun _ _ => none))
    start.compiled.locals (Recipe.ofDerives (.decode natSeed.checked)) = some field :=
  compileField_expected natSeed _ _ _ rfl

/-- The displayed field is the actual result of checking the written
decoded declaration against the two seeded aliases. -/
def generated : State locals := start.install (fun _ _ => none) (.decode natSeed.checked) compiles

theorem generated_advances : start.advance (fun _ _ => none) annotation = some generated :=
  start.advance_replay (fun _ _ => none) (.decode natSeed.checked) compiles

private abbrev originalTail : Fields host finish [] := .empty finish
private abbrev displayedTail : DisplayedFields originalTail finishErase := .empty finishErase

def declaredPoint : Point (host := host) finishErase 0 :=
  Point.fromSuffix erase unitCode natSeed.witness originalTail displayedTail

def displayedPoint : Reading host finishErase (.variable 0) := Reading.ofPoint declaredPoint

private theorem point_from_history : generated.accepted.points 0 = some declaredPoint := by
  have located := generated.accepted.points_at_decoded 0 (by decide) (source := .variable 0) rfl
  have selected : evaluatedCode (start.reader (fun _ _ => none)) locals natSeed.checked = some natSeed.witness := rfl
  have read := FieldSuffix.decodedPoint_known natSeed locals originalTail displayedTail compiles selected
  exact located.trans read

theorem displayed_member_reads : generated.accepted.members (.variable 0) = some displayedPoint := by
  change (generated.accepted.points 0).map Reading.ofPoint = _
  rw [point_from_history]
  rfl

def requestedDomain : CheckedCode host finishErase (.variable 2) :=
  unitSeed.weaken (ScopeWeakening.bind scope (.decoded unitCode)) (fieldPrefix showField) (field_commutes showField)

theorem requested_domain_reads : generated.compiled.locals 2 = some requestedDomain := by
  change (locals.bind showField none) (1+1) = _
  rw [Locals.bind_old]
  rfl

private theorem equal_native_names : displayedPoint.ordinaryCode = requestedDomain.code.name :=
  (weakenedDomain_name unitSeed).symm

def nativeChoice : Source displayedPoint requestedDomain.code (Map.identityMap finish.total) :=
  ⟨equal_native_names⟩

def written : RawTerm := .memberRefl (.variable 2) (.variable 0)

/-- The same native member converts to the other seed code. The native
elaborator constructs its reflexivity proof at that written code. -/
theorem native_reflexivity_reads :
    RawTerm.elaborate host finish written =
      (SignatureSurface.Binding.reflectReflexivity (.member requestedDomain.code.name nativeChoice.member)).map Value.core := by
  have selected : host.identity.member displayedPoint.ordinaryMember = some nativeChoice.member := nativeChoice.converted
  unfold written
  rw [RawTerm.elaborate]
  change ((RawTerm.code host finish (.variable 2)).bind _) = _
  rw [requestedDomain.checked, Option.bind_some]
  unfold SignatureKaposiKovacsSyntax.Host.atMember
  rw [displayedPoint.checked, Option.bind_some, displayedPoint.erases]
  change ((host.identity.member (expected := requestedDomain.code.name) displayedPoint.ordinaryMember).bind _) = _
  rw (config := { transparency := .default }) [selected]
  rfl

theorem native_reflexivity_elaborates : (RawTerm.elaborate host finish written).isSome := by
  rw [native_reflexivity_reads]
  rfl


private theorem units_code_on {X Y : Context.{0}} (move : Map X Y) :
    move.thenMap (units Y).classify = (units X).classify :=
  (StrictSmallDisplayedPaths.classify_change (units Y) move).symm.trans
    (congrArg Fibrant.classify (units_reindex move))

private theorem unit_witness_values {Q : Context.{0}} (parameter : Map Q base)
    (value : Map Q Russell.decoded.{0}.total)
    (fits : value.thenMap Russell.decoded.projection = parameter.thenMap unitCode.name) :
    unitWitness.apply parameter value fits = (units Q).classify := by
  let lift := Russell.decoded.reindexLift unitCode.name
  let selected := liftMap lift parameter value (fun point => congrArg (fun map => map.apply point) fits)
  have selectedAt : selected.thenMap (Russell.decodeFibrant unitCode.name).family.projection = parameter :=
    Map.equal_of_apply_eq fun point => lift.lift_parameter (parameter.apply point) (value.apply point)
      (congrArg (fun map => map.apply point) fits)
  have selectedValue : selected.thenMap (Russell.decoded.reindexFamilyMap unitCode.name).value = value :=
    Map.equal_of_apply_eq fun point => lift.lift_value (parameter.apply point) (value.apply point)
      (congrArg (fun map => map.apply point) fits)
  exact (predicate_agreement unitWitness unitWitness parameter parameter value _ rfl selectedValue.symm fits
    (congrArg (fun map => map.thenMap unitCode.name) selectedAt)).trans
    ((abstractWitness_apply unitCode.name (units (Russell.decodeFibrant unitCode.name).family.total).classify
      parameter selected selectedAt).trans (units_code_on selected))

private theorem recorded_code_is_nat : displayedPoint.displayedCode = (naturals display).classify := by
  let domain := displayedPoint.domain
  let parameter := displayedPoint.parameter
  exact (domain.witness.apply_substitute parameter domain.parameters domain.universal domain.universal_over).symm.trans
    (plain_witness_values unitCode.name (parameter.thenMap domain.parameters) (parameter.thenMap domain.universal)
      (congrArg parameter.thenMap domain.universal_over))

private theorem requested_code_is_unit : expectedDisplayedCode nativeChoice = (units display).classify := by
  let domain := identityDomain requestedDomain
  let site := memberInPrefix finishErase requestedDomain.code nativeChoice.member
  let parameter := site.thenMap domain.parameters
  let value := site.thenMap domain.universal
  have fits : value.thenMap Russell.decoded.projection = parameter.thenMap (finishErase.thenMap requestedDomain.code.name) :=
    congrArg site.thenMap domain.universal_over
  have codeNames : finishErase.thenMap requestedDomain.code.name = (fieldPrefix showField).thenMap unitCode.name :=
    requestedDomain.witness.over.symm.trans (congrArg (fieldPrefix showField).thenMap unitWitness.over)
  have originalFits : value.thenMap Russell.decoded.projection =
      (parameter.thenMap (fieldPrefix showField)).thenMap unitCode.name :=
    fits.trans (congrArg parameter.thenMap codeNames)
  have same : PredicateAt.ofWitness domain.witness parameter =
      PredicateAt.ofWitness unitWitness (parameter.thenMap (fieldPrefix showField)) := rfl
  exact (domain.witness.apply_substitute site domain.parameters domain.universal domain.universal_over).symm.trans
    ((predicate_agreement domain.witness unitWitness parameter (parameter.thenMap (fieldPrefix showField)) value value
      same rfl fits originalFits).trans (unit_witness_values (parameter.thenMap (fieldPrefix showField)) value originalFits))

private abbrev fieldSite := FieldContext (.decoded unitCode) erase

private def nativePointAtZero : fieldSite.At 0 :=
  ⟨(⟨()⟩, unitMember.term.name.apply ⟨()⟩), unitMember.atParameter ⟨()⟩⟩

private theorem showField_is_nat : showField = .small (naturals fieldSite) := by
  have selected := plain_witness_values unitCode.name (memberParameter erase unitCode) (memberValue erase unitCode)
    (SignatureKaposiKovacsDisplayedLocalCodes.memberValue_over erase unitCode)
  exact congrArg Formed.small ((congrArg Russell.decodeFibrant selected).trans (Russell.decodeFibrant_classify _))

private def displayedPointAtZero : display.At 0 :=
  cast (congrArg (fun family : Formed fieldSite => family.total.At 0) showField_is_nat.symm)
    (show (naturals fieldSite).family.total.At 0 from ⟨nativePointAtZero, (0 : Nat)⟩)

private theorem nat_and_unit_differ : (naturals display).classify ≠ (units display).classify := by
  intro same
  have families : naturals display = units display :=
    (Russell.decodeFibrant_classify _).symm.trans ((congrArg Russell.decodeFibrant same).trans (Russell.decodeFibrant_classify _))
  have fibres : Nat = Unit := congrArg (fun family : Fibrant.{1,0} display => family.family.fibre displayedPointAtZero) families
  have sameNaturals := congrArg (cast fibres.symm) (Unit.ext (cast fibres (0 : Nat)) (cast fibres (1 : Nat)))
  simp at sameNaturals

theorem chosen_codes_differ : displayedPoint.displayedCode ≠ expectedDisplayedCode nativeChoice := by
  rw [recorded_code_is_nat, requested_code_is_unit]
  exact nat_and_unit_differ

private theorem by_code_rejects : tryLiftAtByCode requestedDomain displayedPoint = none := by
  classical
  unfold tryLiftAtByCode
  rw [nativeChoice.check_exact]
  dsimp only
  exact dite_eq_right chosen_codes_differ

theorem selected_display_rejects : tryLiftAt requestedDomain displayedPoint = none :=
  (tryLiftAt_eq_byCode requestedDomain displayedPoint).trans by_code_rejects

theorem compatible_display_rejects : tryLiftAtCompatible requestedDomain displayedPoint = none :=
  (tryLiftAtCompatible_eq_byCode requestedDomain displayedPoint).trans by_code_rejects

section Runtime

variable (roots : Roots host finishErase) (codes : Codes host finishErase) (members : Members host finishErase)
  (betas : MemberBetas host finishErase) (calls : MemberJs host finishErase) (rules : CodeRules host finishErase)

private theorem raw_child_member (noCode : codes (.variable 0) = none) (found : members (.variable 0) = some displayedPoint) :
    evaluateWith roots codes members betas (.variable 0) calls rules = some (.member displayedPoint) := by
  change ((((codes (.variable 0)).map Readback.code).orElse (fun _ => (members (.variable 0)).map Readback.member)).orElse
    (fun _ => (roots 0).map Readback.stage)) = _
  rw [noCode, Option.map_none, Option.orElse_none, found]
  rfl

private theorem raw_child_code (found : codes (.variable 2) = some requestedDomain) :
    evaluateWith roots codes members betas (.variable 2) calls rules = some (.code requestedDomain) := by
  change ((((codes (.variable 2)).map Readback.code).orElse (fun _ => (members (.variable 2)).map Readback.member)).orElse
    (fun _ => (roots 2).map Readback.stage)) = _
  rw [found]
  rfl

private theorem eval_declines
    (annotation : codes (.variable 2) = some requestedDomain)
    (noCode : codes (.variable 0) = none) (found : members (.variable 0) = some displayedPoint)
    (fallbackCode : codes written = none) (fallbackMember : members written = none) :
    evaluateWith roots codes members betas written calls rules = none := by
  have typed := raw_child_code roots codes members betas calls rules annotation
  have read := raw_child_member roots codes members betas calls rules noCode found
  unfold written at fallbackCode fallbackMember ⊢
  rw [evaluateWith]
  simp only [Option.bind_eq_bind, typed, read, Option.bind_some, Readback.asCode, Readback.asMember,
    selected_display_rejects, Option.bind_none, Option.orElse_none]
  change ((codes (.memberRefl (.variable 2) (.variable 0))).map Readback.code).orElse
    (fun _ => (members (.memberRefl (.variable 2) (.variable 0))).map Readback.member) = none
  rw [fallbackCode, fallbackMember]
  rfl

end Runtime

private abbrev history := generated.accepted

private theorem history_atomic_rejects (betas : MemberBetas host finishErase) (calls : MemberJs host finishErase)
    (rules : CodeRules host finishErase) :
    evaluateWith history.roots history.atomCodes history.members betas written calls rules = none :=
  eval_declines history.roots history.atomCodes history.members betas calls rules
    requested_domain_reads rfl displayed_member_reads rfl rfl

private theorem history_scoped_declines (betas : MemberBetas host finishErase) (calls : MemberJs host finishErase)
    (rules : CodeRules host finishErase) :
    evaluateWith history.scopedReader.roots history.scopedReader.codes history.scopedReader.members
      betas written calls rules = none := by
  have annotation : history.scopedReader.codes (.variable 2) = some requestedDomain := by
    change (generated.compiled.locals 2).orElse (fun _ => history.scopedReader.environment.codes (.variable 2)) = _
    rw [requested_domain_reads]
    rfl
  have pointWithoutCode : history.scopedReader.codes (.variable 0) = none := by
    change (generated.compiled.locals 0).orElse (fun _ =>
      SignatureKaposiKovacsDisplayedRecursiveAtoms.readCode history.roots history.atomCodes history.members (.variable 0)) = none
    have read := raw_child_member history.roots history.atomCodes history.members noMemberBetas noMemberJs noCodeRules
      rfl displayed_member_reads
    change none.orElse (fun _ => (evaluateWith history.roots history.atomCodes history.members noMemberBetas (.variable 0)
      noMemberJs noCodeRules).bind Readback.asCode) = none
    rw (config := { transparency := .default }) [read]
    rfl
  have fallback : history.scopedReader.codes written = none := by
    change (evaluateWith history.roots history.atomCodes history.members noMemberBetas written noMemberJs noCodeRules).bind
      Readback.asCode = none
    rw (config := { transparency := .default }) [history_atomic_rejects noMemberBetas noMemberJs noCodeRules]
    rfl
  exact eval_declines history.scopedReader.roots history.scopedReader.codes history.scopedReader.members betas calls rules
    annotation pointWithoutCode displayed_member_reads fallback rfl

private theorem scoped_read_none (depth : Nat) :
    SignatureKaposiKovacsDisplayedScopedEvaluation.readMember depth history.scopedReader written = none := by
  cases depth <;>
    exact congrArg (fun result => result.bind Readback.asMember) (history_scoped_declines _ _ _)

/-- All three branches of the default generated-history reader decline.
The chosen display at the declared member is Nat, while the converted
annotation requires Unit there. Both readings are present. -/
theorem default_display_rejects : generated.accepted.memberExpression written = none := by
  unfold History.memberExpression
  change (((evaluateWith history.roots history.atomCodes history.members noMemberBetas written noMemberJs noCodeRules).bind
    Readback.asMember).orElse (fun _ =>
      ((evaluateWith history.roots history.atomCodes history.members history.proofMotiveReads written history.proofMotiveCalls
        history.codeMotiveRules).bind Readback.asMember).orElse (fun _ =>
          SignatureKaposiKovacsDisplayedScopedEvaluation.readMember (sizeOf written) history.scopedReader written))) = none
  rw (config := { transparency := .default }) [history_atomic_rejects noMemberBetas noMemberJs noCodeRules, scoped_read_none]
  rfl

/-- Unrestricted lifting from native synthesis to the fixed chosen
display fails for a generated history over independently witnessed seeds. -/
theorem seeded_history_obstruction :
    (RawTerm.elaborate host finish written).isSome ∧ generated.accepted.memberExpression written = none :=
  ⟨native_reflexivity_elaborates, default_display_rejects⟩

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedSeedObstruction
