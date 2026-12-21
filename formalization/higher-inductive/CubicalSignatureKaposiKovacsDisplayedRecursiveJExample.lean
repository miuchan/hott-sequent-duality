import CubicalSignatureKaposiKovacsDisplayedBetaReadingDerived
import CubicalSignatureKaposiKovacsDisplayedRecursiveJ
import CubicalSignatureKaposiKovacsDisplayedDerivedJ
import CubicalSignatureKaposiKovacsDisplayedDecodedSpineCore
import CubicalSignatureKaposiKovacsDisplayedProgressiveRecursive

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedRecursiveJ.Example

open SignatureIdentityCompiler (Context Arguments)
open SignatureSurface (Synthesized MemberAt)
open SignatureKaposiKovacsSyntax (Scope Host RawTerm RawType)
open SignatureKaposiKovacsBinding (Fields)
open SignatureKaposiKovacsDisplayedTelescope (DisplayedFields baseProjection fieldErase)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode Locals ScopeWeakening)
open SignatureKaposiKovacsDisplayedLocalCompiler
open SignatureKaposiKovacsDisplayedCompilationTrace (History State Trace FieldSuffix)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureKaposiKovacsDisplayedUniverse (universeDisplay)
open SignatureKaposiKovacsDisplayedDerivedMember (Derived formation fieldScope canonicalStep compileField_expected fromAccepted)
open SignatureKaposiKovacsDisplayedRecursiveArgument (tryLiftAt tryLiftAt_accepts identityDomain Source Matches)
open SignatureKaposiKovacsDisplayedOlderPositive (Point PredicateAt)
open SignatureKaposiKovacsDisplayedSmallIdentity (memberInPrefix memberIdentityChecked)
open SignatureKaposiKovacsDisplayedRecursiveAtoms (evaluate_identity evaluate_reflexive evaluate_member_j_reflexive evaluate_member_beta reflexive readCode readMember)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading)
open SignatureKaposiKovacsDisplayedSmallIdentity (LiftedMember)
open SignatureKaposiKovacsDisplayedSmallIdentityReflexivity (nativeProof native_reads meaning)
open SignatureKaposiKovacsDisplayedTermIdentity (JRead readJ)
open SignatureKaposiKovacsDisplayedDecodedSpine (CoreRead)
open SignatureKaposiKovacsDisplayedBetaReading (localMember)
open BoundSides (CubeSub)
open SignatureBasedJReplay (KernelResult kernelCheck kernel_check_exact kernel_reflexivity)
open SignatureLexicalTypeClosure (TypeForm Value)

noncomputable section

private def parameters : Context.{0} where
  At _ := ULift Unit
  restrict point _ := point
  identity _ := rfl
  compose _ _ _ := rfl
  congruent := by intros; rfl

def host : Host.{0} where
  external := ⟨fun _ _ => none, fun _ _ => none⟩
  identity := {
    lookup := fun _ _ => none
    names := fun _ _ _ => False
    lookup_exact := by simp
    converts := Eq
    decide := fun _ _ => Classical.propDecidable _
    sound := id }
  smallProduct := fun _ _ => none

abbrev initial : Scope.{0} := Scope.empty parameters
abbrev start : Map parameters initial.total := Map.identityMap parameters
private abbrev locals : Locals host start := Locals.empty

private def sort : Step (host := host) .universeType start :=
  ⟨universeDisplay initial start, locals.bindUniverse⟩

private theorem sortAccepted :
    compileField noOtherCodes noCodeIdentities locals (Recipe.ofDerives (.typeUniverse initial)) = some sort :=
  (Recipe.universeType (host := host) initial).ofDerives_replay (.typeUniverse initial) ▸ rfl

private def annotation : CheckedCode host (fieldErase sort.family) (.variable 0) :=
  CheckedCode.ofUniverse start

private def pointField := canonicalStep annotation sort.locals

private theorem pointAccepted :
    compileField noOtherCodes noCodeIdentities sort.locals (Recipe.ofDerives (.decode annotation.checked)) = some pointField :=
  compileField_expected annotation noOtherCodes noCodeIdentities sort.locals rfl

def fields : Fields host initial [.typeUniverse, .decode (.variable 0)] :=
  .extend .universeType (.typeUniverse initial)
    (.extend (formation annotation) (.decode annotation.checked) (.empty _))

def displayed : Compiled fields start :=
  ⟨.extend sort.family (.extend pointField.family (.empty _)), pointField.locals⟩

def accepted : Trace noOtherCodes noCodeIdentities locals displayed :=
  .extend sort sortAccepted (.extend pointField pointAccepted (.empty _))

def state : State locals :=
  ⟨_, fields, displayed, History.ofTrace accepted⟩

private def last : Derived annotation pointField :=
  fromAccepted annotation noOtherCodes noCodeIdentities sort.locals rfl pointAccepted (fun _ => rfl)

abbrev domain := last.weakened
abbrev point := last.member
abbrev previous := fieldScope annotation
abbrev erase := fieldErase pointField.family

def proofSource : RawTerm := .memberRefl (.variable 1) (.variable 0)
def source : RawTerm := .memberJ (.variable 1) (.variable 0) (.variable 3) (.variable 0) (.variable 0) proofSource
def later : RawType := .decode (.memberIdentity (.variable 1) source source)

section Selected

variable (selected : LiftedMember erase domain.code domain.witness host (.variable 0))

private abbrev reflexiveCode := (meaning domain selected).code
private abbrev reflexivity : MemberAt (reflexiveCode selected) := nativeProof domain selected
private abbrev center : Synthesized previous.total := .member domain.code.name selected.member
private abbrev reflected : Synthesized previous.total := .member (reflexiveCode selected) (reflexivity selected)

private theorem converted_member {Γ : Context.{0}} {before after : Map Γ russellUniverse.{0}}
    {left : MemberAt before} {right : MemberAt after}
    (read : host.identity.member left = some right) :
    Synthesized.member before left = Synthesized.member after right := by
  obtain ⟨licensed, retained⟩ := (host.identity.member_eq_some left right).mp read
  have equal := host.identity.sound licensed
  cases equal
  exact congrArg (Synthesized.member before) retained.symm

private theorem endpoint_read : (RawTerm.elaborate host previous (.variable 0)).bind Value.eraseCore = some (center selected) := by
  obtain ⟨value, chosen, converted⟩ := Option.bind_eq_some_iff.mp selected.reads
  have reading : (RawTerm.elaborate host previous (.variable 0)).bind Value.eraseCore =
      value.eraseCore :=
    congrArg (fun option => option.bind Value.eraseCore) chosen
  refine reading.trans ?_
  unfold Host.atMember at converted
  cases erased : value.eraseCore with
  | none => simp [erased] at converted
  | some seen =>
    cases seen with
    | code _ => simp [erased] at converted
    | codePath _ _ => simp [erased] at converted
    | member code member =>
      have convertedMember : host.identity.member (expected := domain.code.name) member = some selected.member := by
        simpa only [erased, Option.bind_eq_bind, Option.bind_some] using converted
      exact congrArg some (converted_member convertedMember)

private theorem proof_read :
    (RawTerm.elaborate host previous proofSource).bind Value.eraseCore = some (reflected selected) :=
  congrArg (fun option => option.bind Value.eraseCore) (native_reads domain selected)

private abbrev based := (SignatureKaposiKovacsDisplayedDerivedJ.native domain selected domain selected).reading
private abbrev binder := SignatureKaposiKovacsDisplayedDerivedJ.binder domain selected
private theorem binder_read : SignatureSurface.Binding.fromPoint (center selected) = some (binder selected) := rfl

private theorem kernel_exists :
    ∃ result, kernelCheck host.identity (center selected) (binder_read selected) (based selected).data (based selected).body (based selected).converted (center selected) (reflected selected) = some result := by
  have premises : SignatureSurface.Binding.MemberPremises host.identity selected.member (center selected) (reflected selected) := by
    refine ⟨show domain.code.name = domain.code.name from rfl, ?_⟩
    rfl
  obtain ⟨selection, found⟩ := (SignatureSurface.Binding.member_succeeds host.identity selected.member (based selected).data
    (based selected).body (based selected).converted (center selected) (reflected selected)).mpr premises
  have checked : (kernelCheck host.identity (center selected) (binder_read selected) (based selected).data (based selected).body (based selected).converted (center selected) (reflected selected)).map
      KernelResult.output = some selection :=
    (kernel_check_exact host.identity (center selected) (binder_read selected) (based selected).data (based selected).body (based selected).converted (center selected) (reflected selected)).trans found
  obtain ⟨result, reads, _⟩ := Option.map_eq_some_iff.mp checked
  exact ⟨result, reads⟩

def native : JRead host previous (center selected) (.variable 3) (.variable 0) (.variable 0) proofSource :=
  ⟨binder selected, binder_read selected, based selected, center selected, endpoint_read selected, reflected selected, proof_read selected,
    Classical.choose (kernel_exists selected), Classical.choose_spec (kernel_exists selected)⟩

theorem native_reader : readJ host previous (center selected) (.variable 3) (.variable 0) (.variable 0) proofSource = some (native selected) :=
  (native selected).replay

theorem native_at_reflexivity : (native selected).result.arguments = Arguments.reflexivity (binder selected) :=
  kernel_reflexivity host.identity (center selected) (binder_read selected) (based selected).data (based selected).body (based selected).converted
    (by rfl : SignatureSurface.Binding.reflectReflexivity (center selected) = some (reflected selected)) (native selected).kernelAt

def sourceMember : CoreRead host previous source :=
  CoreRead.memberJ domain.checked selected.reads (native selected)

theorem native_source :
    RawTerm.elaborate host previous source = some (.core (.member (sourceMember selected).code (sourceMember selected).member)) :=
  (sourceMember selected).checked

theorem result_code : (sourceMember selected).code = domain.code.name := by
  change (based selected).data.atArguments (native selected).result.arguments.identity = domain.code.name
  rw [native_at_reflexivity selected]
  change (binder selected).refl.thenMap (based selected).data.code = domain.code.name
  rw [(based selected).code_exact, (SignatureKaposiKovacsDisplayedDerivedJ.native domain selected domain selected).sameCode]
  exact SignatureKaposiKovacsDisplayedDerivedJ.motive_method_code domain selected domain

def call : ConstantCall domain selected domain selected (.variable 0) proofSource :=
  ConstantCall.ofReflexivity domain selected domain selected (endpoint_read selected) (native selected).kernelAt

theorem displayed_call_read :
    readReflexive domain selected domain selected = some (call selected).reading := by
  unfold readReflexive
  rw [readReflexiveCall_ofKernel domain selected domain selected (endpoint_read selected) (native selected).kernelAt]
  rfl

theorem displayed_call_native :
    (call selected).reading.lexical = .core (.member (sourceMember selected).code (sourceMember selected).member) := rfl

theorem displayed_member_lifts :
    ∃ lifted, tryLiftAt domain (call selected).reading = some lifted := by
  let reading := (call selected).reading
  let source : Source reading domain.code (Map.identityMap previous.total) :=
    ⟨(call selected).code_eq⟩
  have same : Matches (reading := reading) (identityDomain domain)
      (memberInPrefix erase domain.code source.member) := by
    change PredicateAt.ofWitness domain.witness
      ((memberInPrefix erase domain.code source.member).thenMap (identityDomain domain).parameters) =
        reading.predicateAt
    have parameter : (memberInPrefix erase domain.code source.member).thenMap (identityDomain domain).parameters =
        Map.identityMap _ := Map.equal_of_apply_eq fun point =>
      SignatureKaposiKovacsDisplayedSmallIdentity.memberInPrefix_parameter erase domain.code source.member point
    rw [parameter]
    exact (call selected).reading_predicate.symm
  exact Option.isSome_iff_exists.mp (tryLiftAt_accepts source same)

def betaSource : RawTerm := .memberBeta (.variable 1) (.variable 0) (.variable 3) (.variable 0)

private abbrev methodRead :=
  SignatureKaposiKovacsDisplayedDerivedJ.native domain selected domain selected

def betaNative : CoreRead host previous betaSource :=
  CoreRead.memberBeta domain.checked selected.reads (methodRead selected).reading

def betaFrame :=
  SignatureKaposiKovacsDisplayedBetaReading.ConstantMember.frame domain selected domain selected (methodRead selected)

def betaResult : Reading host erase betaSource := (betaFrame selected).reading

/-- Native reflexivity computation is exposed as the original core
member, with its complete selected proof. -/
theorem beta_native :
    RawTerm.elaborate host previous betaSource = some (.core (.member (betaNative selected).code (betaNative selected).member)) :=
  (betaNative selected).checked

theorem beta_result_native :
    (betaResult selected).lexical = .core (.member (betaNative selected).code (betaNative selected).member) :=
  rfl

theorem beta_encoded_native :
    (betaFrame selected).encoded.thenMap (betaFrame selected).line.displayed.projection =
      (localMember (betaNative selected) erase).term.name :=
  (betaFrame selected).encoded_native

/-- Both signed faces of the encoded compact witness are evaluated
at the actual native beta proof. -/
theorem beta_displayed_faces {d : Nat} (entry : pointField.family.total.At d) :
    let frame := betaFrame selected
    let proof := (frame.encoded.apply entry).2.value
    let original := (localMember (betaNative selected) erase).term.name.apply entry
    frame.motive.family.total.restrict proof (CubeSub.close false) = (frame.line.endpoint false).apply original ∧
    frame.motive.family.total.restrict proof (CubeSub.close true) = (frame.line.endpoint true).apply original :=
  ⟨(betaFrame selected).encoded_faces entry false, (betaFrame selected).encoded_faces entry true⟩

end Selected

private def pointTail : Fields host previous [] := .empty _
private def pointDisplay : DisplayedFields pointTail erase := .empty _

private def actualPoint : Point (host := host) erase 0 :=
  Point.fromSuffix (fieldErase sort.family) annotation.code annotation.witness pointTail pointDisplay

def observedPoint : Reading host erase (.variable 0) := Reading.ofPoint actualPoint

private theorem trackedPoint :
    state.accepted.members (.variable 0) = some observedPoint := by
  change (state.accepted.points 0).map Reading.ofPoint = some observedPoint
  unfold History.points
  have inRange : 0 < state.written.length := by decide
  rw (config := { transparency := .default }) [dite_eq_left inRange]
  let reference : FieldSuffix (host := host) noOtherCodes noCodeIdentities previous
      pointDisplay.total.context pointDisplay.total.erase :=
    ⟨⟨_, _, fieldErase sort.family, sort.locals, .decode (.variable 0), formation annotation,
      .decode annotation.checked, pointField, pointAccepted⟩, _, pointTail, pointDisplay, rfl, rfl, HEq.rfl⟩
  change (reference.decodedPoint (token := .variable 0) rfl).map Reading.ofPoint = some observedPoint
  unfold FieldSuffix.decodedPoint
  dsimp only [reference]
  simp only [Recipe.ofDerives_replay (Recipe.decoded annotation.checked)]
  rfl

theorem code_available : readCode state.accepted.roots state.accepted.atomCodes state.accepted.members (.variable 1) = some domain :=
  rfl

theorem point_available : readMember state.accepted.roots state.accepted.atomCodes state.accepted.members (.variable 0) = some observedPoint := by
  change ((((state.accepted.members (.variable 0)).map SignatureKaposiKovacsDisplayedRecursiveAtoms.Readback.member).orElse
      fun _ => (state.accepted.roots 0).map SignatureKaposiKovacsDisplayedRecursiveAtoms.Readback.stage).bind
        SignatureKaposiKovacsDisplayedRecursiveAtoms.Readback.asMember) = _
  rw [trackedPoint]
  rfl

private def matchedPoint : Source observedPoint domain.code (Map.identityMap previous.total) :=
  ⟨(Classical.choose_spec ((ScopeWeakening.bind (initial.bind .universeType) (formation annotation)).variable_code
    annotation.checked)).2.symm⟩

theorem point_lift_exists : ∃ selected, tryLiftAt domain observedPoint = some selected := by
  have same : Matches (reading := observedPoint) (identityDomain domain)
      (memberInPrefix erase domain.code matchedPoint.member) := rfl
  exact Option.isSome_iff_exists.mp (tryLiftAt_accepts matchedPoint same)

theorem proof_available (selected : LiftedMember erase domain.code domain.witness host (.variable 0))
    (accepted : tryLiftAt domain observedPoint = some selected) :
    state.accepted.memberExpression proofSource = some (reflexive domain selected) := by
  have reflected := evaluate_reflexive state.accepted.roots state.accepted.atomCodes state.accepted.members
    code_available point_available accepted
  apply state.accepted.memberExpression_ofBase
  exact congrArg (fun outcome => outcome.bind SignatureKaposiKovacsDisplayedRecursiveAtoms.Readback.asMember) reflected

theorem later_code_of_j (selected : LiftedMember erase domain.code domain.witness host (.variable 0))
    (computed : readMember state.accepted.roots state.accepted.atomCodes state.accepted.members source = some (call selected).reading) :
    ∃ result : CheckedCode host erase (.memberIdentity (.variable 1) source source),
      state.accepted.codeExpression (.memberIdentity (.variable 1) source source) = some result := by
  obtain ⟨lifted, liftedAt⟩ := displayed_member_lifts selected
  have identity := evaluate_identity state.accepted.roots state.accepted.atomCodes state.accepted.members
    code_available computed computed liftedAt liftedAt
  refine ⟨memberIdentityChecked domain lifted lifted, ?_⟩
  apply state.accepted.codeExpression_ofBase
  exact congrArg (fun outcome => outcome.bind SignatureKaposiKovacsDisplayedRecursiveAtoms.Readback.asCode) identity

theorem advances_from_j (selected : LiftedMember erase domain.code domain.witness host (.variable 0))
    (computed : readMember state.accepted.roots state.accepted.atomCodes state.accepted.members source = some (call selected).reading) :
    (state.advanceRecursive noOtherCodes later).isSome := by
  obtain ⟨result, found⟩ := later_code_of_j selected computed
  exact state.advanceRecursive_identity_decoded noOtherCodes
    (source := .variable 1) (first := source) (next := source) (code := result) found

private theorem tracked_j_base (selected : LiftedMember erase domain.code domain.witness host (.variable 0))
    (found : tryLiftAt domain observedPoint = some selected) :
    readMember state.accepted.roots state.accepted.atomCodes state.accepted.members source = some (call selected).reading := by
  have oldCode : state.accepted.atomCodes (.variable 1) = some domain := rfl
  have computed := evaluate_member_j_reflexive state.accepted.roots state.accepted.atomCodes state.accepted.members
    code_available point_available point_available oldCode found found (displayed_call_read selected)
  exact congrArg (fun outcome => outcome.bind SignatureKaposiKovacsDisplayedRecursiveAtoms.Readback.asMember) computed

theorem tracked_j_member (selected : LiftedMember erase domain.code domain.witness host (.variable 0))
    (found : tryLiftAt domain observedPoint = some selected) :
    state.accepted.memberExpression source = some (call selected).reading :=
  state.accepted.memberExpression_ofBase (tracked_j_base selected found)

theorem tracked_beta_member (selected : LiftedMember erase domain.code domain.witness host (.variable 0))
    (found : tryLiftAt domain observedPoint = some selected) :
    state.accepted.memberExpression betaSource = some (betaResult selected) := by
  have oldCode : state.accepted.atomCodes (.variable 1) = some domain := rfl
  have computed := evaluate_member_beta state.accepted.roots state.accepted.atomCodes state.accepted.members
    code_available point_available point_available oldCode found found
  apply state.accepted.memberExpression_ofBase
  exact congrArg (fun outcome => outcome.bind SignatureKaposiKovacsDisplayedRecursiveAtoms.Readback.asMember) computed

/-- The tracked reader finds the actual beta member at the compiled
universe and point, with no supplied proof result. -/
theorem history_has_beta :
    ∃ selected : LiftedMember erase domain.code domain.witness host (.variable 0),
      state.accepted.memberExpression betaSource = some (betaResult selected) ∧
      RawTerm.elaborate host previous betaSource = some (betaResult selected).lexical := by
  obtain ⟨selected, found⟩ := point_lift_exists
  exact ⟨selected, tracked_beta_member selected found, (betaResult selected).checked⟩

/-- The native J output is used twice by the following annotated
identity, and the ordinary progressive compiler installs its display. -/
theorem advances_with_j :
    (state.advanceRecursive noOtherCodes later).isSome := by
  obtain ⟨selected, found⟩ := point_lift_exists
  exact advances_from_j selected (tracked_j_base selected found)

theorem checked_extension :
    ∃ next, state.advanceRecursive noOtherCodes later = some next ∧
      SignatureKaposiKovacsSyntax.checkSignature host initial (state.written ++ [later]) = some next.fields.finish := by
  obtain ⟨next, installed⟩ := Option.isSome_iff_exists.mp advances_with_j
  refine ⟨next, installed, ?_⟩
  exact state.runRecursive_source noOtherCodes [later]
    (by change (state.advanceRecursive noOtherCodes later).bind some = some next; rw [installed]; rfl)

end

end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedRecursiveJ.Example
