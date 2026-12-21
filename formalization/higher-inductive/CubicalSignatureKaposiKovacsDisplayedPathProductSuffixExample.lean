import CubicalSignatureKaposiKovacsDisplayedPathProductHistoryExample

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedPathProductSuffixExample

open SignatureIdentityCompiler (Context)
open SignatureSurface (MemberAt)
open SignatureLexicalTypeClosure (Value)
open SignatureKaposiKovacsSyntax (Host RawType RawTerm RawSignature Scope)
open SignatureKaposiKovacsDisplayedRecursiveJ.Example (host initial start previous erase)
open SignatureKaposiKovacsDisplayedPathProductMotiveExample (actualOpenedCode)
open SignatureKaposiKovacsDisplayedPathProductMethod
open SignatureKaposiKovacsDisplayedCompilationTrace (History Trace)
open SignatureKaposiKovacsDisplayedLocalCompiler (Compiled Step compileField noOtherCodes noCodeIdentities)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureKaposiKovacsDisplayedTelescope (fieldErase fieldPrefix field_commutes baseProjection)
open SignatureKaposiKovacsDisplayedUniverse (universeDisplay)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode ScopeWeakening Locals)
open SignatureKaposiKovacsBinding (Fields)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading)
open SignatureKaposiKovacsDisplayedSmallIdentity (LiftedMember memberInPrefix weakened_predicate_at)
open SignatureKaposiKovacsDisplayedRecursiveArgument (Source Matches tryLiftAt tryLiftAt_accepts identityDomain try_lift_payload)
open SignatureKaposiKovacsDisplayedProofMotiveNative (Head readHead read_head_exact openedBranch reflexiveBranch)
open SignatureKaposiKovacsDisplayedDerivedJ (binder realizedMember_universal)
open SignatureKaposiKovacsDisplayedProofMotive (originalRead nativePointedChange)
open SignatureKaposiKovacsDisplayedOlderPositive (PredicateAt Point)
open SignatureKaposiKovacsDisplayedMotiveHistory (Entry)

noncomputable section

variable (body : OpenedCode)

def suffixField : Step (host := host) .universeType (afterErase body) :=
  ⟨universeDisplay (afterMethod body) (afterErase body), (withMethod body).compiled.locals.bindUniverse⟩

theorem suffix_field_accepted :
    compileField noOtherCodes noCodeIdentities (withMethod body).compiled.locals
      (Recipe.ofDerives (.typeUniverse (afterMethod body))) = some (suffixField body) :=
  (Recipe.universeType (host := host) (afterMethod body)).ofDerives_replay (.typeUniverse (afterMethod body)) ▸ rfl

def withSuffix :=
  (withMethod body).installWith noOtherCodes noCodeIdentities (.typeUniverse (afterMethod body)) (suffix_field_accepted body)

theorem installs_suffix :
    (withMethod body).advanceUsing noOtherCodes noCodeIdentities .typeUniverse = some (withSuffix body) :=
  (withMethod body).advanceUsing_replay noOtherCodes noCodeIdentities (.typeUniverse (afterMethod body))
    (suffix_field_accepted body) none

theorem signature_checks_with_suffix :
    SignatureKaposiKovacsSyntax.checkSignature host initial ((withMethod body).written ++ [.typeUniverse]) =
      some (withSuffix body).fields.finish := by
  rw [← (withMethod body).advanceUsing_written noOtherCodes noCodeIdentities .typeUniverse (installs_suffix body)]
  exact (withSuffix body).fields.checks

theorem method_stays_recorded (present : 1 < (withSuffix body).written.length) :
    (withSuffix body).accepted.motiveAt (Trace.slotIndex 1 present) = some (methodMotive body) := rfl

theorem method_has_real_suffix (present : 1 < (withSuffix body).written.length) :
    let reference := ((withSuffix body).accepted.locate (Trace.slotIndex 1 present)).2.2
    reference.rest = [.typeUniverse] ∧ reference.field.written = methodSource :=
  ⟨rfl, rfl⟩

theorem fresh_universe_has_no_motive (present : 0 < (withSuffix body).written.length) :
    (withSuffix body).accepted.motiveAt (Trace.slotIndex 0 present) = none := rfl

/-- The actual extra declaration is accepted. The default history
finds the original method body at its shifted lexical slot, through a
suffix containing the newly compiled universe field. -/
theorem actual_method_lookup_through_suffix :
    let next := withSuffix actualOpenedCode
    ∃ present : 1 < next.written.length,
      (withMethod actualOpenedCode).advanceUsing noOtherCodes noCodeIdentities .typeUniverse = some next ∧
        next.accepted.motiveAt (Trace.slotIndex 1 present) = some (methodMotive actualOpenedCode) := by
  have present : 1 < (withSuffix actualOpenedCode).written.length := by change 1 < 5; decide
  exact ⟨present, installs_suffix actualOpenedCode, method_stays_recorded actualOpenedCode present⟩

abbrev suffixScope := (afterMethod body).bind .universeType
abbrev suffixErase := fieldErase (suffixField body).family
abbrev suffixPrefix := fieldPrefix (suffixField body).family
abbrev suffixProjection := baseProjection (.universeType (Γ := (afterMethod body).total))
abbrev suffixWeakening := ScopeWeakening.bind (afterMethod body) .universeType

def suffixDomain : CheckedCode host (suffixErase body) (.variable 4) :=
  (laterDomain body).weaken (suffixWeakening body) (suffixPrefix body) (field_commutes (suffixField body).family)

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
theorem suffix_domain_reads :
    (withSuffix body).accepted.atomCodes (.variable 4) = some (suffixDomain body) := by
  let weaken := fun code : CheckedCode host (afterErase body) (.variable 3) =>
    code.weaken (suffixWeakening body) (suffixPrefix body) (field_commutes (suffixField body).family)
  have earlier : (withMethod body).compiled.locals 3 = some (laterDomain body) :=
    SignatureKaposiKovacsDisplayedPathProductHistoryExample.history_domain body
  exact congrArg (Option.map weaken) earlier

theorem suffix_domain_name :
    (suffixDomain body).code.name = (suffixProjection body).thenMap (laterDomain body).code.name :=
  (Classical.choose_spec ((suffixWeakening body).variable_code (laterDomain body).checked)).2

def suffixPoint : Reading host (suffixErase body) (.variable 3) :=
  (laterPoint body).weakenVariable (suffixWeakening body) (suffixPrefix body) (field_commutes (suffixField body).family)

def suffixMethod : Reading host (suffixErase body) (.variable 1) :=
  (methodReading body).weakenVariable (suffixWeakening body) (suffixPrefix body) (field_commutes (suffixField body).family)

theorem shifted_method_native :
    RawTerm.elaborate host (suffixScope body) (.variable 1) = some (suffixMethod body).lexical :=
  (suffixMethod body).checked

def suffixHead : Head (suffixDomain body) 2 where
  origin := (laterHead body).origin
  code := (laterHead body).code
  proofCode := (laterHead body).proofCode
  parameters := (suffixProjection body).thenMap (laterHead body).parameters
  term := SignatureLargeApplication.weakenTerm (suffixProjection body) (laterHead body).term
  projects := fun entry => (laterHead body).projects ((suffixProjection body).apply entry)
  reads := ((suffixWeakening body).locals 1).trans
    (congrArg (Option.map (Value.weaken (suffixProjection body))) (laterHead body).reads)
  argumentName := (congrArg (suffixProjection body).thenMap (laterHead body).argumentName).trans
    (suffix_domain_name body).symm

theorem suffix_head_reads : readHead (suffixDomain body) 2 = some (suffixHead body) :=
  read_head_exact (suffixDomain body) (suffixHead body)

private theorem annotation_matches {scope : Scope.{0}} {P : Context.{0}} {over : Map P scope.total}
    {source written : RawTerm} (annotation : CheckedCode host over source) (value : Reading host over written)
    (lift : LiftedMember over annotation.code annotation.witness host written) :
    value.ordinaryCode = annotation.code.name := by
  have read := lift.reads
  unfold Host.atMember at read
  rw [value.checked, Option.bind_some, value.erases] at read
  exact host.identity.sound ((host.identity.member_eq_some _ _).mp read).choose

private def suffixPointConversion :
    Source (suffixPoint body) (suffixDomain body).code (Map.identityMap (suffixScope body).total) :=
  ⟨(congrArg (suffixProjection body).thenMap (annotation_matches (laterDomain body) (laterPoint body) (laterLift body))).trans
    (suffix_domain_name body).symm⟩

theorem suffix_lift_exists :
    ∃ lifted, tryLiftAt (suffixDomain body) (suffixPoint body) = some lifted := by
  have matching : Matches (reading := suffixPoint body) (identityDomain (suffixDomain body))
      (memberInPrefix (suffixErase body) (suffixDomain body).code (suffixPointConversion body).member) := rfl
  exact Option.isSome_iff_exists.mp (tryLiftAt_accepts (suffixPointConversion body) matching)

def suffixLift : LiftedMember (suffixErase body) (suffixDomain body).code (suffixDomain body).witness host (.variable 3) :=
  Classical.choose (suffix_lift_exists body)

theorem suffix_lift_reads : tryLiftAt (suffixDomain body) (suffixPoint body) = some (suffixLift body) :=
  Classical.choose_spec (suffix_lift_exists body)

private abbrev nativeMember {X : Context.{0}} {code : Map X russellUniverse.{0}} (value : MemberAt code) :=
  value.term.name.thenMap (originalRead code)

private theorem annotation_value {scope : Scope.{0}} {P : Context.{0}} {over : Map P scope.total}
    {source written : RawTerm} (annotation : CheckedCode host over source) (value : Reading host over written)
    (lift : LiftedMember over annotation.code annotation.witness host written) :
    nativeMember lift.member = value.term.name.thenMap (originalRead value.code.name) := by
  have read := lift.reads
  unfold Host.atMember at read
  rw [value.checked, Option.bind_some, value.erases] at read
  obtain ⟨conversion, exactMember⟩ := (host.identity.member_eq_some _ _).mp read
  exact (congrArg nativeMember exactMember).trans
    ((member_cast (host.identity.sound conversion) value.ordinaryMember).trans
      ((congrArg value.ordinaryMember.term.name.thenMap (realizedMember_universal value.change value.code.name)).symm.trans
        (congrArg (fun map => map.thenMap (originalRead value.code.name)) value.ordinary_reads)))

theorem suffix_point_native :
    nativeMember (suffixLift body).member = (suffixProjection body).thenMap (nativeMember (laterLift body).member) :=
  (annotation_value (suffixDomain body) (suffixPoint body) (suffixLift body)).trans
    (congrArg (suffixProjection body).thenMap (annotation_value (laterDomain body) (laterPoint body) (laterLift body)).symm)

theorem suffix_point_payload {d : Nat} (entry : (suffixField body).family.total.At d) :
    HEq ((suffixLift body).lift.apply entry).2 ((laterLift body).lift.apply ((suffixPrefix body).apply entry)).2 :=
  (try_lift_payload (suffixPoint body) (suffixDomain body) (suffix_lift_reads body) entry).trans
    (((laterPoint body).weakened_displayed_payload (suffixWeakening body) (suffixPrefix body)
      (field_commutes (suffixField body).family) entry).trans
      (try_lift_payload (laterPoint body) (laterDomain body) (later_lift_reads body) ((suffixPrefix body).apply entry)).symm)

theorem suffix_point_predicate :
    PredicateAt.ofWitness (laterDomain body).witness (suffixPrefix body) =
      PredicateAt.ofWitness (suffixDomain body).witness (Map.identityMap _) :=
  (weakened_predicate_at (laterDomain body) (suffixWeakening body) (suffixPrefix body)
    (field_commutes (suffixField body).family) (Map.identityMap _)).symm

abbrev suffixFromOriginal := (suffixProjection body).thenMap (methodProjection body)
abbrev suffixShownFromOriginal := (suffixPrefix body).thenMap (methodPrefix body)

private def pullPredicate {A B : Context.{0}} (change : Map B A) (predicate : PredicateAt A) : PredicateAt B :=
  ⟨predicate.context, predicate.code, change.thenMap predicate.name⟩

/-- The recorded original point and the twice-shifted point agree in
both their ordinary and displayed coordinates. -/
theorem suffix_record_compatible :
    (methodMotive body).Compatible (suffixDomain body) (suffixLift body) (suffixFromOriginal body) (suffixShownFromOriginal body) :=
  ⟨(congrArg (suffixProjection body).thenMap (method_opening_type body)).trans (suffix_domain_name body).symm,
    (congrArg (pullPredicate (suffixPrefix body)) (method_opening_predicate body)).trans (suffix_point_predicate body),
    (suffix_point_native body).trans (congrArg (suffixProjection body).thenMap (method_opening_point body)),
    fun entry => (suffix_point_payload body entry).trans (method_opening_payload body ((suffixPrefix body).apply entry))⟩

open SignatureKaposiKovacsDisplayedPathProduct.Example (extendedDomain head opened_conversion)
open SignatureKaposiKovacsDisplayedProofMotive
  (opened eraseOpening proofCode nativeProof native_values_read opened_proof_code_change opened_proof_member_change
    Branch motiveSource checkedProof motive_reads)
open SignatureLargeApplication (decodedArgument decodedArgument_at)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureSurface (Term)
open BasedIdentity (PointedFamily PointedMap)
open BoundSides (CubeSub)

abbrev suffixMotiveBranch := openedBranch (suffixDomain body) (suffixLift body) (suffixHead body) rfl

private abbrev earlierBinder := binder extendedDomain startingPoint
private abbrev suffixBinder := binder (suffixDomain body) (suffixLift body)
private abbrev suffixPointChange := nativePointedChange extendedDomain (suffixDomain body) startingPoint (suffixLift body)
  (suffixFromOriginal body) (suffix_record_compatible body).code (suffix_record_compatible body).nativePoint

abbrev suffixNativeOpening := (suffixPointChange body).basedMap

private abbrev originalEndpoint := SignatureLexical.member earlierBinder.forget extendedDomain.code.name
  earlierBinder.endpoint earlierBinder.endpoint_over

private abbrev laterEndpoint := SignatureLexical.member (suffixBinder body).forget (suffixDomain body).code.name
  (suffixBinder body).endpoint (suffixBinder body).endpoint_over

private theorem pointed_endpoint_change {X Y : Context.{0}} {old : PointedFamily.{1,1} X}
    {new : PointedFamily.{1,1} Y} {change : Map Y X} (pointed : PointedMap new old change) :
    new.endpointMap.thenMap pointed.values.value = pointed.basedMap.thenMap old.endpointMap :=
  Map.equal_of_apply_eq fun entry => (pointed.values.value.natural entry.path (CubeSub.close true)).symm

private theorem endpoint_changes :
    (suffixBinder body).endpoint.thenMap (suffixPointChange body).values.value =
      (suffixNativeOpening body).thenMap earlierBinder.endpoint :=
  pointed_endpoint_change (suffixPointChange body)

private theorem native_endpoint_change :
    nativeMember (laterEndpoint body) = (suffixNativeOpening body).thenMap (nativeMember originalEndpoint) := by
  have old := moved_member earlierBinder.forget extendedDomain.code.name earlierBinder.endpoint earlierBinder.endpoint_over
  have next := moved_member (suffixBinder body).forget (suffixDomain body).code.name
    (suffixBinder body).endpoint (suffixBinder body).endpoint_over
  have reads := native_values_read extendedDomain (suffixDomain body) (suffixFromOriginal body) ((suffix_record_compatible body).code)
  exact next.trans ((congrArg (suffixBinder body).endpoint.thenMap reads.symm).trans
    ((congrArg (fun name => name.thenMap (originalRead extendedDomain.code.name)) (endpoint_changes body)).trans
      (congrArg (suffixNativeOpening body).thenMap old.symm)))

theorem suffix_opened_parameters :
    (suffixMotiveBranch body).parameters = (suffixNativeOpening body).thenMap priorMotiveBranch.parameters :=
  cut_change head.code (suffixNativeOpening body)
    (earlierBinder.forget.thenMap head.parameters) ((suffixBinder body).forget.thenMap (suffixHead body).parameters) rfl
    (congrArg earlierBinder.forget.thenMap head.argumentName.symm)
    (congrArg (suffixBinder body).forget.thenMap (suffixHead body).argumentName.symm)
    originalEndpoint (laterEndpoint body) (native_endpoint_change body)

/-- After the further declaration, the reopened function is the
original first cut reindexed along the actual native based opening. -/
theorem suffix_opened_function :
    (suffixMotiveBranch body).function.name = (suffixNativeOpening body).thenMap priorMotiveBranch.function.name := by
  apply Map.equal_of_apply_eq
  intro d entry
  let oldName := earlierBinder.forget.thenMap head.term.name
  let newName := (suffixBinder body).forget.thenMap (suffixHead body).term.name
  let before := priorMotiveBranch.parameters
  let after := (suffixMotiveBranch body).parameters
  have fitsOld {e : Nat} (point : earlierBinder.scope.At e) :
      (Russell.decodeFibrant head.code.name).family.projection.apply (before.apply point) = (oldName.apply point).1 :=
    (SignatureLargeApplication.decodedArgument_at _
        head.code (show MemberAt ((earlierBinder.forget.thenMap head.parameters).thenMap head.code.name) from
          (congrArg earlierBinder.forget.thenMap head.argumentName.symm) ▸ originalEndpoint) point).trans
        (head.projects (earlierBinder.forget.apply point)).symm
  have fitsNew {e : Nat} (point : (suffixBinder body).scope.At e) :
      (Russell.decodeFibrant head.code.name).family.projection.apply (after.apply point) = (newName.apply point).1 :=
    (SignatureLargeApplication.decodedArgument_at _ head.code
      (show MemberAt ((((suffixBinder body).forget.thenMap (suffixHead body).parameters).thenMap head.code.name)) from
        (congrArg (suffixBinder body).forget.thenMap (suffixHead body).argumentName.symm) ▸ laterEndpoint body) point).trans
      ((suffixHead body).projects ((suffixBinder body).forget.apply point)).symm
  exact evaluate_change (overA := (Russell.decodeFibrant head.code.name).family.projection)
    (overB := head.body.formed.projection) (suffixNativeOpening body) oldName newName before after rfl
    (suffix_opened_parameters body) fitsOld fitsNew entry

theorem suffix_opened_proof_code :
    proofCode (suffixDomain body) (suffixLift body) = (suffixNativeOpening body).thenMap (proofCode extendedDomain startingPoint) :=
  opened_proof_code_change extendedDomain (suffixDomain body) startingPoint (suffixLift body)
    (suffixFromOriginal body) ((suffix_record_compatible body).code) ((suffix_record_compatible body).nativePoint)

theorem suffix_opened_conversion :
    host.identity.converts (proofCode (suffixDomain body) (suffixLift body)) (suffixMotiveBranch body).target :=
  (suffix_opened_proof_code body).trans
    ((congrArg (suffixNativeOpening body).thenMap (opened_conversion startingPoint)).trans
      ((congrArg (fun map => map.thenMap head.proofCode.name) (suffix_opened_parameters body)).symm))

abbrev suffixMotiveTerm := (suffixMotiveBranch body).app
  (checkedProof (suffixDomain body) (suffixLift body) (suffixMotiveBranch body) (suffix_opened_conversion body))

theorem suffix_native_motive :
    RawTerm.code host (opened (suffixDomain body) (suffixLift body)) (motiveSource 2) = some (suffixMotiveTerm body) :=
  motive_reads (suffixDomain body) (suffixLift body) (suffixMotiveBranch body) (suffix_opened_conversion body)

private abbrev priorCheckedProof := checkedProof extendedDomain startingPoint priorMotiveBranch (opened_conversion startingPoint)

private abbrev laterCheckedProof :=
  checkedProof (suffixDomain body) (suffixLift body) (suffixMotiveBranch body) (suffix_opened_conversion body)

private abbrev priorMotiveTerm := priorMotiveBranch.app priorCheckedProof

private theorem prior_native_motive :
    RawTerm.code host (opened extendedDomain startingPoint) (motiveSource 0) = some priorMotiveTerm :=
  motive_reads extendedDomain startingPoint priorMotiveBranch (opened_conversion startingPoint)

theorem suffix_native_proof_reindexes :
  nativeMember (nativeProof (suffixDomain body) (suffixLift body)) =
    (suffixNativeOpening body).thenMap (nativeMember (nativeProof extendedDomain startingPoint))
  := opened_proof_member_change extendedDomain (suffixDomain body) startingPoint (suffixLift body)
    (suffixFromOriginal body) ((suffix_record_compatible body).code) ((suffix_record_compatible body).nativePoint)

private theorem suffix_opened_proof_argument :
    (decodedArgument (suffixMotiveBranch body).parameters head.proofCode (laterCheckedProof body)).name =
      (suffixNativeOpening body).thenMap (decodedArgument priorMotiveBranch.parameters head.proofCode priorCheckedProof).name :=
  cut_change head.proofCode (suffixNativeOpening body) priorMotiveBranch.parameters (suffixMotiveBranch body).parameters
    (suffix_opened_parameters body) (host.identity.sound (opened_conversion startingPoint))
    (host.identity.sound (suffix_opened_conversion body))
    (nativeProof extendedDomain startingPoint) (nativeProof (suffixDomain body) (suffixLift body)) (suffix_native_proof_reindexes body)

/-- The actual native reading after the further declaration retains
the compound code at the substituted pair of opened arguments. -/
theorem suffix_motive_name :
    (suffixMotiveTerm body).name = (suffixNativeOpening body).thenMap body.code.name := by
  have same : priorMotiveTerm = body.code := Option.some.inj (prior_native_motive.symm.trans body.checked)
  have name : (suffixMotiveTerm body).name = (suffixNativeOpening body).thenMap priorMotiveTerm.name :=
    branch_code_change (X := opened extendedDomain startingPoint) (Y := opened (suffixDomain body) (suffixLift body))
      (code := head.proofCode) (suffixNativeOpening body) priorMotiveBranch (suffixMotiveBranch body)
      priorCheckedProof (laterCheckedProof body) (suffix_opened_function body) (suffix_opened_proof_argument body)
  exact name.trans (congrArg (suffixNativeOpening body).thenMap (congrArg Term.name same))

open SignatureKaposiKovacsDisplayedPathProduct.Example (extendedErase)

theorem suffix_prefix_square :
    (suffixShownFromOriginal body).thenMap extendedErase = (suffixErase body).thenMap (suffixFromOriginal body) :=
  (congrArg (suffixPrefix body).thenMap (field_commutes (methodFamily body))).trans
    (congrArg (fun map => map.thenMap (methodProjection body)) (field_commutes (suffixField body).family))

abbrev SuffixOpenedCode := Entry.OpenedResult (suffixDomain body) (suffixLift body) 2

def suffixRecheck : Option (SuffixOpenedCode body) :=
  (methodMotive body).recheckOpened (suffixDomain body) (suffixLift body) (suffixFromOriginal body)
    (suffixShownFromOriginal body) (suffix_prefix_square body) (suffix_record_compatible body) 2

theorem suffix_bodies_exist : (suffixRecheck body).isSome :=
  ((methodMotive body).recheckOpened_iff (suffixDomain body) (suffixLift body) (suffixFromOriginal body)
    (suffixShownFromOriginal body) (suffix_prefix_square body) (suffix_record_compatible body) 2).mpr
    ⟨suffixMotiveTerm body, suffix_native_motive body, suffix_motive_name body⟩

def suffixOpenedCode : SuffixOpenedCode body :=
  Classical.choose (Option.isSome_iff_exists.mp (suffix_bodies_exist body))

theorem suffix_code_rechecked : suffixRecheck body = some (suffixOpenedCode body) :=
  Classical.choose_spec (Option.isSome_iff_exists.mp (suffix_bodies_exist body))

end

end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedPathProductSuffixExample
