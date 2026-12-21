import CubicalSignatureKaposiKovacsDisplayedPathProductMethodOpening
import CubicalSignatureKaposiKovacsDisplayedOpenedProofTermChange

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedPathProductMethod

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term MemberAt)
open SignatureKaposiKovacsSyntax (Scope RawTerm)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode)
open SignatureKaposiKovacsDisplayedOlderPositive (PredicateAt)
open SignatureKaposiKovacsDisplayedDerivedJ (binder realizedMember_universal)
open SignatureKaposiKovacsDisplayedProofMotive
  (opened eraseOpening proofCode nativeProof nativePointedChange native_values_read originalRead
   opened_proof_code_change opened_proof_member_change Branch motiveSource checkedProof motive_reads native_reflexive_proof)
open SignatureKaposiKovacsDisplayedProofMotiveNative (openedBranch nativeBeta native_beta_reads)
open SignatureKaposiKovacsDisplayedPathProduct.Example (extendedDomain head opened_conversion)
open SignatureKaposiKovacsDisplayedRecursiveJ.Example (host)
open SignatureKaposiKovacsDisplayedCodeWeakening (recheck recheck_iff)
open SignatureLargeApplication (decodedArgument decodedArgument_at)
open BoundSides (CubeSub)

noncomputable section

variable (body : OpenedCode)

abbrev priorMotiveBranch := openedBranch extendedDomain startingPoint head rfl
abbrev laterMotiveBranch := openedBranch (laterDomain body) (laterLift body) (laterHead body) rfl

private abbrev earlierBinder := binder extendedDomain startingPoint
private abbrev laterBinder := binder (laterDomain body) (laterLift body)
private abbrev pointChange := nativePointedChange extendedDomain (laterDomain body) startingPoint (laterLift body)
  (methodProjection body) (method_opening_type body) (method_opening_point body)

private abbrev nativeName {X : Context.{0}} {code : Map X russellUniverse.{0}} (term : MemberAt code) :=
  term.term.name.thenMap (originalRead code)

theorem member_cast {X : Context.{0}} {first next : Map X russellUniverse.{0}}
    (same : first = next) (value : MemberAt first) :
    nativeName (show MemberAt next from same ▸ value) = nativeName value := by
  cases same
  rfl

theorem moved_member {X Y : Context.{0}} (base : Map Y X) (code : Map X russellUniverse.{0})
    (value : Map Y (Russell.decodeFibrant code).family.total) (projects : ∀ {d} (entry : Y.At d), (value.apply entry).1 = base.apply entry) :
    nativeName (SignatureLexical.member base code value projects) = value.thenMap (originalRead code) := by
  let selected := SignatureLexical.member base code value projects
  have exact : selected.term.name.thenMap (SignatureLexical.decodedMap base code).value = value :=
    Map.equal_of_apply_eq fun entry => SignatureLexical.member_reads base code value projects entry
  exact (congrArg selected.term.name.thenMap (realizedMember_universal base code)).symm.trans
    (congrArg (fun map => map.thenMap (originalRead code)) exact)

private theorem decoded_argument_read {X Y : Context.{0}} (base : Map Y X) (code : Term X russellUniverse.{0})
    {actual : Map Y russellUniverse.{0}} (agrees : actual = base.thenMap code.name) (value : MemberAt actual) :
    (decodedArgument base code (agrees ▸ value)).name.thenMap (originalRead code.name) = nativeName value :=
  (congrArg (fun map => (show MemberAt (base.thenMap code.name) from agrees ▸ value).term.name.thenMap map)
    (realizedMember_universal base code.name)).trans (member_cast agrees value)

theorem cut_change {X Y Z : Context.{0}} (code : Term Z russellUniverse.{0})
    (change : Map Y X) (prior : Map X Z) (later : Map Y Z) (parameters : later = change.thenMap prior)
    {before : Map X russellUniverse.{0}} {after : Map Y russellUniverse.{0}}
    (beforeType : before = prior.thenMap code.name) (afterType : after = later.thenMap code.name)
    (first : MemberAt before) (next : MemberAt after)
    (values : nativeName next = change.thenMap (nativeName first)) :
    (decodedArgument later code (afterType ▸ next)).name =
      change.thenMap (decodedArgument prior code (beforeType ▸ first)).name := by
  let firstArg : MemberAt (prior.thenMap code.name) := beforeType ▸ first
  let nextArg : MemberAt (later.thenMap code.name) := afterType ▸ next
  have old := decoded_argument_read prior code beforeType first
  have new := decoded_argument_read later code afterType next
  have coherent := new.trans (values.trans (congrArg change.thenMap old.symm))
  apply Map.equal_of_apply_eq
  intro d entry
  apply (Russell.decoded.reindexLift code.name).ext
  · exact (decodedArgument_at later code nextArg entry).trans
      ((congrArg (fun map => map.apply entry) parameters).trans
        (decodedArgument_at prior code firstArg (change.apply entry)).symm)
  · exact congrArg (fun map => map.apply entry) coherent

private abbrev originalEndpoint := SignatureLexical.member earlierBinder.forget extendedDomain.code.name
  earlierBinder.endpoint earlierBinder.endpoint_over

private abbrev laterEndpoint := SignatureLexical.member (laterBinder body).forget (laterDomain body).code.name
  (laterBinder body).endpoint (laterBinder body).endpoint_over

private theorem endpoint_changes :
    (laterBinder body).endpoint.thenMap (pointChange body).values.value =
      (methodNativeOpening body).thenMap earlierBinder.endpoint := by
  apply Map.equal_of_apply_eq
  intro d entry
  exact ((pointChange body).values.value.natural entry.path (CubeSub.close true)).symm

private theorem native_endpoint_change :
    nativeName (laterEndpoint body) = (methodNativeOpening body).thenMap (nativeName originalEndpoint) := by
  have old := moved_member earlierBinder.forget extendedDomain.code.name earlierBinder.endpoint earlierBinder.endpoint_over
  have next := moved_member (laterBinder body).forget (laterDomain body).code.name
    (laterBinder body).endpoint (laterBinder body).endpoint_over
  have reads := native_values_read extendedDomain (laterDomain body) (methodProjection body) (method_opening_type body)
  exact next.trans ((congrArg (laterBinder body).endpoint.thenMap reads.symm).trans
    ((congrArg (fun name => name.thenMap (originalRead extendedDomain.code.name)) (endpoint_changes body)).trans
      (congrArg (methodNativeOpening body).thenMap old.symm)))

theorem later_opened_parameters :
    (laterMotiveBranch body).parameters = (methodNativeOpening body).thenMap priorMotiveBranch.parameters :=
  cut_change head.code (methodNativeOpening body)
    (earlierBinder.forget.thenMap head.parameters) ((laterBinder body).forget.thenMap (laterHead body).parameters) rfl
    (congrArg earlierBinder.forget.thenMap head.argumentName.symm)
    (congrArg (laterBinder body).forget.thenMap (laterHead body).argumentName.symm)
    originalEndpoint (laterEndpoint body) (native_endpoint_change body)

theorem evaluate_change {X Y : Context.{0}} {A B C : Context.{0}}
    {overA : Map B A} {overB : Map C B} (change : Map Y X)
    (old : Map X (DependentProduct.displayed overA overB).total)
    (new : Map Y (DependentProduct.displayed overA overB).total)
    (before : Map X B) (after : Map Y B)
    (sameFunction : new = change.thenMap old) (sameArgument : after = change.thenMap before)
    (beforeFits : ∀ {d} (entry : X.At d), overA.apply (before.apply entry) = (old.apply entry).1)
    (afterFits : ∀ {d} (entry : Y.At d), overA.apply (after.apply entry) = (new.apply entry).1)
    {d : Nat} (entry : Y.At d) :
    DependentProduct.evaluate (new.apply entry) (after.apply entry) (afterFits entry) =
      DependentProduct.evaluate (old.apply (change.apply entry)) (before.apply (change.apply entry)) (beforeFits (change.apply entry)) :=
  DependentProduct.evaluate_eq (congrArg (fun map => map.apply entry) sameFunction)
    (congrArg (fun map => map.apply entry) sameArgument) (afterFits entry) (beforeFits (change.apply entry))

/-- After appending the method, the reopened function is the original
first cut reindexed along the actual native based opening. -/
theorem later_opened_function :
    (laterMotiveBranch body).function.name = (methodNativeOpening body).thenMap priorMotiveBranch.function.name := by
  apply Map.equal_of_apply_eq
  intro d entry
  let oldName := earlierBinder.forget.thenMap head.term.name
  let newName := (laterBinder body).forget.thenMap (laterHead body).term.name
  let before := priorMotiveBranch.parameters
  let after := (laterMotiveBranch body).parameters
  have fitsOld {e : Nat} (point : earlierBinder.scope.At e) :
      (Russell.decodeFibrant head.code.name).family.projection.apply (before.apply point) = (oldName.apply point).1 :=
    (SignatureLargeApplication.decodedArgument_at _
        head.code (show MemberAt ((earlierBinder.forget.thenMap head.parameters).thenMap head.code.name) from
          (congrArg earlierBinder.forget.thenMap head.argumentName.symm) ▸ originalEndpoint) point).trans
        (head.projects (earlierBinder.forget.apply point)).symm
  have fitsNew {e : Nat} (point : (laterBinder body).scope.At e) :
      (Russell.decodeFibrant head.code.name).family.projection.apply (after.apply point) = (newName.apply point).1 :=
    (SignatureLargeApplication.decodedArgument_at _ head.code
      (show MemberAt ((((laterBinder body).forget.thenMap (laterHead body).parameters).thenMap head.code.name)) from
        (congrArg (laterBinder body).forget.thenMap (laterHead body).argumentName.symm) ▸ laterEndpoint body) point).trans
      ((laterHead body).projects ((laterBinder body).forget.apply point)).symm
  exact evaluate_change (overA := (Russell.decodeFibrant head.code.name).family.projection)
    (overB := head.body.formed.projection) (methodNativeOpening body) oldName newName before after rfl
    (later_opened_parameters body) fitsOld fitsNew entry

theorem later_opened_proof_code :
    proofCode (laterDomain body) (laterLift body) = (methodNativeOpening body).thenMap (proofCode extendedDomain startingPoint) :=
  opened_proof_code_change extendedDomain (laterDomain body) startingPoint (laterLift body)
    (methodProjection body) (method_opening_type body) (method_opening_point body)

theorem later_opened_conversion :
    host.identity.converts (proofCode (laterDomain body) (laterLift body)) (laterMotiveBranch body).target :=
  (later_opened_proof_code body).trans
    ((congrArg (methodNativeOpening body).thenMap (opened_conversion startingPoint)).trans
      ((congrArg (fun map => map.thenMap head.proofCode.name) (later_opened_parameters body)).symm))

abbrev laterMotiveTerm := (laterMotiveBranch body).app
  (checkedProof (laterDomain body) (laterLift body) (laterMotiveBranch body) (later_opened_conversion body))

theorem later_native_motive :
    RawTerm.code host (opened (laterDomain body) (laterLift body)) (motiveSource 1) = some (laterMotiveTerm body) :=
  motive_reads (laterDomain body) (laterLift body) (laterMotiveBranch body) (later_opened_conversion body)

private abbrev priorCheckedProof := checkedProof extendedDomain startingPoint priorMotiveBranch (opened_conversion startingPoint)

private abbrev laterCheckedProof :=
  checkedProof (laterDomain body) (laterLift body) (laterMotiveBranch body) (later_opened_conversion body)

private abbrev priorMotiveTerm := priorMotiveBranch.app priorCheckedProof

private theorem prior_native_motive :
    RawTerm.code host (opened extendedDomain startingPoint) (motiveSource 0) = some priorMotiveTerm :=
  motive_reads extendedDomain startingPoint priorMotiveBranch (opened_conversion startingPoint)

theorem native_proof_reindexes :
  nativeName (nativeProof (laterDomain body) (laterLift body)) =
    (methodNativeOpening body).thenMap (nativeName (nativeProof extendedDomain startingPoint))
  := opened_proof_member_change extendedDomain (laterDomain body) startingPoint (laterLift body)
    (methodProjection body) (method_opening_type body) (method_opening_point body)

private theorem method_opened_proof_argument :
    (decodedArgument (laterMotiveBranch body).parameters head.proofCode (laterCheckedProof body)).name =
      (methodNativeOpening body).thenMap (decodedArgument priorMotiveBranch.parameters head.proofCode priorCheckedProof).name :=
  cut_change head.proofCode (methodNativeOpening body) priorMotiveBranch.parameters (laterMotiveBranch body).parameters
    (later_opened_parameters body) (host.identity.sound (opened_conversion startingPoint))
    (host.identity.sound (later_opened_conversion body))
    (nativeProof extendedDomain startingPoint) (nativeProof (laterDomain body) (laterLift body)) (native_proof_reindexes body)

theorem branch_code_change {X Y : Scope.{0}} {Z : Context.{0}} {before after : RawTerm}
    {code : Term Z russellUniverse.{0}} (change : Map Y.total X.total)
    (old : Branch host X before code) (new : Branch host Y after code)
    (first : MemberAt old.target) (next : MemberAt new.target)
    (functionReads : new.function.name = change.thenMap old.function.name)
    (argumentReads : (decodedArgument new.parameters code next).name =
      change.thenMap (decodedArgument old.parameters code first).name) :
    (new.app next).name = change.thenMap (old.app first).name := by
  apply Map.equal_of_apply_eq
  intro d entry
  let codomain : TypeForm (Russell.decodeFibrant code.name).family.total := .universeType
  have firstFits {e : Nat} (point : X.total.At e) :=
    (decodedArgument_at old.parameters code first point).trans (old.over point).symm
  have nextFits {e : Nat} (point : Y.total.At e) :=
    (decodedArgument_at new.parameters code next point).trans (new.over point).symm
  exact congrArg Sigma.snd (evaluate_change (overA := (Russell.decodeFibrant code.name).family.projection)
    (overB := codomain.formed.projection) change old.function.name new.function.name
    (decodedArgument old.parameters code first).name (decodedArgument new.parameters code next).name
    functionReads argumentReads firstFits nextFits entry)

/-- The actual native reading after the method declaration retains
the same compound code at the substituted pair of opened arguments. -/
theorem later_motive_name :
    (laterMotiveTerm body).name = (methodNativeOpening body).thenMap body.code.name := by
  have same : priorMotiveTerm = body.code := Option.some.inj (prior_native_motive.symm.trans body.checked)
  have name : (laterMotiveTerm body).name = (methodNativeOpening body).thenMap priorMotiveTerm.name :=
    branch_code_change (X := opened extendedDomain startingPoint) (Y := opened (laterDomain body) (laterLift body))
      (code := head.proofCode) (methodNativeOpening body) priorMotiveBranch (laterMotiveBranch body)
      priorCheckedProof (laterCheckedProof body) (later_opened_function body) (method_opened_proof_argument body)
  exact name.trans (congrArg (methodNativeOpening body).thenMap (congrArg Term.name same))

abbrev LaterOpenedCode := CheckedCode host (scope := opened (laterDomain body) (laterLift body))
  (eraseOpening (laterDomain body) (laterLift body)) (motiveSource 1)

private abbrev laterOpening := opened (laterDomain body) (laterLift body)
private abbrev laterOpeningErase := eraseOpening (laterDomain body) (laterLift body)

def recheckLaterMotive : Option (LaterOpenedCode body) :=
  recheck (old := opened extendedDomain startingPoint) (new := laterOpening body)
    (over := eraseOpening extendedDomain startingPoint) (newOver := laterOpeningErase body)
    (methodNativeOpening body) (methodDisplayedOpening body) (method_opening_commutes body) body (motiveSource 1)

theorem recheck_later_motive : (recheckLaterMotive body).isSome :=
  (recheck_iff (old := opened extendedDomain startingPoint) (new := laterOpening body)
    (over := eraseOpening extendedDomain startingPoint) (newOver := laterOpeningErase body)
    (methodNativeOpening body) (methodDisplayedOpening body) (method_opening_commutes body) body (motiveSource 1)).mpr
      ⟨laterMotiveTerm body, later_native_motive body, later_motive_name body⟩

def laterOpenedCode : LaterOpenedCode body :=
  Classical.choose (Option.isSome_iff_exists.mp (recheck_later_motive body))

theorem later_opened_code_reads :
    recheckLaterMotive body = some (laterOpenedCode body) :=
  Classical.choose_spec (Option.isSome_iff_exists.mp (recheck_later_motive body))

theorem later_opened_code_name :
    (laterOpenedCode body).code.name = (methodNativeOpening body).thenMap body.code.name :=
  (congrArg Term.name (Option.some.inj ((laterOpenedCode body).checked.symm.trans (later_native_motive body)))).trans
    (later_motive_name body)

private theorem recheck_predicate {X Y : Scope.{0}} {P Q : Context.{0}}
    {over : Map P X.total} {nextOver : Map Q Y.total}
    (native : Map Y.total X.total) (shown : Map Q P) (square : shown.thenMap over = nextOver.thenMap native)
    {source next : RawTerm} (code : CheckedCode host over source) (result : CheckedCode host nextOver next)
    (reads : recheck native shown square code next = some result) :
    PredicateAt.ofWitness result.witness (Map.identityMap Q) = PredicateAt.ofWitness code.witness shown := by
  classical
  unfold recheck at reads
  split at reads
  · cases reads
  · split at reads
    · cases Option.some.inj reads
      rfl
    · cases reads

theorem later_opened_predicate :
    PredicateAt.ofWitness (laterOpenedCode body).witness (Map.identityMap _) =
      PredicateAt.ofWitness body.witness (methodDisplayedOpening body) :=
  recheck_predicate (X := opened extendedDomain startingPoint) (Y := laterOpening body)
    (over := eraseOpening extendedDomain startingPoint) (nextOver := laterOpeningErase body)
    (methodNativeOpening body) (methodDisplayedOpening body) (method_opening_commutes body) body
    (laterOpenedCode body) (later_opened_code_reads body)

def laterNativeBeta :=
  nativeBeta (laterDomain body) (laterLift body) (laterHead body) rfl (later_opened_conversion body)
    (later_reflexive_conversion body) (revivedMethod body) (methodLift body) (native_reflexive_proof (laterDomain body) (laterLift body))

abbrev laterBetaSource : RawTerm := .memberBeta (.variable 3) (.variable 2) (motiveSource 1) (.variable 0)

/-- Recheck the written β against the whole signature with the
newly bound method occupying its actual lexical position. -/
theorem later_native_beta_reads :
    let reading := (laterNativeBeta body).reading
    RawTerm.elaborate host (afterMethod body) laterBetaSource =
      some (.core (SignatureSurface.Binding.beta reading.data reading.body reading.converted)) :=
  native_beta_reads (laterDomain body) (laterLift body) (laterHead body) rfl (later_opened_conversion body)
    (later_reflexive_conversion body) (revivedMethod body) (methodLift body)
    (native_reflexive_proof (laterDomain body) (laterLift body))

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedPathProductMethod
