import CubicalSignatureKaposiKovacsDisplayedRecursiveArgumentRuntime

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedRecursiveArgument

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (Scope Host RawTerm RawType)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsDisplayedLocalCodes (CodeWitness)
open SignatureKaposiKovacsDisplayedProductRecursion (ValueOver)
open SignatureKaposiKovacsDisplayedMixedArgument (Domain)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading PositiveInput)
open SignatureKaposiKovacsDisplayedExternal (sourceDomain)
open SignatureKaposiKovacsDisplayedNestedDerivedApplication (Input)

universe u

noncomputable section

section Gates

variable {host : Host.{u}} {current : Scope.{u}} {E A : Context.{u}}
  {erase : Map E current.total} {written : RawTerm} {reading : Reading host erase written}
  {code : Term A russellUniverse.{u}} {change : Map current.total A}

namespace Source

theorem check_eq_none_iff :
    check reading code change = none ↔ ¬ host.identity.converts reading.ordinaryCode (change.thenMap code.name) := by
  unfold check
  cases host.identity.decide reading.ordinaryCode (change.thenMap code.name) with
  | isTrue same => simp [same]
  | isFalse different => simp [different]

end Source

variable {P D : Context.{u}} {base : Map P A}
  (domain : Domain (D := D) code base) (payload : Source reading code change)
  (site : Map E D) (native : site.thenMap domain.ordinary = erase.thenMap payload.argument.name)

theorem run_lift_eq_some_iff (shown : domain.Lift site) :
    runLift domain payload site native = some shown ↔
      ∃ same : site.thenMap domain.codeAt = reading.displayedCode, shown = liftByCode domain site same := by
  constructor
  · intro accepted
    unfold runLift at accepted
    split at accepted
    · rename_i retained
      exact ⟨code_matches domain payload site native retained, (Option.some.inj accepted).symm⟩
    · split at accepted
      · rename_i same
        exact ⟨same, (Option.some.inj accepted).symm⟩
      · cases accepted
  · rintro ⟨same, rfl⟩
    exact run_lift_code_exact domain payload site native same

end Gates

section CodePositive

open SignatureKaposiKovacsDisplayedMixedSpine (Shape Plan Cursor)

variable {host : Host.{u}} {scope current : Scope.{u}} {P Q R : Context.{u}}
  {over : Map P scope.total} {erase : Map R current.total} {source argument : RawTerm}
  {domain : Term scope.total russellUniverse.{u}} {body : TypeForm (scope.decoded domain).total}
  {typeRead : RawTerm} {read : RawTerm.code host scope typeRead = some domain}
  {written : RawType} {shape : Shape host (scope.decoded domain) written body}
  {value : ValueOver (.inductiveProduct domain body) over Q}
  {witness : CodeWitness (over.thenMap domain.name)} {tail : Plan shape (Shape.positiveNext value witness)}
  (cursor : Cursor (Plan.positive (read := read) witness tail) erase source)
  (reading : Reading host erase argument)

/-- The two gates at a genuine positive product are precisely native
conversion and agreement of the displayed code at the actual argument.
Success returns the entire dependent cursor. -/
theorem CodeStage.positive_eq_some_iff (result : CodeStage host erase (.positiveApply source argument)) :
    (ofCursor cursor).positive reading = some result ↔
      ∃ (payload : Source reading domain cursor.change)
        (same : (codePositiveSite cursor payload).thenMap (Domain.ofValue (Shape.positiveArgument value) witness).codeAt =
          reading.displayedCode),
        result = ofCursor (codePositiveStep cursor payload (liftByCode _ _ same)) := by
  constructor
  · intro accepted
    rw [positive_ofCursor] at accepted
    split at accepted
    · contradiction
    · rename_i payload _
      obtain ⟨shown, found, exactResult⟩ := Option.map_eq_some_iff.mp accepted
      obtain ⟨same, rfl⟩ := (run_lift_eq_some_iff _ _ _ _ _).mp found
      exact ⟨payload, same, exactResult.symm⟩
  · rintro ⟨payload, same, rfl⟩
    exact positive_byCode_exact cursor reading payload same

theorem CodeStage.positive_eq_none_iff :
    (ofCursor cursor).positive reading = none ↔
      ¬ ∃ payload : Source reading domain cursor.change,
        (codePositiveSite cursor payload).thenMap (Domain.ofValue (Shape.positiveArgument value) witness).codeAt =
          reading.displayedCode := by
  cases found : (ofCursor cursor).positive reading with
  | none =>
    constructor
    · rintro _ ⟨payload, same⟩
      have next := positive_byCode_exact cursor reading payload same
      rw [found] at next
      cases next
    · intro _
      rfl
  | some result =>
    constructor
    · intro impossible
      cases impossible
    · intro missing
      obtain ⟨payload, same, _⟩ := (positive_eq_some_iff cursor reading result).mp found
      exact (missing ⟨payload, same⟩).elim

end CodePositive

section MemberPositive

open SignatureKaposiKovacsDisplayedDecodedSpine (Shape Plan Cursor)
open SignatureKaposiKovacsDisplayedMixedSpine.Shape (positiveArgument positiveNext)

variable {host : Host.{u}} {scope current : Scope.{u}} {P Q R : Context.{u}}
  {over : Map P scope.total} {erase : Map R current.total} {source argument : RawTerm}
  {domain : Term scope.total russellUniverse.{u}} {body : TypeForm (scope.decoded domain).total}
  {typeRead : RawTerm} {read : RawTerm.code host scope typeRead = some domain}
  {written : RawType} {shape : Shape host (scope.decoded domain) written body}
  {value : ValueOver (.inductiveProduct domain body) over Q}
  {witness : CodeWitness (over.thenMap domain.name)} {tail : Plan shape (positiveNext value witness)}
  (cursor : Cursor (Plan.positive (read := read) witness tail) erase source)
  (reading : Reading host erase argument)

def Source.positiveInput
    {scope current : Scope.{u}} {over : Map R current.total} {argument : RawTerm}
    {domain : Term scope.total russellUniverse.{u}} {change : Map current.total scope.total}
    {reading : Reading host over argument} (payload : Source reading domain change) :
    PositiveInput host domain change argument :=
  ⟨reading.lexical, reading.checked, reading.ordinaryCode, reading.ordinaryMember, reading.erases,
    payload.member, payload.converted⟩

/-- The checked member or path stage uses the same two gates as the
universe-ending stage and retains its actual selected member and chart. -/
theorem MemberStage.positive_eq_some_iff (result : MemberStage host erase (.positiveApply source argument)) :
    (ofCursor cursor).positive reading = some result ↔
      ∃ (payload : Source reading domain cursor.change)
        (same : (cursor.positiveSite payload.positiveInput).thenMap
          (Domain.ofValue (positiveArgument value) witness).codeAt = reading.displayedCode),
        result = ofCursor (cursor.positiveStep payload.positiveInput (liftByCode _ _ same)) := by
  unfold MemberStage.positive
  dsimp only [ofCursor]
  constructor
  · intro accepted
    split at accepted
    · contradiction
    · rename_i payload _
      obtain ⟨shown, found, exactResult⟩ := Option.map_eq_some_iff.mp accepted
      obtain ⟨same, rfl⟩ := (run_lift_eq_some_iff _ _ _ _ _).mp found
      exact ⟨payload, same, exactResult.symm⟩
  · rintro ⟨payload, same, rfl⟩
    rw [payload.check_exact]
    dsimp only
    exact congrArg (fun answer => answer.map fun shown => ofCursor (cursor.positiveStep payload.positiveInput shown))
      (run_lift_code_exact _ payload (cursor.positiveSite payload.positiveInput)
        (cursor.positive_site_read payload.positiveInput) same)

theorem MemberStage.positive_byCode_exact
    (payload : Source reading domain cursor.change)
    (same : (cursor.positiveSite payload.positiveInput).thenMap
      (Domain.ofValue (positiveArgument value) witness).codeAt = reading.displayedCode) :
    (ofCursor cursor).positive reading =
      some (ofCursor (cursor.positiveStep payload.positiveInput (liftByCode _ _ same))) :=
  (positive_eq_some_iff cursor reading _).mpr ⟨payload, same, rfl⟩

theorem MemberStage.positive_eq_none_iff :
    (ofCursor cursor).positive reading = none ↔
      ¬ ∃ payload : Source reading domain cursor.change,
        (cursor.positiveSite payload.positiveInput).thenMap
          (Domain.ofValue (positiveArgument value) witness).codeAt = reading.displayedCode := by
  cases found : (ofCursor cursor).positive reading with
  | none =>
    constructor
    · rintro _ ⟨payload, same⟩
      have next := positive_byCode_exact cursor reading payload same
      rw [found] at next
      cases next
    · intro _
      rfl
  | some result =>
    constructor
    · intro impossible
      cases impossible
    · intro missing
      obtain ⟨payload, same, _⟩ := (positive_eq_some_iff cursor reading result).mp found
      exact (missing ⟨payload, same⟩).elim

end MemberPositive

section Head

variable {host : Host.{u}} {current : Scope.{u}} {R : Context.{u}}
  {erase : Map R current.total} {source argument : RawTerm}

def CodeStage.hasPositiveHead (stage : CodeStage host erase source) : Bool := by
  rcases stage with ⟨scope, written, type, shape, P, Q, over, value, plan, cursor⟩
  cases plan with
  | done => exact false
  | external _ => exact false
  | positive _ _ => exact true

theorem CodeStage.reject_nonpositive (stage : CodeStage host erase source)
    (reading : Reading host erase argument) (different : stage.hasPositiveHead = false) :
    stage.positive reading = none := by
  rcases stage with ⟨scope, written, type, shape, P, Q, over, value, plan, cursor⟩
  cases plan with
  | done => rfl
  | external _ => rfl
  | positive _ _ =>
    change true = false at different
    cases different

def MemberStage.hasPositiveHead (stage : MemberStage host erase source) : Bool := by
  rcases stage with ⟨scope, written, type, shape, P, Q, over, value, plan, cursor⟩
  cases plan with
  | done _ => exact false
  | identity _ _ => exact false
  | external _ => exact false
  | positive _ _ => exact true

theorem MemberStage.reject_nonpositive (stage : MemberStage host erase source)
    (reading : Reading host erase argument) (different : stage.hasPositiveHead = false) :
    stage.positive reading = none := by
  rcases stage with ⟨scope, written, type, shape, P, Q, over, value, plan, cursor⟩
  cases plan with
  | done _ => rfl
  | identity _ _ => rfl
  | external _ => rfl
  | positive _ _ =>
    change true = false at different
    cases different

theorem Stage.member_rejects_positive (member : Reading host erase source) (reading : Reading host erase argument) :
    (Stage.member member).positive reading = none := rfl

theorem Stage.member_rejects_external (member : Reading host erase source) (token : Nat) :
    (Stage.member member).external token = none := rfl

end Head

section External

variable {host : Host.{u}} {scope current : Scope.{u}} {P Q R : Context.{u}}
  {over : Map P scope.total} {erase : Map R current.total} {source : RawTerm}
  {domain : Fibrant.{u+1,u} scope.base} {typeToken token : Nat}
  {body : TypeForm (scope.underExternal domain).total}
  {read : host.external.type scope.base typeToken = some domain}
  {written : RawType} {value : ValueOver (.externalProduct (sourceDomain scope domain) body) over Q}

section CodeExternal

open SignatureKaposiKovacsDisplayedMixedSpine (Shape Plan Cursor)

variable {shape : Shape host (scope.underExternal domain) written body}
  {tail : Plan shape (Shape.externalNext value)}
  (cursor : Cursor (Plan.external (read := read) tail) erase source)

/-- The actual current-scope external read determines the complete next
    universe-ending stage at a declared external binder. -/
theorem CodeStage.external_eq_some_iff (result : CodeStage host erase (.externalApply source token)) :
    (ofCursor cursor).external token = some result ↔
      ∃ input : Input (host := host) current ((sourceDomain scope domain).reindex cursor.change) token,
        result = ofCursor (cursor.externalStep input) := by
  change ((Input.find current host ((sourceDomain scope domain).reindex cursor.change) token).map
      (fun input => ofCursor (cursor.externalStep input))) = some result ↔ _
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨input, _, rfl⟩
    exact ⟨input, rfl⟩
  · rintro ⟨input, rfl⟩
    exact ⟨input, Input.find_exact current input, rfl⟩

end CodeExternal

section MemberExternal

open SignatureKaposiKovacsDisplayedDecodedSpine (Shape Plan Cursor)
open SignatureKaposiKovacsDisplayedMixedSpine.Shape (externalNext)

variable {shape : Shape host (scope.underExternal domain) written body}
  {tail : Plan shape (externalNext value)}
  (cursor : Cursor (Plan.external (read := read) tail) erase source)

/-- A member-ending external cut retains the checked argument token
    and the exact dependent displayed cursor in the codomain. -/
theorem MemberStage.external_eq_some_iff (result : MemberStage host erase (.externalApply source token)) :
    (ofCursor cursor).external token = some result ↔
      ∃ input : Input (host := host) current ((sourceDomain scope domain).reindex cursor.change) token,
        result = ofCursor (cursor.externalStep input) := by
  unfold MemberStage.external
  dsimp only [ofCursor]
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨input, _, rfl⟩
    exact ⟨input, rfl⟩
  · rintro ⟨input, rfl⟩
    exact ⟨input, Input.find_exact current input, rfl⟩

end MemberExternal
end External

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedRecursiveArgument
