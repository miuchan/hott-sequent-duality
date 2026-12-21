import CubicalSignatureKaposiKovacsDisplayedTraceSuffix

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedCodeWeakening

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax
open SignatureKaposiKovacsDisplayedLocalCodes (CodeWitness CheckedCode ScopeWeakening)
open SignatureKaposiKovacsDisplayedLocalCompiler (OtherCodes CodeIdentities)
open SignatureKaposiKovacsDisplayedTelescope (fieldErase basePrefix baseProjection)
open SignatureKaposiKovacsBinding (Fields)
open SignatureKaposiKovacsDisplayedCompilationTrace (FieldSuffix)

universe u

/-- Weaken signature variables, with the two local binders of a
based motive retained. External binders introduce no signature slot. -/
def shift (amount : Nat) : Nat → RawTerm → RawTerm
  | cutoff, .variable index => .variable (if cutoff ≤ index then index + amount else index)
  | cutoff, .positiveApply fn arg => .positiveApply (shift amount cutoff fn) (shift amount cutoff arg)
  | cutoff, .memberIdentity code first next =>
    .memberIdentity (shift amount cutoff code) (shift amount cutoff first) (shift amount cutoff next)
  | cutoff, .memberRefl code point => .memberRefl (shift amount cutoff code) (shift amount cutoff point)
  | cutoff, .memberJ code point motive method endpoint proof =>
    .memberJ (shift amount cutoff code) (shift amount cutoff point)
      (shift amount (cutoff+2) motive) (shift amount cutoff method)
      (shift amount cutoff endpoint) (shift amount cutoff proof)
  | cutoff, .memberBeta code point motive method =>
    .memberBeta (shift amount cutoff code) (shift amount cutoff point)
      (shift amount (cutoff+2) motive) (shift amount cutoff method)
  | cutoff, .codeRefl point => .codeRefl (shift amount cutoff point)
  | cutoff, .codeJ point motive method endpoint proof =>
    .codeJ (shift amount cutoff point) (shift amount (cutoff+2) motive)
      (shift amount cutoff method) (shift amount cutoff endpoint) (shift amount cutoff proof)
  | cutoff, .codeBeta point motive method =>
    .codeBeta (shift amount cutoff point) (shift amount (cutoff+2) motive) (shift amount cutoff method)
  | cutoff, .externalApply fn token => .externalApply (shift amount cutoff fn) token
  | cutoff, .infinitaryProduct token body => .infinitaryProduct token (shift amount cutoff body)
  | cutoff, .infinitaryApply fn token => .infinitaryApply (shift amount cutoff fn) token

theorem shift_variable (amount index : Nat) : shift amount 0 (.variable index) = .variable (index + amount) :=
  rfl

theorem shift_bound (amount cutoff index : Nat) (bound : index < cutoff) :
    shift amount cutoff (.variable index) = .variable index := by
  simp only [shift, ite_eq_right (Nat.not_le_of_lt bound)]

theorem shift_compose (first next cutoff : Nat) (written : RawTerm) :
    shift next cutoff (shift first cutoff written) = shift (first + next) cutoff written := by
  induction written generalizing cutoff with
  | «variable» index =>
    by_cases free : cutoff ≤ index
    · have remainsFree : cutoff ≤ index + first := Nat.le_trans free (Nat.le_add_right _ _)
      simp only [shift, ite_eq_left free, ite_eq_left remainsFree, Nat.add_assoc]
    · simp only [shift, ite_eq_right free]
  | _ => simp only [shift, *]

section Comparison

variable {host : Host.{u}} {old new : Scope.{u}} {P Q : Context.{u}}
  {over : Map P old.total} {newOver : Map Q new.total}
  (originalMap : Map new.total old.total) (displayedMap : Map Q P)
  (square : displayedMap.thenMap over = newOver.thenMap originalMap)
  {original : RawTerm} (previous : CheckedCode host over original)

/-- Rechecking a term in the new scope determines which underlying
code may be used. Once its name is verified, the old predicate is
transported through the actual displayed projection. -/
noncomputable def recheck (written : RawTerm) : Option (CheckedCode host newOver written) := by
  classical
  exact match found : RawTerm.code host new written with
  | none => none
  | some code =>
    if agrees : code.name = originalMap.thenMap previous.code.name then
      let oldWitness := previous.witness.reindex displayedMap
      some ⟨code, found, ⟨oldWitness.context, oldWitness.code, oldWitness.predicate,
        oldWitness.over.trans ((congrArg (fun map => map.thenMap previous.code.name) square).trans
          (congrArg newOver.thenMap agrees).symm)⟩⟩
    else none

theorem recheck_iff (written : RawTerm) :
    (recheck originalMap displayedMap square previous written).isSome ↔
      ∃ code : Term new.total russellUniverse.{u},
        RawTerm.code host new written = some code ∧ code.name = originalMap.thenMap previous.code.name := by
  classical
  unfold recheck
  split
  · rename_i missing
    constructor
    · intro present; cases present
    · rintro ⟨code, found, _⟩
      cases found.symm.trans missing
  · rename_i selected found
    by_cases known : selected.name = originalMap.thenMap previous.code.name
    · rw [dite_eq_left known]
      exact ⟨fun _ => ⟨selected, found, known⟩, fun _ => rfl⟩
    · rw [dite_eq_right known]
      constructor
      · intro present; cases present
      · rintro ⟨code, available, agrees⟩
        cases Option.some.inj (found.symm.trans available)
        exact (known agrees).elim

theorem recheck_name (written : RawTerm) {checked : CheckedCode host newOver written}
    (success : recheck originalMap displayedMap square previous written = some checked) :
    checked.code.name = originalMap.thenMap previous.code.name := by
  obtain ⟨_, found, agrees⟩ := (recheck_iff originalMap displayedMap square previous written).mp
    (Option.isSome_of_eq_some success)
  cases Option.some.inj (checked.checked.symm.trans found)
  exact agrees

theorem recheck_predicate (written : RawTerm) {checked : CheckedCode host newOver written}
    (success : recheck originalMap displayedMap square previous written = some checked) :
    HEq checked.witness.predicate (displayedMap.thenMap previous.witness.predicate) := by
  classical
  unfold recheck at success
  split at success
  · cases success
  · split at success
    · cases Option.some.inj success
      rfl
    · cases success

theorem recheck_variable (weakens : ScopeWeakening old new) {index : Nat}
    (square : displayedMap.thenMap over = newOver.thenMap weakens.map)
    (previous : CheckedCode host over (.variable index)) :
    (recheck weakens.map displayedMap square previous (shift weakens.offset 0 (.variable index))).isSome :=
  (recheck_iff weakens.map displayedMap square previous _).mpr (weakens.variable_code previous.checked)

end Comparison

/-- The native variable check and its original code persist through
the entire suffix, with exactly one index shift per declaration. -/
theorem variable_after_fields {host : Host.{u}} {initial : Scope.{u}} {rest : RawSignature}
    (fields : Fields host initial rest) {index : Nat} {code : Term initial.total russellUniverse.{u}}
    (found : RawTerm.code host initial (.variable index) = some code) :
    ∃ returned, RawTerm.code host fields.finish (.variable (index + rest.length)) = some returned ∧
      returned.name = (basePrefix fields).thenMap code.name := by
  induction fields generalizing index with
  | empty =>
    exact ⟨code, by simpa only [Fields.finish, List.length_nil, Nat.add_zero] using found, rfl⟩
  | @extend scope written rest formation checked tail ih =>
    obtain ⟨shifted, retained, same⟩ := (ScopeWeakening.bind scope formation).variable_code found
    obtain ⟨returned, actual, unchanged⟩ := ih retained
    refine ⟨returned, ?_, unchanged.trans ?_⟩
    · simpa only [Fields.finish, ScopeWeakening.bind, List.length_cons, Nat.add_assoc, Nat.add_comm 1 rest.length] using actual
    · rw [same]
      rfl

section Suffix

variable {host : Host.{u}} {other : OtherCodes host} {identities : CodeIdentities host}
  {last : Scope.{u}} {context : Context.{u}} {erase : Map context last.total}
  (reference : FieldSuffix other identities last context erase)
  {source : RawTerm} (previous : CheckedCode host (fieldErase reference.field.generated.family) source)

/-- Carry a code expression accepted immediately after an earlier
field through its actual checked suffix, with exact rechecking in the
final lexical scope. -/
noncomputable def recheckInSuffix :
    Option (CheckedCode host erase (shift reference.rest.length 0 source)) :=
  recheck reference.nativeProjection reference.displayedProjection reference.projection_commutes
    previous (shift reference.rest.length 0 source)

theorem recheckInSuffix_iff :
    (recheckInSuffix reference previous).isSome ↔
      ∃ code : Term last.total russellUniverse.{u},
        RawTerm.code host last (shift reference.rest.length 0 source) = some code ∧
          code.name = reference.nativeProjection.thenMap previous.code.name :=
  recheck_iff reference.nativeProjection reference.displayedProjection reference.projection_commutes previous _

theorem variable_rechecks {index : Nat}
    (previous : CheckedCode host (fieldErase reference.field.generated.family) (.variable index)) :
    (recheckInSuffix reference previous).isSome := by
  rcases reference with ⟨field, rest, original, displayed, nativeEnd, displayedEnd, erasure⟩
  cases nativeEnd
  cases displayedEnd
  cases erasure
  exact (recheckInSuffix_iff _ previous).mpr (variable_after_fields original previous.checked)

end Suffix

end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedCodeWeakening
