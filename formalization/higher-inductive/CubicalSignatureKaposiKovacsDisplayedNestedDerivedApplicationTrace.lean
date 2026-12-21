import CubicalSignatureKaposiKovacsDisplayedNestedDerivedApplication
import CubicalSignatureKaposiKovacsDisplayedTrackedOlder

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedCompilationTrace

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax
open SignatureKaposiKovacsBinding (Fields)
open SignatureKaposiKovacsDisplayedLocalCodes (Locals CheckedCode decodedField)
open SignatureKaposiKovacsDisplayedLocalCompiler (OtherCodes CodeIdentities Compiled compileField decoded evaluatedCode selectCode)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe fieldValue)
open SignatureKaposiKovacsDisplayedNestedDerivedApplication
  (application writtenType outer recipe runCompiled run_compiled_iff_source)

universe u

noncomputable section

variable {host : Host.{u}} {other : OtherCodes host} {identities : CodeIdentities host}
  {last : Scope.{u}} {context : Context.{u}} {erase : Map context last.total}

theorem nested_source_formation {scope : Scope.{u}} {type} {firstType secondType : Nat}
    (source : RawType.Derives host scope (writtenType firstType secondType) type)
    {first : Fibrant.{u+1,u} scope.base} {second : Fibrant.{u+1,u} (scope.underExternal first).base}
    (firstRead : host.external.type scope.base firstType = some first)
    (secondRead : host.external.type (scope.underExternal first).base secondType = some second) :
    type = outer scope first second := by
  have found := (RawType.elaborate_iff host).mpr source
  exact Option.some.inj (found.symm.trans (recipe scope first second firstRead secondRead).source_replay)

/-- Read both declared external binders of a single tracked field.
The actual suffix carries its available displayed function. -/
def FieldSuffix.applyExternalTwice
    (reference : FieldSuffix other identities last context erase) {firstType secondType : Nat}
    (product : reference.field.written = writtenType firstType secondType)
    (firstArgument secondArgument : Nat) :
    Option (CheckedCode host erase (application reference.rest.length firstArgument secondArgument)) := by
  rcases reference with ⟨field, rest, original, displayed, nativeEnd, displayedEnd, erasure⟩
  rcases field with ⟨scope, base, over, locals, written, selected, source, step, accepted⟩
  change written = writtenType firstType secondType at product
  subst written
  cases nativeEnd
  cases displayedEnd
  cases erasure
  exact match firstRead : host.external.type scope.base firstType with
  | none => none
  | some first =>
    match secondRead : host.external.type (scope.underExternal first).base secondType with
    | none => none
    | some second => by
      have same := nested_source_formation source firstRead secondRead
      subst selected
      have exactRecipe : Recipe.ofDerives source = recipe scope first second firstRead secondRead :=
        eq_of_heq (Recipe.source_unique _ _)
      rw [exactRecipe] at accepted
      exact runCompiled scope first second over original other identities locals firstRead secondRead accepted displayed
        firstArgument secondArgument

theorem FieldSuffix.applyExternalTwice_iff_source
    (reference : FieldSuffix other identities last context erase) {firstType secondType : Nat}
    (product : reference.field.written = writtenType firstType secondType)
    (firstArgument secondArgument : Nat) :
    (reference.applyExternalTwice product firstArgument secondArgument).isSome ↔
      (RawTerm.elaborate host last (application reference.rest.length firstArgument secondArgument)).isSome := by
  rcases reference with ⟨field, rest, original, displayed, nativeEnd, displayedEnd, erasure⟩
  rcases field with ⟨scope, base, over, locals, written, selected, source, step, accepted⟩
  change written = writtenType firstType secondType at product
  subst written
  cases nativeEnd
  cases displayedEnd
  cases erasure
  unfold FieldSuffix.applyExternalTwice
  dsimp only
  split
  · rename_i firstRead
    have found := (RawType.elaborate_iff host).mpr source
    rw [writtenType, RawType.elaborate, firstRead] at found
    cases found
  · rename_i first firstRead
    split
    · rename_i secondRead
      have found := (RawType.elaborate_iff host).mpr source
      simp only [writtenType, RawType.elaborate, firstRead, secondRead] at found
      cases found
    · rename_i second secondRead
      have same := nested_source_formation source firstRead secondRead
      subst selected
      have exactRecipe : Recipe.ofDerives source = recipe scope first second firstRead secondRead :=
        eq_of_heq (Recipe.source_unique _ _)
      exact run_compiled_iff_source scope first second over original other identities locals firstRead secondRead
        (exactRecipe ▸ accepted) displayed firstArgument secondArgument

namespace Trace

variable {scope : Scope.{u}} {written : RawSignature} {fields : Fields host scope written}
  {P : Context.{u}} {over : Map P scope.total} {locals : Locals host over} {compiled : Compiled fields over}
  (trace : Trace other identities locals compiled)

def nestedExternalCode (slot firstArgument secondArgument : Nat) :
    Option (CheckedCode host compiled.display.total.erase (application slot firstArgument secondArgument)) :=
  if inRange : slot < written.length then
    let index := slotIndex slot inRange
    let selected := trace.locate index
    match found : written[index.val] with
    | .externalProduct firstType (.externalProduct secondType .typeUniverse) =>
      let checked := selected.applyExternalTwice ((trace.locate_source index).trans found) firstArgument secondArgument
      cast (congrArg (fun idx => Option (CheckedCode host compiled.display.total.erase
        (application idx firstArgument secondArgument))) (trace.slot_depth slot inRange)) checked
    | _ => none
  else none

private theorem cast_status {family : Nat → Type u} {before next : Nat}
    (same : before = next) (value : Option (family before)) :
    (cast (congrArg (fun index => Option (family index)) same) value).isSome = value.isSome := by
  cases same
  rfl

theorem nested_external_code_iff_source (slot firstArgument secondArgument : Nat) (inRange : slot < written.length)
    {firstType secondType : Nat}
    (kind : written[(slotIndex slot inRange).val] = writtenType firstType secondType) :
    (trace.nestedExternalCode slot firstArgument secondArgument).isSome ↔
      (RawTerm.elaborate host fields.finish (application slot firstArgument secondArgument)).isSome := by
  unfold nestedExternalCode
  rw [dite_eq_left inRange]
  dsimp only
  split
  · rename_i first second observed
    rw [cast_status (family := fun idx => CheckedCode host compiled.display.total.erase
      (application idx firstArgument secondArgument)) (trace.slot_depth slot inRange)]
    exact ((trace.locate (slotIndex slot inRange)).applyExternalTwice_iff_source
      ((trace.locate_source (slotIndex slot inRange)).trans observed) firstArgument secondArgument).trans
      (by rw [trace.slot_depth slot inRange])
  · rename_i rejected
    exact (rejected firstType secondType kind).elim

def nestedCodeReader : OtherCodes host :=
  atScope compiled.display.total.erase fun source =>
    match source with
    | .externalApply (.externalApply (.variable slot) firstArgument) secondArgument =>
      trace.nestedExternalCode slot firstArgument secondArgument
    | _ => none

theorem nested_reader_here (slot firstArgument secondArgument : Nat) :
    trace.nestedCodeReader compiled.locals (application slot firstArgument secondArgument) =
      trace.nestedExternalCode slot firstArgument secondArgument :=
  atScope_here _ compiled.locals (application slot firstArgument secondArgument)

theorem next_nested_decoded_field (slot firstArgument secondArgument : Nat) (nextIdentities : CodeIdentities host)
    {chosen : CheckedCode host compiled.display.total.erase (application slot firstArgument secondArgument)}
    (success : trace.nestedExternalCode slot firstArgument secondArgument = some chosen) :
    ∃ step, compileField trace.nestedCodeReader nextIdentities compiled.locals (Recipe.decoded chosen.checked) = some step ∧
      step.family = decodedField compiled.display.total.erase chosen.code chosen.witness := by
  have accepted : selectCode trace.nestedCodeReader compiled.locals (application slot firstArgument secondArgument) = some chosen :=
    (trace.nested_reader_here slot firstArgument secondArgument).trans success
  have display :
      decoded trace.nestedCodeReader compiled.locals chosen.checked
        (fieldValue (.decoded chosen.code) compiled.display.total.erase) =
      some (decodedField compiled.display.total.erase chosen.code chosen.witness) := by
    unfold decoded evaluatedCode
    rw [accepted]
    rfl
  let family := decodedField compiled.display.total.erase chosen.code chosen.witness
  refine ⟨⟨family, compiled.locals.bind family none⟩, ?_, rfl⟩
  change (decoded trace.nestedCodeReader compiled.locals chosen.checked
    (fieldValue (.decoded chosen.code) compiled.display.total.erase)).map _ = _
  rw [display]
  rfl

end Trace
end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedCompilationTrace
