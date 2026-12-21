import CubicalSignatureKaposiKovacsDisplayedOlderApplication
import CubicalSignatureKaposiKovacsDisplayedTraceSuffix
import CubicalSignatureKaposiKovacsDisplayedTrackedApplication

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedCompilationTrace

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax
open SignatureKaposiKovacsBinding (Fields)
open SignatureKaposiKovacsDisplayedLocalCodes (Locals CheckedCode decodedField)
open SignatureKaposiKovacsDisplayedLocalCompiler (OtherCodes CodeIdentities Compiled compileField decoded evaluatedCode rules selectCode)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe Rules fieldValue)
open SignatureKaposiKovacsDisplayedDerivedApplication (recipe)
open SignatureKaposiKovacsDisplayedOlderApplication (ApplicationSource runCompiled run_compiled_iff_source)

universe u

variable {host : Host.{u}} {other : OtherCodes host} {identities : CodeIdentities host}
  {last : Scope.{u}} {context : Context.{u}} {erase : Map context last.total}

/-- Apply an accepted external field in the current scope using the
actual compiled suffix and the original check that generated its display. -/
noncomputable def FieldSuffix.applyExternal
    (reference : FieldSuffix other identities last context erase) {domainToken : Nat}
    (product : reference.field.written = .externalProduct domainToken .typeUniverse)
    (token : Nat) : Option (CheckedCode host erase (ApplicationSource reference.rest.length token)) := by
  rcases reference with ⟨field, rest, original, displayed, nativeEnd, displayedEnd, erasure⟩
  rcases field with ⟨scope, base, over, locals, written, selected, source, step, accepted⟩
  change written = .externalProduct domainToken .typeUniverse at product
  subst written
  cases nativeEnd
  cases displayedEnd
  cases erasure
  exact match domainRead : host.external.type scope.base domainToken with
  | none => none
  | some domain => by
    have same := sourceFormation source domainRead
    subst selected
    have exactRecipe : Recipe.ofDerives source = recipe scope domain domainRead :=
      eq_of_heq (Recipe.source_unique _ _)
    rw [exactRecipe] at accepted
    exact runCompiled scope domain over original other identities locals domainRead accepted displayed token

theorem FieldSuffix.applyExternal_iff_source
    (reference : FieldSuffix other identities last context erase) {domainToken : Nat}
    (product : reference.field.written = .externalProduct domainToken .typeUniverse) (token : Nat) :
    (reference.applyExternal product token).isSome ↔
      (RawTerm.elaborate host last (ApplicationSource reference.rest.length token)).isSome := by
  rcases reference with ⟨field, rest, original, displayed, nativeEnd, displayedEnd, erasure⟩
  rcases field with ⟨scope, base, over, locals, written, selected, source, step, accepted⟩
  change written = .externalProduct domainToken .typeUniverse at product
  subst written
  cases nativeEnd
  cases displayedEnd
  cases erasure
  unfold FieldSuffix.applyExternal
  dsimp only
  split
  · rename_i domainRead
    have found := (RawType.elaborate_iff host).mpr source
    rw [RawType.elaborate, domainRead] at found
    cases found
  · rename_i domain domainRead
    have same := sourceFormation source domainRead
    subst selected
    have exactRecipe : Recipe.ofDerives source = recipe scope domain domainRead :=
      eq_of_heq (Recipe.source_unique _ _)
    have later := run_compiled_iff_source scope domain over original other identities locals
      (token := token) domainRead (exactRecipe ▸ accepted) displayed
    exact later

namespace Trace

variable {scope : Scope.{u}} {written : RawSignature} {fields : Fields host scope written}
  {P : Context.{u}} {over : Map P scope.total} {locals : Locals host over} {compiled : Compiled fields over}
  (trace : Trace other identities locals compiled)

def slotIndex (slot : Nat) (inRange : slot < written.length) : Fin written.length :=
  ⟨written.length - (slot + 1), by omega⟩

theorem slot_depth (slot : Nat) (inRange : slot < written.length) :
    (trace.locate (slotIndex slot inRange)).rest.length = slot := by
  have depth := trace.locate_depth (slotIndex slot inRange)
  change (trace.locate (slotIndex slot inRange)).rest.length + (written.length - (slot + 1) + 1) =
    written.length at depth
  omega

/-- Resolve a raw de Bruijn function slot to the exact earlier
accepted field. The original external argument reader then performs
the application at the current scope. -/
noncomputable def externalCode (slot argument : Nat) :
    Option (CheckedCode host compiled.display.total.erase (ApplicationSource slot argument)) :=
  if inRange : slot < written.length then
    let index := slotIndex slot inRange
    let selected := trace.locate index
    match found : written[index.val] with
    | .externalProduct domainToken .typeUniverse =>
      let checked := selected.applyExternal ((trace.locate_source index).trans found) argument
      cast (congrArg (fun idx => Option (CheckedCode host compiled.display.total.erase
        (ApplicationSource idx argument))) (trace.slot_depth slot inRange)) checked
    | _ => none
  else none

theorem isSome_cast {family : Nat → Type u} {before next : Nat}
    (same : before = next) (value : Option (family before)) :
    (cast (congrArg (fun index => Option (family index)) same) value).isSome = value.isSome := by
  cases same
  rfl

theorem externalCode_iff_source (slot argument : Nat) (inRange : slot < written.length) {domainToken : Nat}
    (kind : written[(slotIndex slot inRange).val] = .externalProduct domainToken .typeUniverse) :
    (trace.externalCode slot argument).isSome ↔
      (RawTerm.elaborate host fields.finish (ApplicationSource slot argument)).isSome := by
  unfold externalCode
  rw [dite_eq_left inRange]
  dsimp only
  split
  · rename_i selected observed
    rw [isSome_cast (family := fun idx => CheckedCode host compiled.display.total.erase
      (ApplicationSource idx argument)) (trace.slot_depth slot inRange)]
    exact ((trace.locate (slotIndex slot inRange)).applyExternal_iff_source
      ((trace.locate_source (slotIndex slot inRange)).trans observed) argument).trans
      (by rw [trace.slot_depth slot inRange])
  · rename_i rejected
    exact (rejected domainToken kind).elim

private structure ScopeKey where
  source : Scope.{u}
  context : Context.{u}
  map : Map context source.total

private def CheckedAt (key : ScopeKey.{u}) (source : RawTerm) := CheckedCode host key.map source

/-- Expose the checks selected at an actual scope to a rule that asks
for scoped code readings. The comparison concerns the full context
and its original erasure. -/
noncomputable def atScope {scope : Scope.{u}} {P : Context.{u}} (over : Map P scope.total)
    (reader : ∀ source, Option (CheckedCode host over source)) : OtherCodes host := by
  classical
  exact fun {requested base requestedMap} _ source =>
    if aligned : ScopeKey.mk scope P over = ScopeKey.mk requested base requestedMap then
      (reader source).map (cast (congrArg (fun key => CheckedAt (host := host) key source) aligned))
    else none

theorem atScope_here {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total}
    (reader : ∀ source, Option (CheckedCode host over source)) (locals : Locals host over) (source : RawTerm) :
    atScope over reader locals source = reader source := by
  classical
  unfold atScope
  rw [dite_eq_left rfl]
  cases reader source <;> rfl

/-- Connect the actual compiled prefix to the code-reading slot of
the next field. Its result is produced by the earlier function and
the native argument reader. -/
noncomputable def codeReader : OtherCodes host :=
  atScope compiled.display.total.erase fun source =>
    match source with
    | .externalApply (.variable slot) argument => trace.externalCode slot argument
    | _ => none

theorem codeReader_here (slot argument : Nat) :
    trace.codeReader compiled.locals (ApplicationSource slot argument) = trace.externalCode slot argument := by
  exact atScope_here _ compiled.locals (ApplicationSource slot argument)

/-- The next written decoded field uses the computed application
predicate in the actual declaration compiler, with no supplied
comparison between that predicate and its declared type. -/
theorem next_decoded_field (slot argument : Nat) (nextIdentities : CodeIdentities host)
    {chosen : CheckedCode host compiled.display.total.erase (ApplicationSource slot argument)}
    (success : trace.externalCode slot argument = some chosen) :
    ∃ step, compileField trace.codeReader nextIdentities compiled.locals (Recipe.decoded chosen.checked) = some step ∧
      step.family = decodedField compiled.display.total.erase chosen.code chosen.witness := by
  have display :
      decoded trace.codeReader compiled.locals chosen.checked
        (fieldValue (.decoded chosen.code) compiled.display.total.erase) =
      some (decodedField compiled.display.total.erase chosen.code chosen.witness) := by
    unfold decoded evaluatedCode
    have accepted : selectCode trace.codeReader compiled.locals (ApplicationSource slot argument) = some chosen :=
      (trace.codeReader_here slot argument).trans success
    rw [accepted]
    rfl
  let family := decodedField compiled.display.total.erase chosen.code chosen.witness
  refine ⟨⟨family, compiled.locals.bind family none⟩, ?_, rfl⟩
  change (decoded trace.codeReader compiled.locals chosen.checked
    (fieldValue (.decoded chosen.code) compiled.display.total.erase)).map _ = _
  rw [display]
  rfl

end Trace

end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedCompilationTrace
