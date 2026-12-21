import CubicalSignatureKaposiKovacsDisplayedOlderPositive

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedCompilationTrace

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsSyntax
open SignatureKaposiKovacsDisplayedTelescope (fieldErase DisplayedFields)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode CodeWitness decodedField Locals)
open SignatureKaposiKovacsDisplayedLocalCompiler
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe fieldValue)
open SignatureKaposiKovacsDisplayedOlderPositive (Point Application)
open SignatureKaposiKovacsBinding (Fields)

universe u

variable {host : Host.{u}} {other identities : _} {last : Scope.{u}} {E : Context.{u}} {erase : Map E last.total}

private theorem decoded_compile {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total} {locals : Locals host over}
    {token : RawTerm} {code} (read : RawTerm.code host scope token = some code)
    (other : OtherCodes host) (identities : CodeIdentities host) :
    compileField other identities locals (Recipe.decoded read) =
      (evaluatedCode other locals read).map (fun witness =>
        let family := decodedField over code witness
        ⟨family, locals.bind family none⟩) := by
  change ((decoded other locals read (fieldValue (.decoded code) over)).map _) = _
  unfold decoded
  cases evaluatedCode other locals read <;> simp only [Option.map_none, Option.map_some]
  rfl

private noncomputable def pointWith {scope : Scope.{u}} {P : Context.{u}} {prefixMap : Map P scope.total}
    {locals : Locals host prefixMap} {code : Term scope.total russellUniverse.{u}}
    (selected : Option (CodeWitness (prefixMap.thenMap code.name))) {step : Step (TypeForm.decoded code) prefixMap}
    (compiled : selected.map (fun witness =>
      let family := decodedField prefixMap code witness
      ⟨family, locals.bind family none⟩) = some step)
    {rest : RawSignature} (tail : Fields host (scope.bind (TypeForm.decoded code)) rest)
    (display : DisplayedFields tail (fieldErase step.family)) :
    Option (Point (host := host) display.total.erase rest.length) := by
  cases selected with
  | none => exact none
  | some chosen =>
    have same := Option.some.inj compiled
    subst step
    exact some (Point.fromSuffix prefixMap code chosen tail display)

private noncomputable def resolvePoint {scope : Scope.{u}} {P : Context.{u}} {prefixMap : Map P scope.total}
    {locals : Locals host prefixMap} {token : RawTerm} {type : TypeForm scope.total}
    (recipe : Recipe host scope (.decode token) type) {step : Step type prefixMap}
    (compiled : compileField other identities locals recipe = some step)
    {rest : RawSignature} (tail : Fields host (scope.bind type) rest)
    (display : DisplayedFields tail (fieldErase step.family)) :
    Option (Point (host := host) display.total.erase rest.length) := by
  cases recipe with
  | @decoded _ _ code read =>
    exact pointWith (evaluatedCode other locals read)
      ((decoded_compile read other identities).symm.trans compiled) tail display

private noncomputable def functionWith {scope : Scope.{u}} {P : Context.{u}} {prefixMap : Map P scope.total}
    {locals : Locals host prefixMap} {code : Term scope.total russellUniverse.{u}}
    (selected : Option (CodeWitness (prefixMap.thenMap code.name)))
    {step : Step (SignatureKaposiKovacsDisplayedDerivedPositive.formation code) prefixMap}
    (compiled : selected.map (fun witness =>
      let family := SignatureKaposiKovacsDisplayedDerivedPositive.generated prefixMap code witness
      ⟨family, locals.bind family none⟩) = some step)
    {rest : RawSignature} (tail : Fields host (SignatureKaposiKovacsDisplayedDerivedPositive.boundScope code) rest)
    (display : DisplayedFields tail (fieldErase step.family))
    {slot : Nat} (point : Point (host := host) display.total.erase slot) :
    Option (CheckedCode host display.total.erase (Application rest.length slot)) := by
  cases selected with
  | none => exact none
  | some chosen =>
    have same := Option.some.inj compiled
    subst step
    exact SignatureKaposiKovacsDisplayedOlderPositive.run prefixMap code chosen tail display point

private noncomputable def resolveFunction {scope : Scope.{u}} {P : Context.{u}} {prefixMap : Map P scope.total}
    {locals : Locals host prefixMap} {token : RawTerm} {type : TypeForm scope.total}
    (recipe : Recipe host scope (.positiveProduct token .typeUniverse) type) {step : Step type prefixMap}
    (compiled : compileField other identities locals recipe = some step)
    {rest : RawSignature} (tail : Fields host (scope.bind type) rest)
    (display : DisplayedFields tail (fieldErase step.family))
    {slot : Nat} (point : Point (host := host) display.total.erase slot) :
    Option (CheckedCode host display.total.erase (Application rest.length slot)) := by
  cases recipe with
  | @positive _ _ _ code codomain read body =>
    cases body
    exact functionWith (evaluatedCode other locals read)
      ((SignatureKaposiKovacsDisplayedDerivedPositive.compile_field_exact prefixMap code other identities locals read).symm.trans
        compiled) tail display point

/-- Recover an older decoded point and both of its actual projections
from the declaration that the compiler accepted. -/
noncomputable def FieldSuffix.decodedPoint
    (reference : FieldSuffix (host := host) other identities last E erase) {token : RawTerm}
    (kind : reference.field.written = .decode token) : Option (Point (host := host) erase reference.rest.length) := by
  rcases reference with ⟨field, rest, original, displayed, nativeEnd, displayedEnd, erasure⟩
  rcases field with ⟨scope, P, prefixMap, locals, written, selected, source, step, accepted⟩
  change written = .decode token at kind
  subst written
  cases nativeEnd
  cases displayedEnd
  cases erasure
  change Fields host (scope.bind selected) rest at original
  change DisplayedFields original (fieldErase step.family) at displayed
  change Option (Point (host := host) displayed.total.erase rest.length)
  exact resolvePoint (Recipe.ofDerives source) accepted original displayed

/-- Replay a decoded field when its actual code predicate and generated
family are already known. The resulting point follows the recorded
suffix's native and displayed projections. -/
theorem FieldSuffix.decodedPoint_known {scope : Scope.{u}} {P : Context.{u}} {prefixMap : Map P scope.total}
    {token : RawTerm} (code : CheckedCode host prefixMap token) (locals : Locals host prefixMap)
    {rest : RawSignature} (tail : Fields host (scope.bind (.decoded code.code)) rest)
    (display : DisplayedFields tail (fieldErase (decodedField prefixMap code.code code.witness)))
    (compiles : compileField other identities locals (Recipe.ofDerives (.decode code.checked)) =
      some ⟨decodedField prefixMap code.code code.witness, locals.bind (decodedField prefixMap code.code code.witness) none⟩)
    (found : evaluatedCode other locals code.checked = some code.witness) :
    let reference : FieldSuffix (host := host) other identities tail.finish display.total.context display.total.erase :=
      ⟨⟨scope, P, prefixMap, locals, .decode token, .decoded code.code, .decode code.checked,
        ⟨decodedField prefixMap code.code code.witness, locals.bind (decodedField prefixMap code.code code.witness) none⟩,
        compiles⟩, rest, tail, display, rfl, rfl, HEq.rfl⟩
    reference.decodedPoint rfl = some (Point.fromSuffix prefixMap code.code code.witness tail display) := by
  let family := decodedField prefixMap code.code code.witness
  let step : Step (host := host) (.decoded code.code) prefixMap := ⟨family, locals.bind family none⟩
  have choose (selected : Option (CodeWitness (prefixMap.thenMap code.code.name)))
      (accepted : selected.map (fun witness =>
        let family := decodedField prefixMap code.code witness
        ⟨family, locals.bind family none⟩) = some step)
      (agrees : selected = some code.witness) :
      pointWith selected accepted tail display = some (Point.fromSuffix prefixMap code.code code.witness tail display) := by
    subst selected
    rfl
  have resolve (recipe : Recipe host scope (.decode token) (.decoded code.code))
      (accepted : compileField other identities locals recipe = some step) :
      resolvePoint recipe accepted tail display = some (Point.fromSuffix prefixMap code.code code.witness tail display) := by
    have exactRecipe : recipe = Recipe.decoded code.checked :=
      eq_of_heq (recipe.source_unique (Recipe.decoded code.checked))
    subst recipe
    exact choose (evaluatedCode other locals code.checked) ((decoded_compile code.checked other identities).symm.trans accepted) found
  exact resolve (Recipe.ofDerives (.decode code.checked)) compiles

/-- Resolve an older universe-valued positive function using its own
compiler acceptance and the independently resolved earlier argument. -/
noncomputable def FieldSuffix.applyPositive
    (reference : FieldSuffix (host := host) other identities last E erase) {token : RawTerm}
    (kind : reference.field.written = .positiveProduct token .typeUniverse)
    {slot : Nat} (point : Point (host := host) erase slot) :
    Option (CheckedCode host erase (Application reference.rest.length slot)) := by
  rcases reference with ⟨field, rest, original, displayed, nativeEnd, displayedEnd, erasure⟩
  rcases field with ⟨scope, P, prefixMap, locals, written, selected, source, step, accepted⟩
  change written = .positiveProduct token .typeUniverse at kind
  subst written
  cases nativeEnd
  cases displayedEnd
  cases erasure
  change Fields host (scope.bind selected) rest at original
  change DisplayedFields original (fieldErase step.family) at displayed
  change Point (host := host) displayed.total.erase slot at point
  change Option (CheckedCode host displayed.total.erase (Application rest.length slot))
  exact resolveFunction (Recipe.ofDerives source) accepted original displayed point

/-- Resolve the two declaration slots independently. The decoded
argument may occur on either side of the function declaration. -/
noncomputable def FieldSuffix.applyPositiveField
    (reference : FieldSuffix (host := host) other identities last E erase) {pointOther pointIdentities}
    (argument : FieldSuffix (host := host) pointOther pointIdentities last E erase)
    {domain token : RawTerm}
    (functionKind : reference.field.written = .positiveProduct domain .typeUniverse)
    (pointKind : argument.field.written = .decode token) :
    Option (CheckedCode host erase (Application reference.rest.length argument.rest.length)) := do
  let selected ← argument.decodedPoint pointKind
  reference.applyPositive functionKind selected

end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedCompilationTrace
