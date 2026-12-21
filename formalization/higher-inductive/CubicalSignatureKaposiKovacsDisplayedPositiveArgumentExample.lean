import CubicalSignatureKaposiKovacsDisplayedPositiveArgument
import CubicalSignatureKaposiKovacsDisplayedCompilationTrace

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedPositiveArgument.Example

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax
open SignatureKaposiKovacsBinding (Fields)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode Locals decodedField)
open SignatureKaposiKovacsDisplayedLocalCompiler
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe fieldValue)
open SignatureKaposiKovacsDisplayedTelescope (fieldErase)
open SignatureKaposiKovacsDisplayedUniverse (universeDisplay)
open SignatureKaposiKovacsDisplayedPositiveArgument
open SignatureLexicalTypeClosure (TypeForm)

noncomputable section

private def base : Context.{0} where
  At _ := ULift Unit
  restrict point _ := point
  identity _ := rfl
  compose _ _ _ := rfl
  congruent := by intros; rfl

private def host : Host.{0} where
  external := ⟨fun _ _ => none, fun _ _ => none⟩
  identity := {
    lookup := fun _ _ => none
    names := fun _ _ _ => False
    lookup_exact := by simp
    converts := Eq
    decide := fun _ _ => Classical.propDecidable _
    sound := id }
  smallProduct := fun _ _ => none

private abbrev initial := Scope.empty base
private abbrev startMap : Map base initial.total := Map.identityMap base
private abbrev withSort := initial.bind TypeForm.universeType
private def sort : Step (host := host) (TypeForm.universeType (Γ := initial.total)) startMap :=
  ⟨universeDisplay initial startMap, (Locals.empty (host := host) (over := startMap)).bindUniverse⟩

private def domain : CheckedCode host (fieldErase sort.family) (.variable 0) :=
  CheckedCode.ofUniverse startMap

private theorem domain_selected : sort.locals 0 = some domain := rfl

private def point := pointStep domain sort.locals
private def fn := functionStep domain sort.locals

def writtenCall : RawTerm := .positiveApply (.variable 0) (.variable 1)

private def applicationCode : CheckedCode host (fieldErase fn.family) writtenCall :=
  ofAccepted domain (fun _ => rfl) noOtherCodes noCodeIdentities sort.locals domain_selected
    (SignatureKaposiKovacsDisplayedDerivedMember.compileField_expected domain
      noOtherCodes noCodeIdentities sort.locals domain_selected)
    (function_compiles domain noOtherCodes noCodeIdentities sort.locals domain_selected)

/-- A sort, a point in that sort, a code-valued positive function on
that sort, and a point in the result of applying the function to the
earlier point. There are no ordinary or displayed member inputs. -/
def written : RawSignature :=
  [.typeUniverse, .decode (.variable 0), .positiveProduct (.variable 1) .typeUniverse, .decode writtenCall]

private structure Query where
  scope : Scope.{0}
  context : Context.{0}
  erase : Map context scope.total
  written : RawTerm

private def query : Query := ⟨functionNative domain, fn.family.total, fieldErase fn.family, writtenCall⟩
private def AtQuery (request : Query) := CheckedCode host request.erase request.written

private def codeReader : OtherCodes host := by
  classical
  exact fun {scope context erase} _ source =>
    if exactQuery : query = ⟨scope, context, erase, source⟩
    then some (cast (congrArg AtQuery exactQuery) applicationCode)
    else none

private theorem specific_read : codeReader fn.locals writtenCall = some applicationCode := by
  classical
  change (if exactQuery : query = query then some (cast (congrArg AtQuery exactQuery) applicationCode) else none) = _
  rw [dite_eq_left rfl]
  rfl

private def finalRecipe : Recipe host (functionNative domain) (.decode writtenCall) (.decoded applicationCode.code) :=
  .decoded applicationCode.checked

private def finalStep : Step (host := host) (.decoded applicationCode.code) (fieldErase fn.family) :=
  let family := decodedField (fieldErase fn.family) applicationCode.code applicationCode.witness
  ⟨family, fn.locals.bind family none⟩

private theorem final_compiles :
    compileField codeReader noCodeIdentities fn.locals finalRecipe = some finalStep := by
  change (decoded codeReader fn.locals applicationCode.checked
    (fieldValue (.decoded applicationCode.code) (fieldErase fn.family))).map _ = _
  unfold decoded evaluatedCode
  have selected : selectCode codeReader fn.locals writtenCall = some applicationCode := specific_read
  rw [selected]
  rfl

private def fields : Fields host initial written :=
  .extend .universeType (.typeUniverse initial)
    (.extend (pointType domain) (.decode domain.checked)
      (.extend (functionType domain) (functionRecipe domain).derives
        (.extend (.decoded applicationCode.code) finalRecipe.derives (.empty _))))

set_option backward.isDefEq.respectTransparency false in
/-- The native signature checker and displayed compiler both accept
the four written declarations. The final field decodes the actual
application of the third field to the second. -/
theorem program_compiles :
    ∃ output, compile codeReader noCodeIdentities (over := startMap) Locals.empty written = some output ∧
      checkSignature host initial written = some output.1.finish := by
  have first : compileField codeReader noCodeIdentities (over := startMap) Locals.empty
      (Recipe.ofDerives (.typeUniverse initial)) = some sort := by
    rw [Recipe.ofDerives_replay (.universeType initial)]
    rfl
  have second : compileField codeReader noCodeIdentities sort.locals (Recipe.ofDerives (.decode domain.checked)) =
      some point :=
    SignatureKaposiKovacsDisplayedDerivedMember.compileField_expected domain
      codeReader noCodeIdentities sort.locals domain_selected
  have third : compileField codeReader noCodeIdentities point.locals (functionRecipe domain) = some fn :=
    function_compiles domain codeReader noCodeIdentities sort.locals domain_selected
  have display : ∃ output, compileFields codeReader noCodeIdentities fields (over := startMap) Locals.empty =
      some output := by
    simp only [fields, compileFields, first, second, Recipe.ofDerives_replay (functionRecipe domain), third,
      Recipe.ofDerives_replay finalRecipe, final_compiles, Option.bind_eq_bind, Option.bind_some, Option.map_some]
    exact ⟨_, rfl⟩
  obtain ⟨output, generated⟩ := display
  refine ⟨⟨fields, output⟩, ?_, fields.checks⟩
  unfold compile
  rw [SignatureKaposiKovacsDisplayedCompilationTrace.source_replays fields]
  change (compileFields codeReader noCodeIdentities fields Locals.empty).map _ = _
  rw [generated]
  rfl

end

end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedPositiveArgument.Example
