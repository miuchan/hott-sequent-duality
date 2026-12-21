import CubicalSignatureKaposiKovacsDisplayedRecursiveArgument

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedComputedPositiveCodeExample

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (Scope Host RawTerm RawType)
open SignatureKaposiKovacsDisplayedLocalCodes (CodeWitness)
open SignatureKaposiKovacsDisplayedProductRecursion (ValueOver)
open SignatureKaposiKovacsDisplayedMixedSpine (Shape Plan Cursor)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading)
open SignatureKaposiKovacsDisplayedMixedArgument (Domain)
open SignatureKaposiKovacsDisplayedRecursiveArgument (Source codePositiveSite codePositiveStep)
open SignatureKaposiKovacsDisplayedPositive (ContextualData)
open SignatureLexicalTypeClosure (TypeForm)

noncomputable section

variable {H : Host.{0}} {scope current : Scope.{0}} {P Q R : Context.{0}} {over : Map P scope.total}
  {erase : Map R current.total} {source argument : RawTerm}
  {code : Term scope.total russellUniverse.{0}} {body : TypeForm (scope.decoded code).total}
  {typeRead : RawTerm} {read : RawTerm.code H scope typeRead = some code}
  {written : RawType} {shape : Shape H (scope.decoded code) written body}
  {value : ValueOver (.inductiveProduct code body) over Q}
  {witness : CodeWitness (over.thenMap code.name)} {tail : Plan shape (Shape.positiveNext value witness)}
  (cursor : Cursor (Plan.positive (read := read) witness tail) erase source)
  {reading : Reading H erase argument} (payload : Source reading code cursor.change)
  (shown : (Domain.ofValue (Shape.positiveArgument value) witness).Lift (codePositiveSite cursor payload))

private abbrev data := Plan.positiveData (value := value) witness tail
private abbrev actualParameter := cursor.displayed.thenMap (data (witness := witness) (tail := tail)).displayed.family.projection

private theorem function_section_same {D F : Context.{0}} {domain₀ : Fibrant.{1,0} D}
    {body₀ : SignatureLargeFormations.Formed domain₀.family.total}
    {function₀ : Term F (SignatureLargeFormations.Formed.product domain₀ body₀).total}
    (data : ContextualData function₀) {parameters : Map R F}
    (first next : data.FunctionSection parameters) (same : first.name = next.name) : first = next := by
  cases first
  cases next
  cases same
  rfl

/-- A displayed positive cut of an actual abstraction reads its
    selected body on the entire lifted argument. -/
theorem positive_abstract_output
    (sectionValue : Map (data (witness := witness) (tail := tail)).argument.total
      (data (witness := witness) (tail := tail)).evaluated.total)
    (sectionAt : sectionValue.thenMap (data (witness := witness) (tail := tail)).evaluated.projection = Map.identityMap _)
    (abstracted : cursor.displayed =
      ((data (witness := witness) (tail := tail)).abstract (atPrefix := actualParameter cursor)
        sectionValue sectionAt).name) :
    (codePositiveStep cursor payload shown).displayed =
      shown.name.thenMap (sectionValue.thenMap
        (tail.family.family.reindexFamilyMap (data (witness := witness) (tail := tail)).resultAtArgument).value) := by
  let family := data (witness := witness) (tail := tail)
  let atPrefix := actualParameter cursor
  let fn : family.FunctionSection atPrefix := ⟨cursor.displayed, rfl⟩
  let arg : family.DomainSection atPrefix := ⟨codePositiveSite cursor payload, rfl, shown.name, shown.over⟩
  let chosen := family.abstract (atPrefix := atPrefix) sectionValue sectionAt
  have same : fn = chosen := function_section_same family fn chosen abstracted
  let project := (tail.family.family.reindexFamilyMap family.resultAtArgument).value
  exact (congrArg (fun function => (family.apply function arg).thenMap project) same).trans
    (congrArg (fun map => map.thenMap project) (family.abstract_beta (arg := arg) sectionValue sectionAt))

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedComputedPositiveCodeExample
