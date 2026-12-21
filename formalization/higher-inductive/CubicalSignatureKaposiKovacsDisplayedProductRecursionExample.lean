import CubicalSignatureKaposiKovacsDisplayedProductRecursion
import CubicalPresheafNatElimination

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedProductRecursion.Example

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax
open SignatureKaposiKovacsBinding (Fields)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureLargeFormations (Formed)
open SignatureKaposiKovacsDisplayedTelescope

private def parameters : Context.{0} where
  At _ := ULift Unit
  restrict value _ := value
  identity _ := rfl
  compose _ _ _ := rfl
  congruent := by intros; rfl

private def natFamily (base : Context.{0}) : Fibrant.{1,0} base :=
  PresheafNat.fibrantNat.reindex ⟨fun _ => (), fun _ _ => rfl⟩

private noncomputable def host : Host.{0} where
  external := ⟨fun base token => if token = 5 then some (natFamily base) else none, fun _ _ => none⟩
  identity := {
    lookup := fun _ _ => none
    names := fun _ _ _ => False
    lookup_exact := by simp
    converts := Eq
    decide := fun _ _ => Classical.propDecidable _
    sound := id }
  smallProduct := fun _ _ => none

private noncomputable def initial : Scope.{0} := Scope.empty parameters
private noncomputable abbrev withSort := initial.bind TypeForm.universeType
private noncomputable def code : Term withSort.total russellUniverse.{0} :=
  SignatureKaposiKovacsDisplayedUniverse.genericCode initial
private noncomputable abbrev argumentScope := withSort.decoded code
private noncomputable abbrev externalDomain := natFamily argumentScope.base
private noncomputable abbrev externalBody : TypeForm (argumentScope.underExternal externalDomain).total := .universeType
private noncomputable abbrev largeBody : TypeForm argumentScope.total :=
  .externalProduct (externalDomain.reindex argumentScope.parameters) externalBody
private noncomputable abbrev nested : TypeForm withSort.total := .inductiveProduct code largeBody

def writtenBody : RawType := .positiveProduct (.variable 0) (.externalProduct 5 .typeUniverse)

def written : RawSignature := [.typeUniverse, writtenBody]

private noncomputable def recipe : Recipe host withSort writtenBody nested :=
  .positive (SignatureKaposiKovacsDisplayedUniverse.variable_exact (host := host) initial)
    (.external (domain := externalDomain) rfl (.universeType _))

private noncomputable def fields : Fields host initial written :=
  .extend .universeType (.typeUniverse initial) (.extend nested recipe.derives (.empty _))

theorem original_signature_checks : checkSignature host initial written = some fields.finish := fields.checks

/-- The host supplies only the decoded atomic predicate. Both products,
    and the universe in their body, are generated from the written type. -/
private noncomputable def rules : Rules host where
  Env := fun _ {_} _ => PUnit
  decoded {_ _ _} _ {_ Q} {_} _ _ := some (.small (natFamily Q))
  identity {_ _ _ _ _} _ _ {_ _} {_} _ _ := none
  enterPositive {_ _ _} _ {_ _} {_} _ _ _ := PUnit.unit
  enterExternal {_ _ _} _ {_ _} {_} _ _ _ _ := PUnit.unit

private def startMap : Map parameters initial.total := Map.identityMap parameters

private noncomputable abbrev first := Rules.universePredicate (fieldValue .universeType startMap)
private noncomputable abbrev active := fieldErase first

private noncomputable def rule : Rule host := rules.declarationRule (fun _ {_} _ => some PUnit.unit)

private theorem nested_read : ∃ result : Formed (FieldContext nested active),
    rules.display recipe PUnit.unit (fieldValue nested active) = some result := by
  simp only [recipe, Rules.display, rules, Option.map_some]
  exact ⟨_, rfl⟩

/-- Generate a sort field and a positive product whose body is an
    external product with a universe codomain. The nested predicates are
    computed in the actual lifted argument contexts. -/
theorem nested_signature_displays : ∃ output : DisplayedFields fields startMap,
    generate rule fields startMap = some output ∧ Reads rule output := by
  obtain ⟨result, selected⟩ := nested_read
  have root : rule initial .typeUniverse .universeType (.typeUniverse initial) startMap = some first := by
    change rules.display (Recipe.ofDerives (.typeUniverse initial)) PUnit.unit (fieldValue .universeType startMap) = some first
    rw [Recipe.ofDerives_replay (.universeType initial)]
    rfl
  have next : rule withSort writtenBody nested recipe.derives active = some result := by
    change rules.display (Recipe.ofDerives recipe.derives) PUnit.unit (fieldValue nested active) = some result
    rw [Recipe.ofDerives_replay recipe]
    exact selected
  have accepted : generate rule fields startMap = some (.extend first (.extend result (.empty _))) := by
    simp only [fields, generate, root, next, Option.map_some] <;> rfl
  exact ⟨_, accepted, (generate_exact rule fields startMap _).mp accepted⟩

end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedProductRecursion.Example
