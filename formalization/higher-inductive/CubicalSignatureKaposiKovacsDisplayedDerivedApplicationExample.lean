import CubicalSignatureKaposiKovacsDisplayedDerivedApplication
import CubicalPresheafNatElimination

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedDerivedApplication.Example

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsSyntax (Scope Host RawType RawTerm)
open SignatureExternalProducts (Argument)
open SignatureKaposiKovacsBinding (Fields)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureKaposiKovacsDisplayedTelescope (FieldContext DisplayedFields fieldErase)
open SignatureKaposiKovacsDisplayedLocalCompiler
open SignatureKaposiKovacsDisplayedLocalCodes (Locals CheckedCode)

noncomputable section

private def parameters : Context.{0} where
  At _ := ULift Unit
  restrict cube _ := cube
  identity _ := rfl
  compose _ _ _ := rfl
  congruent := by intros; rfl

private def natFamily (base : Context.{0}) : Fibrant.{1,0} base :=
  PresheafNat.fibrantNat.reindex ⟨fun _ => (), fun _ _ => rfl⟩

private def seven (base : Context.{0}) : Argument (natFamily base) :=
  ⟨Term.named ⟨fun point => ⟨point, (7 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

private def host : Host.{0} where
  external := {
    type := fun base token => if token = 0 then some (natFamily base) else none
    term := fun base token => if token = 1 then some ⟨natFamily base, seven base⟩ else none }
  identity := {
    lookup := fun _ _ => none
    names := fun _ _ _ => False
    lookup_exact := by simp
    converts := Eq
    decide := fun _ _ => Classical.propDecidable _
    sound := id }
  smallProduct := fun _ _ => none

private abbrev initial : Scope.{0} := Scope.empty parameters
private abbrev domain := natFamily initial.base
private abbrev startMap : Map parameters initial.total := Map.identityMap parameters
private abbrev firstType := formation initial domain

private def firstRecipe : Recipe host initial (.externalProduct 0 .typeUniverse) firstType :=
  recipe initial domain (domainToken := 0) rfl

private def chosenStep : Step (host := host) firstType startMap :=
  let entry := generated initial domain startMap
  ⟨entry, (Locals.empty (host := host) (over := startMap)).bind entry none⟩

theorem first_compiles :
    compileField noOtherCodes noCodeIdentities Locals.empty firstRecipe = some chosenStep :=
  rfl

private def firstFields : Fields host initial [.externalProduct 0 .typeUniverse] :=
  .extend firstType firstRecipe.derives (.empty _)

private def firstDisplay : DisplayedFields firstFields startMap :=
  .extend chosenStep.family (.empty _)

theorem first_is_an_actual_field : (SignatureKaposiKovacsDisplayedFieldLookup.select firstDisplay 0).isSome :=
  (SignatureKaposiKovacsDisplayedFieldLookup.select_exact firstDisplay 0).mpr (by decide)

def derivedCode : CheckedCode host (fieldErase chosenStep.family) (application 1) :=
  ofCompiled initial domain startMap (seven initial.base) noOtherCodes noCodeIdentities
    Locals.empty (domainToken := 0) rfl first_compiles rfl

def secondSource : RawType := .decode (application 1)

theorem code_used_in_next_source :
    RawType.elaborate host (boundScope initial domain) secondSource = some (.decoded derivedCode.code) :=
  (RawType.elaborate_iff (host := host)).mpr (.decode derivedCode.checked)

theorem run_resolves_written_token :
    runCompiled initial domain startMap noOtherCodes noCodeIdentities Locals.empty (domainToken := 0)
      rfl first_compiles 1 = some derivedCode :=
  run_compiled_exact initial domain startMap (seven initial.base) noOtherCodes noCodeIdentities Locals.empty
    (domainToken := 0) rfl first_compiles rfl

private structure CodeQuery where
  scope : Scope.{0}
  record : Context.{0}
  over : Map record scope.total
  written : RawTerm

private def query := CodeQuery.mk (boundScope initial domain) chosenStep.family.total
  (fieldErase chosenStep.family) (application 1)

private def Reading (query : CodeQuery) := CheckedCode host query.over query.written

/-- Only the predicate computed for this exact source and this exact
record is installed in the next declaration's code reader. -/
private def chooseCode : OtherCodes host := by
  classical
  exact fun {scope record over} _ written =>
    if exactSite : query = ⟨scope, record, over, written⟩ then
      some (cast (congrArg Reading exactSite) derivedCode)
    else none

private theorem chosen_read :
    selectCode chooseCode chosenStep.locals (application 1) = some derivedCode := by
  classical
  change (if exactSite : query = query then some (cast (congrArg Reading exactSite) derivedCode) else none) = _
  rw [dite_eq_left rfl]
  rfl

private def secondRecipe : Recipe host (boundScope initial domain) secondSource (.decoded derivedCode.code) :=
  .decoded derivedCode.checked

theorem second_compiles_with_derived_predicate :
    ∃ step, compileField chooseCode noCodeIdentities chosenStep.locals secondRecipe = some step ∧
      step.family = SignatureKaposiKovacsDisplayedLocalCodes.decodedField
        (fieldErase chosenStep.family) derivedCode.code derivedCode.witness := by
  have compiled :
      decoded chooseCode chosenStep.locals derivedCode.checked
        (SignatureKaposiKovacsDisplayedProductRecursion.fieldValue (.decoded derivedCode.code) (fieldErase chosenStep.family)) =
      some (SignatureKaposiKovacsDisplayedLocalCodes.decodedField
        (fieldErase chosenStep.family) derivedCode.code derivedCode.witness) := by
    unfold decoded
    change ((selectCode chooseCode chosenStep.locals (application 1)).map _).map _ = _
    rw [chosen_read]
    rfl
  let family := SignatureKaposiKovacsDisplayedLocalCodes.decodedField
    (fieldErase chosenStep.family) derivedCode.code derivedCode.witness
  refine ⟨⟨family, chosenStep.locals.bind family none⟩, ?_, rfl⟩
  change ((decoded chooseCode chosenStep.locals derivedCode.checked
    (SignatureKaposiKovacsDisplayedProductRecursion.fieldValue (.decoded derivedCode.code) (fieldErase chosenStep.family))).map _) = _
  rw [compiled]
  rfl

def program : List RawType := [.externalProduct 0 .typeUniverse, secondSource]

private def checkedFields : Fields host initial program :=
  .extend firstType firstRecipe.derives (.extend (.decoded derivedCode.code) secondRecipe.derives (.empty _))

private theorem source_readback {scope : Scope.{0}} {written : List RawType} (fields : Fields host scope written) :
    SignatureKaposiKovacsBinding.readback host scope written = some fields := by
  induction fields with
  | empty => rfl
  | @extend scope written rest formation checked tail ih =>
    have accepted := (RawType.elaborate_iff (host := host)).mpr checked
    rw [SignatureKaposiKovacsBinding.readback]
    split
    · rename_i failure
      rw [accepted] at failure
      contradiction
    · rename_i selected found
      have same := Option.some.inj (found.symm.trans accepted)
      subst selected
      rw [ih]
      rfl

set_option backward.isDefEq.respectTransparency false in
/-- The native checker and displayed compiler both accept the original
two-field program. The second field uses only the predicate just derived. -/
theorem program_compiles :
    ∃ compiled, compile chooseCode noCodeIdentities (over := startMap) Locals.empty program = some compiled ∧
      SignatureKaposiKovacsSyntax.checkSignature host initial program = some compiled.1.finish := by
  obtain ⟨second, admitted, _⟩ := second_compiles_with_derived_predicate
  have first : compileField chooseCode noCodeIdentities Locals.empty firstRecipe = some chosenStep := rfl
  have displays : ∃ compiled, compileFields chooseCode noCodeIdentities checkedFields (over := startMap) Locals.empty =
      some compiled := by
    simp only [checkedFields, program, compileFields, firstRecipe.ofDerives_replay firstRecipe.derives, first,
      secondRecipe.ofDerives_replay secondRecipe.derives, Option.bind_eq_bind, Option.bind_some, admitted, Option.map_some]
    exact ⟨_, rfl⟩
  obtain ⟨compiled, exactDisplay⟩ := displays
  refine ⟨⟨checkedFields, compiled⟩, ?_, checkedFields.checks⟩
  unfold compile
  rw [source_readback checkedFields]
  change (compileFields chooseCode noCodeIdentities checkedFields Locals.empty).map _ = _
  rw [exactDisplay]
  rfl

end

end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedDerivedApplication.Example
