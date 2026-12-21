import CubicalSignatureKaposiKovacsDisplayedOlderApplication
import CubicalSignatureKaposiKovacsDisplayedCompilationTrace
import CubicalSignatureKaposiKovacsDisplayedTrackedOlder
import CubicalSignatureKaposiKovacsDisplayedProgressive
import CubicalPresheafNatElimination

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedOlderApplication.Example

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsSyntax (Scope Host RawType RawTerm)
open SignatureKaposiKovacsBinding (Fields)
open SignatureExternalProducts (Argument)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureKaposiKovacsDisplayedTelescope (DisplayedFields fieldErase)
open SignatureKaposiKovacsDisplayedLocalCompiler
open SignatureKaposiKovacsDisplayedLocalCodes (Locals CheckedCode)
open SignatureKaposiKovacsDisplayedDerivedApplication (formation boundScope generated recipe)

noncomputable section

private def base : Context.{0} where
  At _ := ULift Unit
  restrict cube _ := cube
  identity _ := rfl
  compose _ _ _ := rfl
  congruent := by intros; rfl

private def natFamily (X : Context.{0}) : Fibrant.{1,0} X :=
  PresheafNat.fibrantNat.reindex ⟨fun _ => (), fun _ _ => rfl⟩

private theorem nat_pull {X Y : Context.{0}} (map : Map Y X) :
    (natFamily X).reindex map = natFamily Y :=
  PresheafNat.fibrantNat.reindex_compose _ _

private def seven (X : Context.{0}) : Argument (natFamily X) :=
  ⟨Term.named ⟨fun point => ⟨point, (7 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

private def host : Host.{0} where
  external := {
    type := fun X token => if token = 2 then some (natFamily X) else none
    term := fun X token => if token = 7 then some ⟨natFamily X, seven X⟩ else none }
  identity := {
    lookup := fun _ _ => none
    names := fun _ _ _ => False
    lookup_exact := by simp
    converts := Eq
    decide := fun _ _ => Classical.propDecidable _
    sound := id }
  smallProduct := fun _ _ => none

private abbrev initial : Scope.{0} := Scope.empty base
private abbrev domain := natFamily initial.base
private abbrev startMap : Map base initial.total := Map.identityMap base
private abbrev firstType := formation initial domain
private abbrev afterFirst := boundScope initial domain

private def firstRecipe : Recipe host initial (.externalProduct 2 .typeUniverse) firstType :=
  recipe initial domain (domainToken := 2) rfl

private def firstStep : Step (host := host) firstType startMap :=
  let field := generated initial domain startMap
  ⟨field, (Locals.empty (host := host) (over := startMap)).bind field none⟩

private def middleRecipe : Recipe host afterFirst .typeUniverse .universeType := .universeType _

private def middleStep : Step (host := host) (.universeType (Γ := afterFirst.total)) (fieldErase firstStep.family) :=
  ⟨SignatureKaposiKovacsDisplayedUniverse.universeDisplay afterFirst (fieldErase firstStep.family),
    firstStep.locals.bindUniverse⟩

private def intervening : Fields host afterFirst [.typeUniverse] :=
  .extend .universeType middleRecipe.derives (.empty _)

private def suffix : DisplayedFields intervening (fieldErase firstStep.family) :=
  .extend middleStep.family (.empty _)

private def acceptedInput : Input initial domain intervening 7 where
  external := natFamily intervening.finish.base
  argument := seven intervening.finish.base
  read := rfl
  compares := (nat_pull intervening.finish.parameters).trans
    ((congrArg (fun family => family.reindex (sourceChange initial domain intervening))
      (nat_pull initial.parameters)).trans (nat_pull (sourceChange initial domain intervening))).symm

def writtenApplication : RawTerm := .externalApply (.variable 1) 7

def derived : CheckedCode host suffix.total.erase writtenApplication :=
  checkedCode initial domain startMap intervening acceptedInput suffix

private theorem first_compiles :
    compileField noOtherCodes noCodeIdentities Locals.empty firstRecipe = some firstStep :=
  rfl

/-- The original external term is read at the current external base,
while the function is now one binding farther away. -/
theorem older_application_accepted :
    runCompiled initial domain startMap intervening noOtherCodes noCodeIdentities Locals.empty
      (domainToken := 2) rfl first_compiles suffix 7 = some derived :=
  run_exact initial domain startMap intervening acceptedInput suffix

theorem older_application_code :
    RawTerm.code host intervening.finish writtenApplication = some derived.code :=
  derived.checked

private def prefixFields : Fields host initial [.externalProduct 2 .typeUniverse, .typeUniverse] :=
  .extend firstType firstRecipe.derives intervening

private def prefixCompiled : Compiled prefixFields startMap :=
  ⟨.extend firstStep.family suffix, middleStep.locals⟩

private def prefixTrace :
    SignatureKaposiKovacsDisplayedCompilationTrace.Trace noOtherCodes noCodeIdentities Locals.empty prefixCompiled :=
  .extend firstStep ((congrArg (compileField noOtherCodes noCodeIdentities Locals.empty)
    (firstRecipe.ofDerives_replay firstRecipe.derives)).trans first_compiles)
    (.extend middleStep
      (congrArg (compileField noOtherCodes noCodeIdentities firstStep.locals)
        (middleRecipe.ofDerives_replay middleRecipe.derives))
      (.empty middleStep.locals))

/-- The ordinary de Bruijn index alone selects the accepted earlier
product in the compilation trace before checking the written argument. -/
theorem trace_external_code : (prefixTrace.externalCode 1 7).isSome := by
  apply (prefixTrace.externalCode_iff_source 1 7 (by decide) (domainToken := 2) rfl).mpr
  obtain ⟨value, checked, _⟩ := Option.bind_eq_some_iff.mp older_application_code
  exact Option.isSome_of_eq_some checked

/-- The derived value is consumed by the declaration compiler at the
actual remaining scope. The reference uses only the source slot and
the argument token. -/
theorem trace_next_decoded :
    ∃ code, prefixTrace.externalCode 1 7 = some code ∧
      ∃ step, compileField prefixTrace.codeReader noCodeIdentities middleStep.locals
        (Recipe.decoded code.checked) = some step ∧
        step.family = SignatureKaposiKovacsDisplayedLocalCodes.decodedField
          suffix.total.erase code.code code.witness := by
  obtain ⟨code, found⟩ := Option.isSome_iff_exists.mp trace_external_code
  exact ⟨code, found, prefixTrace.next_decoded_field 1 7 noCodeIdentities found⟩

def fedType : RawType := .decode writtenApplication

private def thirdRecipe : Recipe host intervening.finish fedType (.decoded derived.code) :=
  .decoded derived.checked

private structure Query where
  scope : Scope.{0}
  context : Context.{0}
  erase : Map context scope.total
  written : RawTerm

private def chosen := Query.mk intervening.finish suffix.total.context suffix.total.erase writtenApplication
private def CheckedAt (query : Query) := CheckedCode host query.erase query.written

private def derivedCodes : OtherCodes host := by
  classical
  exact fun {scope context erase} _ written =>
    if same : chosen = ⟨scope, context, erase, written⟩ then some (cast (congrArg CheckedAt same) derived)
    else none

private theorem code_selected : selectCode derivedCodes middleStep.locals writtenApplication = some derived := by
  classical
  change (if same : chosen = chosen then some (cast (congrArg CheckedAt same) derived) else none) = _
  rw [dite_eq_left rfl]
  rfl

private theorem third_compiles :
    ∃ step, compileField derivedCodes noCodeIdentities middleStep.locals thirdRecipe = some step ∧
      step.family = SignatureKaposiKovacsDisplayedLocalCodes.decodedField
        suffix.total.erase derived.code derived.witness := by
  have displayed :
      decoded derivedCodes middleStep.locals derived.checked
        (SignatureKaposiKovacsDisplayedProductRecursion.fieldValue (.decoded derived.code) suffix.total.erase) =
      some (SignatureKaposiKovacsDisplayedLocalCodes.decodedField suffix.total.erase derived.code derived.witness) := by
    unfold decoded evaluatedCode
    rw [code_selected]
    rfl
  let family := SignatureKaposiKovacsDisplayedLocalCodes.decodedField suffix.total.erase derived.code derived.witness
  refine ⟨⟨family, middleStep.locals.bind family none⟩, ?_, rfl⟩
  change (decoded derivedCodes middleStep.locals derived.checked
    (SignatureKaposiKovacsDisplayedProductRecursion.fieldValue (.decoded derived.code) suffix.total.erase)).map _ = _
  rw [displayed]
  rfl

def program : List RawType := [.externalProduct 2 .typeUniverse, .typeUniverse, fedType]

private def checkedFields : Fields host initial program :=
  .extend firstType firstRecipe.derives (.extend .universeType middleRecipe.derives
    (.extend (.decoded derived.code) thirdRecipe.derives (.empty _)))

set_option backward.isDefEq.respectTransparency false in
/-- The whole native declaration program checks. The last type uses
the computed predicate of the first function across the middle field. -/
theorem program_compiles :
    ∃ compiled, compile derivedCodes noCodeIdentities (over := startMap) Locals.empty program = some compiled ∧
      SignatureKaposiKovacsSyntax.checkSignature host initial program = some compiled.1.finish := by
  obtain ⟨third, admitted, _⟩ := third_compiles
  have first : compileField derivedCodes noCodeIdentities Locals.empty firstRecipe = some firstStep := rfl
  have middle : compileField derivedCodes noCodeIdentities firstStep.locals middleRecipe = some middleStep := rfl
  have displays : ∃ compiled, compileFields derivedCodes noCodeIdentities checkedFields (over := startMap) Locals.empty =
      some compiled := by
    simp only [checkedFields, program, compileFields, firstRecipe.ofDerives_replay firstRecipe.derives, first,
      middleRecipe.ofDerives_replay middleRecipe.derives, middle, thirdRecipe.ofDerives_replay thirdRecipe.derives,
      Option.bind_eq_bind, Option.bind_some, admitted, Option.map_some]
    exact ⟨_, rfl⟩
  obtain ⟨compiled, exactDisplay⟩ := displays
  refine ⟨⟨checkedFields, compiled⟩, ?_, checkedFields.checks⟩
  unfold compile
  rw [SignatureKaposiKovacsDisplayedCompilationTrace.source_replays checkedFields]
  change (compileFields derivedCodes noCodeIdentities checkedFields Locals.empty).map _ = _
  rw [exactDisplay]
  rfl

open SignatureKaposiKovacsDisplayedCompilationTrace (State History)

private def starting : State (Locals.empty : Locals host startMap) := State.empty _

private theorem initial_field :
    compileField (starting.reader noOtherCodes) (starting.identities noOtherCodes)
      starting.compiled.locals (Recipe.ofDerives firstRecipe.derives) = some firstStep := by
  rw (config := { transparency := .default }) [firstRecipe.ofDerives_replay]
  rfl

private def afterInitial := starting.install noOtherCodes firstRecipe.derives initial_field

private theorem intervening_field :
    compileField (afterInitial.reader noOtherCodes) (afterInitial.identities noOtherCodes)
      afterInitial.compiled.locals (Recipe.ofDerives middleRecipe.derives) = some middleStep := by
  rw (config := { transparency := .default }) [middleRecipe.ofDerives_replay]
  rfl

private def afterIntervening := afterInitial.install noOtherCodes middleRecipe.derives intervening_field

private theorem processed_argument :
    (afterIntervening.accepted.externalCode 1 7).isSome := by
  apply (afterIntervening.accepted.externalCode_iff_source 1 7 (by decide) (domain := 2) rfl).mpr
  obtain ⟨typed, available, _⟩ := Option.bind_eq_some_iff.mp older_application_code
  exact Option.isSome_of_eq_some available

private theorem final_field :
    (afterIntervening.advance noOtherCodes fedType).isSome := by
  obtain ⟨value, computed⟩ := Option.isSome_iff_exists.mp processed_argument
  exact afterIntervening.advance_decoded noOtherCodes
    (afterIntervening.accepted.reader_external noOtherCodes 1 7 computed)

/-- A single run of the prefix compiler accepts the complete program
with no separately supplied code reader for the last application. -/
theorem progressive_program_compiles : (State.run noOtherCodes starting program).isSome := by
  change (State.run noOtherCodes starting [.externalProduct 2 .typeUniverse, .typeUniverse, fedType]).isSome = true
  rw [State.run, starting.advance_replay noOtherCodes firstRecipe.derives initial_field, Option.bind_some]
  change (State.run noOtherCodes afterInitial [.typeUniverse, fedType]).isSome = true
  rw [State.run, afterInitial.advance_replay noOtherCodes middleRecipe.derives intervening_field, Option.bind_some]
  change (State.run noOtherCodes afterIntervening [fedType]).isSome = true
  rw [State.run]
  obtain ⟨next, accepted⟩ := Option.isSome_iff_exists.mp final_field
  rw [accepted]
  rfl

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedOlderApplication.Example
