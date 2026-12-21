import CubicalSignatureKaposiKovacsDisplayedOlderPositiveTracked
import CubicalSignatureKaposiKovacsDisplayedProgressive

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedOlderPositive.Example

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax
open SignatureKaposiKovacsBinding (Fields)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode Locals ScopeWeakening)
open SignatureKaposiKovacsDisplayedLocalCompiler
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureKaposiKovacsDisplayedTelescope (DisplayedFields fieldErase fieldPrefix field_commutes)
open SignatureKaposiKovacsDisplayedUniverse (universeDisplay)
open SignatureKaposiKovacsDisplayedDerivedPositive
  (formation boundScope generated recipe compile_field_exact)
open SignatureKaposiKovacsDisplayedCompilationTrace (FieldSuffix Trace History State)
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
private abbrev opened := fieldErase sort.family
private def domain : CheckedCode host opened (.variable 0) := CheckedCode.ofUniverse startMap

private def fn : Step (host := host) (formation domain.code) opened :=
  let family := generated opened domain.code domain.witness
  ⟨family, sort.locals.bind family none⟩

private abbrev withFn := boundScope domain.code
private abbrev fnErase := fieldErase fn.family

private def pointCode : CheckedCode host fnErase (.variable 1) :=
  domain.weaken (ScopeWeakening.bind withSort (formation domain.code))
    (fieldPrefix fn.family) (field_commutes fn.family)

private abbrev pointType := pointFormation pointCode.code
private abbrev point := SignatureKaposiKovacsDisplayedDerivedMember.canonicalStep pointCode fn.locals
private abbrev withPoint := withFn.bind pointType
private abbrev pointErase := fieldErase point.family

private def middle : Step (host := host) (TypeForm.universeType (Γ := withPoint.total)) pointErase :=
  ⟨universeDisplay withPoint pointErase, point.locals.bindUniverse⟩

private def pointTail : Fields host withPoint [.typeUniverse] :=
  .extend .universeType (.typeUniverse _) (.empty _)

private def pointDisplay : DisplayedFields pointTail pointErase :=
  .extend middle.family (.empty _)

private def functionTail : Fields host withFn [.decode (.variable 1), .typeUniverse] :=
  .extend pointType (.decode pointCode.checked) pointTail

private def functionDisplay : DisplayedFields functionTail fnErase :=
  .extend point.family pointDisplay

private def selectedPoint : Point (host := host) functionDisplay.total.erase 1 :=
  Point.fromSuffix fnErase pointCode.code pointCode.witness pointTail pointDisplay

private theorem sameCode :
    host.identity.converts selectedPoint.ordinaryCode
      ((baseChange domain.code functionTail).thenMap domain.code.name) := by
  have actual := (Classical.choose_spec
    ((ScopeWeakening.bind withSort (formation domain.code)).variable_code domain.checked)).2
  exact congrArg
    ((selectedPoint.ordinaryProjection.thenMap (SignatureKaposiKovacsDisplayedTelescope.baseProjection pointType)).thenMap)
    actual

private theorem samePredicate :
    PredicateAt.ofWitness domain.witness (functionPrefix opened domain.code domain.witness functionTail functionDisplay) =
      PredicateAt.ofWitness selectedPoint.predicate selectedPoint.previous := rfl

def writtenCall : RawTerm := Application 2 1

/-- The function precedes its argument in the actual signature, and
an extra universe declaration shifts both slots at the application. -/
theorem after_both :
    ∃ result : CheckedCode host functionDisplay.total.erase writtenCall,
      run opened domain.code domain.witness functionTail functionDisplay selectedPoint = some result :=
  ⟨_, run_replays opened domain.code domain.witness functionTail functionDisplay selectedPoint
    sameCode samePredicate⟩

private theorem functionSelected : evaluatedCode noOtherCodes sort.locals domain.checked = some domain.witness := rfl

private theorem functionCompiled :
    compileField noOtherCodes noCodeIdentities sort.locals (recipe domain.code domain.checked) = some fn := by
  rw [compile_field_exact, functionSelected]
  rfl

private theorem pointCompiled : compileField noOtherCodes noCodeIdentities fn.locals
    (Recipe.ofDerives (.decode pointCode.checked)) = some point :=
  SignatureKaposiKovacsDisplayedDerivedMember.compileField_expected pointCode
    noOtherCodes noCodeIdentities fn.locals rfl

private def functionReference : FieldSuffix (host := host) noOtherCodes noCodeIdentities
    functionTail.finish functionDisplay.total.context functionDisplay.total.erase :=
  ⟨⟨withSort, _, opened, sort.locals, _, _, (recipe domain.code domain.checked).derives, fn,
    (congrArg (compileField noOtherCodes noCodeIdentities sort.locals)
      ((recipe domain.code domain.checked).ofDerives_replay (recipe domain.code domain.checked).derives)).trans functionCompiled⟩,
    _, functionTail, functionDisplay, rfl, rfl, HEq.rfl⟩

private def pointReference : FieldSuffix (host := host) noOtherCodes noCodeIdentities
    functionTail.finish functionDisplay.total.context functionDisplay.total.erase :=
  ⟨⟨withFn, _, fnErase, fn.locals, _, pointType, .decode pointCode.checked, point, pointCompiled⟩,
    _, pointTail, pointDisplay, rfl, rfl, HEq.rfl⟩

private theorem pointSelected :
    pointReference.decodedPoint (token := .variable 1) rfl = some selectedPoint := by
  unfold FieldSuffix.decodedPoint
  dsimp only [pointReference]
  simp only [Recipe.ofDerives_replay (Recipe.decoded pointCode.checked)]
  rfl

private theorem functionApplied :
    functionReference.applyPositive (token := .variable 0) rfl selectedPoint =
      run opened domain.code domain.witness functionTail functionDisplay selectedPoint := by
  unfold FieldSuffix.applyPositive
  dsimp only [functionReference]
  simp only [Recipe.ofDerives_replay (recipe domain.code domain.checked)]
  rfl

/-- Select both earlier declarations from their accepted compiler
records, and decode their application at the actual last scope. -/
theorem tracked :
    ∃ result, functionReference.applyPositiveField pointReference (domain := .variable 0)
      (token := .variable 1) rfl rfl = some result ∧
      RawTerm.code host functionTail.finish writtenCall = some result.code := by
  obtain ⟨result, ran⟩ := after_both
  refine ⟨result, ?_, result.checked⟩
  unfold FieldSuffix.applyPositiveField
  rw [pointSelected]
  exact functionApplied.trans ran

private def priorFields : Fields host initial
    [.typeUniverse, .positiveProduct (.variable 0) .typeUniverse, .decode (.variable 1), .typeUniverse] :=
  .extend .universeType (.typeUniverse initial)
    (.extend (formation domain.code) (recipe domain.code domain.checked).derives functionTail)

private def displayedPrior : Compiled priorFields startMap :=
  ⟨.extend sort.family (.extend fn.family functionDisplay), middle.locals⟩

private def acceptedPrior : Trace noOtherCodes noCodeIdentities Locals.empty displayedPrior :=
  .extend sort ((Recipe.universeType (host := host) initial).ofDerives_replay _ ▸ rfl)
    (.extend fn ((recipe domain.code domain.checked).ofDerives_replay _ ▸ functionCompiled)
      (.extend point pointCompiled
        (.extend middle ((Recipe.universeType (host := host) withPoint).ofDerives_replay _ ▸ rfl) (.empty middle.locals))))

private def priorState : State (Locals.empty : Locals host startMap) :=
  ⟨_, priorFields, displayedPrior, History.ofTrace acceptedPrior⟩

/-- The same prefix reader selects both slots and advances the
native declaration compiler with the generated positive code. -/
theorem progressive_positive_decodes : (priorState.advance noOtherCodes (.decode writtenCall)).isSome := by
  obtain ⟨value, chosen, _⟩ := tracked
  have accepted : priorState.accepted.positiveCode 2 1 = some value := by
    change functionReference.applyPositiveField pointReference (domain := .variable 0)
      (token := .variable 1) rfl rfl = some value
    exact chosen
  exact priorState.advance_decoded noOtherCodes (priorState.accepted.reader_positive noOtherCodes 2 1 accepted)

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedOlderPositive.Example
