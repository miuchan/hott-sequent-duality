import CubicalSignatureKaposiKovacsDisplayedMixedSpine
import CubicalSignatureKaposiKovacsDisplayedProgressive
import CubicalPresheafNatElimination

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedMixedSpine.Example

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (Scope Host RawType RawTerm)
open SignatureKaposiKovacsBinding (Fields)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsDisplayedTelescope (DisplayedFields fieldErase fieldPrefix field_commutes baseProjection)
open SignatureKaposiKovacsDisplayedUniverse (universeDisplay)
open SignatureKaposiKovacsDisplayedLocalCodes (Locals CheckedCode ScopeWeakening)
open SignatureKaposiKovacsDisplayedLocalCompiler
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe fieldValue)
open SignatureKaposiKovacsDisplayedOlderPositive (Point PredicateAt pointFormation)
open SignatureKaposiKovacsDisplayedMixedArgument (Source)
open SignatureKaposiKovacsDisplayedExternal (sourceDomain)
open SignatureKaposiKovacsDisplayedNestedDerivedApplication (Input)
open SignatureKaposiKovacsDisplayedCompilationTrace (FieldSuffix Trace History State)

noncomputable section

private def base : Context.{0} where
  At _ := ULift Unit
  restrict point _ := point
  identity _ := rfl
  compose _ _ _ := rfl
  congruent := by intros; rfl

private def natFamily (X : Context.{0}) : Fibrant.{1,0} X :=
  PresheafNat.fibrantNat.reindex ⟨fun _ => (), fun _ _ => rfl⟩

private theorem nat_pull {X Y : Context.{0}} (change : Map Y X) :
    (natFamily X).reindex change = natFamily Y :=
  PresheafNat.fibrantNat.reindex_compose _ _

private def host : Host.{0} where
  external := {
    type := fun X _ => some (natFamily X)
    term := fun X n => if n = 7 then some ⟨natFamily X,
      ⟨Term.named ⟨fun point => ⟨point, n⟩, fun _ _ => rfl⟩, fun _ => rfl⟩⟩ else none }
  identity := {
    lookup := fun _ _ => none
    names := fun _ _ _ => False
    lookup_exact := by simp
    converts := Eq
    decide := fun _ _ => Classical.propDecidable _
    sound := id }
  smallProduct := fun _ _ => none

private abbrev initial : Scope.{0} := Scope.empty base
private abbrev startMap : Map base initial.total := Map.identityMap base
private abbrev withSort := initial.bind TypeForm.universeType

private def sort : Step (host := host) (TypeForm.universeType (Γ := initial.total)) startMap :=
  ⟨universeDisplay initial startMap, (Locals.empty (host := host) (over := startMap)).bindUniverse⟩

private abbrev opened := fieldErase sort.family
private def domain : CheckedCode host opened (.variable 0) := CheckedCode.ofUniverse startMap
private abbrev argumentScope := withSort.decoded domain.code
private abbrev external := natFamily argumentScope.base
private abbrev body := TypeForm.externalProduct (sourceDomain argumentScope external)
  (TypeForm.universeType (Γ := (argumentScope.underExternal external).total))
private abbrev functionType := TypeForm.inductiveProduct domain.code body
private abbrev declaration : RawType := .positiveProduct (.variable 0) (.externalProduct 6 .typeUniverse)

private def shape : Shape host withSort declaration functionType :=
  .positive domain.checked (.external rfl (.done _))

private def selectedPlan : Plan shape (fieldValue functionType opened) :=
  .positive domain.witness (.external (.done _))

private def functionField : Step (host := host) functionType opened :=
  let family := generated selectedPlan
  ⟨family, sort.locals.bind family none⟩

private theorem planRead :
    Plan.read noOtherCodes noCodeIdentities shape sort.locals (fieldValue functionType opened) = some selectedPlan :=
  rfl

private theorem functionAccepted :
    compileField noOtherCodes noCodeIdentities sort.locals shape.recipe = some functionField :=
  congrArg (fun chosen => chosen.map (fun family =>
    (⟨family, sort.locals.bind family none⟩ : Step (host := host) functionType opened)))
    ((Plan.read_exact noOtherCodes noCodeIdentities shape sort.locals (fieldValue functionType opened)).symm.trans
      (congrArg (fun result => result.map (fun plan => SignatureLargeFormations.Formed.large plan.family)) planRead))

private abbrev withFunction := withSort.bind functionType
private abbrev functionErase := fieldErase functionField.family
private def pointCode : CheckedCode host functionErase (.variable 1) :=
  domain.weaken (ScopeWeakening.bind withSort functionType)
    (fieldPrefix functionField.family) (field_commutes functionField.family)

private abbrev pointType := pointFormation pointCode.code
private abbrev point := SignatureKaposiKovacsDisplayedDerivedMember.canonicalStep pointCode functionField.locals
private abbrev withPoint := withFunction.bind pointType
private abbrev pointErase := fieldErase point.family

private def middle : Step (host := host) (TypeForm.universeType (Γ := withPoint.total)) pointErase :=
  ⟨universeDisplay withPoint pointErase, point.locals.bindUniverse⟩

private def pointTail : Fields host withPoint [.typeUniverse] := .extend .universeType (.typeUniverse _) (.empty _)
private def pointDisplay : DisplayedFields pointTail pointErase := .extend middle.family (.empty _)

private def functionTail : Fields host withFunction [.decode (.variable 1), .typeUniverse] :=
  .extend pointType (.decode pointCode.checked) pointTail

private def display : DisplayedFields functionTail functionErase := .extend point.family pointDisplay
private def selectedPoint : Point (host := host) display.total.erase 1 :=
  Point.fromSuffix functionErase pointCode.code pointCode.witness pointTail pointDisplay

private def root := rootCursor selectedPlan functionTail display

private theorem sourceFits :
    host.identity.converts selectedPoint.ordinaryCode (root.change.thenMap domain.code.name) := by
  have actual := (Classical.choose_spec
    ((ScopeWeakening.bind withSort functionType).variable_code domain.checked)).2
  exact congrArg ((selectedPoint.ordinaryProjection.thenMap (baseProjection pointType)).thenMap) actual

private def payload : Source selectedPoint domain.code root.change := ⟨sourceFits⟩

private abbrev pointDomain :=
  Cursor.positiveDomain (value := fieldValue functionType opened) (witness := domain.witness)

private theorem samePredicate : pointDomain.Matches (point := selectedPoint) (root.positiveSite payload) :=
  rfl

private def moved := root.positiveStep payload
  (pointDomain.lift payload (root.positiveSite payload) (root.positive_site_read payload) samePredicate)

private def secondInput : Input (host := host) functionTail.finish
    ((sourceDomain argumentScope external).reindex moved.change) 7 where
  external := natFamily functionTail.finish.base
  term := ⟨Term.named ⟨fun point => ⟨point, (7 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩
  read := rfl
  compares := (nat_pull functionTail.finish.parameters).trans
    (((congrArg (fun family => family.reindex moved.change) (nat_pull argumentScope.parameters)).trans
      (nat_pull moved.change))).symm

private def done := moved.externalStep secondInput

private theorem pointAccepted : compileField noOtherCodes noCodeIdentities functionField.locals
    (Recipe.ofDerives (.decode pointCode.checked)) = some point :=
  SignatureKaposiKovacsDisplayedDerivedMember.compileField_expected pointCode
    noOtherCodes noCodeIdentities functionField.locals rfl

private def pointReference : FieldSuffix (host := host) noOtherCodes noCodeIdentities
    functionTail.finish display.total.context display.total.erase :=
  ⟨⟨withFunction, _, functionErase, functionField.locals, _, pointType, .decode pointCode.checked, point, pointAccepted⟩,
    _, pointTail, pointDisplay, rfl, rfl, HEq.rfl⟩

private theorem pointSelected :
    pointReference.decodedPoint (token := .variable 1) rfl = some selectedPoint := by
  unfold FieldSuffix.decodedPoint
  dsimp only [pointReference]
  simp only [Recipe.ofDerives_replay (Recipe.decoded pointCode.checked)]
  rfl

private def points : Points host display.total.erase :=
  fun slot => if same : 1 = slot then
    (pointReference.decodedPoint (token := .variable 1) rfl).map (fun point => same ▸ point)
  else none

private theorem chosenPoint : points 1 = some selectedPoint := by
  unfold points
  rw [dite_eq_left rfl, pointSelected]
  rfl

def source : RawTerm := .externalApply (.positiveApply (.variable 2) (.variable 1)) 7

theorem source_checks : RawTerm.code host functionTail.finish source = some done.finish.code :=
  done.finish.checked

theorem mixed_cursor_replays :
    Cursor.run points root [.positive 1, .external 7] = some done.finish :=
  (Cursor.run_positive points root chosenPoint payload samePredicate [.external 7]).trans
    ((Cursor.run_external points moved secondInput []).trans (Cursor.run_done points done))

private def functionReference : FieldSuffix (host := host) noOtherCodes noCodeIdentities
    functionTail.finish display.total.context display.total.erase :=
  ⟨⟨withSort, _, opened, sort.locals, declaration, functionType, shape.recipe.derives, functionField,
    (shape.recipe.ofDerives_replay shape.recipe.derives ▸ functionAccepted)⟩,
    _, functionTail, display, rfl, rfl, HEq.rfl⟩

/-- Both functions and points come from the accepted field records.
The positive cut yields the displayed function used by the external cut. -/
theorem tracked_mixed_spine :
    functionReference.applyMixedSpine points [.positive 1, .external 7] = some done.finish := by
  unfold FieldSuffix.applyMixedSpine
  dsimp only [functionReference]
  simp only [Recipe.ofDerives_replay shape.recipe, Shape.of_recipe, Option.bind_some]
  change ((match found : Plan.read noOtherCodes noCodeIdentities shape sort.locals (fieldValue functionType opened) with
    | none => none
    | some plan => runCompiled plan functionTail noOtherCodes noCodeIdentities sort.locals found functionAccepted display
      points [.positive 1, .external 7]) : Option (CheckedCode host display.total.erase source)) = _
  split
  · rename_i found
    cases planRead.symm.trans found
  · rename_i plan found
    have same := Option.some.inj (found.symm.trans planRead)
    subst plan
    exact mixed_cursor_replays

private def priorFields : Fields host initial [.typeUniverse, declaration, .decode (.variable 1), .typeUniverse] :=
  .extend .universeType (.typeUniverse initial) (.extend functionType shape.recipe.derives functionTail)

private def priorDisplay : Compiled priorFields startMap :=
  ⟨.extend sort.family (.extend functionField.family display), middle.locals⟩

private def priorTrace : Trace noOtherCodes noCodeIdentities Locals.empty priorDisplay :=
  .extend sort ((Recipe.universeType (host := host) initial).ofDerives_replay _ ▸ rfl)
    (.extend functionField (shape.recipe.ofDerives_replay _ ▸ functionAccepted)
      (.extend point pointAccepted
        (.extend middle ((Recipe.universeType (host := host) withPoint).ofDerives_replay _ ▸ rfl) (.empty middle.locals))))

private def prefixState : State (Locals.empty : Locals host startMap) :=
  ⟨_, priorFields, priorDisplay, History.ofTrace priorTrace⟩

private theorem point_from_history : prefixState.accepted.points 1 = some selectedPoint := by
  change pointReference.decodedPoint (token := .variable 1) rfl = some selectedPoint
  exact pointSelected

private theorem application_from_history :
    prefixState.accepted.mixedCode source = some done.finish := by
  change functionReference.applyMixedSpine prefixState.accepted.points [.positive 1, .external 7] = some done.finish
  unfold FieldSuffix.applyMixedSpine
  dsimp only [functionReference]
  simp only [Recipe.ofDerives_replay shape.recipe, Shape.of_recipe, Option.bind_some]
  change ((match found : Plan.read noOtherCodes noCodeIdentities shape sort.locals (fieldValue functionType opened) with
    | none => none
    | some plan => runCompiled plan functionTail noOtherCodes noCodeIdentities sort.locals found functionAccepted display
      prefixState.accepted.points [.positive 1, .external 7]) : Option (CheckedCode host display.total.erase source)) = _
  split
  · rename_i found
    cases planRead.symm.trans found
  · rename_i plan found
    have same := Option.some.inj (found.symm.trans planRead)
    subst plan
    exact (Cursor.run_positive prefixState.accepted.points root point_from_history payload samePredicate [.external 7]).trans
      ((Cursor.run_external prefixState.accepted.points moved secondInput []).trans (Cursor.run_done prefixState.accepted.points done))

/-- The ordinary declaration driver reads both selected variables
and the external argument from the raw application for its next field. -/
theorem progressive_mixed_decodes : (prefixState.advance noOtherCodes (.decode source)).isSome := by
  have read := prefixState.accepted.reader_mixed_spine noOtherCodes (source := source)
    (Or.inl ⟨_, _, rfl⟩) rfl application_from_history
  exact prefixState.advance_decoded noOtherCodes read

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedMixedSpine.Example
