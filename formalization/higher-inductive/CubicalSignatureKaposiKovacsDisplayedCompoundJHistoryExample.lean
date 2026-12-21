import CubicalSignatureKaposiKovacsDisplayedCompoundJHistory

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedCompoundJHistory.Example

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Scope Host RawType RawTerm)
open SignatureKaposiKovacsBinding (Fields)
open SignatureKaposiKovacsDisplayedTelescope (DisplayedFields fieldErase fieldPrefix field_commutes baseProjection)
open SignatureKaposiKovacsDisplayedLocalCodes (Locals CheckedCode ScopeWeakening)
open SignatureKaposiKovacsDisplayedLocalCompiler
open SignatureKaposiKovacsDisplayedMixedSpine (Plan Shape rootCursor generated)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe fieldValue)
open SignatureKaposiKovacsDisplayedUniverse (universeDisplay)
open SignatureKaposiKovacsDisplayedCompilationTrace (Trace History State FieldSuffix)
open SignatureKaposiKovacsDisplayedRecursiveArgument (CodeStage Stage Source Matches tryLiftAt tryLiftAt_accepts identityDomain)
open SignatureKaposiKovacsDisplayedOlderPositive (Point PredicateAt)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading)
open SignatureKaposiKovacsDisplayedSmallIdentity (LiftedMember memberInPrefix)
open SignatureLexicalTypeClosure (TypeForm)

noncomputable section

private def parameters : Context.{0} where
  At _ := ULift Unit
  restrict point _ := point
  identity _ := rfl
  compose _ _ _ := rfl
  congruent := by intros; rfl

def host : Host.{0} where
  external := ⟨fun _ _ => none, fun _ _ => none⟩
  identity := {
    lookup := fun _ _ => none
    names := fun _ _ _ => False
    lookup_exact := by simp
    converts := Eq
    decide := fun _ _ => Classical.propDecidable _
    sound := id }
  smallProduct := fun _ _ => none

abbrev initial : Scope.{0} := Scope.empty parameters
abbrev start : Map parameters initial.total := Map.identityMap parameters
private abbrev withSort := initial.bind TypeForm.universeType
private abbrev locals : Locals host start := Locals.empty

private def sort : Step (host := host) (TypeForm.universeType (Γ := initial.total)) start :=
  ⟨universeDisplay initial start, locals.bindUniverse⟩

private abbrev opened := fieldErase sort.family
private def annotation : CheckedCode host opened (.variable 0) := CheckedCode.ofUniverse start

private abbrev fType := functionType annotation.code
private abbrev fWritten : RawType := .positiveProduct (.variable 0) .typeUniverse
private def fShape : Shape host withSort fWritten fType := .positive annotation.checked (.done _)
private def fPlan : Plan fShape (fieldValue fType opened) := .positive annotation.witness (.done _)

private def fn : Step (host := host) fType opened :=
  let family := generated fPlan
  ⟨family, sort.locals.bind family none⟩

private theorem fnAccepted : compileField noOtherCodes noCodeIdentities sort.locals fShape.recipe = some fn := rfl

private abbrev withFn := withSort.bind fType
private abbrev fnErase := fieldErase fn.family
private def pointCode : CheckedCode host fnErase (.variable 1) :=
  annotation.weaken (ScopeWeakening.bind withSort fType) (fieldPrefix fn.family) (field_commutes fn.family)

private abbrev pointType := TypeForm.decoded pointCode.code
private def point := SignatureKaposiKovacsDisplayedDerivedMember.canonicalStep pointCode fn.locals
private abbrev withPoint := withFn.bind pointType
abbrev erase := fieldErase point.family
def domain : CheckedCode host erase (.variable 2) :=
  pointCode.weaken (ScopeWeakening.bind withFn pointType) (fieldPrefix point.family) (field_commutes point.family)

private theorem pointAccepted :
    compileField noOtherCodes noCodeIdentities fn.locals (Recipe.ofDerives (.decode pointCode.checked)) = some point :=
  SignatureKaposiKovacsDisplayedDerivedMember.compileField_expected pointCode
    noOtherCodes noCodeIdentities fn.locals rfl

private def pointTail : Fields host withPoint [] := .empty _
private def pointDisplay : DisplayedFields pointTail erase := .empty _
private def fnTail : Fields host withFn [.decode (.variable 1)] := .extend pointType (.decode pointCode.checked) pointTail
private def fnShown : DisplayedFields fnTail fnErase := .extend point.family pointDisplay

private def fields : Fields host initial [.typeUniverse, fWritten, .decode (.variable 1)] :=
  .extend .universeType (.typeUniverse _) (.extend fType fShape.recipe.derives fnTail)

private def compiled : Compiled fields start := ⟨.extend sort.family (.extend fn.family fnShown), point.locals⟩

private def trace : Trace noOtherCodes noCodeIdentities locals compiled :=
  .extend sort ((Recipe.universeType (host := host) initial).ofDerives_replay _ ▸ rfl)
    (.extend fn (fShape.recipe.ofDerives_replay fShape.recipe.derives ▸ fnAccepted)
      (.extend point pointAccepted (.empty point.locals)))

def state : State locals := ⟨_, fields, compiled, History.ofTrace trace⟩

private def root := rootCursor fPlan fnTail fnShown

private theorem native_domain : root.change.thenMap annotation.code.name = domain.code.name := by
  have before := (Classical.choose_spec ((ScopeWeakening.bind withSort fType).variable_code annotation.checked)).2
  have after := (Classical.choose_spec ((ScopeWeakening.bind withFn pointType).variable_code pointCode.checked)).2
  exact (congrArg (baseProjection pointType).thenMap before.symm).trans after.symm

def selected : Selected (slot := 1) domain := ofPositive domain annotation.witness root native_domain

private def reference : FieldSuffix (host := host) noOtherCodes noCodeIdentities withPoint
    fnShown.total.context fnShown.total.erase :=
  ⟨⟨withSort, _, opened, sort.locals, fWritten, fType, fShape.recipe.derives, fn,
    fShape.recipe.ofDerives_replay fShape.recipe.derives ▸ fnAccepted⟩,
    _, fnTail, fnShown, rfl, rfl, HEq.rfl⟩

private theorem opened_function :
    state.accepted.roots 1 = some (.code (CodeStage.ofCursor root)) := by
  unfold History.roots
  have inRange : 1 < state.written.length := by decide
  rw (config := { transparency := .default }) [dite_eq_left inRange]
  change reference.openRecursiveStage = _
  unfold FieldSuffix.openRecursiveStage FieldSuffix.openCodeStage
  dsimp only [reference]
  simp only [Recipe.ofDerives_replay fShape.recipe, Shape.of_recipe, Option.bind_some]
  rfl

theorem head_from_history : state.accepted.compoundHead domain 1 = some selected := by
  unfold History.compoundHead
  rw [opened_function, Option.bind_some]
  exact select_positive domain annotation.witness root native_domain

private def chosenPoint : Point (host := host) erase 0 :=
  Point.fromSuffix fnErase pointCode.code pointCode.witness pointTail pointDisplay

private def reading : Reading host erase (.variable 0) := Reading.ofPoint chosenPoint

private theorem native_point_code : reading.ordinaryCode = domain.code.name :=
  (Classical.choose_spec ((ScopeWeakening.bind withFn pointType).variable_code pointCode.checked)).2.symm

private def checkPoint : Source reading domain.code (Map.identityMap withPoint.total) := ⟨native_point_code⟩

theorem actual_point_lift :
    ∃ lifted, tryLiftAt domain reading = some lifted := by
  have same : Matches (reading := reading) (identityDomain domain) (memberInPrefix erase domain.code checkPoint.member) := rfl
  exact Option.isSome_iff_exists.mp (tryLiftAt_accepts checkPoint same)

theorem retained_from_history : selected.retained = PredicateAt.ofWitness domain.witness (Map.identityMap _) := rfl

def applied : RawTerm := SignatureKaposiKovacsDisplayedCompoundJ.atPointSource 1 (.variable 0)

theorem application_from_history
    (point : LiftedMember erase domain.code domain.witness host (.variable 0)) :
    state.accepted.compoundAtPoint domain point 1 =
      some (selected.atPoint point (selected.displayedHead point retained_from_history)) := by
  unfold History.compoundAtPoint
  rw [head_from_history]
  change (selected.readDisplayed point).map (selected.atPoint point) = _
  rw [selected.read_displayed_exact point retained_from_history]
  rfl

theorem native_motive_reads (point : LiftedMember erase domain.code domain.witness host (.variable 0)) :
    RawTerm.code host (SignatureKaposiKovacsDisplayedCompoundJ.opened domain point)
      (SignatureKaposiKovacsDisplayedCompoundJ.motiveSource 1) =
        some (SignatureKaposiKovacsDisplayedCompoundJ.motiveCode domain point selected.head) :=
  SignatureKaposiKovacsDisplayedCompoundJ.motive_reads domain point selected.head (fun _ => rfl)

def readerOfApplication
    (point : LiftedMember erase domain.code domain.witness host (.variable 0)) : OtherCodes host := by
  classical
  let checked : CheckedCode host erase applied :=
    selected.atPoint point (selected.displayedHead point retained_from_history)
  let activeReader : OtherCodes host := Trace.atScope (scope := withPoint) erase fun source =>
    if same : applied = source then some (cast (congrArg (CheckedCode host erase) same) checked) else none
  exact fun {requested R over} active source => @activeReader requested R over active source

/-- The result of applying the actual retained family is consumed by
the native progressive declaration compiler as a next decoded field. -/
theorem accepts_at_point :
    ∃ lifted : LiftedMember erase domain.code domain.witness host (.variable 0),
      (state.advanceUsing (readerOfApplication lifted) noCodeIdentities (.decode applied)).isSome := by
  classical
  obtain ⟨lifted, _⟩ := actual_point_lift
  let checked : CheckedCode host erase applied :=
    selected.atPoint lifted (selected.displayedHead lifted retained_from_history)
  have found : selectCode (readerOfApplication lifted) point.locals applied = some checked := by
    change readerOfApplication lifted point.locals applied = _
    exact (Trace.atScope_here
      (fun source => if same : applied = source then
        some (cast (congrArg (CheckedCode host erase) same) checked) else none)
      point.locals applied).trans (dite_eq_left (rfl : applied = applied))
  exact ⟨lifted, state.advanceUsing_decoded (readerOfApplication lifted) noCodeIdentities found⟩

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedCompoundJHistory.Example
