import CubicalSignatureKaposiKovacsDisplayedProgressiveRecursive
import CubicalSignatureKaposiKovacsDisplayedRecursiveAtomsRuntime

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedRecursiveAtoms.Example

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsBinding (Fields)
open SignatureKaposiKovacsDisplayedLocalCodes (Locals CheckedCode ScopeWeakening)
open SignatureKaposiKovacsDisplayedLocalCompiler
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureKaposiKovacsDisplayedTelescope (DisplayedFields fieldErase fieldPrefix field_commutes baseProjection)
open SignatureKaposiKovacsDisplayedUniverse (universeDisplay)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading)
open SignatureKaposiKovacsDisplayedOlderPositive (Point PredicateAt)
open SignatureKaposiKovacsDisplayedSmallIdentity (LiftedMember memberIdentityChecked memberInPrefix)
open SignatureKaposiKovacsDisplayedSmallIdentityReflexivity (nativeProof native_reads)
open SignatureKaposiKovacsDisplayedRecursiveArgument (Roots Members Source Matches tryLiftAt tryLiftAt_accepts identityDomain)
open SignatureKaposiKovacsDisplayedCompilationTrace (FieldSuffix Trace History State)
open SignatureLexicalTypeClosure (TypeForm)

noncomputable section

private def base : Context.{0} where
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

private abbrev initial := Scope.empty base
private abbrev startMap : Map base initial.total := Map.identityMap base
private abbrev withSort := initial.bind TypeForm.universeType
private def sort : Step (host := host) (TypeForm.universeType (Γ := initial.total)) startMap :=
  ⟨universeDisplay initial startMap, (Locals.empty (host := host) (over := startMap)).bindUniverse⟩
private abbrev opened := fieldErase sort.family
private def initialCode : CheckedCode host opened (.variable 0) := CheckedCode.ofUniverse startMap

private abbrev pointType := TypeForm.decoded initialCode.code
private def point := SignatureKaposiKovacsDisplayedDerivedMember.canonicalStep initialCode sort.locals
private abbrev withPoint := withSort.bind pointType
private abbrev pointErase := fieldErase point.family

private def code : CheckedCode host pointErase (.variable 1) :=
  initialCode.weaken (ScopeWeakening.bind withSort pointType) (fieldPrefix point.family) (field_commutes point.family)

private def tail : Fields host withPoint [] := .empty _
private def displayedTail : DisplayedFields tail pointErase := .empty _

private def savedPoint : Point (host := host) pointErase 0 :=
  Point.fromSuffix opened initialCode.code initialCode.witness tail displayedTail
private def reading : Reading host pointErase (.variable 0) := Reading.ofPoint savedPoint

private def fields : Fields host initial [.typeUniverse, .decode (.variable 0)] :=
  .extend .universeType (.typeUniverse _) (.extend pointType (.decode initialCode.checked) tail)

private def prefixDisplay : Compiled fields startMap :=
  ⟨.extend sort.family (.extend point.family displayedTail), point.locals⟩

private theorem pointAccepted : compileField noOtherCodes noCodeIdentities sort.locals
    (Recipe.ofDerives (.decode initialCode.checked)) = some point :=
  SignatureKaposiKovacsDisplayedDerivedMember.compileField_expected initialCode
    noOtherCodes noCodeIdentities sort.locals rfl

private def trace : Trace noOtherCodes noCodeIdentities (Locals.empty (host := host)) prefixDisplay :=
  .extend sort ((Recipe.universeType (host := host) initial).ofDerives_replay (.typeUniverse initial) ▸ rfl)
    (.extend point pointAccepted (.empty point.locals))

def state : State (Locals.empty (host := host) (over := startMap)) :=
  ⟨_, fields, prefixDisplay, History.ofTrace trace⟩

private def roots : Roots host pointErase := state.accepted.roots
private def codes : Codes host pointErase := state.accepted.atomCodes
private def members : Members host pointErase := state.accepted.members

theorem code_read : readCode roots codes members (.variable 1) = some code := rfl

private theorem point_reference :
    members (.variable 0) = some reading := by
  change (state.accepted.points 0).map Reading.ofPoint = some reading
  unfold History.points
  have inRange : 0 < state.written.length := by decide
  rw (config := { transparency := .default }) [dite_eq_left inRange]
  let reference : FieldSuffix (host := host) noOtherCodes noCodeIdentities withPoint
      displayedTail.total.context displayedTail.total.erase :=
    ⟨⟨withSort, _, opened, sort.locals, .decode (.variable 0), pointType, .decode initialCode.checked, point, pointAccepted⟩,
      _, tail, displayedTail, rfl, rfl, HEq.rfl⟩
  change (reference.decodedPoint (token := .variable 0) rfl).map Reading.ofPoint = some reading
  unfold FieldSuffix.decodedPoint
  dsimp only [reference]
  simp only [Recipe.ofDerives_replay (Recipe.decoded initialCode.checked)]
  rfl

theorem point_read : readMember roots codes members (.variable 0) = some reading := by
  change ((((members (.variable 0)).map Readback.member).orElse fun _ =>
      (roots 0).map Readback.stage).bind Readback.asMember) = _
  rw [point_reference]
  rfl

private def selectedConversion : Source reading code.code (Map.identityMap withPoint.total) :=
  ⟨(Classical.choose_spec ((ScopeWeakening.bind withSort pointType).variable_code initialCode.checked)).2.symm⟩

private theorem predicate_matches :
    Matches (reading := reading) (identityDomain code) (memberInPrefix pointErase code.code selectedConversion.member) :=
  rfl

private theorem actual_lift :
    ∃ selected, tryLiftAt code reading = some selected :=
  Option.isSome_iff_exists.mp (tryLiftAt_accepts selectedConversion predicate_matches)

def firstIdentity : RawTerm := .memberIdentity (.variable 1) (.variable 0) (.variable 0)
def refl : RawTerm := .memberRefl (.variable 1) (.variable 0)
def nested : RawTerm := .memberIdentity firstIdentity refl refl

/-- The two endpoints are the same genuine core reflexivity value,
computed from the atom in the accepted point declaration. -/
theorem reflexivity_is_read :
    ∃ proof : Reading host pointErase refl, readMember roots codes members refl = some proof ∧
      RawTerm.elaborate host withPoint refl = some proof.lexical := by
  obtain ⟨selected, accepted⟩ := actual_lift
  have computed := evaluate_reflexive roots codes members code_read point_read accepted
  refine ⟨reflexive code selected, ?_, (reflexive code selected).checked⟩
  unfold readMember refl
  rw [computed]
  rfl

theorem compound_identity_read :
    ∃ code : CheckedCode host pointErase nested, readCode roots codes members nested = some code := by
  obtain ⟨selected, accepted⟩ := actual_lift
  let identity := memberIdentityChecked code selected selected
  let reflexivity := reflexive code selected
  have identityRead : readCode roots codes members firstIdentity = some identity := by
    have computed := evaluate_identity roots codes members code_read point_read point_read accepted accepted
    unfold readCode firstIdentity
    rw [computed]
    rfl
  have reflRead : readMember roots codes members refl = some reflexivity := by
    have computed := evaluate_reflexive roots codes members code_read point_read accepted
    unfold readMember refl
    rw [computed]
    rfl
  let overIdentity : Source reflexivity identity.code (Map.identityMap withPoint.total) := ⟨rfl⟩
  have same : Matches (reading := reflexivity) (identityDomain identity)
      (memberInPrefix pointErase identity.code overIdentity.member) := by
    change PredicateAt.ofWitness identity.witness ((memberInPrefix pointErase identity.code overIdentity.member).thenMap
      (identityDomain identity).parameters) = reflexivity.predicateAt
    have projects : (memberInPrefix pointErase identity.code overIdentity.member).thenMap
        (identityDomain identity).parameters = Map.identityMap _ := Map.equal_of_apply_eq fun point =>
      SignatureKaposiKovacsDisplayedSmallIdentity.memberInPrefix_parameter pointErase identity.code overIdentity.member point
    rw [projects]
    exact (reflexive_predicate code selected).symm
  obtain ⟨proof, lifted⟩ := Option.isSome_iff_exists.mp (tryLiftAt_accepts overIdentity same)
  have computed := evaluate_identity roots codes members identityRead reflRead reflRead lifted lifted
  refine ⟨memberIdentityChecked identity proof proof, ?_⟩
  unfold readCode nested
  rw [computed]
  rfl

/-- The generated code is accepted as the next decoded declaration by
the actual progressive native compiler. -/
theorem advances_nested_identity :
    (state.advanceRecursive noOtherCodes (.decode nested)).isSome := by
  obtain ⟨result, found⟩ := compound_identity_read
  exact state.advanceRecursive_identity_decoded noOtherCodes
    (source := firstIdentity) (first := refl) (next := refl) (code := result) (state.accepted.codeExpression_ofBase found)

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedRecursiveAtoms.Example
