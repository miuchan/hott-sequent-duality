import CubicalSignatureKaposiKovacsDisplayedProgressiveRecursive
import CubicalPresheafNatElimination

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedRecursiveArgument.Example

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (Scope Host RawType RawTerm)
open SignatureKaposiKovacsBinding (Fields)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsDisplayedUniverse (universeDisplay)
open SignatureKaposiKovacsDisplayedTelescope (DisplayedFields fieldErase fieldPrefix field_commutes baseProjection)
open SignatureKaposiKovacsDisplayedLocalCodes (Locals CheckedCode ScopeWeakening)
open SignatureKaposiKovacsDisplayedLocalCompiler
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe fieldValue)
open SignatureKaposiKovacsDisplayedMixedSpine (Shape Plan rootCursor generated)
open SignatureKaposiKovacsDisplayedExternal (sourceDomain arguments retain)
open SignatureKaposiKovacsDisplayedNestedDerivedApplication (Input original_argument_at)
open SignatureKaposiKovacsDisplayedOlderPositive (PredicateAt)
open SignatureKaposiKovacsDisplayedMixedArgument (Domain)
open SignatureKaposiKovacsDisplayedSmallIdentity (memberInPrefix memberInPrefix_parameter memberIdentityChecked)
open SignatureKaposiKovacsDisplayedRecursiveAtoms (Readback evaluateWith)
open SignatureKaposiKovacsDisplayedCompilationTrace (FieldSuffix Trace History State)
open SignatureKaposiKovacsDisplayedMixedSpine.Shape (externalNext positiveArgument)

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

def host : Host.{0} where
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

abbrev initial : Scope.{0} := Scope.empty base
abbrev start : Map base initial.total := Map.identityMap base
private abbrev withSort := initial.bind TypeForm.universeType

private def sort : Step (host := host) (TypeForm.universeType (Γ := initial.total)) start :=
  ⟨universeDisplay initial start, (Locals.empty (host := host) (over := start)).bindUniverse⟩

private abbrev opened := fieldErase sort.family
private def domain : CheckedCode host opened (.variable 0) := CheckedCode.ofUniverse start

private abbrev fType := TypeForm.inductiveProduct domain.code .universeType
private abbrev fWritten : RawType := .positiveProduct (.variable 0) .typeUniverse
private def fShape : Shape host withSort fWritten fType := .positive domain.checked (.done _)
private def fPlan : Plan fShape (fieldValue fType opened) := .positive domain.witness (.done _)

private def fField : Step (host := host) fType opened :=
  let family := generated fPlan
  ⟨family, sort.locals.bind family none⟩

private theorem fPlanRead :
    Plan.read noOtherCodes noCodeIdentities fShape sort.locals (fieldValue fType opened) = some fPlan := rfl

private theorem fAccepted : compileField noOtherCodes noCodeIdentities sort.locals fShape.recipe = some fField :=
  rfl

private abbrev withF := withSort.bind fType
private abbrev fErase := fieldErase fField.family

private def sourceSort : CheckedCode host fErase (.variable 1) :=
  domain.weaken (ScopeWeakening.bind withSort fType) (fieldPrefix fField.family) (field_commutes fField.family)

private abbrev ext := natFamily withF.base
private abbrev gBodyScope := withF.underExternal ext
private def gBodyCode : Term gBodyScope.total russellUniverse.{0} :=
  Classical.choose ((ScopeWeakening.external withF ext).variable_code sourceSort.checked)
private theorem gBodyCodeRead : RawTerm.code host gBodyScope (.variable 1) = some gBodyCode :=
  (Classical.choose_spec ((ScopeWeakening.external withF ext).variable_code sourceSort.checked)).1

private abbrev gBody := TypeForm.decoded gBodyCode
private abbrev gType := TypeForm.externalProduct (sourceDomain withF ext) gBody
private abbrev gWritten : RawType := .externalProduct 6 (.decode (.variable 1))
private def gShape : SignatureKaposiKovacsDisplayedDecodedSpine.Shape host withF gWritten gType :=
  .external rfl (.done gBodyCodeRead)

private abbrev gValue := fieldValue gType fErase
private abbrev gBaseMap := gValue.prior.thenMap fErase
private abbrev retained := retain withF ext gBaseMap
private abbrev gPrefix := (arguments withF ext gBaseMap).family.projection.thenMap gValue.prior

private def gAtomic : CheckedCode host (scope := gBodyScope) retained.value (.variable 1) :=
  sourceSort.weaken (ScopeWeakening.external withF ext) gPrefix (Map.equal_of_apply_eq (fun point => (retained.over point).symm))

private def gPlan : SignatureKaposiKovacsDisplayedDecodedSpine.Plan gShape gValue :=
  .external (.done gAtomic.witness)

private def gField : Step (host := host) gType fErase :=
  let family := SignatureKaposiKovacsDisplayedDecodedSpine.generated gPlan
  ⟨family, fField.locals.bind family none⟩

private theorem gPlanRead :
    SignatureKaposiKovacsDisplayedDecodedSpine.Plan.read noOtherCodes noCodeIdentities gShape fField.locals gValue = some gPlan :=
  rfl

private theorem gAccepted : compileField noOtherCodes noCodeIdentities fField.locals gShape.recipe = some gField :=
  rfl

private abbrev withG := withF.bind gType
private abbrev gErase := fieldErase gField.family
private def gTail : Fields host withG [] := .empty _
private def gShown : DisplayedFields gTail gErase := .empty _
private def fTail : Fields host withF [gWritten] := .extend gType gShape.recipe.derives gTail
private def fShown : DisplayedFields fTail fErase := .extend gField.family gShown

private def fRoot := rootCursor fPlan fTail fShown
private def gRoot := SignatureKaposiKovacsDisplayedDecodedSpine.rootCursor gPlan gTail gShown

private def seven : Input (host := host) withG ((sourceDomain withF ext).reindex gRoot.change) 7 where
  external := natFamily withG.base
  term := ⟨Term.named ⟨fun point => ⟨point, (7 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩
  read := rfl
  compares := (nat_pull withG.parameters).trans
    (((congrArg (fun family => family.reindex gRoot.change) (nat_pull withF.parameters)).trans (nat_pull gRoot.change))).symm

private def result := gRoot.externalStep seven
private def reading := result.finish

private theorem same_native_code :
    host.identity.converts reading.ordinaryCode (fRoot.change.thenMap domain.code.name) := by
  have first : gBodyCode.name = (sourceDomain withF ext).family.projection.thenMap sourceSort.code.name :=
    (Classical.choose_spec ((ScopeWeakening.external withF ext).variable_code sourceSort.checked)).2
  have second : sourceSort.code.name = (baseProjection fType).thenMap domain.code.name :=
    (Classical.choose_spec ((ScopeWeakening.bind withSort fType).variable_code domain.checked)).2
  have actual : result.change.thenMap (sourceDomain withF ext).family.projection = gRoot.change :=
    Map.equal_of_apply_eq fun point => original_argument_at withG (sourceDomain withF ext) gRoot.change seven point
  exact (congrArg result.change.thenMap first).trans
    ((congrArg (fun name => name.thenMap sourceSort.code.name) actual).trans (congrArg gRoot.change.thenMap second))

private def converted : Source reading domain.code fRoot.change := ⟨same_native_code⟩
private abbrev domainAt := Domain.ofValue (positiveArgument (fieldValue fType opened)) domain.witness

private theorem same_predicate :
    Matches (reading := reading) domainAt (codePositiveSite fRoot converted) := by
  have sites := gRoot.external_step_prefix seven
  have selected : (reading.parameter.thenMap reading.domain.parameters).thenMap gPrefix = fieldPrefix gField.family := by
    exact congrArg (fun name => name.thenMap gValue.prior) sites
  let atSort := (fieldPrefix fField.family)
  change PredicateAt.ofWitness domain.witness ((codePositiveSite fRoot converted).thenMap domainAt.parameters) =
    PredicateAt.ofWitness domain.witness (((reading.parameter.thenMap reading.domain.parameters).thenMap gPrefix).thenMap atSort)
  rw [selected]
  rfl

private def passed := lift domainAt converted (codePositiveSite fRoot converted)
  (code_positive_site_read fRoot converted) same_predicate

private def complete := codePositiveStep fRoot converted passed

def source : RawTerm := .positiveApply (.variable 1) (.externalApply (.variable 0) 7)

theorem source_checks :
    RawTerm.code host withG source = some complete.finish.code :=
  complete.finish.checked

private def fReference : FieldSuffix (host := host) noOtherCodes noCodeIdentities withG
    fShown.total.context fShown.total.erase :=
  ⟨⟨withSort, _, opened, sort.locals, fWritten, fType, fShape.recipe.derives, fField,
    (fShape.recipe.ofDerives_replay fShape.recipe.derives ▸ fAccepted)⟩,
    _, fTail, fShown, rfl, rfl, HEq.rfl⟩

private def gReference : FieldSuffix (host := host) noOtherCodes noCodeIdentities withG
    gShown.total.context gShown.total.erase :=
  ⟨⟨withF, _, fErase, fField.locals, gWritten, gType, gShape.recipe.derives, gField,
    (gShape.recipe.ofDerives_replay gShape.recipe.derives ▸ gAccepted)⟩,
    _, gTail, gShown, rfl, rfl, HEq.rfl⟩

def roots : Roots host gErase
  | 0 => gReference.openRecursiveStage
  | 1 => fReference.openRecursiveStage
  | _ => none

def noMembers : Members host gErase := fun _ => none

def prefixFields : Fields host initial [.typeUniverse, fWritten, gWritten] :=
  .extend .universeType (.typeUniverse initial) (.extend fType fShape.recipe.derives fTail)

def prefixDisplay : Compiled prefixFields start :=
  ⟨.extend sort.family (.extend fField.family fShown), gField.locals⟩

def prefixTrace : Trace noOtherCodes noCodeIdentities (Locals.empty (host := host) (over := start)) prefixDisplay :=
  .extend sort ((Recipe.universeType (host := host) initial).ofDerives_replay (.typeUniverse initial) ▸ rfl)
    (.extend fField (fShape.recipe.ofDerives_replay fShape.recipe.derives ▸ fAccepted)
      (.extend gField (gShape.recipe.ofDerives_replay gShape.recipe.derives ▸ gAccepted) (.empty gField.locals)))

theorem root_zero :
    HEq (prefixTrace.locate ⟨2, by decide⟩).openRecursiveStage (roots 0) :=
  HEq.rfl

theorem root_one :
    HEq (prefixTrace.locate ⟨1, by decide⟩).openRecursiveStage (roots 1) :=
  HEq.rfl

def resultCode : CheckedCode host prefixDisplay.display.total.erase source :=
  complete.finish

theorem parsed_compound : parse source = some (1, [.positive (.externalApply (.variable 0) 7)]) := rfl

private theorem fOpened : roots 1 = some (.code (CodeStage.ofCursor fRoot)) := by
  change fReference.openRecursiveStage = _
  unfold FieldSuffix.openRecursiveStage FieldSuffix.openCodeStage
  dsimp only [fReference]
  simp only [Recipe.ofDerives_replay fShape.recipe, Shape.of_recipe, Option.bind_some]
  rfl

private theorem gOpened : roots 0 = some (.decoded (MemberStage.ofCursor gRoot)) := by
  change gReference.openRecursiveStage = _
  unfold FieldSuffix.openRecursiveStage FieldSuffix.openCodeStage FieldSuffix.openMemberStage FieldSuffix.withDecodedSpine
  dsimp only [gReference]
  simp only [Recipe.ofDerives_replay gShape.recipe, SignatureKaposiKovacsDisplayedDecodedSpine.Shape.of_recipe,
    Option.bind_some]
  rfl

private theorem externalRead :
    (MemberStage.ofCursor gRoot).external 7 = some (MemberStage.ofCursor result) := by
  change (Input.find withG host ((sourceDomain withF ext).reindex gRoot.change) 7).map
      (fun input => MemberStage.ofCursor (gRoot.externalStep input)) = _
  rw [Input.find_exact withG seven]
  rfl

private theorem positiveRead :
    (CodeStage.ofCursor fRoot).positive reading = some (CodeStage.ofCursor complete) :=
  CodeStage.positive_exact fRoot reading converted same_predicate

/-- The raw evaluator derives the argument `g 7` from its own accepted
field before applying `f`. The independent member reader is empty. -/
theorem compound_replay_from (otherRoots : Roots host gErase) (members : Members host gErase)
    (atG : otherRoots 0 = roots 0) (atF : otherRoots 1 = roots 1) :
    readCode otherRoots members source = some resultCode := by
  have fRead : evaluate otherRoots members (.variable 1) = some (.code (CodeStage.ofCursor fRoot)) := by
    rw [evaluate, atF, fOpened]
    rfl
  have gRead : evaluate otherRoots members (.variable 0) = some (.decoded (MemberStage.ofCursor gRoot)) := by
    rw [evaluate, atG, gOpened]
    rfl
  have observed : evaluate otherRoots members (.externalApply (.variable 0) 7) =
      some (.decoded (MemberStage.ofCursor result)) := by
    rw [evaluate, gRead]
    change (((MemberStage.ofCursor gRoot).external 7).map Stage.decoded).orElse _ = _
    rw [externalRead]
    rfl
  unfold readCode source
  rw [evaluate, fRead, observed]
  change (((CodeStage.ofCursor fRoot).positive reading).map Stage.code |>.orElse
    (fun _ => (members (.positiveApply (.variable 1) (.externalApply (.variable 0) 7))).map Stage.member)).bind Stage.finishCode = _
  rw [positiveRead]
  rfl

theorem recursive_compound_checks :
    readCode roots noMembers source = some resultCode :=
  compound_replay_from roots noMembers rfl rfl

private def prefixState : State (Locals.empty : Locals host start) :=
  ⟨_, prefixFields, prefixDisplay, History.ofTrace prefixTrace⟩

private abbrev atoms (term : RawTerm) :=
  SignatureKaposiKovacsDisplayedRecursiveAtoms.evaluate prefixState.accepted.roots
    prefixState.accepted.atomCodes prefixState.accepted.members term

private def endpoint : RawTerm := .externalApply (.variable 0) 7

private theorem atomEndpoint : atoms endpoint = some (.stage (.decoded (MemberStage.ofCursor result))) := by
  have chosen : atoms (.variable 0) = some (.stage (.decoded (MemberStage.ofCursor gRoot))) := by
    unfold atoms
    rw [SignatureKaposiKovacsDisplayedRecursiveAtoms.evaluate, evaluateWith]
    change (roots 0).map Readback.stage = _
    rw [gOpened]
    rfl
  unfold atoms SignatureKaposiKovacsDisplayedRecursiveAtoms.evaluate at chosen
  unfold atoms endpoint SignatureKaposiKovacsDisplayedRecursiveAtoms.evaluate
  rw (config := { transparency := .default }) [evaluateWith, chosen]
  simp only [Option.bind_eq_bind, Option.bind_some, Readback.asStage, Stage.external, Option.pure_def]
  rw (config := { transparency := .default }) [externalRead]
  rfl

/-- The declaration driver computes the inner decoded application
from the actual prefix and then uses it as the positive argument.
The resulting code supplies the next decoded declaration. -/
theorem progressive_compound_decodes :
    (prefixState.advanceRecursive noOtherCodes (.decode source)).isSome := by
  have fn : atoms (.variable 1) = some (.stage (.code (CodeStage.ofCursor fRoot))) := by
    unfold atoms
    rw [SignatureKaposiKovacsDisplayedRecursiveAtoms.evaluate, evaluateWith]
    change (roots 1).map Readback.stage = _
    rw [fOpened]
    rfl
  have endpoints := atomEndpoint
  unfold atoms at fn endpoints
  unfold endpoint at endpoints
  have computed : prefixState.accepted.codeExpression source = some resultCode := by
    apply prefixState.accepted.codeExpression_ofBase
    unfold SignatureKaposiKovacsDisplayedRecursiveAtoms.readCode SignatureKaposiKovacsDisplayedRecursiveAtoms.evaluate source
    unfold SignatureKaposiKovacsDisplayedRecursiveAtoms.evaluate at fn endpoints
    rw (config := { transparency := .default }) [evaluateWith, fn, endpoints]
    have point : (Readback.stage (.decoded (MemberStage.ofCursor result))).asMember = some reading := rfl
    simp only [Option.bind_eq_bind, Option.bind_some, Readback.asStage, Stage.positive, Option.pure_def]
    rw (config := { transparency := .default }) [point]
    change ((((CodeStage.ofCursor fRoot).positive reading).map Stage.code).bind
      (fun stage => some (Readback.stage stage)) |>.orElse _).bind Readback.asCode = _
    rw (config := { transparency := .default }) [positiveRead]
    rfl
  exact prefixState.advanceRecursive_decoded noOtherCodes (Or.inr ⟨_, _, rfl⟩) rfl computed

private def annotation : CheckedCode host gErase (.variable 2) :=
  sourceSort.weaken (ScopeWeakening.bind withF gType) (fieldPrefix gField.family) (field_commutes gField.family)

private def identityConversion : Source reading annotation.code (Map.identityMap withG.total) :=
  ⟨by
    have retained : annotation.code.name = (baseProjection gType).thenMap sourceSort.code.name :=
      (Classical.choose_spec ((ScopeWeakening.bind withF gType).variable_code sourceSort.checked)).2
    have original : sourceSort.code.name = (baseProjection fType).thenMap domain.code.name :=
      (Classical.choose_spec ((ScopeWeakening.bind withSort fType).variable_code domain.checked)).2
    exact same_native_code.trans ((congrArg (baseProjection gType).thenMap original).symm.trans retained.symm)⟩

private theorem actualEndpoint : SignatureKaposiKovacsDisplayedRecursiveAtoms.readMember prefixState.accepted.roots
    prefixState.accepted.atomCodes prefixState.accepted.members endpoint = some reading := by
  have found := atomEndpoint
  unfold atoms at found
  exact congrArg (fun outcome => outcome.bind Readback.asMember) found

private theorem endpoint_predicate : Matches (reading := reading) (identityDomain annotation)
    (memberInPrefix gErase annotation.code identityConversion.member) := by
  have site : (memberInPrefix gErase annotation.code identityConversion.member).thenMap
      (identityDomain annotation).parameters = Map.identityMap _ :=
    Map.equal_of_apply_eq fun point => memberInPrefix_parameter gErase annotation.code identityConversion.member point
  have base : (reading.parameter.thenMap reading.domain.parameters).thenMap gPrefix = fieldPrefix gField.family :=
    congrArg (fun name => name.thenMap gValue.prior) (gRoot.external_step_prefix seven)
  unfold Matches
  rw (config := { transparency := .default }) [site]
  change PredicateAt.ofWitness domain.witness ((fieldPrefix gField.family).thenMap (fieldPrefix fField.family)) =
    PredicateAt.ofWitness domain.witness (((reading.parameter.thenMap reading.domain.parameters).thenMap gPrefix).thenMap
      (fieldPrefix fField.family))
  rw (config := { transparency := .default }) [base]
  rfl

/-- The next native declaration decodes the identity of an actual
compound endpoint `g 7`. The code and displayed endpoint come from the
same accepted prefix and require no independent fallback. -/
theorem progressive_compound_identity_decodes :
    (prefixState.advanceRecursive noOtherCodes
      (.decode (.memberIdentity (.variable 2) endpoint endpoint))).isSome := by
  obtain ⟨shown, lifted⟩ := Option.isSome_iff_exists.mp (tryLiftAt_accepts identityConversion endpoint_predicate)
  have code : SignatureKaposiKovacsDisplayedRecursiveAtoms.readCode prefixState.accepted.roots
      prefixState.accepted.atomCodes prefixState.accepted.members (.variable 2) = some annotation := rfl
  have computed : prefixState.accepted.codeExpression (.memberIdentity (.variable 2) endpoint endpoint) =
      some (memberIdentityChecked annotation shown shown) := by
    apply prefixState.accepted.codeExpression_ofBase
    exact congrArg (fun outcome => outcome.bind Readback.asCode)
      (SignatureKaposiKovacsDisplayedRecursiveAtoms.evaluate_identity _ _ _ code actualEndpoint actualEndpoint lifted lifted)
  exact prefixState.advanceRecursive_identity_decoded noOtherCodes computed

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedRecursiveArgument.Example
