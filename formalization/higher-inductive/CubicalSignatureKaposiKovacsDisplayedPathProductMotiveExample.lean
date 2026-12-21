import CubicalSignatureKaposiKovacsDisplayedPathProductExample
import CubicalSignatureKaposiKovacsDisplayedProofMotiveDriver
import CubicalSignatureKaposiKovacsDisplayedIdentityProofChange

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedPathProductMotiveExample

open SignatureIdentityCompiler (Context MemberIdentity)
open SignatureKaposiKovacsSyntax (RawTerm Host Scope)
open SignatureKaposiKovacsBinding (Fields)
open SignatureKaposiKovacsDisplayedTelescope (DisplayedFields)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode CodeWitness)
open SignatureKaposiKovacsDisplayedLocalCompiler (noCodeIdentities)
open SignatureKaposiKovacsDisplayedMixedSpine (Plan Shape Cursor rootCursor)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureKaposiKovacsDisplayedRecursiveJ.Example (host previous erase domain state)
open SignatureKaposiKovacsDisplayedPathProduct
  (displayPlan plan_exact pathWitness read_path_endpoint_reads codeAtBinder coordinates oldRead newRead)
open SignatureKaposiKovacsDisplayedPathProduct.Example
  (extended extendedScope extendedErase extendedDomain extendedPoint extended_point_exists fieldType field head
   pathCode pathAtField native_path codeReader field_accepted checkedRecipe opened_conversion reflexive_conversion path_at_field)
open SignatureKaposiKovacsDisplayedCompilationTrace (FieldSuffix History)
open SignatureKaposiKovacsDisplayedSmallIdentity (LiftedMember memberIdentityChecked decodedProof codeInPrefix identity predicate relativeLine relativeEnds relativeProof selected_identity_family relative_proof_cube readRelativeMember)
open SignatureKaposiKovacsDisplayedOlderPositive (PredicateAt)
open SignatureKaposiKovacsDisplayedRecursiveArgument
  (CodeStage Stage Source Matches identityDomain tryLiftAt codePositiveSite code_positive_site_read codePositiveStep code_positive_step_argument code_positive_site_parameter code_positive_argument_native code_positive_argument_prior predicate_agreement lift liftByCode)
open SignatureKaposiKovacsDisplayedMixedArgument (Domain)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading)
open SignatureKaposiKovacsDisplayedProofMotive
  (opened displayedOpening eraseOpening parameter openingForget opening_square endpointReading openStage openedRoots
   openedMembers proofReading proofCode proofIdentity nativeProof proof_reading_whole openedCodes readOpened firstApplication motiveSource
   displayedProof displayed_proof_reads eraseValue selectedProofLine proof_selected_line)
open SignatureKaposiKovacsDisplayedProofMotiveNative (EndpointReflexivity openedBranch)
open SignatureKaposiKovacsDisplayedDerivedJ (binder pointPredicate)
open SignatureKaposiKovacsDisplayedCodeScopes (Environment)
open SignatureKaposiKovacsDisplayedRecursiveAtoms
  (Codes readCode evaluate evaluateWith Readback noMemberBetas)
open SignatureKaposiKovacsDisplayedProductRecursion (ValueOver)
open SignatureKaposiKovacsDisplayedPositive (ContextualData PositiveData)
open SignatureKaposiKovacsDisplayedExternal (liftMap)
open SignatureSurface (Term MemberAt)
open SignatureKaposiKovacsDisplayedRules (overLine memberProof)

noncomputable section

abbrev plan := displayPlan domain pathCode pathAtField native_path
private def emptyTail : Fields host extendedScope [] := .empty _
private def emptyDisplay : DisplayedFields emptyTail extendedErase := .empty _

def originalCursor := rootCursor plan emptyTail emptyDisplay

private def reference : FieldSuffix (host := host) codeReader noCodeIdentities extendedScope
    emptyDisplay.total.context emptyDisplay.total.erase :=
  ⟨⟨previous, _, erase, state.compiled.locals, _, fieldType, checkedRecipe.recipe.derives, field, field_accepted⟩,
    _, emptyTail, emptyDisplay, rfl, rfl, HEq.rfl⟩

theorem function_selected : extended.accepted.roots 0 = some (.code (CodeStage.ofCursor originalCursor)) := by
  unfold History.roots
  have inRange : 0 < extended.written.length := by decide
  rw (config := { transparency := .default }) [dite_eq_left inRange]
  change reference.openRecursiveStage = _
  unfold FieldSuffix.openRecursiveStage FieldSuffix.openCodeStage
  dsimp only [reference]
  simp only [Recipe.ofDerives_replay checkedRecipe.recipe, Shape.of_recipe, Option.bind_some]
  have read := plan_exact domain pathCode pathAtField state.compiled.locals rfl native_path
  split
  · rename_i noneRead
    cases read.symm.trans noneRead
  · rename_i found success
    have exactPlan := Option.some.inj (success.symm.trans read)
    subst found
    rfl

variable (point : LiftedMember extendedErase extendedDomain.code extendedDomain.witness host (.variable 1))

def openedCursor : Cursor plan (current := opened extendedDomain point) (eraseOpening extendedDomain point) (.variable 2) where
  change := (openingForget extendedDomain point).thenMap originalCursor.change
  term := SignatureLargeApplication.weakenTerm (openingForget extendedDomain point) originalCursor.term
  atChange := fun entry => originalCursor.atChange ((openingForget extendedDomain point).apply entry)
  sourceRead := SignatureKaposiKovacsDisplayedProofMotiveNative.opened_family_reads extendedDomain point head
  displayed := (parameter extendedDomain point).thenMap originalCursor.displayed
  reads := (congrArg (parameter extendedDomain point).thenMap originalCursor.reads).trans
    (congrArg (fun name => name.thenMap originalCursor.term.name) (opening_square extendedDomain point))

theorem function_opened :
    openedRoots extendedDomain point extended.accepted.roots 2 =
      some (.code (CodeStage.ofCursor (openedCursor point))) := by
  change (extended.accepted.roots 0).map (openStage extendedDomain point) = _
  rw [function_selected]
  rfl

def endpointSource : Source (endpointReading extendedDomain point) domain.code (openedCursor point).change :=
  ⟨congrArg (openingForget extendedDomain point).thenMap head.argumentName.symm⟩

abbrev outerValue := SignatureKaposiKovacsDisplayedPathProduct.value domain pathCode
abbrev firstDomain := Domain.ofValue (Shape.positiveArgument outerValue) domain.witness

theorem actual_endpoint_parameter :
    (endpointReading extendedDomain point).parameter.thenMap (identityDomain extendedDomain).parameters =
      parameter extendedDomain point :=
  Map.equal_of_apply_eq fun entry => entry.endpoint_at

theorem endpoint_predicate :
    Matches (reading := endpointReading extendedDomain point) firstDomain (codePositiveSite (openedCursor point) (endpointSource point)) := by
  have routed := actual_endpoint_parameter point
  change PredicateAt.ofWitness domain.witness ((parameter extendedDomain point).thenMap
    (SignatureKaposiKovacsDisplayedTelescope.fieldPrefix field.family)) =
      PredicateAt.ofWitness extendedDomain.witness
        ((endpointReading extendedDomain point).parameter.thenMap (identityDomain extendedDomain).parameters)
  rw [routed]
  rfl

def firstLift := lift firstDomain (endpointSource point) (codePositiveSite (openedCursor point) (endpointSource point))
  (code_positive_site_read (openedCursor point) (endpointSource point)) (endpoint_predicate point)

def firstCursor := codePositiveStep (openedCursor point) (endpointSource point) (firstLift point)

theorem first_read :
    (CodeStage.ofCursor (openedCursor point)).positive (endpointReading extendedDomain point) =
      some (CodeStage.ofCursor (firstCursor point)) :=
  CodeStage.positive_exact (openedCursor point) (endpointReading extendedDomain point)
    (endpointSource point) (endpoint_predicate point)

/-- The cursor is the same native dependent branch as the one obtained
from the actual head under the motive's endpoint and proof binders. -/
theorem first_cut_parameters :
    (firstCursor point).change = (openedBranch extendedDomain point head
      (show EndpointReflexivity extendedDomain point from rfl)).parameters :=
  rfl

/-- The second argument is the actual opened path slot. The native
conversion is computed from the recovered dependent identity code. -/
def proofSource : Source (proofReading extendedDomain point) pathCode (firstCursor point).change :=
  ⟨opened_conversion point⟩

abbrev innerValue := Shape.positiveNext outerValue domain.witness
abbrev proofDomain := Domain.ofValue (Shape.positiveArgument innerValue)
  (pathWitness domain pathCode pathAtField native_path)

/-- The only remaining comparison is between the two actual
instantiated displayed Russell codes at the accepted proof. -/
def StrictProofMatch : Prop :=
  (codePositiveSite (firstCursor point) (proofSource point)).thenMap proofDomain.codeAt =
    (proofReading extendedDomain point).displayedCode

set_option backward.isDefEq.respectTransparency false in
theorem second_read (same : StrictProofMatch point) :
    ∃ stage, (CodeStage.ofCursor (firstCursor point)).positive (proofReading extendedDomain point) =
      some stage ∧ stage.finish.isSome := by
  have replay := CodeStage.positive_byCode_exact (firstCursor point) (proofReading extendedDomain point)
    (proofSource point) same
  exact ⟨_, replay, rfl⟩

theorem first_displayed_parameter :
    (firstCursor point).displayed.thenMap
      (((Plan.positiveData (pathWitness domain pathCode pathAtField native_path)
        (.done (Shape.positiveNext innerValue (pathWitness domain pathCode pathAtField native_path)))).displayed.family.projection).thenMap innerValue.prior) = (firstLift point).name :=
  code_positive_step_argument (openedCursor point) (endpointSource point) (firstLift point)

abbrev oldParameters := coordinates domain pathCode
abbrev oldScope := previous.decoded domain.code
abbrev oldErase := SignatureKaposiKovacsDisplayedPathProduct.entered domain pathCode
abbrev binderCode := codeAtBinder domain oldParameters

private theorem opened_endpoint_reads :
    ∃ (older : LiftedMember oldErase binderCode.code binderCode.witness host (.variable 1))
      (newer : LiftedMember oldErase binderCode.code binderCode.witness host (.variable 0)),
      tryLiftAt binderCode (oldRead domain SignatureKaposiKovacsDisplayedRecursiveJ.Example.observedPoint oldParameters) = some older ∧
      tryLiftAt binderCode (newRead (host := host) domain oldParameters) = some newer ∧
      pathAtField = memberIdentityChecked binderCode older newer :=
  read_path_endpoint_reads domain SignatureKaposiKovacsDisplayedRecursiveJ.Example.observedPoint oldParameters path_at_field

def olderLift := Classical.choose opened_endpoint_reads
def newerLift := Classical.choose (Classical.choose_spec opened_endpoint_reads)

theorem olderLift_selected :
    tryLiftAt binderCode (oldRead domain SignatureKaposiKovacsDisplayedRecursiveJ.Example.observedPoint oldParameters) =
      some olderLift :=
  (Classical.choose_spec (Classical.choose_spec opened_endpoint_reads)).1

theorem newerLift_selected :
    tryLiftAt binderCode (newRead (host := host) domain oldParameters) = some newerLift :=
  (Classical.choose_spec (Classical.choose_spec opened_endpoint_reads)).2.1

def identityRead := memberIdentityChecked binderCode olderLift newerLift

theorem old_identity_checked : pathAtField = identityRead :=
  (Classical.choose_spec (Classical.choose_spec opened_endpoint_reads)).2.2

theorem old_identity_code : pathCode.name = identityRead.code.name :=
  congrArg Term.name ((Option.some.inj (native_path.symm.trans identityRead.checked)))

private def retag {X : Context.{0}} {first next : Map X russellUniverse.{0}} (same : first = next) :
    Map (Russell.decodeFibrant first).family.total (Russell.decodeFibrant next).family.total :=
  same ▸ Map.identityMap _

private theorem retag_projection {X : Context.{0}} {first next : Map X russellUniverse.{0}}
    (same : first = next) :
    (retag same).thenMap (Russell.decodeFibrant next).family.projection =
      (Russell.decodeFibrant first).family.projection := by
  cases same
  rfl

private theorem retag_reads {X : Context.{0}} {first next : Map X russellUniverse.{0}}
    (same : first = next) :
    (retag same).thenMap (Russell.decoded.reindexFamilyMap next).value =
      (Russell.decoded.reindexFamilyMap first).value := by
  cases same
  rfl

abbrev selection := codePositiveSite (firstCursor point) (proofSource point)

theorem selected_earlier : (selection point).thenMap proofDomain.parameters = (firstLift point).name :=
  (code_positive_site_parameter (firstCursor point) (proofSource point)).trans (first_displayed_parameter point)

private theorem selected_argument :
    (firstLift point).name.thenMap oldErase = (eraseOpening extendedDomain point).thenMap (firstCursor point).change :=
  code_positive_argument_native (openedCursor point) (endpointSource point) (firstLift point)

def nativeProofAtField :
    Map (displayedOpening extendedDomain point) (Russell.decodeFibrant identityRead.code.name).family.total :=
  ((eraseOpening extendedDomain point).thenMap (proofSource point).argument.name).thenMap (retag old_identity_code)

private theorem native_proof_projects :
    (nativeProofAtField point).thenMap (Russell.decodeFibrant identityRead.code.name).family.projection =
      (firstLift point).name.thenMap oldErase := by
  apply Map.equal_of_apply_eq
  intro d entry
  let origin := (eraseOpening extendedDomain point).apply entry
  have projection := congrArg (fun name => name.apply ((proofSource point).argument.name.apply origin))
    (retag_projection old_identity_code)
  exact projection.trans (((proofSource point).argument_over origin).trans
    (congrArg (fun name => name.apply entry) (selected_argument point)).symm)


private def cartesianDecoded {X Y Z : Context.{0}} (change : Map Y X) (code : Map X russellUniverse.{0})
    (parameter : Map Z Y) (member : Map Z (Russell.decodeFibrant code).family.total)
    (same : member.thenMap (Russell.decodeFibrant code).family.projection = parameter.thenMap change) :
    Map Z (Russell.decodeFibrant (change.thenMap code)).family.total :=
  liftMap (cartesian := SignatureLexical.decodedMap change code) (SignatureLexical.decodedLift change code)
    parameter member (fun point => congrArg (fun name => name.apply point) same)

private theorem cartesian_decoded_at {X Y Z : Context.{0}} (change : Map Y X) (code : Map X russellUniverse.{0})
    (parameter : Map Z Y) (member : Map Z (Russell.decodeFibrant code).family.total)
    (same : member.thenMap (Russell.decodeFibrant code).family.projection = parameter.thenMap change) :
    (cartesianDecoded change code parameter member same).thenMap
      (Russell.decodeFibrant (change.thenMap code)).family.projection = parameter :=
  Map.equal_of_apply_eq fun point => (SignatureLexical.decodedLift change code).lift_parameter
    (parameter.apply point) (member.apply point) (congrArg (fun name => name.apply point) same)

private theorem cartesian_decoded_reads {X Y Z : Context.{0}} (change : Map Y X) (code : Map X russellUniverse.{0})
    (parameter : Map Z Y) (member : Map Z (Russell.decodeFibrant code).family.total)
    (same : member.thenMap (Russell.decodeFibrant code).family.projection = parameter.thenMap change) :
    (cartesianDecoded change code parameter member same).thenMap (SignatureLexical.decodedMap change code).value = member :=
  Map.equal_of_apply_eq fun point => (SignatureLexical.decodedLift change code).lift_value
    (parameter.apply point) (member.apply point) (congrArg (fun name => name.apply point) same)

abbrev selectedNativeCode := identityRead.code.name

abbrev nativeProofInOldDisplay := Russell.decodeFibrant (oldErase.thenMap selectedNativeCode)

abbrev nativeProofMap := SignatureLexical.decodedMap oldErase selectedNativeCode

def proofAtField : Map (displayedOpening extendedDomain point) nativeProofInOldDisplay.family.total :=
  cartesianDecoded oldErase selectedNativeCode (firstLift point).name (nativeProofAtField point) (native_proof_projects point)

theorem proof_at_field_parameter :
    (proofAtField point).thenMap nativeProofInOldDisplay.family.projection = (firstLift point).name :=
  cartesian_decoded_at oldErase selectedNativeCode (firstLift point).name (nativeProofAtField point) (native_proof_projects point)

theorem proof_at_field_native :
    (proofAtField point).thenMap nativeProofMap.value = nativeProofAtField point :=
  cartesian_decoded_reads oldErase selectedNativeCode (firstLift point).name (nativeProofAtField point) (native_proof_projects point)

def leftLine :=
  (overLine (relativeLine binderCode olderLift newerLift) (predicate binderCode) (relativeEnds binderCode olderLift newerLift)).precompose
    ((proofAtField point).thenMap (relativeProof binderCode olderLift newerLift))

abbrev fieldIdentity := identity binderCode olderLift newerLift

theorem field_identity :
    fieldIdentity = SignatureKaposiKovacsDisplayedPathProduct.Example.nativeIdentity := by
  let old := SignatureKaposiKovacsDisplayedPathProduct.Example.nativeOlder
  let new := SignatureKaposiKovacsDisplayedPathProduct.Example.nativeNewer
  have earlier : olderLift.member = old.member := Option.some.inj (olderLift.reads.symm.trans old.reads)
  have later : newerLift.member = new.member := Option.some.inj (newerLift.reads.symm.trans new.reads)
  exact (congrArg (fun member => SignatureSurface.Binding.memberMeaning member newerLift.member) earlier).trans
    (congrArg (SignatureSurface.Binding.memberMeaning old.member) later)

private theorem decoded_reads_generic {X Y : Context.{0}} (change : Map Y X) (code : Map X russellUniverse.{0}) :
    (SignatureLexical.decodedMap change code).value.thenMap (Russell.decoded.reindexFamilyMap code).value =
      (Russell.decoded.reindexFamilyMap (change.thenMap code)).value := by
  apply Map.equal_of_apply_eq
  intro d value
  let family : Fibrant.{1,0} russellUniverse.{0} := ⟨Russell.decoded, Russell.decodedKan⟩
  have same : (Russell.decodeFibrant code).family.reindex change =
      (Russell.decodeFibrant (change.thenMap code)).family :=
    congrArg Fibrant.family (family.reindex_compose code change)
  exact Sigma.ext (congrArg code.apply ((SignatureLexical.decodedMap change code).over value))
    ((Russell.decodeFibrant code).family.realizedMap_value change same value)

private def selectedProof : Map (displayedOpening extendedDomain point) Russell.decoded.{0}.total := (proofAtField point).thenMap
  (Russell.decoded.reindexFamilyMap (oldErase.thenMap selectedNativeCode)).value

private def fromSource : Map (displayedOpening extendedDomain point) Russell.decoded.{0}.total :=
  ((eraseOpening extendedDomain point).thenMap (proofSource point).argument.name).thenMap
    (Russell.decoded.reindexFamilyMap pathCode.name).value

private theorem decoded_path_read {A B X : Context.{0}} (change : Map B A) (code : Map A russellUniverse.{0})
    (sourceRead : Map X (Russell.decodeFibrant (change.thenMap code)).family.total)
    (to : Map X (Russell.decodeFibrant code).family.total)
    (agrees : sourceRead.thenMap (SignatureLexical.decodedMap change code).value = to) :
    sourceRead.thenMap (Russell.decoded.reindexFamilyMap (change.thenMap code)).value =
      to.thenMap (Russell.decoded.reindexFamilyMap code).value :=
  (congrArg sourceRead.thenMap (decoded_reads_generic change code)).symm.trans
    (congrArg (fun name => name.thenMap (Russell.decoded.reindexFamilyMap code).value) agrees)

private theorem retag_from_source {A X : Context.{0}} {before after : Map A russellUniverse.{0}}
    (equal : before = after) (source : Map X (Russell.decodeFibrant before).family.total) :
    (source.thenMap (retag equal)).thenMap (Russell.decoded.reindexFamilyMap after).value =
      source.thenMap (Russell.decoded.reindexFamilyMap before).value :=
  congrArg source.thenMap (retag_reads equal)

set_option maxHeartbeats 500000 in
private theorem selected_proof_read :
    (selection point).thenMap proofDomain.universal = selectedProof point := by
  have earlier : (selection point).thenMap proofDomain.universal = fromSource point :=
    congrArg (fun name => name.thenMap (Russell.decoded.reindexFamilyMap pathCode.name).value)
      (code_positive_site_read (firstCursor point) (proofSource point))
  have selected : selectedProof point = (nativeProofAtField point).thenMap
      (Russell.decoded.reindexFamilyMap selectedNativeCode).value :=
    decoded_path_read oldErase selectedNativeCode (proofAtField point) (nativeProofAtField point) (proof_at_field_native point)
  have same : (nativeProofAtField point).thenMap (Russell.decoded.reindexFamilyMap selectedNativeCode).value = fromSource point :=
    retag_from_source old_identity_code ((eraseOpening extendedDomain point).thenMap (proofSource point).argument.name)
  exact earlier.trans ((selected.trans same).symm)

private theorem cast_observation {X Y : Context.{0}} {before after : Term Y russellUniverse.{0}}
    (erase : Map X Y) (same : before = after) (selected : CodeWitness (erase.thenMap before.name))
    {E : Context.{0}} (parameter : Map E X) :
    PredicateAt.ofWitness (cast (congrArg (fun term => CodeWitness (erase.thenMap term.name)) same) selected) parameter =
      PredicateAt.ofWitness selected parameter := by
  cases same
  rfl

private theorem selected_predicate :
    PredicateAt.ofWitness proofDomain.witness ((selection point).thenMap proofDomain.parameters) =
      PredicateAt.ofWitness identityRead.witness (firstLift point).name := by
  rw [selected_earlier]
  have observation := cast_observation oldErase
    (Option.some.inj (pathAtField.checked.symm.trans native_path)) pathAtField.witness (firstLift point).name
  have stored := congrArg (fun (entry : CheckedCode host oldErase (SignatureKaposiKovacsDisplayedPathProduct.pathSource 1 0)) =>
    PredicateAt.ofWitness entry.witness (firstLift point).name) old_identity_checked
  exact observation.trans stored

private theorem read_of_projection {X Y : Context.{0}} (code : Map Y russellUniverse.{0})
    (member : Map X (Russell.decodeFibrant code).family.total) (parameter : Map X Y)
    (fits : member.thenMap (Russell.decodeFibrant code).family.projection = parameter) :
    (member.thenMap (Russell.decoded.reindexFamilyMap code).value).thenMap Russell.decoded.projection =
      parameter.thenMap code :=
  congrArg (fun name => name.thenMap code) fits

private theorem selected_proof_fits :
    (selectedProof point).thenMap Russell.decoded.projection =
      (firstLift point).name.thenMap (oldErase.thenMap selectedNativeCode) :=
  read_of_projection (oldErase.thenMap selectedNativeCode) (proofAtField point) (firstLift point).name
    (proof_at_field_parameter point)

theorem selected_code :
    (selection point).thenMap proofDomain.codeAt =
      identityRead.witness.apply (firstLift point).name (selectedProof point) (selected_proof_fits point) :=
  (proofDomain.witness.apply_substitute (selection point) proofDomain.parameters proofDomain.universal
    proofDomain.universal_over).symm.trans
    (predicate_agreement proofDomain.witness identityRead.witness ((selection point).thenMap proofDomain.parameters)
      (firstLift point).name ((selection point).thenMap proofDomain.universal) (selectedProof point)
      (selected_predicate point) (selected_proof_read point)
      (congrArg (selection point).thenMap proofDomain.universal_over) (selected_proof_fits point))

theorem selected_path_family :
    Russell.decodeFibrant ((selection point).thenMap proofDomain.codeAt) =
      SmallDisplayedPaths.fibrant (predicate binderCode) (leftLine point) :=
  (congrArg Russell.decodeFibrant (selected_code point)).trans
    (selected_identity_family binderCode olderLift newerLift (firstLift point).name (proofAtField point) (proof_at_field_parameter point))

theorem left_parameter :
    (firstLift point).name.thenMap (SignatureKaposiKovacsDisplayedPathProduct.prior oldParameters domain.witness) =
      (parameter extendedDomain point).thenMap (SignatureKaposiKovacsDisplayedTelescope.fieldPrefix field.family) :=
  code_positive_argument_prior (openedCursor point) (endpointSource point) (firstLift point)

abbrev nativeCutMap := (firstCursor point).change
abbrev newNativeIdentity := fieldIdentity.substitute (nativeCutMap point)

theorem native_identity_opened : newNativeIdentity point = proofIdentity extendedDomain point := by
  unfold newNativeIdentity
  rw [field_identity]
  exact SignatureKaposiKovacsDisplayedPathProduct.Example.opened_identity point

private abbrev universal {X : Context.{0}} (code : Map X russellUniverse.{0}) :=
  (Russell.decoded.reindexFamilyMap code).value

private theorem projected_universal {Γ Δ : Context.{0}} (identity : MemberIdentity Γ) (change : Map Δ Γ) :
    (identity.proofValueProjection change).value.thenMap (universal identity.code) =
      universal (identity.substitute change).code := by
  apply Map.equal_of_apply_eq
  intro d entry
  let map := identity.proofValueProjection change
  have chosen := (Russell.decodeFibrant identity.code).family.realizedMap_value change
    (congrArg Fibrant.family (identity.decoded_proof_substitute change)) entry
  exact Sigma.ext ((congrArg identity.code.apply (map.over entry)).trans
    (congrArg (fun name => name.apply entry.1) (identity.substitute_code change).symm)) chosen

section
variable {host : Host.{0}} {scope : Scope.{0}} {P : Context.{0}} {over : Map P scope.total}
  {domainSource pointSource : RawTerm} (annotation : CheckedCode host over domainSource)
  (selected : LiftedMember over annotation.code annotation.witness host pointSource)

private abbrev openedProofRead : Map (displayedOpening annotation selected)
    (Russell.decodeFibrant (proofIdentity annotation selected).code).family.total :=
  (eraseOpening annotation selected).thenMap (proofReading annotation selected).term.name
end

private def openedNativeName : Map (opened extendedDomain point).total russellUniverse.{0} :=
  (proofIdentity extendedDomain point).code

private theorem opened_name_match : openedNativeName point = (newNativeIdentity point).code :=
  congrArg MemberIdentity.code (native_identity_opened point).symm

private def directProof : Map (displayedOpening extendedDomain point) (Russell.decodeFibrant (openedNativeName point)).family.total :=
  openedProofRead extendedDomain point

def nativeSelected : Map (displayedOpening extendedDomain point) (Russell.decodeFibrant (newNativeIdentity point).code).family.total :=
  (openedProofRead extendedDomain point).thenMap (retag (opened_name_match point))

private theorem composition_eq {W X Y Z : Context.{0}} (before : Map W X) {left right : Map X Y} (after : Map Y Z)
    (equal : left = right) : before.thenMap (left.thenMap after) = before.thenMap (right.thenMap after) :=
  congrArg (fun name => before.thenMap (name.thenMap after)) equal

theorem proof_reading_universal :
    (proofReading extendedDomain point).universal = (directProof point).thenMap (universal (openedNativeName point)) :=
  (proofReading extendedDomain point).universal_reads

theorem native_selection_universal :
    (nativeSelected point).thenMap (universal (newNativeIdentity point).code) =
      (proofReading extendedDomain point).universal :=
  (retag_from_source (opened_name_match point) (directProof point)).trans (proof_reading_universal point).symm

private theorem retag_preserves_projection {A X : Context.{0}} {before after : Map A russellUniverse.{0}}
    (equal : before = after) (source : Map X (Russell.decodeFibrant before).family.total) :
    (source.thenMap (retag equal)).thenMap (Russell.decodeFibrant after).family.projection =
      source.thenMap (Russell.decodeFibrant before).family.projection :=
  congrArg source.thenMap (retag_projection equal)

private theorem projected_term {H : Host.{0}} {ctx : Scope.{0}} {X : Context.{0}} {erase : Map X ctx.total}
    {raw : RawTerm} (reading : Reading H erase raw) :
    (erase.thenMap reading.term.name).thenMap (Russell.decodeFibrant reading.code.name).family.projection =
      erase.thenMap reading.change :=
  Map.equal_of_apply_eq fun entry => reading.atChange (erase.apply entry)

theorem native_selection_projection :
    (nativeSelected point).thenMap (Russell.decodeFibrant (newNativeIdentity point).code).family.projection =
      eraseOpening extendedDomain point := by
  have reads : (directProof point).thenMap (Russell.decodeFibrant (openedNativeName point)).family.projection =
      eraseOpening extendedDomain point := projected_term (proofReading extendedDomain point)
  exact (retag_preserves_projection (opened_name_match point) (directProof point)).trans reads

theorem earlier_selection_universal :
    (nativeProofAtField point).thenMap (universal fieldIdentity.code) = (proofReading extendedDomain point).universal := by
  let selected := (eraseOpening extendedDomain point).thenMap (proofSource point).argument.name
  have casted : (nativeProofAtField point).thenMap (universal fieldIdentity.code) = selected.thenMap (universal pathCode.name) :=
    retag_from_source old_identity_code selected
  exact casted.trans ((proofSource point).universal_read)

theorem proof_selection_projects :
    nativeProofAtField point =
      (nativeSelected point).thenMap (fieldIdentity.proofValueProjection (nativeCutMap point)).value := by
  apply Map.equal_of_apply_eq
  intro d entry
  apply (Russell.decoded.reindexLift fieldIdentity.code).ext
  · have earlier := congrArg (fun name => name.apply entry) (native_proof_projects point)
    have site := congrArg (fun name => name.apply entry) (selected_argument point)
    have later := (fieldIdentity.proofValueProjection (nativeCutMap point)).over ((nativeSelected point).apply entry)
    have parameter := congrArg (fun name => name.apply entry) (native_selection_projection point)
    exact earlier.trans (site.trans (later.trans (congrArg (nativeCutMap point).apply parameter)).symm)
  · have earlier := congrArg (fun name => name.apply entry) (earlier_selection_universal point)
    have later := (congrArg (nativeSelected point).thenMap (projected_universal fieldIdentity (nativeCutMap point))).trans
      (native_selection_universal point)
    exact earlier.trans (congrArg (fun name => name.apply entry) later).symm

section
variable {host : Host.{0}} {scope : Scope.{0}} {P : Context.{0}} {over : Map P scope.total}
  {domainSource pointSource : RawTerm} (domain : CheckedCode host over domainSource)
  (point : LiftedMember over domain.code domain.witness host pointSource)

private theorem opened_proof_term : (proofReading domain point).term.name = (nativeProof domain point).term.name := by
  let code := (proofIdentity domain point).code
  let original := (nativeProof domain point).term.name
  have mapId : (SignatureLexical.decodedMap (Map.identityMap _) code).value =
      Map.identityMap (Russell.decodeFibrant code).family.total := by
    apply Map.equal_of_apply_eq
    intro d value
    let family := (Russell.decodeFibrant code).family
    let map := SignatureLexical.decodedMap (Map.identityMap _) code
    exact Sigma.ext (map.over value) (family.realizedMap_value (Map.identityMap _) family.reindex_identity value)
  exact congrArg original.thenMap mapId

private theorem reproject_proof {X : Context.{0}} (identity : MemberIdentity X) (proof : MemberAt identity.code)
    {d : Nat} (entry : X.At d) :
    (identity.proofDecode.apply (proof.term.name.apply entry)).2.value = ((memberProof identity proof).apply entry).2.value :=
  congrArg (fun name => (name.apply entry).2.value) (identity.proof_decode_eq_member proof)

private theorem projection_of_right_line {d : Nat} (entry : (displayedOpening domain point).At d) :
    (readRelativeMember over domain.code).apply ((selectedProofLine domain point).line entry) =
      (universal domain.code.name).apply ((eraseValue domain point).apply ((displayedProof domain point).apply entry).2.value) :=
  congrArg (readRelativeMember over domain.code).apply (proof_selected_line domain point entry)

theorem right_native_cube {d : Nat} (entry : (displayedOpening domain point).At d) :
    (readRelativeMember over domain.code).apply ((selectedProofLine domain point).line entry) =
      (universal (proofIdentity domain point).type).apply
        (((proofIdentity domain point).proofDecode.apply
          ((openedProofRead domain point).apply entry)).2.value) := by
  let id := proofIdentity domain point
  let native := nativeProof domain point
  let erasure := eraseOpening domain point
  let witness := ((memberProof id native).apply (erasure.apply entry)).2.value
  have displayed := congrArg (universal domain.code.name).apply (displayed_proof_reads domain point entry)
  have inUniverse := congrArg (fun name => name.apply witness) (decoded_reads_generic (openingForget domain point) domain.code.name)
  have reproject := congrArg (universal id.type).apply (reproject_proof id native (erasure.apply entry))
  have actual := congrArg (fun name => (universal id.type).apply ((id.proofDecode.apply (name.apply (erasure.apply entry))).2.value))
    (opened_proof_term domain point)
  exact (projection_of_right_line domain point entry).trans (displayed.trans (inUniverse.trans (reproject.symm.trans actual.symm)))
end

private theorem universe_proof_projection {X Y : Context.{0}} (identity : MemberIdentity X) (change : Map Y X)
    {d : Nat} (value : (Russell.decodeFibrant (identity.substitute change).code).family.total.At d) :
    (universal identity.type).apply ((identity.proofDecode.apply ((identity.proofValueProjection change).value.apply value)).2.value) =
      (universal (identity.substitute change).type).apply (((identity.substitute change).proofDecode.apply value).2.value) :=
  (congrArg (universal identity.type).apply (identity.proof_projection_cube change value)).trans
    (congrArg (fun name => name.apply (((identity.substitute change).proofDecode.apply value).2.value))
      (decoded_reads_generic change identity.type))

private theorem selected_relative_universal {H : Host.{0}} {scope : Scope.{0}} {P : Context.{0}}
    {erase : Map P scope.total} {type low high : RawTerm} (annotation : CheckedCode H erase type)
    (lower : LiftedMember erase annotation.code annotation.witness H low)
    (upper : LiftedMember erase annotation.code annotation.witness H high)
    {d : Nat} (proof : (decodedProof annotation lower upper).family.total.At d) :
    (readRelativeMember erase annotation.code).apply ((relativeProof annotation lower upper).apply proof).2.value =
      (universal (identity annotation lower upper).type).apply
        ((((identity annotation lower upper).proofDecode.apply
          ((SignatureLexical.decodedMap erase (identity annotation lower upper).code).value.apply proof))).2.value) :=
  congrArg (universal (identity annotation lower upper).type).apply (relative_proof_cube annotation lower upper proof)

private theorem native_proof_universal_eq {X : Context.{0}} (identity : MemberIdentity X) {d : Nat}
    {first second : (Russell.decodeFibrant identity.code).family.total.At d} (same : first = second) :
    (universal identity.type).apply ((identity.proofDecode.apply first).2.value) =
      (universal identity.type).apply ((identity.proofDecode.apply second).2.value) :=
  congrArg (fun value => (universal identity.type).apply ((identity.proofDecode.apply value).2.value)) same

private theorem selected_relative_substitute {H : Host.{0}} {scope : Scope.{0}} {P X : Context.{0}}
    {erase : Map P scope.total} {type low high : RawTerm} (annotation : CheckedCode H erase type)
    (lower : LiftedMember erase annotation.code annotation.witness H low)
    (upper : LiftedMember erase annotation.code annotation.witness H high) (change : Map X scope.total)
    {d : Nat} (read : (decodedProof annotation lower upper).family.total.At d)
    (supplied : (Russell.decodeFibrant ((identity annotation lower upper).substitute change).code).family.total.At d)
    (projects : (SignatureLexical.decodedMap erase (identity annotation lower upper).code).value.apply read =
      ((identity annotation lower upper).proofValueProjection change).value.apply supplied) :
    (readRelativeMember erase annotation.code).apply ((relativeProof annotation lower upper).apply read).2.value =
      (universal ((identity annotation lower upper).substitute change).type).apply
        ((((identity annotation lower upper).substitute change).proofDecode.apply supplied).2.value) :=
  (selected_relative_universal annotation lower upper read).trans
    ((native_proof_universal_eq (identity annotation lower upper) projects).trans
      (universe_proof_projection (identity annotation lower upper) change supplied))

private theorem selected_relative_line {H : Host.{0}} {scope : Scope.{0}} {P X E : Context.{0}}
    {erase : Map P scope.total} {type low high : RawTerm} (annotation : CheckedCode H erase type)
    (lower : LiftedMember erase annotation.code annotation.witness H low)
    (upper : LiftedMember erase annotation.code annotation.witness H high) (change : Map X scope.total)
    (read : Map E (decodedProof annotation lower upper).family.total)
    (supplied : Map E (Russell.decodeFibrant ((identity annotation lower upper).substitute change).code).family.total)
    (projects : read.thenMap (SignatureLexical.decodedMap erase (identity annotation lower upper).code).value =
      supplied.thenMap ((identity annotation lower upper).proofValueProjection change).value)
    {d : Nat} (entry : E.At d) :
    (readRelativeMember erase annotation.code).apply
      (((overLine (relativeLine annotation lower upper) (predicate annotation) (relativeEnds annotation lower upper)).precompose
        (read.thenMap (relativeProof annotation lower upper))).line entry) =
      (universal ((identity annotation lower upper).substitute change).type).apply
        ((((identity annotation lower upper).substitute change).proofDecode.apply (supplied.apply entry)).2.value) := by
  exact selected_relative_substitute annotation lower upper change (read.apply entry) (supplied.apply entry)
    (congrArg (fun map => map.apply entry) projects)
private theorem projection_of_selected_proof :
    (proofAtField point).thenMap nativeProofMap.value =
      (nativeSelected point).thenMap (fieldIdentity.proofValueProjection (nativeCutMap point)).value :=
  (proof_at_field_native point).trans (proof_selection_projects point)

section
attribute [local irreducible] proofAtField nativeSelected MemberIdentity.proofValueProjection

set_option backward.isDefEq.respectTransparency false in
/-- The entire old relative path as an actual selected proof cube. -/
theorem left_native_cube {d : Nat} (entry : (displayedOpening extendedDomain point).At d) :
    (readRelativeMember oldErase binderCode.code).apply ((leftLine point).line entry) =
      (universal (newNativeIdentity point).type).apply
        (((newNativeIdentity point).proofDecode.apply ((nativeSelected point).apply entry)).2.value) :=
  @selected_relative_line host oldScope _ _ _ oldErase _ _ _ binderCode olderLift newerLift (nativeCutMap point)
      (proofAtField point) (nativeSelected point) (projection_of_selected_proof point) d entry

end

private theorem retag_identity_cube {X E : Context.{0}} {old next : MemberIdentity X} (same : old = next)
    (source : Map E (Russell.decodeFibrant next.code).family.total) {d : Nat} (entry : E.At d) :
    (universal old.type).apply ((old.proofDecode.apply
      ((source.thenMap (retag (congrArg MemberIdentity.code same.symm))).apply entry)).2.value) =
      (universal next.type).apply ((next.proofDecode.apply (source.apply entry)).2.value) := by
  cases same
  rfl

section
attribute [local irreducible] MemberIdentity.proofDecode leftLine

private theorem opening_cube_retag {d : Nat} (entry : (displayedOpening extendedDomain point).At d) :
    (universal (newNativeIdentity point).type).apply
        (((newNativeIdentity point).proofDecode.apply ((nativeSelected point).apply entry)).2.value) =
    (universal (proofIdentity extendedDomain point).type).apply
      (((proofIdentity extendedDomain point).proofDecode.apply
        ((openedProofRead extendedDomain point).apply entry)).2.value) :=
  @retag_identity_cube _ (displayedOpening extendedDomain point) (newNativeIdentity point)
    (proofIdentity extendedDomain point) (native_identity_opened point)
    (openedProofRead extendedDomain point) d entry

/-- The declared and opened proof arguments have the same full native cube. -/
theorem same_native_whole {d : Nat} (entry : (displayedOpening extendedDomain point).At d) :
    (readRelativeMember oldErase binderCode.code).apply ((leftLine point).line entry) =
      (readRelativeMember extendedErase extendedDomain.code).apply ((selectedProofLine extendedDomain point).line entry) := by
  refine (left_native_cube point (d := d) entry).trans ?_
  refine (opening_cube_retag point (d := d) entry).trans ?_
  exact (right_native_cube extendedDomain point (d := d) entry).symm
end

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedPathProductMotiveExample
