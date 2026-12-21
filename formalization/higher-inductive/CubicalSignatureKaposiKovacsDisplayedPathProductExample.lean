import CubicalSignatureKaposiKovacsDisplayedPathProduct
import CubicalSignatureKaposiKovacsDisplayedRecursiveJExample
import CubicalSignatureKaposiKovacsDisplayedProofMotiveNative
import CubicalSignatureMemberIdentitySubstitution
import CubicalSignatureKaposiKovacsDisplayedProofMotiveReflexivity

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedPathProduct.Example

open SignatureIdentityCompiler (Context MemberIdentity)
open SignatureSurface (Term MemberAt)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType)
open SignatureKaposiKovacsDisplayedProductRecursion (ValueOver Recipe)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode ScopeWeakening)
open SignatureKaposiKovacsDisplayedLocalCompiler (OtherCodes Step compileField noCodeIdentities)
open SignatureKaposiKovacsDisplayedMixedSpine (generated)
open SignatureKaposiKovacsDisplayedOlderPositive (PredicateAt)
open SignatureKaposiKovacsDisplayedRecursiveArgument (Source tryLiftAt tryLiftAt_accepts Matches identityDomain)
open SignatureKaposiKovacsDisplayedSmallIdentity (LiftedMember memberInPrefix)
open SignatureKaposiKovacsDisplayedTelescope (fieldErase fieldPrefix field_commutes baseProjection)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading)
open SignatureKaposiKovacsDisplayedRecursiveJ.Example
  (host initial start state previous erase domain observedPoint point_lift_exists point_available)
open SignatureLexicalTypeClosure (TypeForm)

noncomputable section

private theorem oldNative : observedPoint.ordinaryCode = domain.code.name := by
  obtain ⟨lifted, accepted⟩ := point_lift_exists
  unfold tryLiftAt at accepted
  cases selected : Source.check observedPoint domain.code (Map.identityMap previous.total) with
  | none =>
    rw [selected] at accepted
    cases accepted
  | some chosen => exact chosen.conversion

private theorem oldPredicate :
    observedPoint.predicateAt = PredicateAt.ofWitness domain.witness (Map.identityMap _) := rfl

private theorem each_argument_reads {Q : Context.{0}} (argument : ValueOver (.decoded domain.code) erase Q) :
    ∃ code, readPath domain observedPoint argument = some code := by
  have name := code_at_binder_name domain argument
  have older : (oldRead domain observedPoint argument).ordinaryCode = (codeAtBinder domain argument).code.name :=
    (congrArg (fun code => (Russell.decodeFibrant domain.code.name).family.projection.thenMap code) oldNative).trans name.symm
  have generic : (newRead (host := host) domain argument).ordinaryCode = (codeAtBinder domain argument).code.name :=
    name.symm
  exact lifted_paths_exist domain observedPoint argument oldPredicate older generic

private abbrev ambient := Russell.decodeFibrant domain.code.name
private abbrev pull := ambient.reindex erase

private def generic : ValueOver (.decoded domain.code) erase pull.family.total :=
  ⟨pull.family.projection, (ambient.family.reindexFamilyMap erase).value, rfl⟩

/-- The domain of the second product is computed by the original
checker at the first binder. No external native code is assigned. -/
def pathCode : Term (previous.decoded domain.code).total russellUniverse.{0} :=
  (Classical.choose (each_argument_reads generic)).code

theorem native_path :
    RawTerm.code host (previous.decoded domain.code) (.memberIdentity (.variable 2) (.variable 1) (.variable 0)) =
      some pathCode :=
  (Classical.choose (each_argument_reads generic)).checked

private def seed : CheckedCode host (openErase generic domain.witness) (pathSource 1 0) :=
  Classical.choose (each_argument_reads generic)

private theorem original_endpoints :
    ∃ (older : LiftedMember (openErase generic domain.witness) (codeAtBinder domain generic).code
          (codeAtBinder domain generic).witness host (.variable 1))
      (newer : LiftedMember (openErase generic domain.witness) (codeAtBinder domain generic).code
          (codeAtBinder domain generic).witness host (.variable 0)),
      seed = SignatureKaposiKovacsDisplayedSmallIdentity.memberIdentityChecked
        (codeAtBinder domain generic) older newer :=
  read_path_endpoints domain observedPoint generic (Classical.choose_spec (each_argument_reads generic))

def nativeOlder := Classical.choose original_endpoints
def nativeNewer := Classical.choose (Classical.choose_spec original_endpoints)

def nativeIdentity : MemberIdentity (previous.decoded domain.code).total :=
  SignatureSurface.Binding.memberMeaning nativeOlder.member nativeNewer.member

theorem path_code_native : pathCode.name = nativeIdentity.code :=
  congrArg (fun (code : CheckedCode host (openErase generic domain.witness) (pathSource 1 0)) => code.code.name)
    (Classical.choose_spec (Classical.choose_spec original_endpoints))

def source : RawType := .positiveProduct (.variable 1)
  (.positiveProduct (.memberIdentity (.variable 2) (.variable 1) (.variable 0)) .typeUniverse)

def checkedRecipe := shape domain pathCode native_path
abbrev fieldType := formation domain pathCode

/-- Rerun the identity reading in the actual generic function field,
using the newly bound variable as a generic displayed member. -/
def pathAtField : CheckedCode host (entered domain pathCode) (pathSource 1 0) :=
  Classical.choose (each_argument_reads (coordinates domain pathCode))

theorem path_at_field :
    readPath domain observedPoint (coordinates domain pathCode) = some pathAtField :=
  Classical.choose_spec (each_argument_reads (coordinates domain pathCode))

def codeReader : OtherCodes host := fun {_ _ _} locals source => reader domain pathCode pathAtField locals source

def field : Step (host := host) fieldType erase :=
  let family := generated (displayPlan domain pathCode pathAtField native_path)
  ⟨family, state.compiled.locals.bind family none⟩

theorem field_accepted : compileField codeReader noCodeIdentities state.compiled.locals
    (Recipe.ofDerives checkedRecipe.recipe.derives) = some field := by
  rw (config := { transparency := .default }) [checkedRecipe.recipe.ofDerives_replay checkedRecipe.recipe.derives]
  exact compile_exact domain pathCode pathAtField state.compiled.locals rfl native_path

def extended := state.installWith codeReader noCodeIdentities checkedRecipe.recipe.derives field_accepted

/-- The ordinary progressive compiler installs the proof-dependent
function using the exact path reader recovered from the first binder. -/
theorem installs_path_product :
    state.advanceUsing codeReader noCodeIdentities source = some extended :=
  state.advanceUsing_replay codeReader noCodeIdentities checkedRecipe.recipe.derives field_accepted

theorem installed_by_path_reader : state.advancePathProductAt 1 0 = some extended :=
  (state.advancePathProductAt_replay rfl native_path (state.accepted.memberExpression_ofBase point_available)
    path_at_field).trans installs_path_product

/-- The standard recursive State driver reaches the same native
path-product declaration without a user-supplied code reader. -/
theorem progressive_accepts :
    (state.advanceRecursive SignatureKaposiKovacsDisplayedLocalCompiler.noOtherCodes source).isSome := by
  apply state.advanceRecursive_ofPathProduct
  change (state.advancePathProduct (written 1 0)).isSome
  rw [state.advancePathProduct_at, installed_by_path_reader]
  rfl

theorem native_signature_checks :
    SignatureKaposiKovacsSyntax.checkSignature host initial (state.written ++ [source]) =
      some extended.fields.finish := by
  rw [← state.advanceUsing_written codeReader noCodeIdentities source installs_path_product]
  exact extended.fields.checks

abbrev extendedScope := previous.bind fieldType
abbrev extendedErase := fieldErase field.family

def extendedDomain : CheckedCode host extendedErase (.variable 2) :=
  domain.weaken (ScopeWeakening.bind previous fieldType) (fieldPrefix field.family) (field_commutes field.family)

def extendedPoint : Reading host extendedErase (.variable 1) :=
  observedPoint.weakenVariable (ScopeWeakening.bind previous fieldType)
    (fieldPrefix field.family) (field_commutes field.family)

theorem extended_point_exists : ∃ lifted, tryLiftAt extendedDomain extendedPoint = some lifted := by
  have name := (Classical.choose_spec ((ScopeWeakening.bind previous fieldType).variable_code domain.checked)).2
  let transport : Source extendedPoint extendedDomain.code (Map.identityMap extendedScope.total) :=
    ⟨(congrArg (baseProjection fieldType).thenMap oldNative).trans name.symm⟩
  have same : Matches (reading := extendedPoint) (identityDomain extendedDomain)
      (memberInPrefix extendedErase extendedDomain.code transport.member) := rfl
  exact Option.isSome_iff_exists.mp (tryLiftAt_accepts transport same)

def head : SignatureKaposiKovacsDisplayedProofMotiveNative.Head extendedDomain 0 where
  origin := previous.total
  code := domain.code
  proofCode := pathCode
  parameters := baseProjection fieldType
  term := SignatureLexicalTypeClosure.Value.boundTerm (SignatureLexicalTypeClosure.TypeAt.here fieldType)
  projects := SignatureLexicalTypeClosure.Value.boundTerm_over (SignatureLexicalTypeClosure.TypeAt.here fieldType)
  reads := rfl
  argumentName := (Classical.choose_spec ((ScopeWeakening.bind previous fieldType).variable_code domain.checked)).2.symm

theorem head_reads :
    SignatureKaposiKovacsDisplayedProofMotiveNative.readHead extendedDomain 0 = some head :=
  SignatureKaposiKovacsDisplayedProofMotiveNative.read_head_exact extendedDomain head

private abbrev decodeToUniverse {X : Context.{0}} (code : Map X russellUniverse.{0}) :=
  (Russell.decoded.reindexFamilyMap code).value

private abbrev nativeMember {X : Context.{0}} {code : Map X russellUniverse.{0}} (term : MemberAt code) :=
  term.term.name.thenMap (decodeToUniverse code)

private theorem natural_decode {X Y : Context.{0}} (change : Map Y X) (code : Map X russellUniverse.{0}) :
    (SignatureLexical.decodedMap change code).value.thenMap (decodeToUniverse code) =
      decodeToUniverse (change.thenMap code) := by
  apply Map.equal_of_apply_eq
  intro d element
  let initially : Fibrant.{1,0} russellUniverse.{0} := ⟨Russell.decoded, Russell.decodedKan⟩
  have same : (Russell.decodeFibrant code).family.reindex change =
      (Russell.decodeFibrant (change.thenMap code)).family :=
    congrArg Fibrant.family (initially.reindex_compose code change)
  exact Sigma.ext (congrArg code.apply ((SignatureLexical.decodedMap change code).over element))
    ((Russell.decodeFibrant code).family.realizedMap_value change same element)

private theorem same_member {X : Context.{0}} {before after : Map X russellUniverse.{0}}
    {left : MemberAt before} {right : MemberAt after} (accepted : host.identity.member left = some right) :
    nativeMember left = nativeMember right := by
  obtain ⟨license, result⟩ := (host.identity.member_eq_some left right).mp accepted
  have equal := host.identity.sound license
  cases equal
  exact congrArg nativeMember result.symm

private theorem transport_native {scope : Scope.{0}} {Q : Context.{0}} {over : Map Q scope.total}
    {typeSource pointSource : RawTerm} (annotation : CheckedCode host over typeSource)
    (reading : Reading host over pointSource) (lifted : LiftedMember over annotation.code annotation.witness host pointSource) :
    nativeMember lifted.member = reading.term.name.thenMap (decodeToUniverse reading.code.name) := by
  have actual := lifted.reads
  unfold Host.atMember at actual
  rw [reading.checked, Option.bind_some, reading.erases] at actual
  refine (same_member actual).symm.trans ?_
  exact (congrArg reading.ordinaryMember.term.name.thenMap (natural_decode reading.change reading.code.name)).symm.trans
    (congrArg (fun name => name.thenMap (decodeToUniverse reading.code.name)) reading.ordinary_reads)

private abbrev selectedOld := observedPoint.term.name.thenMap (decodeToUniverse observedPoint.code.name)

private theorem older_endpoint :
    nativeIdentity.first.thenMap (decodeToUniverse nativeIdentity.type) =
      ambient.family.projection.thenMap selectedOld :=
  transport_native (codeAtBinder domain generic) (oldRead domain observedPoint generic) nativeOlder

private theorem newer_endpoint :
    nativeIdentity.next.thenMap (decodeToUniverse nativeIdentity.type) = decodeToUniverse domain.code.name :=
  (transport_native (codeAtBinder domain generic) (newRead (host := host) domain generic) nativeNewer).trans
    (congrArg (fun name => name.thenMap (decodeToUniverse domain.code.name)) (generic_argument (code := domain.code)))

private theorem normalized_member {X Y : Context.{0}} (change : Map Y X) (code : Map X russellUniverse.{0})
    (name : Map Y (Russell.decodeFibrant code).family.total)
    (fits : ∀ {d} (entry : Y.At d), (name.apply entry).1 = change.apply entry) :
    nativeMember (SignatureLexical.member change code name fits) = name.thenMap (decodeToUniverse code) := by
  let member := SignatureLexical.member change code name fits
  have reads : member.term.name.thenMap (SignatureLexical.decodedMap change code).value = name :=
    Map.equal_of_apply_eq fun entry => SignatureLexical.member_reads change code name fits entry
  exact (congrArg member.term.name.thenMap (natural_decode change code)).symm.trans
    (congrArg (fun result => result.thenMap (decodeToUniverse code)) reads)

private theorem cast_endpoint {X : Context.{0}} {before after : Map X russellUniverse.{0}}
    (same : before = after) (member : MemberAt before) :
    nativeMember (show MemberAt after from same ▸ member) = nativeMember member := by
  cases same
  rfl

open SignatureKaposiKovacsDisplayedProofMotiveNative (openedCutArgument openedBranch reflexiveBranch EndpointReflexivity proof_domain_specialization)
open SignatureKaposiKovacsDisplayedProofMotive (proofIdentity proofCode)
open SignatureKaposiKovacsDisplayedDerivedJ (binder)
open SignatureLargeApplication (decodedArgument decodedArgument_at)

section OpenedConversion

variable (lifted : LiftedMember extendedErase extendedDomain.code extendedDomain.witness host (.variable 1))

private abbrev forgotten := (binder extendedDomain lifted).forget
private abbrev endpoint := (binder extendedDomain lifted).endpoint

private def atEndpoint : MemberAt ((forgotten lifted).thenMap extendedDomain.code.name) :=
  SignatureLexical.member (forgotten lifted) extendedDomain.code.name (endpoint lifted)
    (binder extendedDomain lifted).endpoint_over

private def actualEndpoint : MemberAt (((forgotten lifted).thenMap head.parameters).thenMap domain.code.name) :=
  (congrArg (forgotten lifted).thenMap head.argumentName.symm) ▸ atEndpoint lifted

private abbrev argumentName := (openedCutArgument extendedDomain lifted head).name

theorem opening_argument_at :
    (argumentName lifted).thenMap ambient.family.projection = (forgotten lifted).thenMap head.parameters :=
  Map.equal_of_apply_eq fun entry => decodedArgument_at ((forgotten lifted).thenMap head.parameters)
    domain.code (actualEndpoint lifted) entry

private theorem extended_point_native :
    nativeMember lifted.member = head.parameters.thenMap selectedOld :=
  transport_native extendedDomain extendedPoint lifted

private theorem opening_argument_reads :
    (argumentName lifted).thenMap (decodeToUniverse domain.code.name) =
      (endpoint lifted).thenMap (decodeToUniverse extendedDomain.code.name) := by
  let input := actualEndpoint lifted
  let opened := (forgotten lifted).thenMap head.parameters
  exact (congrArg input.term.name.thenMap (natural_decode opened domain.code.name)).trans
    ((cast_endpoint (congrArg (forgotten lifted).thenMap head.argumentName.symm) (atEndpoint lifted)).trans
      (normalized_member (forgotten lifted) extendedDomain.code.name (endpoint lifted) (binder extendedDomain lifted).endpoint_over))

private theorem proof_endpoints (side : Bool) :
    ((proofIdentity extendedDomain lifted).line.endpoint side).thenMap
        (decodeToUniverse (proofIdentity extendedDomain lifted).type) =
      (if side then endpoint lifted else (forgotten lifted).thenMap lifted.member.term.name).thenMap
        (decodeToUniverse extendedDomain.code.name) := by
  cases side with
  | false =>
    exact normalized_member (forgotten lifted) extendedDomain.code.name
      ((forgotten lifted).thenMap lifted.member.term.name) (fun point => lifted.member.atParameter ((forgotten lifted).apply point))
  | true =>
    exact normalized_member (forgotten lifted) extendedDomain.code.name
      (endpoint lifted) (binder extendedDomain lifted).endpoint_over

theorem opened_identity :
    nativeIdentity.substitute (argumentName lifted) = proofIdentity extendedDomain lifted := by
  apply MemberIdentity.eq_of_endpoints
  · exact ((congrArg (argumentName lifted).thenMap (code_at_binder_name domain generic)).trans
      (congrArg (fun coordinates => coordinates.thenMap domain.code.name) (opening_argument_at lifted))).trans
      (congrArg (forgotten lifted).thenMap head.argumentName)
  · exact (nativeIdentity.substitute_endpoint (argumentName lifted) false).trans
      ((congrArg (argumentName lifted).thenMap older_endpoint).trans
        ((congrArg (fun coordinates => coordinates.thenMap selectedOld) (opening_argument_at lifted)).trans
          ((congrArg (forgotten lifted).thenMap (extended_point_native lifted).symm).trans (proof_endpoints lifted false).symm)))
  · exact (nativeIdentity.substitute_endpoint (argumentName lifted) true).trans
      ((congrArg (argumentName lifted).thenMap newer_endpoint).trans
        ((opening_argument_reads lifted).trans (proof_endpoints lifted true).symm))

/-- The opened native proof is checked at the dependent domain of
the actual selected function, after applying it to the bound endpoint. -/
theorem opened_conversion :
    host.identity.converts (proofCode extendedDomain lifted)
      (openedBranch extendedDomain lifted head (show EndpointReflexivity extendedDomain lifted from rfl)).target := by
  change (proofIdentity extendedDomain lifted).code = (argumentName lifted).thenMap pathCode.name
  exact (congrArg MemberIdentity.code (opened_identity lifted).symm).trans
    ((nativeIdentity.substitute_code (argumentName lifted)).trans (congrArg (argumentName lifted).thenMap path_code_native.symm))

/-- Specializing the very same proof domain at reflexivity gives the
native annotation of the original reflexive proof. -/
theorem reflexive_conversion :
    host.identity.converts (SignatureKaposiKovacsDisplayedSmallIdentity.identity extendedDomain lifted lifted).code
      (reflexiveBranch extendedDomain lifted head).target :=
  (SignatureKaposiKovacsDisplayedProofMotive.native_reflexive_code extendedDomain lifted).symm.trans
    ((congrArg (binder extendedDomain lifted).refl.thenMap (opened_conversion lifted)).trans
      (proof_domain_specialization extendedDomain lifted head rfl))

end OpenedConversion

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedPathProduct.Example
