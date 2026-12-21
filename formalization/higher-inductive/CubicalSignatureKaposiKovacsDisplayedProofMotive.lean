import CubicalSignatureKaposiKovacsDisplayedCompoundJ
import CubicalSignatureKaposiKovacsDisplayedSmallIdentityReflexivity

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedProofMotive

open SignatureIdentityCompiler (Context Binder MemberIdentity MotiveJudgement)
open SignatureSurface (Term MemberAt SectionAt Synthesized)
open SignatureLexicalTypeClosure (Value TypeForm)
open SignatureLargeApplication (Over decodedArgument decodedArgument_at)
open SignatureKaposiKovacsSyntax
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode)
open SignatureKaposiKovacsDisplayedSmallIdentity (LiftedMember memberInPrefix memberInPrefix_original memberInPrefix_parameter
  relativeAmbient relativePredicate readRelativeMember)
open SignatureKaposiKovacsDisplayedDerivedJ
  (binder relativePointed relativePointedMap pointPredicate displayedPointed displayedPointedMap)
open SignatureKaposiKovacsDisplayedRules (memberProof)
open SignatureKaposiKovacsDisplayedRulesJ (JointMotive jointMethod MotiveDisplay)
open SignatureKaposiKovacsDisplayedTermIdentity (BasedRead memberBeta_replay)
open SignatureKaposiKovacsDisplayedPositive (PositiveData ContextualData)
open SignatureKaposiKovacsDisplayedVaryingJ (universal universalPredicates evaluateUniversal)
open SignatureKaposiKovacsDisplayedInfinitaryCodes (abstractWitness abstractWitness_apply)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open BasedIdentity
open BoundSides (CubeSub)

universe u

variable {host : Host.{u}} {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total}
  {domainSource pointSource : RawTerm} (domain : CheckedCode host over domainSource)
  (point : LiftedMember over domain.code domain.witness host pointSource)

noncomputable abbrev opened := scope.underMotive (binder domain point)

abbrev nativeOpening := (binder domain point).scope

private abbrev forget := (binder domain point).forget

private def line := SignatureLexical.boundMemberLine domain.code.name point.member

private theorem line_at {d : Nat} (entry : (nativeOpening domain point).At d) :
    ((line domain point).value entry).1 = scope.total.restrict ((forget domain point).apply entry) CubeSub.weaken :=
  entry.along

/-- The native annotation of the actual proof at de Bruijn slot zero.
It is formed from the bound endpoint and the fixed start. -/
def proofIdentity : MemberIdentity (nativeOpening domain point) :=
  SignatureLexical.identity (forget domain point) domain.code.name (line domain point) (line_at domain point)

abbrev proofCode := (proofIdentity domain point).code

def nativeProof : MemberAt (proofCode domain point) :=
  cast (congrArg SectionAt (proofIdentity domain point).code_decodes.symm)
    (SignatureLexical.proof (forget domain point) domain.code.name (line domain point) (line_at domain point))

theorem native_proof_reads :
    RawTerm.elaborate host (opened domain point) (.variable 0) =
      some (.core (.member (proofCode domain point) (nativeProof domain point))) := rfl

theorem native_proof_cube {d : Nat} (entry : (nativeOpening domain point).At d) :
    (SignatureLexical.decodedMap (forget domain point) domain.code.name).value.apply
      (((memberProof (proofIdentity domain point) (nativeProof domain point)).apply entry).2.value) = entry.path := by
  let actual := proofIdentity domain point
  let shift := forget domain point
  let original := SignatureLexical.proof shift domain.code.name (line domain point) (line_at domain point)
  have decoded : cast (congrArg SectionAt actual.code_decodes) (nativeProof domain point) = original := by
    change cast (congrArg SectionAt actual.code_decodes) (cast (congrArg SectionAt actual.code_decodes.symm) original) = original
    exact cast_cast _ _ _
  unfold memberProof
  rw [decoded]
  let full : actual.line.Member entry :=
    ⟨SignatureLexical.path shift domain.code.name (line domain point) (line_at domain point) entry,
      SignatureLexical.path_at shift domain.code.name (line domain point) (line_at domain point) entry,
      fun side => by
        cases side
        · exact SignatureLexical.path_end shift domain.code.name (line domain point) (line_at domain point) entry false
        · exact SignatureLexical.path_end shift domain.code.name (line domain point) (line_at domain point) entry true⟩
  have same := congrArg PathLine.Member.value (SmallDisplayedPaths.Member.encode_decode (family := actual.ambient) full)
  exact (congrArg (SignatureLexical.decodedMap shift domain.code.name).value.apply same).trans
    (SignatureLexical.path_reads shift domain.code.name (line domain point) (line_at domain point) entry)

noncomputable abbrev displayedOpening := (displayedPointed domain point).based

noncomputable def eraseOpening : Map (displayedOpening domain point) (nativeOpening domain point) :=
  (displayedPointedMap domain point).basedMap.thenMap (relativePointedMap domain point).basedMap

/-- The proof at the opened slot carries the complete lifted cube and
keeps both actual lifted endpoints over the displayed prefix. -/
noncomputable def displayedLine : PathLine (displayedOpening domain point) (displayedPointed domain point).over where
  line entry := P.restrict entry.parameter CubeSub.weaken
  natural entry sub := restrict_weaken_lift P entry.parameter sub
  endpoint
    | false => ⟨fun entry => point.lift.apply entry.parameter, fun entry sub => point.lift.natural entry.parameter sub⟩
    | true => (displayedPointed domain point).endpointMap
  endpoint_at side entry := by
    cases side
    · exact ((displayedPointed domain point).atPoint entry.parameter).trans
        (restrict_weaken_close P entry.parameter false).symm
    · exact entry.endpoint_at.trans (restrict_weaken_close P entry.parameter true).symm

noncomputable def displayedProof : Map (displayedOpening domain point) (displayedLine domain point).displayed.total where
  apply entry := ⟨entry, ⟨entry.path, entry.along, fun side => by
    cases side
    · exact entry.starts
    · rfl⟩⟩
  natural _ _ := Sigma.ext rfl (PathLine.Member.heq_value rfl rfl)

theorem displayed_proof_faces {d : Nat} (entry : (displayedOpening domain point).At d) (side : Bool) :
    (displayedPointed domain point).total.restrict (((displayedProof domain point).apply entry).2.value) (CubeSub.close side) =
      ((displayedLine domain point).endpoint side).apply entry :=
  ((displayedProof domain point).apply entry).2.endpoint side

noncomputable def eraseValue :
    Map (displayedPointed domain point).total (binder domain point).pointed.total :=
  (displayedPointedMap domain point).values.value.thenMap (relativePointedMap domain point).values.value

theorem displayed_proof_reads {d : Nat} (entry : (displayedOpening domain point).At d) :
    (eraseValue domain point).apply (((displayedProof domain point).apply entry).2.value) =
      (SignatureLexical.decodedMap (forget domain point) domain.code.name).value.apply
        (((memberProof (proofIdentity domain point) (nativeProof domain point)).apply
          ((eraseOpening domain point).apply entry)).2.value) :=
  (native_proof_cube domain point ((eraseOpening domain point).apply entry)).symm

section NativeApplication

/-- The parser keeps both actual opened slots. The first application
opens the proof's endpoint and the second consumes the proof itself. -/
def firstApplication (slot : Nat) : RawTerm := .positiveApply (.variable (slot+2)) (.variable 1)

def motiveSource (slot : Nat) : RawTerm := .positiveApply (firstApplication slot) (.variable 0)

def reflexiveSource (slot : Nat) (domainSource pointSource : RawTerm) : RawTerm :=
  .positiveApply (.positiveApply (.variable slot) pointSource) (.memberRefl domainSource pointSource)

/-- Read the first application as an actual positive function, with
its dependent domain retained at the newly selected endpoint. -/
structure Branch (host : Host.{u}) (scope : Scope.{u}) (source : RawTerm)
    {origin : Context.{u}} (code : Term origin russellUniverse.{u}) where
  parameters : Map scope.total origin
  function : Term scope.total (TypeForm.inductiveProduct code .universeType).formed.total
  over : Over (TypeForm.inductiveProduct code .universeType).formed.projection parameters function
  reads : RawTerm.elaborate host scope source =
    some (.bound ⟨origin, .inductiveProduct code .universeType, parameters⟩ function over)

namespace Branch

variable {origin : Context.{u}} {code : Term origin russellUniverse.{u}} {source argument : RawTerm}
  (branch : Branch host scope source code)

noncomputable abbrev target := branch.parameters.thenMap code.name

noncomputable def value (term : MemberAt branch.target) : Value scope.total :=
  Value.applyAt branch.parameters .universeType branch.function branch.over
    (decodedArgument branch.parameters code term) (decodedArgument_at branch.parameters code term)

noncomputable def app (term : MemberAt branch.target) : Term scope.total russellUniverse.{u} :=
  let body : TypeForm (Russell.decodeFibrant code.name).family.total := .universeType
  (SignatureLargeApplication.apply branch.parameters body.formed branch.function branch.over
    (decodedArgument branch.parameters code term) (decodedArgument_at branch.parameters code term)).follow
      ⟨fun output => output.2, fun _ _ => rfl⟩

theorem app_reads {suppliedCode : Map scope.total russellUniverse.{u}} (supplied : MemberAt suppliedCode)
    (actual : Value scope.total) (reads : RawTerm.elaborate host scope argument = some actual)
    (core : actual.eraseCore = some (.member suppliedCode supplied))
    (term : MemberAt branch.target) (converted : host.identity.member supplied = some term) :
    RawTerm.code host scope (.positiveApply source argument) = some (branch.app term) := by
  have full : RawTerm.elaborate host scope (.positiveApply source argument) = some (branch.value term) := by
    rw [RawTerm.elaborate, branch.reads, reads]
    exact (Value.positiveApply_product_iff host.identity branch.parameters code .universeType branch.function branch.over
      actual (branch.value term)).mpr ⟨suppliedCode, supplied, term, core, converted, rfl⟩
  change (RawTerm.elaborate host scope (.positiveApply source argument)).bind Host.asCode = _
  rw [full]
  rfl

end Branch

variable {origin : Context.{u}} {code : Term origin russellUniverse.{u}} {slot : Nat}
  (branch : Branch host (opened domain point) (firstApplication slot) code)

variable (conversion : host.identity.converts (proofCode domain point) branch.target)

/-- Read the proof slot at the actual domain inferred after the
endpoint application. -/
def checkedProof : MemberAt branch.target := (host.identity.sound conversion) ▸ nativeProof domain point

theorem motive_reads :
    RawTerm.code host (opened domain point) (motiveSource slot) =
      some (branch.app (checkedProof domain point branch conversion)) := by
  exact branch.app_reads (nativeProof domain point) (.core (.member (proofCode domain point) (nativeProof domain point)))
    (native_proof_reads domain point) rfl (checkedProof domain point branch conversion)
    ((host.identity.member_eq_some _ _).mpr ⟨conversion, rfl⟩)

open SignatureKaposiKovacsDisplayedSmallIdentityReflexivity (native_reads)

private abbrev reflexiveIdentity :=
  SignatureKaposiKovacsDisplayedSmallIdentity.identity domain point point

private noncomputable abbrev reflexiveProof := SignatureKaposiKovacsDisplayedSmallIdentityReflexivity.nativeProof domain point

variable (companion : Branch host scope (.positiveApply (.variable slot) pointSource) code)
  (reflexivityConversion : host.identity.converts (reflexiveIdentity domain point).code companion.target)

noncomputable def checkedReflexivity : MemberAt companion.target :=
  (host.identity.sound reflexivityConversion) ▸ reflexiveProof domain point

theorem reflexive_reads :
    RawTerm.code host scope (reflexiveSource slot domainSource pointSource) =
      some (companion.app (checkedReflexivity domain point companion reflexivityConversion)) := by
  exact companion.app_reads (reflexiveProof domain point) (.core (.member _ (reflexiveProof domain point)))
    (native_reads domain point) rfl (checkedReflexivity domain point companion reflexivityConversion)
    ((host.identity.member_eq_some _ _).mpr ⟨reflexivityConversion, rfl⟩)

/-- A comparison between actual native operands in the same decoded
domain suffices for exact motive specialization. The structure asks
for neither equality of the output Russell codes nor equality of
abstractly equivalent path families. -/
structure ReflexiveOperands where
  function : (binder domain point).refl.thenMap branch.function.name = companion.function.name
  proof : (binder domain point).refl.thenMap
      (decodedArgument branch.parameters code (checkedProof domain point branch conversion)).name =
    (decodedArgument companion.parameters code (checkedReflexivity domain point companion reflexivityConversion)).name

theorem motive_at_reflexivity
    (alignment : ReflexiveOperands domain point branch conversion companion reflexivityConversion) :
    (binder domain point).refl.thenMap (branch.app (checkedProof domain point branch conversion)).name =
      (companion.app (checkedReflexivity domain point companion reflexivityConversion)).name := by
  apply Map.equal_of_apply_eq
  intro d entry
  let actual := (binder domain point).refl.apply entry
  let before := checkedProof domain point branch conversion
  let after := checkedReflexivity domain point companion reflexivityConversion
  let first := decodedArgument branch.parameters code before
  let next := decodedArgument companion.parameters code after
  let body : TypeForm (Russell.decodeFibrant code.name).family.total := .universeType
  have firstAt : (Russell.decodeFibrant code.name).family.projection.apply (first.name.apply actual) =
      (branch.function.name.apply actual).1 :=
    (decodedArgument_at _ _ before actual).trans (branch.over actual).symm
  have nextAt : (Russell.decodeFibrant code.name).family.projection.apply (next.name.apply entry) =
      (companion.function.name.apply entry).1 :=
    (decodedArgument_at _ _ after entry).trans (companion.over entry).symm
  exact congrArg Sigma.snd (DependentProduct.evaluate_eq (b := body.formed.projection)
    (congrArg (fun map => map.apply entry) alignment.function)
    (congrArg (fun map => map.apply entry) alignment.proof) firstAt nextAt)

private theorem reading_member {written : RawTerm}
    (atCode : MemberAt domain.code.name)
    (success : (RawTerm.elaborate host scope written).bind (host.atMember domain.code) = some atCode)
    {target : Map scope.total russellUniverse.{u}} (same : domain.code.name = target) :
    ∃ (value : Value scope.total) (actual : Map scope.total russellUniverse.{u}) (supplied : MemberAt actual),
      RawTerm.elaborate host scope written = some value ∧ value.eraseCore = some (.member actual supplied) ∧
        host.identity.member (expected := target) supplied = some (same ▸ atCode) := by
  subst target
  obtain ⟨value, observed, found⟩ := Option.bind_eq_some_iff.mp success
  unfold Host.atMember at found
  cases erased : value.eraseCore with
  | none => simp [erased] at found
  | some selected =>
    cases selected with
    | code _ => simp [erased] at found
    | codePath _ _ => simp [erased] at found
    | member actual supplied =>
      exact ⟨value, actual, supplied, observed, erased, by simpa [erased] using found⟩


section NativeComputation

variable (alignment : ReflexiveOperands domain point branch conversion companion reflexivityConversion)
  {methodSource : RawTerm}
  (result : CheckedCode host over (reflexiveSource slot domainSource pointSource))
  (method : LiftedMember over result.code result.witness host methodSource)

theorem original_result :
    result.code = companion.app (checkedReflexivity domain point companion reflexivityConversion) :=
  Option.some.inj (result.checked.symm.trans (reflexive_reads domain point companion reflexivityConversion))

include companion reflexivityConversion alignment in
private theorem method_type :
    result.code.name = (binder domain point).refl.thenMap (branch.app (checkedProof domain point branch conversion)).name :=
  (congrArg Term.name (original_result domain point companion reflexivityConversion result)).trans
    (motive_at_reflexivity domain point branch conversion companion reflexivityConversion alignment).symm

structure Native where
  reading : BasedRead host scope (binder domain point) (motiveSource slot) methodSource
  motive_exact : reading.code = branch.app (checkedProof domain point branch conversion)
  actual : Map scope.total russellUniverse.{u}
  supplied : MemberAt actual
  original : reading.method = .member actual supplied
  converted : host.identity.member (expected := (binder domain point).refl.thenMap reading.code.name) supplied =
    some ((show result.code.name = (binder domain point).refl.thenMap reading.code.name from
      (method_type domain point branch conversion companion reflexivityConversion alignment result).trans (congrArg (fun code : Term (binder domain point).scope russellUniverse.{u} =>
        (binder domain point).refl.thenMap code.name) motive_exact.symm)) ▸ method.member)

private theorem native_exists :
    Nonempty (Native domain point branch conversion companion reflexivityConversion alignment result method) := by
  let name := branch.app (checkedProof domain point branch conversion)
  obtain ⟨value, actual, supplied, found, core, checked⟩ :=
    reading_member result method.member method.reads (method_type domain point branch conversion companion reflexivityConversion alignment result)
  have suppliedAt : (RawTerm.elaborate host scope methodSource).bind Value.eraseCore = some (.member actual supplied) :=
    Option.bind_eq_some_iff.mpr ⟨value, found, core⟩
  have fits : SignatureSurface.Binding.MethodPremise host.identity (binder domain point) name (.member actual supplied) :=
    (host.identity.member_exists supplied).mp ⟨_, checked⟩
  obtain ⟨⟨data, body, typed⟩, prepared⟩ :=
    (SignatureSurface.Binding.motive_succeeds host.identity (binder domain point) name (.member actual supplied)).mpr fits
  exact ⟨⟨⟨name, motive_reads domain point branch conversion, .member actual supplied, suppliedAt, data, body, typed, prepared⟩,
    rfl, actual, supplied, rfl, checked⟩⟩

noncomputable def native :
    Native domain point branch conversion companion reflexivityConversion alignment result method := Classical.choice (native_exists domain point branch conversion companion reflexivityConversion alignment result method)

theorem native_beta_reads :
    let reading := (native domain point branch conversion companion reflexivityConversion alignment result method).reading
    RawTerm.elaborate host scope (.memberBeta domainSource pointSource (motiveSource slot) methodSource) =
      some (.core (SignatureSurface.Binding.beta reading.data reading.body reading.converted)) :=
  memberBeta_replay domain.checked point.reads (native domain point branch conversion companion reflexivityConversion alignment result method).reading

end NativeComputation

section DisplayedApplication

/-- The result of interpreting the earlier function on the bound
proof in the opened context. This is a predicate on its code-valued
output, prior to selection of any value of the motive. -/
structure ApplicationDisplay where
  application : Map (displayedOpening domain point) (universalPredicates.{u}).family.total
  projects : application.thenMap (universalPredicates.{u}).family.projection =
    (eraseOpening domain point).thenMap (branch.app (checkedProof domain point branch conversion)).name

private noncomputable def universeCode {X : Context.{u}} : Map (TypeForm.universeType (Γ := X)).formed.total russellUniverse.{u} :=
  ⟨fun value => value.2, fun _ _ => rfl⟩

/-- Use the chosen positive product interpretation at the actual
proof. Its supplied argument witness is required to recover the
entire opened displayed proof through the declared domain map. -/
structure PositiveApplication {X : Context.{u}}
    (ordinary : Term X (TypeForm.inductiveProduct code .universeType).formed.total)
    (data : ContextualData (codomain := (TypeForm.universeType
      (Γ := (Russell.decodeFibrant code.name).family.total)).formed) ordinary) where
  atField : Map (displayedOpening domain point) X
  function : data.FunctionSection atField
  argument : data.DomainSection atField
  function_reads : atField.thenMap ordinary.name = (eraseOpening domain point).thenMap branch.function.name
  argument_reads : argument.ordinary.thenMap (PositiveData.ordinaryValue ordinary) =
    (eraseOpening domain point).thenMap (decodedArgument branch.parameters code (checkedProof domain point branch conversion)).name
  proofCoordinate : Map data.argument.total (displayedLine domain point).displayed.total
  proof_reads : argument.witness.thenMap proofCoordinate = displayedProof domain point
  output : Map data.evaluated.total (universalPredicates.{u}).family.total
  output_reads : output.thenMap (universalPredicates.{u}).family.projection = data.ordinaryResult.thenMap universeCode

noncomputable def PositiveApplication.compile {X : Context.{u}}
    {ordinary : Term X (TypeForm.inductiveProduct code .universeType).formed.total}
    {data : ContextualData (codomain := (TypeForm.universeType
      (Γ := (Russell.decodeFibrant code.name).family.total)).formed) ordinary}
    (inputs : PositiveApplication domain point branch conversion ordinary data) :
    ApplicationDisplay domain point branch conversion := by
  let applied := data.apply inputs.function inputs.argument
  refine ⟨applied.thenMap inputs.output, ?_⟩
  have witnesses := (congrArg applied.thenMap inputs.output_reads).trans
    (congrArg (fun name => name.thenMap universeCode) (data.application_reads inputs.function inputs.argument))
  refine witnesses.trans ?_
  apply Map.equal_of_apply_eq
  intro d entry
  let erase := (eraseOpening domain point).apply entry
  let member := checkedProof domain point branch conversion
  let selected := decodedArgument branch.parameters code member
  let first := ordinary.name.apply (inputs.argument.ordinary.apply entry).1
  let next := branch.function.name.apply erase
  let supplied := (PositiveData.ordinaryValue ordinary).apply (inputs.argument.ordinary.apply entry)
  let body : TypeForm (Russell.decodeFibrant code.name).family.total := .universeType
  have parameters := congrArg (fun name => name.apply entry) inputs.argument.over
  have functionRead : first = next :=
    (congrArg ordinary.name.apply parameters).trans (congrArg (fun name => name.apply entry) inputs.function_reads)
  have argumentRead : supplied = selected.name.apply erase := congrArg (fun name => name.apply entry) inputs.argument_reads
  have firstAt : (Russell.decodeFibrant code.name).family.projection.apply supplied = first.1 := rfl
  have nextAt : (Russell.decodeFibrant code.name).family.projection.apply (selected.name.apply erase) = next.1 :=
    (decodedArgument_at _ _ member erase).trans (branch.over erase).symm
  exact congrArg Sigma.snd (DependentProduct.evaluate_eq (b := body.formed.projection) functionRead argumentRead firstAt nextAt)

variable (shown : ApplicationDisplay domain point branch conversion)
  (alignment : ReflexiveOperands domain point branch conversion companion reflexivityConversion)

noncomputable def reflexivePredicate : Map P (universalPredicates.{u}).family.total :=
  (displayedPointed domain point).reflexivity.thenMap shown.application

theorem erase_reflexivity :
    (displayedPointed domain point).reflexivity.thenMap (eraseOpening domain point) =
      over.thenMap (binder domain point).refl :=
  Map.equal_of_apply_eq fun entry =>
    (congrArg (relativePointedMap domain point).basedMap.apply ((displayedPointedMap domain point).refl entry)).trans
      ((relativePointedMap domain point).refl entry)

noncomputable abbrev reflexiveCode := companion.app (checkedReflexivity domain point companion reflexivityConversion)

noncomputable abbrev reflexiveName := over.thenMap (reflexiveCode domain point companion reflexivityConversion).name

include alignment in
theorem reflexive_predicate_at :
    (reflexivePredicate domain point branch conversion shown).thenMap (universalPredicates.{u}).family.projection =
      reflexiveName domain point companion reflexivityConversion :=
  (congrArg (displayedPointed domain point).reflexivity.thenMap shown.projects).trans
    ((congrArg (fun name => name.thenMap (branch.app (checkedProof domain point branch conversion)).name)
      (erase_reflexivity domain point)).trans
      (congrArg over.thenMap (motive_at_reflexivity domain point branch conversion companion reflexivityConversion alignment)))

noncomputable def reflexiveBody :
    Map (Russell.decodeFibrant (reflexiveName domain point companion reflexivityConversion)).family.total russellUniverse.{u} :=
  let code := reflexiveName domain point companion reflexivityConversion
  let decode := Russell.decodeFibrant code
  evaluateUniversal (decode.family.projection.thenMap (reflexivePredicate domain point branch conversion shown))
    (Russell.decoded.reindexFamilyMap code).value
    (congrArg decode.family.projection.thenMap
      (reflexive_predicate_at domain point branch conversion companion reflexivityConversion shown alignment).symm)

/-- The written reflexive application is checked in the original
scope and its witness is computed by substituting the real displayed
reflexive proof into the newly read application. -/
noncomputable def reflexiveChecked : CheckedCode host over (reflexiveSource slot domainSource pointSource) :=
  ⟨reflexiveCode domain point companion reflexivityConversion,
    reflexive_reads domain point companion reflexivityConversion,
    abstractWitness (reflexiveName domain point companion reflexivityConversion)
      (reflexiveBody domain point branch conversion companion reflexivityConversion shown alignment)⟩

end DisplayedApplication

section InterpretedMotive

variable (shown : ApplicationDisplay domain point branch conversion)
  (alignment : ReflexiveOperands domain point branch conversion companion reflexivityConversion)
  {methodSource : RawTerm}
  (method : LiftedMember over (reflexiveChecked domain point branch conversion companion reflexivityConversion shown alignment).code
      (reflexiveChecked domain point branch conversion companion reflexivityConversion shown alignment).witness host methodSource)
  (reading : Native domain point branch conversion companion reflexivityConversion alignment
    (reflexiveChecked domain point branch conversion companion reflexivityConversion shown alignment) method)

private theorem native_map_universal {X Y : Context.{u}} (change : Map X Y) (code : Map Y russellUniverse.{u}) :
    (SignatureLexical.decodedMap change code).value.thenMap (Russell.decoded.reindexFamilyMap code).value =
      (Russell.decoded.reindexFamilyMap (change.thenMap code)).value := by
  apply Map.equal_of_apply_eq
  intro d value
  let agreement := congrArg Fibrant.family ((universal.{u}).reindex_compose code change)
  let compare := SignatureLexical.decodedMap change code
  exact Sigma.ext (congrArg code.apply (compare.over value))
    ((Russell.decodeFibrant code).family.realizedMap_value change agreement value)

private theorem cast_member_universal {X : Context.{u}} {first next : Map X russellUniverse.{u}} (same : first = next)
    (value : MemberAt first) :
    (show MemberAt next from same ▸ value).term.name.thenMap (Russell.decoded.reindexFamilyMap next).value =
      value.term.name.thenMap (Russell.decoded.reindexFamilyMap first).value := by
  cases same
  rfl

private theorem decoded_argument_after_cast {X Y : Context.{u}} (change : Map X Y)
    (code : Term Y russellUniverse.{u}) {source : Map X russellUniverse.{u}}
    (same : source = change.thenMap code.name) (member : MemberAt source) :
    (decodedArgument change code (same ▸ member)).name.thenMap (Russell.decoded.reindexFamilyMap code.name).value =
      member.term.name.thenMap (Russell.decoded.reindexFamilyMap source).value :=
  (congrArg (fun map => (show MemberAt (change.thenMap code.name) from same ▸ member).term.name.thenMap map)
    (native_map_universal change code.name)).trans (cast_member_universal same member)

section OperandCompatibility

include conversion reflexivityConversion in
/-- Once the underlying function specializes exactly, the source
conversions force the same proof code at reflexivity. -/
theorem reflexive_proof_code
    (function : (binder domain point).refl.thenMap branch.function.name = companion.function.name) :
    (binder domain point).refl.thenMap (proofCode domain point) = (reflexiveIdentity domain point).code := by
  have parameters : (binder domain point).refl.thenMap branch.parameters = companion.parameters :=
    Map.equal_of_apply_eq fun entry =>
      (branch.over ((binder domain point).refl.apply entry)).symm.trans
        ((congrArg Sigma.fst (congrArg (fun map => map.apply entry) function)).trans (companion.over entry))
  exact (congrArg (binder domain point).refl.thenMap (host.identity.sound conversion)).trans
    ((congrArg (fun map => map.thenMap code.name) parameters).trans (host.identity.sound reflexivityConversion).symm)

/-- Check the compatibility on the two actual native proof values in
the universal decoded family. Exact function substitution already
determines their base parameter and their native code. -/
theorem ReflexiveOperands.ofUniversal
    (function : (binder domain point).refl.thenMap branch.function.name = companion.function.name)
    (proof : (binder domain point).refl.thenMap ((nativeProof domain point).term.name.thenMap
        (Russell.decoded.reindexFamilyMap (proofCode domain point)).value) =
      (reflexiveProof domain point).term.name.thenMap
        (Russell.decoded.reindexFamilyMap (reflexiveIdentity domain point).code).value) :
    ReflexiveOperands domain point branch conversion companion reflexivityConversion := by
  refine ⟨function, ?_⟩
  have parameters : (binder domain point).refl.thenMap branch.parameters = companion.parameters :=
    Map.equal_of_apply_eq fun entry =>
      (branch.over ((binder domain point).refl.apply entry)).symm.trans
        ((congrArg Sigma.fst (congrArg (fun map => map.apply entry) function)).trans (companion.over entry))
  let before := checkedProof domain point branch conversion
  let after := checkedReflexivity domain point companion reflexivityConversion
  have first := decoded_argument_after_cast branch.parameters code (host.identity.sound conversion) (nativeProof domain point)
  have next := decoded_argument_after_cast companion.parameters code (host.identity.sound reflexivityConversion) (reflexiveProof domain point)
  apply Map.equal_of_apply_eq
  intro d entry
  apply (Russell.decoded.reindexLift code.name).ext
  · exact (decodedArgument_at _ _ before ((binder domain point).refl.apply entry)).trans
      ((congrArg (fun map => map.apply entry) parameters).trans (decodedArgument_at _ _ after entry).symm)
  · exact congrArg (fun map => map.apply entry)
      ((congrArg (binder domain point).refl.thenMap first).trans (proof.trans next.symm))

end OperandCompatibility

private theorem preparedMethod_universal {Γ : Context.{u}} {bound : Binder Γ}
    {code : Term bound.scope russellUniverse.{u}} {actual : Map Γ russellUniverse.{u}} {input : MemberAt actual}
    {checked : MemberAt (bound.refl.thenMap code.name)} {data : MotiveJudgement bound}
    {body : SignatureIdentityCompiler.Expr data.code} {converted : SignatureIdentityCompiler.Expr data.method}
    (accepted : host.identity.member input = some checked)
    (prepared : SignatureSurface.Binding.motive host.identity bound code (.member actual input) =
      some ⟨data, body, converted⟩) :
    data.method.thenMap (Russell.decoded.reindexFamilyMap data.code).value =
      checked.term.name.thenMap (Russell.decoded.reindexFamilyMap (bound.refl.thenMap code.name)).value := by
  unfold SignatureSurface.Binding.motive at prepared
  change (host.identity.member (expected := bound.refl.thenMap code.name) input).bind _ = _ at prepared
  rw [accepted, Option.bind_some] at prepared
  cases Option.some.inj prepared
  exact congrArg checked.term.name.thenMap (native_map_universal bound.refl code.name)

theorem original_method :
    reading.reading.data.method.thenMap (Russell.decoded.reindexFamilyMap reading.reading.data.code).value =
      method.member.term.name.thenMap (Russell.decoded.reindexFamilyMap (reflexiveCode domain point companion reflexivityConversion).name).value := by
  have prepared := reading.reading.prepared
  rw [reading.original] at prepared
  exact (preparedMethod_universal reading.converted prepared).trans (cast_member_universal _ method.member)

abbrev originalMotive := reading.reading.data.decoded.motive

def relativeMotive : Motive.{u+1,u+1,u+1} (relativePointed domain point) where
  total := (originalMotive domain point branch conversion companion reflexivityConversion shown alignment method reading).over.pullback (relativePointedMap domain point).basedMap
  over := (originalMotive domain point branch conversion companion reflexivityConversion shown alignment method reading).over.pullbackProjection (relativePointedMap domain point).basedMap
  kan := ((originalMotive domain point branch conversion companion reflexivityConversion shown alignment method reading).over.pullbackLift
    (relativePointedMap domain point).basedMap).liftKan (originalMotive domain point branch conversion companion reflexivityConversion shown alignment method reading).kan
  method := {
    apply entry := ⟨((relativePointed domain point).reflValue entry, (originalMotive domain point branch conversion companion reflexivityConversion shown alignment method reading).method.apply (over.apply entry)),
      ((originalMotive domain point branch conversion companion reflexivityConversion shown alignment method reading).atMethod _).trans ((relativePointedMap domain point).refl entry).symm⟩
    natural entry sub := Subtype.ext (Prod.ext ((relativePointed domain point).reflexivity.natural entry sub)
      (((originalMotive domain point branch conversion companion reflexivityConversion shown alignment method reading).method.natural (over.apply entry) sub).trans
        (congrArg (originalMotive domain point branch conversion companion reflexivityConversion shown alignment method reading).method.apply (over.natural entry sub)))) }
  atMethod _ := rfl

def relativeMotiveMap :
    MotiveMap (relativePointedMap domain point) (relativeMotive domain point branch conversion companion reflexivityConversion shown alignment method reading) (originalMotive domain point branch conversion companion reflexivityConversion shown alignment method reading) :=
  ⟨(originalMotive domain point branch conversion companion reflexivityConversion shown alignment method reading).over.pullbackFamilyMap (relativePointedMap domain point).basedMap,
    ((originalMotive domain point branch conversion companion reflexivityConversion shown alignment method reading).over.pullbackLift (relativePointedMap domain point).basedMap).liftKan_preserves
      (originalMotive domain point branch conversion companion reflexivityConversion shown alignment method reading).kan, fun _ => rfl⟩

noncomputable abbrev joint :=
  JointMotive (relativePointed domain point) (pointPredicate domain) point.lift
    (fun entry => congrArg (fun name => name.apply entry) point.projects) (relativeMotive domain point branch conversion companion reflexivityConversion shown alignment method reading)

noncomputable abbrev atReflexivity :=
  jointMethod (relativePointed domain point) (pointPredicate domain) point.lift
    (fun entry => congrArg (fun name => name.apply entry) point.projects) (relativeMotive domain point branch conversion companion reflexivityConversion shown alignment method reading)

noncomputable def nativeValue :
    Map (joint domain point branch conversion companion reflexivityConversion shown alignment method reading) (originalMotive domain point branch conversion companion reflexivityConversion shown alignment method reading).total :=
  ((relativeMotive domain point branch conversion companion reflexivityConversion shown alignment method reading).over.pullbackForget (displayedPointedMap domain point).basedMap).thenMap
    (relativeMotiveMap domain point branch conversion companion reflexivityConversion shown alignment method reading).values.value

noncomputable def nativeMember : Map (joint domain point branch conversion companion reflexivityConversion shown alignment method reading) Russell.decoded.{u}.total :=
  (nativeValue domain point branch conversion companion reflexivityConversion shown alignment method reading).thenMap (Russell.decoded.reindexFamilyMap reading.reading.data.code).value

noncomputable def endpointPredicate : Map (joint domain point branch conversion companion reflexivityConversion shown alignment method reading) (universalPredicates.{u}).family.total :=
  ((relativeMotive domain point branch conversion companion reflexivityConversion shown alignment method reading).over.pullbackProjection
    (displayedPointedMap domain point).basedMap).thenMap shown.application

theorem endpoint_member_agrees :
    (nativeMember domain point branch conversion companion reflexivityConversion shown alignment method reading).thenMap Russell.decoded.projection =
      (endpointPredicate domain point branch conversion companion reflexivityConversion shown alignment method reading).thenMap (universalPredicates.{u}).family.projection := by
  apply Map.equal_of_apply_eq
  intro d input
  let path := input.val.1
  let raw := (nativeValue domain point branch conversion companion reflexivityConversion shown alignment method reading).apply input
  have based : raw.1 = (eraseOpening domain point).apply path :=
    input.val.2.property.trans (congrArg (relativePointedMap domain point).basedMap.apply input.property)
  have nativeCode := reading.reading.code_exact.trans (congrArg Term.name reading.motive_exact)
  have exactCode := congrArg (fun map => map.apply raw.1) nativeCode
  have shownAt := congrArg (fun map => map.apply path) shown.projects
  exact exactCode.trans ((congrArg
    (branch.app (checkedProof domain point branch conversion)).name.apply based).trans shownAt.symm)

/-- Apply the actual predicate returned by the proof argument to the
actual native motive value at the same lifted proof. -/
noncomputable def motivePredicateCode : Map (joint domain point branch conversion companion reflexivityConversion shown alignment method reading) russellUniverse.{u} :=
  evaluateUniversal (endpointPredicate domain point branch conversion companion reflexivityConversion shown alignment method reading) (nativeMember domain point branch conversion companion reflexivityConversion shown alignment method reading)
    (endpoint_member_agrees domain point branch conversion companion reflexivityConversion shown alignment method reading)

noncomputable def motivePredicate : Fibrant.{u+1,u} (joint domain point branch conversion companion reflexivityConversion shown alignment method reading) :=
  Russell.decodeFibrant (motivePredicateCode domain point branch conversion companion reflexivityConversion shown alignment method reading)

theorem reflexivity_endpoint :
    (atReflexivity domain point branch conversion companion reflexivityConversion shown alignment method reading).thenMap (endpointPredicate domain point branch conversion companion reflexivityConversion shown alignment method reading) =
      reflexivePredicate domain point branch conversion shown := rfl

private noncomputable abbrev result := reflexiveChecked domain point branch conversion companion reflexivityConversion shown alignment

theorem reflexivity_member :
    (atReflexivity domain point branch conversion companion reflexivityConversion shown alignment method reading).thenMap (nativeMember domain point branch conversion companion reflexivityConversion shown alignment method reading) =
      (memberInPrefix over (result domain point branch conversion companion reflexivityConversion shown alignment).code method.member).thenMap
        (readRelativeMember over (result domain point branch conversion companion reflexivityConversion shown alignment).code) := by
  apply Map.equal_of_apply_eq
  intro d entry
  exact (congrArg (fun map => map.apply (over.apply entry)) (original_method domain point branch conversion companion reflexivityConversion shown alignment method reading)).trans
    (congrArg (Russell.decoded.reindexFamilyMap (reflexiveCode domain point companion reflexivityConversion).name).value.apply
      (memberInPrefix_original over (reflexiveCode domain point companion reflexivityConversion) method.member entry)).symm

private theorem evaluate_agrees {X : Context.{u}} {before after : Map X (universalPredicates.{u}).family.total}
    {first next : Map X Russell.decoded.{u}.total}
    (predicate : before = after) (member : first = next)
    (overBefore : first.thenMap Russell.decoded.projection = before.thenMap (universalPredicates.{u}).family.projection)
    (overAfter : next.thenMap Russell.decoded.projection = after.thenMap (universalPredicates.{u}).family.projection) :
    evaluateUniversal before first overBefore = evaluateUniversal after next overAfter := by
  subst after
  subst next
  rfl

private theorem decode_reindex {X Y : Context.{u}} (change : Map X Y) (code : Map Y russellUniverse.{u}) :
    (Russell.decodeFibrant code).reindex change = Russell.decodeFibrant (change.thenMap code) :=
  (universal.{u}).reindex_compose code change

private noncomputable abbrev methodPoint := memberInPrefix over (result domain point branch conversion companion reflexivityConversion shown alignment).code method.member

private noncomputable abbrev resultPredicate :=
  relativePredicate over (result domain point branch conversion companion reflexivityConversion shown alignment).code (result domain point branch conversion companion reflexivityConversion shown alignment).witness

private noncomputable def methodResultValue : Map P (Russell.decodeFibrant (reflexiveName domain point companion reflexivityConversion)).family.total :=
  (decode_reindex over (reflexiveCode domain point companion reflexivityConversion).name) ▸ methodPoint domain point branch conversion companion reflexivityConversion shown alignment method

private theorem method_result_reads :
    (methodResultValue domain point branch conversion companion reflexivityConversion shown alignment method).thenMap (Russell.decoded.reindexFamilyMap (reflexiveName domain point companion reflexivityConversion)).value =
      (methodPoint domain point branch conversion companion reflexivityConversion shown alignment method).thenMap (readRelativeMember over (reflexiveCode domain point companion reflexivityConversion)) := by
  have compare := native_map_universal over (reflexiveCode domain point companion reflexivityConversion).name
  have transport {A : Fibrant.{u+1,u} scope.total} {B : Fibrant.{u+1,u} P}
      (same : A.reindex over = B) (m : Map P (A.reindex over).family.total) :
      (show Map P B.family.total from same ▸ m).thenMap
        (A.family.realizedMap over (congrArg Fibrant.family same)).value =
        m.thenMap (A.family.reindexFamilyMap over).value := by
    cases same
    rfl
  exact (congrArg (methodResultValue domain point branch conversion companion reflexivityConversion shown alignment method).thenMap compare).symm.trans
    (congrArg (fun map => map.thenMap (Russell.decoded.reindexFamilyMap (reflexiveCode domain point companion reflexivityConversion).name).value)
      (transport (decode_reindex over (reflexiveCode domain point companion reflexivityConversion).name) (methodPoint domain point branch conversion companion reflexivityConversion shown alignment method)))

private theorem method_result_parameter :
    (methodResultValue domain point branch conversion companion reflexivityConversion shown alignment method).thenMap (Russell.decodeFibrant (reflexiveName domain point companion reflexivityConversion)).family.projection =
        Map.identityMap P := by
  let agreement := decode_reindex over (reflexiveCode domain point companion reflexivityConversion).name
  let value := methodPoint domain point branch conversion companion reflexivityConversion shown alignment method
  have old : value.thenMap (relativeAmbient over (reflexiveCode domain point companion reflexivityConversion)).family.projection = Map.identityMap P :=
    Map.equal_of_apply_eq (memberInPrefix_parameter over (reflexiveCode domain point companion reflexivityConversion) method.member)
  have cast_projects {A B : Fibrant.{u+1,u} P} (s : A = B) (m : Map P A.family.total) :
      (show Map P B.family.total from s ▸ m).thenMap B.family.projection = m.thenMap A.family.projection := by
    cases s
    rfl
  exact (cast_projects agreement value).trans old

theorem reflexivity_predicate_code :
    (atReflexivity domain point branch conversion companion reflexivityConversion shown alignment method reading).thenMap (motivePredicateCode domain point branch conversion companion reflexivityConversion shown alignment method reading) =
      (methodPoint domain point branch conversion companion reflexivityConversion shown alignment method).thenMap
        ((result domain point branch conversion companion reflexivityConversion shown alignment).witness.apply (relativeAmbient over (reflexiveCode domain point companion reflexivityConversion)).family.projection
          (readRelativeMember over (reflexiveCode domain point companion reflexivityConversion))
          (SignatureKaposiKovacsDisplayedSmallIdentity.readRelativeMember_parameter over (reflexiveCode domain point companion reflexivityConversion))) := by
  let reflexivity := atReflexivity domain point branch conversion companion reflexivityConversion shown alignment method reading
  let member := methodResultValue domain point branch conversion companion reflexivityConversion shown alignment method
  let shownAt := reflexivePredicate domain point branch conversion shown
  let actual := reflexiveName domain point companion reflexivityConversion
  let ordinary := Russell.decodeFibrant actual
  let selected := methodPoint domain point branch conversion companion reflexivityConversion shown alignment method
  let value := readRelativeMember over (reflexiveCode domain point companion reflexivityConversion)
  let ambient := relativeAmbient over (reflexiveCode domain point companion reflexivityConversion)
  let witness := (result domain point branch conversion companion reflexivityConversion shown alignment).witness
  have localParameters : member.thenMap ordinary.family.projection = Map.identityMap P :=
    method_result_parameter domain point branch conversion companion reflexivityConversion shown alignment method
  have oldParameters : selected.thenMap ambient.family.projection = Map.identityMap P :=
    Map.equal_of_apply_eq (memberInPrefix_parameter over (reflexiveCode domain point companion reflexivityConversion) method.member)
  have localMember := method_result_reads domain point branch conversion companion reflexivityConversion shown alignment method
  have displayedAt : reflexivity.thenMap (endpointPredicate domain point branch conversion companion reflexivityConversion shown alignment method reading) =
      (member.thenMap ordinary.family.projection).thenMap shownAt :=
    (reflexivity_endpoint domain point branch conversion companion reflexivityConversion shown alignment method reading).trans (congrArg (fun name => name.thenMap shownAt) localParameters.symm)
  have actualMember : reflexivity.thenMap (nativeMember domain point branch conversion companion reflexivityConversion shown alignment method reading) =
      member.thenMap (Russell.decoded.reindexFamilyMap actual).value :=
    (reflexivity_member domain point branch conversion companion reflexivityConversion shown alignment method reading).trans localMember.symm
  have computed := evaluate_agrees displayedAt actualMember
    (congrArg reflexivity.thenMap (endpoint_member_agrees domain point branch conversion companion reflexivityConversion shown alignment method reading))
    (congrArg member.thenMap (congrArg ordinary.family.projection.thenMap (reflexive_predicate_at domain point branch conversion companion reflexivityConversion shown alignment).symm))
  have original := abstractWitness_apply actual (reflexiveBody domain point branch conversion companion reflexivityConversion shown alignment) (Map.identityMap P) member localParameters
  have substituted := witness.apply_substitute selected ambient.family.projection value
    (SignatureKaposiKovacsDisplayedSmallIdentity.readRelativeMember_parameter over (reflexiveCode domain point companion reflexivityConversion))
  have apply_exact {parameters next : Map P P} {before after : Map P Russell.decoded.{u}.total}
      (maps : parameters = next) (values : before = after)
      (fits : before.thenMap Russell.decoded.projection = parameters.thenMap actual)
      (later : after.thenMap Russell.decoded.projection = next.thenMap actual) :
      witness.apply parameters before fits = witness.apply next after later := by
    subst next
    subst after
    rfl
  exact computed.trans (original.symm.trans ((apply_exact oldParameters.symm localMember _ _).trans substituted))

theorem reflexivity_predicate :
    (motivePredicate domain point branch conversion companion reflexivityConversion shown alignment method reading).reindex (atReflexivity domain point branch conversion companion reflexivityConversion shown alignment method reading) =
      (resultPredicate domain point branch conversion companion reflexivityConversion shown alignment).reindex (methodPoint domain point branch conversion companion reflexivityConversion shown alignment method) :=
  (decode_reindex _ _).trans ((congrArg Russell.decodeFibrant
    (reflexivity_predicate_code domain point branch conversion companion reflexivityConversion shown alignment method reading)).trans (decode_reindex _ _).symm)

private theorem castTotal_over {X Y : Context.{u}} {A B : Fibrant.{u+1,u} Y} (same : A = B)
    (value : Map X A.family.total) :
    (show Map X B.family.total from same ▸ value).thenMap B.family.projection = value.thenMap A.family.projection := by
  cases same
  rfl

private noncomputable def oldMethodSection :
    Map P ((resultPredicate domain point branch conversion companion reflexivityConversion shown alignment).reindex
      (methodPoint domain point branch conversion companion reflexivityConversion shown alignment method)).family.total :=
  liftMap ((resultPredicate domain point branch conversion companion reflexivityConversion shown alignment).family.reindexLift
    (methodPoint domain point branch conversion companion reflexivityConversion shown alignment method)) (Map.identityMap P) method.lift
    (fun entry => congrArg (fun map => map.apply entry) method.projects)

private theorem oldMethodSection_projects :
    (oldMethodSection domain point branch conversion companion reflexivityConversion shown alignment method).thenMap ((resultPredicate domain point branch conversion companion reflexivityConversion shown alignment).reindex
      (methodPoint domain point branch conversion companion reflexivityConversion shown alignment method)).family.projection = Map.identityMap P := by
  apply Map.equal_of_apply_eq
  intro d entry
  exact ((resultPredicate domain point branch conversion companion reflexivityConversion shown alignment).family.reindexLift
    (methodPoint domain point branch conversion companion reflexivityConversion shown alignment method)).lift_parameter entry (method.lift.apply entry)
      (congrArg (fun map => map.apply entry) method.projects)

private noncomputable def methodSection :
    Map P ((motivePredicate domain point branch conversion companion reflexivityConversion shown alignment method reading).reindex
      (atReflexivity domain point branch conversion companion reflexivityConversion shown alignment method reading)).family.total :=
  (reflexivity_predicate domain point branch conversion companion reflexivityConversion shown alignment method reading).symm ▸ oldMethodSection domain point branch conversion companion reflexivityConversion shown alignment method

/-- The method in the joint motive is constructed from the actual
displayed method of the source, with its checked reflexivity type. -/
noncomputable def methodWitness : Map P (motivePredicate domain point branch conversion companion reflexivityConversion shown alignment method reading).family.total :=
  (methodSection domain point branch conversion companion reflexivityConversion shown alignment method reading).thenMap
    ((motivePredicate domain point branch conversion companion reflexivityConversion shown alignment method reading).family.reindexFamilyMap
      (atReflexivity domain point branch conversion companion reflexivityConversion shown alignment method reading)).value

theorem methodWitness_projects :
    (methodWitness domain point branch conversion companion reflexivityConversion shown alignment method reading).thenMap (motivePredicate domain point branch conversion companion reflexivityConversion shown alignment method reading).family.projection =
      atReflexivity domain point branch conversion companion reflexivityConversion shown alignment method reading := by
  have atParameter := (castTotal_over (reflexivity_predicate domain point branch conversion companion reflexivityConversion shown alignment method reading).symm
    (oldMethodSection domain point branch conversion companion reflexivityConversion shown alignment method)).trans (oldMethodSection_projects domain point branch conversion companion reflexivityConversion shown alignment method)
  apply Map.equal_of_apply_eq
  intro d entry
  let reflexivity := atReflexivity domain point branch conversion companion reflexivityConversion shown alignment method reading
  let value := (methodSection domain point branch conversion companion reflexivityConversion shown alignment method reading).apply entry
  exact (((motivePredicate domain point branch conversion companion reflexivityConversion shown alignment method reading).family.reindexFamilyMap reflexivity).over value).trans
    (congrArg reflexivity.apply (congrArg (fun map => map.apply entry) atParameter))

noncomputable def displayedMotive :
    MotiveDisplay (relativePointed domain point) (pointPredicate domain) point.lift (fun entry => congrArg (fun name => name.apply entry) point.projects)
      (relativeMotive domain point branch conversion companion reflexivityConversion shown alignment method reading) :=
  ⟨motivePredicate domain point branch conversion companion reflexivityConversion shown alignment method reading, methodWitness domain point branch conversion companion reflexivityConversion shown alignment method reading,
    fun entry => congrArg (fun map => map.apply entry) (methodWitness_projects domain point branch conversion companion reflexivityConversion shown alignment method reading)⟩

noncomputable abbrev totalMotive :=
  (displayedMotive domain point branch conversion companion reflexivityConversion shown alignment method reading).totalMotive

noncomputable abbrev eraseMotive :=
  (displayedMotive domain point branch conversion companion reflexivityConversion shown alignment method reading).motiveProjection

/-- A full displayed computation path, natural in the actual
displayed prefix and calculated using the chosen Kan operations. -/
noncomputable def displayedBeta : Map P (totalMotive domain point branch conversion companion reflexivityConversion shown alignment method reading).betaLine.displayed.total where
  apply entry := ⟨entry, (totalMotive domain point branch conversion companion reflexivityConversion shown alignment method reading).betaMember entry⟩
  natural entry sub := Sigma.ext rfl (PathLine.Member.heq_value rfl
    ((totalMotive domain point branch conversion companion reflexivityConversion shown alignment method reading).beta_natural entry sub))

theorem displayedBeta_projects {d : Nat} (entry : P.At d) :
    let value := ((displayedBeta domain point branch conversion companion reflexivityConversion shown alignment method reading).apply entry).2.value
    (relativeMotiveMap domain point branch conversion companion reflexivityConversion shown alignment method reading).values.value.apply
      ((eraseMotive domain point branch conversion companion reflexivityConversion shown alignment method reading).values.value.apply value) =
      reading.reading.data.betaLineValue (reading.reading.data.computation.apply (over.apply entry)) :=
  (congrArg (relativeMotiveMap domain point branch conversion companion reflexivityConversion shown alignment method reading).values.value.apply
    ((eraseMotive domain point branch conversion companion reflexivityConversion shown alignment method reading).beta entry)).trans
    (((relativeMotiveMap domain point branch conversion companion reflexivityConversion shown alignment method reading).beta entry).trans
      (reading.reading.data.computation_line (over.apply entry)).symm)

theorem displayedBeta_faces {d : Nat} (entry : P.At d) :
    let displayed := totalMotive domain point branch conversion companion reflexivityConversion shown alignment method reading
    let value := ((displayedBeta domain point branch conversion companion reflexivityConversion shown alignment method reading).apply entry).2.value
    displayed.total.restrict value (CubeSub.close false) = displayed.eliminate ((displayedPointed domain point).reflValue entry) ∧
    displayed.total.restrict value (CubeSub.close true) = (methodWitness domain point branch conversion companion reflexivityConversion shown alignment method reading).apply entry :=
  ⟨(totalMotive domain point branch conversion companion reflexivityConversion shown alignment method reading).beta_lower entry,
    (totalMotive domain point branch conversion companion reflexivityConversion shown alignment method reading).beta_upper entry⟩

theorem displayedBeta_substitution {Q : Context.{u}} (change : Map Q P) {d : Nat} (entry : Q.At d) :
    let displayed := totalMotive domain point branch conversion companion reflexivityConversion shown alignment method reading
    let value := (displayed.reindexMap change).values.value.apply ((displayed.reindex change).beta entry)
    (relativeMotiveMap domain point branch conversion companion reflexivityConversion shown alignment method reading).values.value.apply
      ((eraseMotive domain point branch conversion companion reflexivityConversion shown alignment method reading).values.value.apply value) =
      reading.reading.data.betaLineValue (reading.reading.data.computation.apply ((change.thenMap over).apply entry)) :=
  (congrArg (fun value => (relativeMotiveMap domain point branch conversion companion reflexivityConversion shown alignment method reading).values.value.apply
    ((eraseMotive domain point branch conversion companion reflexivityConversion shown alignment method reading).values.value.apply value))
    ((totalMotive domain point branch conversion companion reflexivityConversion shown alignment method reading).beta_reindex change entry)).trans
    (displayedBeta_projects domain point branch conversion companion reflexivityConversion shown alignment method reading (change.apply entry))

end InterpretedMotive

end NativeApplication

end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedProofMotive
