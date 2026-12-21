import CubicalSignatureKaposiKovacsDisplayedVaryingJ
import CubicalSignatureKaposiKovacsDisplayedDerivedPositive

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedCompoundJ

open SignatureIdentityCompiler (Context Binder MotiveJudgement)
open SignatureSurface (Term MemberAt Synthesized)
open SignatureLexicalTypeClosure (Value TypeForm)
open SignatureLargeApplication (Over weakenTerm decodedArgument decodedArgument_at)
open SignatureKaposiKovacsSyntax
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode CodeWitness ScopeWeakening)
open SignatureKaposiKovacsDisplayedSmallIdentity (LiftedMember memberInPrefix readRelativeMember relativeAmbient relativePredicate
  memberInPrefix_parameter memberInPrefix_original)
open SignatureKaposiKovacsDisplayedDerivedJ (binder relativePointed relativePointedMap pointPredicate displayedPointed displayedPointedMap)
open SignatureKaposiKovacsDisplayedTermIdentity (BasedRead readBased memberBeta_replay)
open SignatureKaposiKovacsDisplayedRulesJ (liftedPointed pointedProjection JointMotive jointMethod MotiveDisplay)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open SignatureKaposiKovacsDisplayedVaryingJ (universal universalPredicates promote evaluateUniversal evaluateUniversal_promote)
open SignatureKaposiKovacsDisplayedInfinitaryCodes (abstractWitness abstractWitness_apply)
open SignatureKaposiKovacsDisplayedPositive (PositiveData ContextualData)
open SignatureLargeFormations (Formed)
open BasedIdentity
open BoundSides (CubeSub)

universe u

variable {host : Host.{u}} {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total}
  {domainSource pointSource : RawTerm} (domain : CheckedCode host over domainSource)
  (point : LiftedMember over domain.code domain.witness host pointSource)
  {slot : Nat}

/-- An actual earlier code-valued positive function, in the native
context after intervening declarations and at its checked argument type. -/
structure Head (slot : Nat) where
  origin : Context.{u}
  code : Term origin russellUniverse.{u}
  parameters : Map scope.total origin
  term : Term scope.total (TypeForm.inductiveProduct code .universeType).formed.total
  projects : Over (TypeForm.inductiveProduct code .universeType).formed.projection parameters term
  reads : RawTerm.elaborate host scope (.variable slot) =
    some (.bound ⟨origin, .inductiveProduct code .universeType, parameters⟩ term projects)
  argumentName : parameters.thenMap code.name = domain.code.name

variable (family : Head domain slot)

noncomputable abbrev opened := scope.underMotive (binder domain point)
abbrev forget := (binder domain point).forget
abbrev endpoint := (binder domain point).endpoint

def atPointSource (slot : Nat) (pointSource : RawTerm) : RawTerm :=
  .positiveApply (.variable slot) pointSource

def motiveSource (slot : Nat) : RawTerm :=
  .positiveApply (.variable (slot+2)) (.variable 1)

private def endpointMember : MemberAt ((forget domain point).thenMap domain.code.name) :=
  SignatureLexical.member (forget domain point) domain.code.name (endpoint domain point) (binder domain point).endpoint_over

theorem endpoint_reads :
    RawTerm.elaborate host (opened domain point) (.variable 1) =
      some (.core (.member ((forget domain point).thenMap domain.code.name) (endpointMember domain point))) := rfl

private def startArgument : MemberAt (family.parameters.thenMap family.code.name) :=
  family.argumentName.symm ▸ point.member

private def openedArgument : MemberAt (((forget domain point).thenMap family.parameters).thenMap family.code.name) :=
  (congrArg (forget domain point).thenMap family.argumentName.symm) ▸ endpointMember domain point

private noncomputable abbrev weakenedFamily := weakenTerm (forget domain point) family.term

private theorem weakenedFamily_projects :
    Over (TypeForm.inductiveProduct family.code .universeType).formed.projection
      ((forget domain point).thenMap family.parameters) (weakenedFamily domain point family) :=
  fun input => family.projects ((forget domain point).apply input)

theorem opened_family_reads :
    RawTerm.elaborate host (opened domain point) (.variable (slot+2)) =
      some (.bound ⟨family.origin, .inductiveProduct family.code .universeType, (forget domain point).thenMap family.parameters⟩
        (weakenedFamily domain point family) (weakenedFamily_projects domain point family)) := by
  have found : scope.locals[slot]? = some (.bound ⟨family.origin, .inductiveProduct family.code .universeType, family.parameters⟩
      family.term family.projects) := family.reads
  change (opened domain point).locals[slot+2]? = _
  rw [Scope.underMotive_local, found]
  rfl

private noncomputable def universeCode {X : Context.{u}} : Map (TypeForm.universeType (Γ := X)).formed.total russellUniverse.{u} :=
  ⟨fun value => value.2, fun _ _ => rfl⟩

private noncomputable def applyFamily {X Y : Context.{u}} (code : Term X russellUniverse.{u}) (parameter : Map Y X)
    (fn : Term Y (TypeForm.inductiveProduct code .universeType).formed.total)
    (atPrefix : Over (TypeForm.inductiveProduct code .universeType).formed.projection parameter fn)
    (input : MemberAt (parameter.thenMap code.name)) : Term Y russellUniverse.{u} :=
  (SignatureLargeApplication.apply parameter (TypeForm.universeType (Γ := (Russell.decodeFibrant code.name).family.total)).formed
    fn atPrefix (decodedArgument parameter code input) (decodedArgument_at parameter code input)).follow universeCode

noncomputable def atPointCode : Term scope.total russellUniverse.{u} :=
  applyFamily family.code family.parameters family.term family.projects (startArgument domain point family)

noncomputable def motiveCode : Term (binder domain point).scope russellUniverse.{u} :=
  applyFamily family.code ((forget domain point).thenMap family.parameters) (weakenedFamily domain point family)
    (weakenedFamily_projects domain point family) (openedArgument domain point family)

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

theorem atPoint_reads :
    RawTerm.code host scope (atPointSource slot pointSource) = some (atPointCode domain point family) := by
  obtain ⟨value, actual, supplied, observed, erased, checked⟩ :=
    reading_member domain point.member point.reads family.argumentName.symm
  let input := startArgument domain point family
  let output := Value.applyAt family.parameters (.universeType) family.term family.projects
    (decodedArgument family.parameters family.code input) (decodedArgument_at family.parameters family.code input)
  have read : RawTerm.elaborate host scope (atPointSource slot pointSource) = some output := by
    rw [atPointSource, RawTerm.elaborate, family.reads, observed]
    exact (Value.positiveApply_product_iff host.identity family.parameters family.code .universeType family.term family.projects value output).mpr
      ⟨actual, supplied, input, erased, checked, rfl⟩
  change (RawTerm.elaborate host scope (atPointSource slot pointSource)).bind Host.asCode = _
  rw [read]
  rfl

abbrev openedDomainCode := (forget domain point).thenMap domain.code.name

theorem motive_reads_at
    (reflexive : host.identity.converts (openedDomainCode domain point) (openedDomainCode domain point)) :
    RawTerm.code host (opened domain point) (motiveSource slot) = some (motiveCode domain point family) := by
  let parameters := (forget domain point).thenMap family.parameters
  let input := openedArgument domain point family
  let function := weakenedFamily domain point family
  let projects : Over (TypeForm.inductiveProduct family.code .universeType).formed.projection parameters function :=
    weakenedFamily_projects domain point family
  let output := Value.applyAt parameters .universeType function projects
    (decodedArgument parameters family.code input) (decodedArgument_at parameters family.code input)
  have converts : host.identity.converts ((forget domain point).thenMap domain.code.name) (parameters.thenMap family.code.name) :=
    (congrArg (forget domain point).thenMap family.argumentName.symm) ▸ reflexive
  have checked : host.identity.member (endpointMember domain point) = some input :=
    (host.identity.member_eq_some _ _).mpr ⟨converts, rfl⟩
  have read : RawTerm.elaborate host (opened domain point) (motiveSource slot) = some output := by
    rw [motiveSource, RawTerm.elaborate, opened_family_reads domain point family, endpoint_reads]
    exact (Value.positiveApply_product_iff host.identity parameters family.code .universeType function projects
      (.core (.member _ (endpointMember domain point))) output).mpr
      ⟨_, endpointMember domain point, input, rfl, checked, rfl⟩
  change (RawTerm.elaborate host (opened domain point) (motiveSource slot)).bind Host.asCode = _
  rw [read]
  rfl

theorem motive_reads
    (reflexive : ∀ code : Map (opened domain point).total russellUniverse.{u}, host.identity.converts code code) :
    RawTerm.code host (opened domain point) (motiveSource slot) = some (motiveCode domain point family) :=
  motive_reads_at domain point family (reflexive (openedDomainCode domain point))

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

private theorem checked_argument_reads {X Y : Context.{u}} {code : Term Y russellUniverse.{u}} {change : Map X Y}
    {target : Map X russellUniverse.{u}} (same : target = change.thenMap code.name) (value : MemberAt target) :
    (decodedArgument change code (same ▸ value)).name.thenMap (Russell.decoded.reindexFamilyMap code.name).value =
      value.term.name.thenMap (Russell.decoded.reindexFamilyMap target).value :=
  (congrArg (fun read => (show MemberAt (change.thenMap code.name) from same ▸ value).term.name.thenMap read)
    (native_map_universal change code.name)).trans (cast_member_universal same value)

private theorem native_endpoint_original :
    (endpointMember domain point).term.name.thenMap
      (Russell.decoded.reindexFamilyMap ((forget domain point).thenMap domain.code.name)).value =
      (endpoint domain point).thenMap (Russell.decoded.reindexFamilyMap domain.code.name).value := by
  let change := forget domain point
  let name := endpoint domain point
  have comparison := congrArg (endpointMember domain point).term.name.thenMap (native_map_universal change domain.code.name)
  have selected : (endpointMember domain point).term.name.thenMap (SignatureLexical.decodedMap change domain.code.name).value = name :=
    Map.equal_of_apply_eq (SignatureLexical.member_reads change domain.code.name name (binder domain point).endpoint_over)
  exact comparison.symm.trans (congrArg (fun map => map.thenMap (Russell.decoded.reindexFamilyMap domain.code.name).value) selected)

/-- The opened endpoint and the original point give exactly the same
decoded argument in the earlier function's domain at reflexivity. -/
theorem reflexivity_argument :
    (binder domain point).refl.thenMap
      (decodedArgument ((forget domain point).thenMap family.parameters) family.code (openedArgument domain point family)).name =
      (decodedArgument family.parameters family.code (startArgument domain point family)).name := by
  let original := decodedArgument family.parameters family.code (startArgument domain point family)
  let opened := decodedArgument ((forget domain point).thenMap family.parameters) family.code (openedArgument domain point family)
  let coordinate := (Russell.decoded.reindexFamilyMap family.code.name).value
  have start := checked_argument_reads (code := family.code) (change := family.parameters) family.argumentName.symm point.member
  have ends := checked_argument_reads (code := family.code) (change := (forget domain point).thenMap family.parameters)
    (congrArg (forget domain point).thenMap family.argumentName.symm) (endpointMember domain point)
  have pointAt : (binder domain point).refl.thenMap (endpoint domain point) = point.member.term.name :=
    Map.equal_of_apply_eq (binder domain point).refl_endpoint
  have memberSame : ((binder domain point).refl.thenMap opened.name).thenMap coordinate = original.name.thenMap coordinate :=
    (congrArg (binder domain point).refl.thenMap (ends.trans (native_endpoint_original domain point))).trans
      ((congrArg (fun name => name.thenMap (Russell.decoded.reindexFamilyMap domain.code.name).value) pointAt).trans start.symm)
  apply Map.equal_of_apply_eq
  intro d input
  apply (Russell.decoded.reindexLift family.code.name).ext
  · exact (decodedArgument_at ((forget domain point).thenMap family.parameters) family.code (openedArgument domain point family)
      ((binder domain point).refl.apply input)).trans
      (decodedArgument_at family.parameters family.code (startArgument domain point family) input).symm
  · exact congrArg (fun map => map.apply input) memberSame

theorem motive_at_reflexivity :
    (binder domain point).refl.thenMap (motiveCode domain point family).name = (atPointCode domain point family).name := by
  apply Map.equal_of_apply_eq
  intro d input
  have argument := congrArg (fun map => map.apply input) (reflexivity_argument domain point family)
  let code := family.code
  let body : TypeForm (Russell.decodeFibrant code.name).family.total := .universeType
  let first := decodedArgument ((forget domain point).thenMap family.parameters) code (openedArgument domain point family)
  let next := decodedArgument family.parameters code (startArgument domain point family)
  have firstAt : (Russell.decodeFibrant code.name).family.projection.apply (first.name.apply ((binder domain point).refl.apply input)) =
      (family.term.name.apply input).1 :=
    (decodedArgument_at _ _ (openedArgument domain point family) ((binder domain point).refl.apply input)).trans
      (family.projects input).symm
  have nextAt : (Russell.decodeFibrant code.name).family.projection.apply (next.name.apply input) =
      (family.term.name.apply input).1 :=
    (decodedArgument_at _ _ (startArgument domain point family) input).trans (family.projects input).symm
  exact congrArg Sigma.snd (DependentProduct.evaluate_eq (b := body.formed.projection)
    (first := family.term.name.apply input) (next := family.term.name.apply input) rfl argument firstAt nextAt)

section NativeComputation

variable {methodSource : RawTerm}
  (result : CheckedCode host over (atPointSource slot pointSource))
  (method : LiftedMember over result.code result.witness host methodSource)

theorem original_result : result.code = atPointCode domain point family :=
  Option.some.inj (result.checked.symm.trans (atPoint_reads domain point family))

private theorem method_type :
    result.code.name = (binder domain point).refl.thenMap (motiveCode domain point family).name :=
  (congrArg Term.name (original_result domain point family result)).trans (motive_at_reflexivity domain point family).symm

structure Native where
  reading : BasedRead host scope (binder domain point) (motiveSource slot) methodSource
  motive_exact : reading.code = motiveCode domain point family
  actual : Map scope.total russellUniverse.{u}
  supplied : MemberAt actual
  original : reading.method = .member actual supplied
  converted : host.identity.member (expected := (binder domain point).refl.thenMap reading.code.name) supplied =
    some ((show result.code.name = (binder domain point).refl.thenMap reading.code.name from
      (method_type domain point family result).trans (congrArg (fun code : Term (binder domain point).scope russellUniverse.{u} =>
        (binder domain point).refl.thenMap code.name) motive_exact.symm)) ▸ method.member)

private theorem native_exists
    (reflexive : host.identity.converts (openedDomainCode domain point) (openedDomainCode domain point)) :
    Nonempty (Native domain point family result method) := by
  let name := motiveCode domain point family
  obtain ⟨value, actual, supplied, found, core, checked⟩ :=
    reading_member result method.member method.reads (method_type domain point family result)
  have suppliedAt : (RawTerm.elaborate host scope methodSource).bind Value.eraseCore = some (.member actual supplied) :=
    Option.bind_eq_some_iff.mpr ⟨value, found, core⟩
  have fits : SignatureSurface.Binding.MethodPremise host.identity (binder domain point) name (.member actual supplied) :=
    (host.identity.member_exists supplied).mp ⟨_, checked⟩
  obtain ⟨⟨data, body, typed⟩, prepared⟩ :=
    (SignatureSurface.Binding.motive_succeeds host.identity (binder domain point) name (.member actual supplied)).mpr fits
  exact ⟨⟨⟨name, motive_reads_at domain point family reflexive, .member actual supplied, suppliedAt, data, body, typed, prepared⟩,
    rfl, actual, supplied, rfl, checked⟩⟩

noncomputable def native_at
    (reflexive : host.identity.converts (openedDomainCode domain point) (openedDomainCode domain point)) :
    Native domain point family result method :=
  Classical.choice (native_exists domain point family result method reflexive)

noncomputable def native
    (reflexive : ∀ code : Map (opened domain point).total russellUniverse.{u}, host.identity.converts code code) :
    Native domain point family result method := native_at domain point family result method
  (reflexive (openedDomainCode domain point))

theorem native_beta_reads
    (reflexive : ∀ code : Map (opened domain point).total russellUniverse.{u}, host.identity.converts code code) :
    let reading := (native domain point family result method reflexive).reading
    RawTerm.elaborate host scope (.memberBeta domainSource pointSource (motiveSource slot) methodSource) =
      some (.core (SignatureSurface.Binding.beta reading.data reading.body reading.converted)) :=
  memberBeta_replay domain.checked point.reads (native domain point family result method reflexive).reading

end NativeComputation

section DisplayedFunction

abbrev argumentSpace := (relativePointed domain point).total
noncomputable abbrev displayedArgumentSpace := (pointPredicate domain).family.total

private def castCodeMember {X : Context.{u}} {old new : Map X russellUniverse.{u}} (same : old = new) :
    Map (Russell.decodeFibrant old).family.total (Russell.decodeFibrant new).family.total :=
  same ▸ Map.identityMap _

private theorem castCodeMember_reads {X : Context.{u}} {old new : Map X russellUniverse.{u}} (same : old = new) :
    (castCodeMember same).thenMap (Russell.decoded.reindexFamilyMap new).value =
      (Russell.decoded.reindexFamilyMap old).value := by
  cases same
  rfl

private theorem castCodeMember_over {X : Context.{u}} {old new : Map X russellUniverse.{u}} (same : old = new) :
    (castCodeMember same).thenMap (Russell.decodeFibrant new).family.projection =
      (Russell.decodeFibrant old).family.projection := by
  cases same
  rfl

def nativeArgument : Map (argumentSpace domain point) (Russell.decodeFibrant family.code.name).family.total :=
  (Russell.decodeFibrant domain.code.name).family.reindexFamilyMap over |>.value |>.thenMap
    ((castCodeMember family.argumentName.symm).thenMap (SignatureLexical.decodedMap family.parameters family.code.name).value)

theorem nativeArgument_over :
    (nativeArgument domain point family).thenMap (Russell.decodeFibrant family.code.name).family.projection =
      (relativePointed domain point).over.thenMap (over.thenMap family.parameters) := by
  apply Map.equal_of_apply_eq
  intro d input
  let original := (Russell.decodeFibrant domain.code.name).family.reindexFamilyMap over |>.value |>.apply input
  exact ((SignatureLexical.decodedMap family.parameters family.code.name).over
    ((castCodeMember family.argumentName.symm).apply original)).trans
    (congrArg family.parameters.apply (congrArg (fun name => name.apply original) (castCodeMember_over family.argumentName.symm)))

theorem nativeArgument_member :
    (nativeArgument domain point family).thenMap (Russell.decoded.reindexFamilyMap family.code.name).value =
      readRelativeMember over domain.code :=
  congrArg (fun name => ((Russell.decodeFibrant domain.code.name).family.reindexFamilyMap over).value.thenMap name)
    ((congrArg (castCodeMember family.argumentName.symm).thenMap (native_map_universal family.parameters family.code.name)).trans
      (castCodeMember_reads family.argumentName.symm))

noncomputable def familyCode : Map (argumentSpace domain point) russellUniverse.{u} :=
  let base := (relativePointed domain point).over.thenMap over
  let input := Term.named (nativeArgument domain point family)
  let source := weakenTerm base family.term
  let body : TypeForm (Russell.decodeFibrant family.code.name).family.total := .universeType
  (SignatureLargeApplication.apply (base.thenMap family.parameters) body.formed
    source (fun entry => family.projects (base.apply entry)) input
    (fun entry => congrArg (fun name => name.apply entry) (nativeArgument_over domain point family))).name.thenMap universeCode

private theorem selected_argument {Q : Context.{u}} (atBase : Map Q (argumentSpace domain point))
    (member : Map Q (Russell.decodeFibrant family.code.name).family.total)
    (fits : member.thenMap (Russell.decodeFibrant family.code.name).family.projection =
      (atBase.thenMap (relativePointed domain point).over).thenMap (over.thenMap family.parameters))
    (exactMember : member.thenMap (Russell.decoded.reindexFamilyMap family.code.name).value =
      atBase.thenMap (readRelativeMember over domain.code)) :
    atBase.thenMap (nativeArgument domain point family) = member := by
  apply Map.equal_of_apply_eq
  intro d x
  apply (Russell.decoded.reindexLift family.code.name).ext
  · exact congrArg (fun name => name.apply x) ((congrArg atBase.thenMap (nativeArgument_over domain point family)).trans fits.symm)
  · exact congrArg (fun name => name.apply x) ((congrArg atBase.thenMap (nativeArgument_member domain point family)).trans exactMember.symm)

theorem familyCode_atPoint :
    (relativePointed domain point).point.thenMap (familyCode domain point family) = over.thenMap (atPointCode domain point family).name := by
  let input := decodedArgument family.parameters family.code (startArgument domain point family)
  have original := checked_argument_reads (code := family.code) (change := family.parameters) family.argumentName.symm point.member
  have memberAt : (relativePointed domain point).point.thenMap
      ((Russell.decodeFibrant domain.code.name).family.reindexFamilyMap over).value =
      over.thenMap point.member.term.name :=
    Map.equal_of_apply_eq (memberInPrefix_original over domain.code point.member)
  have chosen := selected_argument domain point family (relativePointed domain point).point (over.thenMap input.name)
    (Map.equal_of_apply_eq (fun entry => (decodedArgument_at _ _ (startArgument domain point family) (over.apply entry)).trans
      (congrArg (fun value => family.parameters.apply (over.apply value)) (memberInPrefix_parameter over domain.code point.member entry)).symm))
    ((congrArg over.thenMap original).trans (congrArg (fun name => name.thenMap (Russell.decoded.reindexFamilyMap domain.code.name).value) memberAt).symm)
  apply Map.equal_of_apply_eq
  intro d entry
  let param := (relativePointed domain point).over.apply ((relativePointed domain point).point.apply entry)
  let left := family.term.name.apply (over.apply param)
  let right := family.term.name.apply (over.apply entry)
  let body : TypeForm (Russell.decodeFibrant family.code.name).family.total := .universeType
  let selected := (nativeArgument domain point family).apply ((relativePointed domain point).point.apply entry)
  let argument := input.name.apply (over.apply entry)
  have sameFn : left = right :=
    congrArg (fun value => family.term.name.apply (over.apply value)) (memberInPrefix_parameter over domain.code point.member entry)
  have leftAt : (Russell.decodeFibrant family.code.name).family.projection.apply selected = left.1 :=
    (congrArg (fun name => name.apply ((relativePointed domain point).point.apply entry)) (nativeArgument_over domain point family)).trans
      (family.projects (over.apply param)).symm
  have rightAt : (Russell.decodeFibrant family.code.name).family.projection.apply argument = right.1 :=
    (decodedArgument_at _ _ (startArgument domain point family) (over.apply entry)).trans (family.projects (over.apply entry)).symm
  exact congrArg Sigma.snd (DependentProduct.evaluate_eq (b := body.formed.projection) sameFn
    (congrArg (fun name => name.apply entry) chosen) leftAt rightAt)

theorem familyCode_opened :
    (relativePointed domain point).endpointMap.thenMap (familyCode domain point family) =
      (relativePointedMap domain point).basedMap.thenMap (motiveCode domain point family).name := by
  let mapped := (relativePointedMap domain point).basedMap
  let endMap := (relativePointed domain point).endpointMap
  let parameters := (forget domain point).thenMap family.parameters
  let input := decodedArgument parameters family.code (openedArgument domain point family)
  have reads := checked_argument_reads (code := family.code) (change := parameters)
    (congrArg (forget domain point).thenMap family.argumentName.symm) (endpointMember domain point)
  have projected : mapped.thenMap (endpoint domain point) = endMap.thenMap (relativePointedMap domain point).values.value :=
    Map.equal_of_apply_eq fun entry => (relativePointedMap domain point).values.value.natural entry.path (CubeSub.close true)
  have chosen := selected_argument domain point family endMap (mapped.thenMap input.name)
    (Map.equal_of_apply_eq (fun entry => (decodedArgument_at parameters family.code (openedArgument domain point family) (mapped.apply entry)).trans
      (congrArg (fun value => family.parameters.apply (over.apply value)) entry.endpoint_at).symm))
    ((congrArg mapped.thenMap (reads.trans (native_endpoint_original domain point))).trans
      (congrArg (fun name => name.thenMap (Russell.decoded.reindexFamilyMap domain.code.name).value) projected))
  apply Map.equal_of_apply_eq
  intro d entry
  let leftParam := (relativePointed domain point).over.apply (endMap.apply entry)
  let left := family.term.name.apply (over.apply leftParam)
  let right := family.term.name.apply (over.apply entry.parameter)
  let body : TypeForm (Russell.decodeFibrant family.code.name).family.total := .universeType
  let selected := (nativeArgument domain point family).apply (endMap.apply entry)
  let argument := input.name.apply (mapped.apply entry)
  have sameFn : left = right := congrArg (fun value => family.term.name.apply (over.apply value)) entry.endpoint_at
  have leftAt : (Russell.decodeFibrant family.code.name).family.projection.apply selected = left.1 :=
    (congrArg (fun name => name.apply (endMap.apply entry)) (nativeArgument_over domain point family)).trans
      (family.projects (over.apply leftParam)).symm
  have rightAt : (Russell.decodeFibrant family.code.name).family.projection.apply argument = right.1 :=
    (decodedArgument_at parameters family.code (openedArgument domain point family) (mapped.apply entry)).trans
      (family.projects (over.apply entry.parameter)).symm
  exact congrArg Sigma.snd (DependentProduct.evaluate_eq (b := body.formed.projection) sameFn
    (congrArg (fun name => name.apply entry) chosen) leftAt rightAt)

/-- The earlier displayed function acts on every decoded argument
with its displayed coordinate, yielding a predicate on its checked
code-valued result. No J motive or method is part of this record. -/
structure DisplayedHead where
  application : Map (displayedArgumentSpace domain) (universalPredicates.{u}).family.total
  projects : application.thenMap (universalPredicates.{u}).family.projection =
    (pointPredicate domain).family.projection.thenMap (familyCode domain point family)

/-- Read a displayed function from an earlier positive field by the
ordinary product application rule. The argument carries the genuine
generic displayed coordinate, and the result projection supplies its
universe predicate. -/
noncomputable def DisplayedHead.ofPositive {X : Context.{u}}
    (ordinary : Term X (TypeForm.inductiveProduct family.code .universeType).formed.total)
    (data : ContextualData (codomain := (TypeForm.universeType
      (Γ := (Russell.decodeFibrant family.code.name).family.total)).formed) ordinary)
    (earlier : Map P X)
    (function : data.FunctionSection earlier)
    (argument : data.DomainSection (((pointPredicate domain).family.projection.thenMap
      (relativePointed domain point).over).thenMap earlier))
    (function_reads : earlier.thenMap ordinary.name = over.thenMap family.term.name)
    (argument_reads : argument.ordinary.thenMap (PositiveData.ordinaryValue ordinary) =
      (pointPredicate domain).family.projection.thenMap (nativeArgument domain point family))
    (output : Map data.evaluated.total (universalPredicates.{u}).family.total)
    (output_reads : output.thenMap (universalPredicates.{u}).family.projection = data.ordinaryResult.thenMap universeCode) :
    DisplayedHead domain point family := by
  let parameter := (pointPredicate domain).family.projection.thenMap (relativePointed domain point).over
  let applied := data.apply (function.substitute data parameter) argument
  refine ⟨applied.thenMap output, ?_⟩
  have witnesses := (congrArg applied.thenMap output_reads).trans
    (congrArg (fun name => name.thenMap universeCode) (data.application_reads (function.substitute data parameter) argument))
  refine witnesses.trans ?_
  apply Map.equal_of_apply_eq
  intro d entry
  let given := (pointPredicate domain).family.projection.apply entry
  let value := (nativeArgument domain point family).apply given
  let first := ordinary.name.apply (earlier.apply (parameter.apply entry))
  let next := family.term.name.apply (over.apply (parameter.apply entry))
  let left := (PositiveData.ordinaryValue ordinary).apply (argument.ordinary.apply entry)
  let body : TypeForm (Russell.decodeFibrant family.code.name).family.total := .universeType
  have params := congrArg (fun name => name.apply entry) argument.over
  have readFn : (ordinary.name.apply (argument.ordinary.apply entry).1) = next :=
    (congrArg ordinary.name.apply params).trans (congrArg (fun name => name.apply (parameter.apply entry)) function_reads)
  have readArg : left = value := congrArg (fun name => name.apply entry) argument_reads
  have nativeAt : (Russell.decodeFibrant family.code.name).family.projection.apply value = next.1 :=
    (congrArg (fun name => name.apply given) (nativeArgument_over domain point family)).trans
      (family.projects (over.apply (parameter.apply entry))).symm
  have argumentAt : (Russell.decodeFibrant family.code.name).family.projection.apply left =
      (ordinary.name.apply (argument.ordinary.apply entry).1).1 := rfl
  exact congrArg Sigma.snd (DependentProduct.evaluate_eq (b := body.formed.projection) readFn readArg argumentAt nativeAt)

variable (shown : DisplayedHead domain point family)

noncomputable def atPointPredicate : Map P (universalPredicates.{u}).family.total :=
  point.lift.thenMap shown.application

theorem atPointPredicate_over :
    (atPointPredicate domain point family shown).thenMap (universalPredicates.{u}).family.projection =
      over.thenMap (atPointCode domain point family).name := by
  have first := congrArg point.lift.thenMap shown.projects
  have next := congrArg (fun name => name.thenMap (familyCode domain point family)) point.projects
  exact first.trans (next.trans (familyCode_atPoint domain point family))

noncomputable abbrev resultName := over.thenMap (atPointCode domain point family).name

noncomputable def atPointBody : Map (Russell.decodeFibrant (resultName domain point family)).family.total russellUniverse.{u} :=
  let found := atPointPredicate domain point family shown
  let actual := Russell.decodeFibrant (resultName domain point family)
  evaluateUniversal (actual.family.projection.thenMap found) (Russell.decoded.reindexFamilyMap (resultName domain point family)).value
    (congrArg actual.family.projection.thenMap (atPointPredicate_over domain point family shown).symm)

noncomputable def atPointChecked : CheckedCode host over (atPointSource slot pointSource) :=
  ⟨atPointCode domain point family, atPoint_reads domain point family,
    abstractWitness (resultName domain point family) (atPointBody domain point family shown)⟩

end DisplayedFunction

section InterpretedMotive

variable (shown : DisplayedHead domain point family)
  {methodSource : RawTerm}
  (method : LiftedMember over (atPointChecked domain point family shown).code
      (atPointChecked domain point family shown).witness host methodSource)
  (reading : Native domain point family (atPointChecked domain point family shown) method)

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
      method.member.term.name.thenMap (Russell.decoded.reindexFamilyMap (atPointCode domain point family).name).value := by
  have prepared := reading.reading.prepared
  rw [reading.original] at prepared
  exact (preparedMethod_universal reading.converted prepared).trans (cast_member_universal _ method.member)

abbrev originalMotive := reading.reading.data.decoded.motive

def relativeMotive : Motive.{u+1,u+1,u+1} (relativePointed domain point) where
  total := (originalMotive domain point family shown method reading).over.pullback (relativePointedMap domain point).basedMap
  over := (originalMotive domain point family shown method reading).over.pullbackProjection (relativePointedMap domain point).basedMap
  kan := ((originalMotive domain point family shown method reading).over.pullbackLift
    (relativePointedMap domain point).basedMap).liftKan (originalMotive domain point family shown method reading).kan
  method := {
    apply entry := ⟨((relativePointed domain point).reflValue entry, (originalMotive domain point family shown method reading).method.apply (over.apply entry)),
      ((originalMotive domain point family shown method reading).atMethod _).trans ((relativePointedMap domain point).refl entry).symm⟩
    natural entry sub := Subtype.ext (Prod.ext ((relativePointed domain point).reflexivity.natural entry sub)
      (((originalMotive domain point family shown method reading).method.natural (over.apply entry) sub).trans
        (congrArg (originalMotive domain point family shown method reading).method.apply (over.natural entry sub)))) }
  atMethod _ := rfl

def relativeMotiveMap :
    MotiveMap (relativePointedMap domain point) (relativeMotive domain point family shown method reading) (originalMotive domain point family shown method reading) :=
  ⟨(originalMotive domain point family shown method reading).over.pullbackFamilyMap (relativePointedMap domain point).basedMap,
    ((originalMotive domain point family shown method reading).over.pullbackLift (relativePointedMap domain point).basedMap).liftKan_preserves
      (originalMotive domain point family shown method reading).kan, fun _ => rfl⟩

noncomputable abbrev joint :=
  JointMotive (relativePointed domain point) (pointPredicate domain) point.lift
    (fun entry => congrArg (fun name => name.apply entry) point.projects) (relativeMotive domain point family shown method reading)

noncomputable abbrev atReflexivity :=
  jointMethod (relativePointed domain point) (pointPredicate domain) point.lift
    (fun entry => congrArg (fun name => name.apply entry) point.projects) (relativeMotive domain point family shown method reading)

noncomputable def nativeValue :
    Map (joint domain point family shown method reading) (originalMotive domain point family shown method reading).total :=
  ((relativeMotive domain point family shown method reading).over.pullbackForget (displayedPointedMap domain point).basedMap).thenMap
    (relativeMotiveMap domain point family shown method reading).values.value

noncomputable def nativeMember : Map (joint domain point family shown method reading) Russell.decoded.{u}.total :=
  (nativeValue domain point family shown method reading).thenMap (Russell.decoded.reindexFamilyMap reading.reading.data.code).value

noncomputable def endpointPredicate : Map (joint domain point family shown method reading) (universalPredicates.{u}).family.total :=
  ((relativeMotive domain point family shown method reading).over.pullbackProjection
    (displayedPointedMap domain point).basedMap).thenMap
      ((displayedPointed domain point).endpointMap.thenMap shown.application)

theorem endpoint_member_agrees :
    (nativeMember domain point family shown method reading).thenMap Russell.decoded.projection =
      (endpointPredicate domain point family shown method reading).thenMap (universalPredicates.{u}).family.projection := by
  apply Map.equal_of_apply_eq
  intro d input
  let path := input.val.1
  let raw := (nativeValue domain point family shown method reading).apply input
  let intermediate := (displayedPointedMap domain point).basedMap.apply path
  have based : raw.1 = (relativePointedMap domain point).basedMap.apply intermediate :=
    input.val.2.property.trans (congrArg (relativePointedMap domain point).basedMap.apply input.property)
  have nativeCode := reading.reading.code_exact.trans (congrArg Term.name reading.motive_exact)
  have exactCode : reading.reading.data.code.apply raw.1 = (motiveCode domain point family).name.apply raw.1 :=
    congrArg (fun map => map.apply raw.1) nativeCode
  have opened := congrArg (fun map => map.apply intermediate) (familyCode_opened domain point family)
  have projected := (pointPredicate domain).family.projection.natural path.path (CubeSub.close true)
  have shownAt := congrArg (fun map => map.apply ((displayedPointed domain point).endpointMap.apply path)) shown.projects
  exact exactCode.trans ((congrArg (motiveCode domain point family).name.apply based).trans
    (opened.symm.trans ((congrArg (familyCode domain point family).apply projected).trans shownAt.symm)))

/-- Evaluate the displayed earlier function at the actual lifted
endpoint, then read this result predicate on the native motive value. -/
noncomputable def motivePredicateCode : Map (joint domain point family shown method reading) russellUniverse.{u} :=
  evaluateUniversal (endpointPredicate domain point family shown method reading) (nativeMember domain point family shown method reading)
    (endpoint_member_agrees domain point family shown method reading)

noncomputable def motivePredicate : Fibrant.{u+1,u} (joint domain point family shown method reading) :=
  Russell.decodeFibrant (motivePredicateCode domain point family shown method reading)

theorem reflexivity_endpoint :
    (atReflexivity domain point family shown method reading).thenMap (endpointPredicate domain point family shown method reading) =
      atPointPredicate domain point family shown :=
  Map.equal_of_apply_eq fun entry => congrArg shown.application.apply
    (restrict_weaken_close (displayedPointed domain point).total (point.lift.apply entry) true)

private noncomputable abbrev result := atPointChecked domain point family shown

theorem reflexivity_member :
    (atReflexivity domain point family shown method reading).thenMap (nativeMember domain point family shown method reading) =
      (memberInPrefix over (result domain point family shown).code method.member).thenMap
        (readRelativeMember over (result domain point family shown).code) := by
  apply Map.equal_of_apply_eq
  intro d entry
  exact (congrArg (fun map => map.apply (over.apply entry)) (original_method domain point family shown method reading)).trans
    (congrArg (Russell.decoded.reindexFamilyMap (atPointCode domain point family).name).value.apply
      (memberInPrefix_original over (atPointCode domain point family) method.member entry)).symm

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

private noncomputable abbrev methodPoint := memberInPrefix over (result domain point family shown).code method.member

private noncomputable abbrev resultPredicate :=
  relativePredicate over (result domain point family shown).code (result domain point family shown).witness

private noncomputable def methodResultValue : Map P (Russell.decodeFibrant (resultName domain point family)).family.total :=
  (decode_reindex over (atPointCode domain point family).name) ▸ methodPoint domain point family shown method

private theorem method_result_reads :
    (methodResultValue domain point family shown method).thenMap (Russell.decoded.reindexFamilyMap (resultName domain point family)).value =
      (methodPoint domain point family shown method).thenMap (readRelativeMember over (atPointCode domain point family)) := by
  have compare := native_map_universal over (atPointCode domain point family).name
  have transport {A : Fibrant.{u+1,u} scope.total} {B : Fibrant.{u+1,u} P}
      (same : A.reindex over = B) (m : Map P (A.reindex over).family.total) :
      (show Map P B.family.total from same ▸ m).thenMap
        (A.family.realizedMap over (congrArg Fibrant.family same)).value =
        m.thenMap (A.family.reindexFamilyMap over).value := by
    cases same
    rfl
  exact (congrArg (methodResultValue domain point family shown method).thenMap compare).symm.trans
    (congrArg (fun map => map.thenMap (Russell.decoded.reindexFamilyMap (atPointCode domain point family).name).value)
      (transport (decode_reindex over (atPointCode domain point family).name) (methodPoint domain point family shown method)))

private theorem method_result_parameter :
    (methodResultValue domain point family shown method).thenMap (Russell.decodeFibrant (resultName domain point family)).family.projection =
        Map.identityMap P := by
  let agreement := decode_reindex over (atPointCode domain point family).name
  let value := methodPoint domain point family shown method
  have old : value.thenMap (relativeAmbient over (atPointCode domain point family)).family.projection = Map.identityMap P :=
    Map.equal_of_apply_eq (memberInPrefix_parameter over (atPointCode domain point family) method.member)
  have cast_projects {A B : Fibrant.{u+1,u} P} (s : A = B) (m : Map P A.family.total) :
      (show Map P B.family.total from s ▸ m).thenMap B.family.projection = m.thenMap A.family.projection := by
    cases s
    rfl
  exact (cast_projects agreement value).trans old

theorem reflexivity_predicate_code :
    (atReflexivity domain point family shown method reading).thenMap (motivePredicateCode domain point family shown method reading) =
      (methodPoint domain point family shown method).thenMap
        ((result domain point family shown).witness.apply (relativeAmbient over (atPointCode domain point family)).family.projection
          (readRelativeMember over (atPointCode domain point family))
          (SignatureKaposiKovacsDisplayedSmallIdentity.readRelativeMember_parameter over (atPointCode domain point family))) := by
  let reflexivity := atReflexivity domain point family shown method reading
  let member := methodResultValue domain point family shown method
  let shownAt := atPointPredicate domain point family shown
  let actual := resultName domain point family
  let ordinary := Russell.decodeFibrant actual
  let selected := methodPoint domain point family shown method
  let value := readRelativeMember over (atPointCode domain point family)
  let ambient := relativeAmbient over (atPointCode domain point family)
  let witness := (result domain point family shown).witness
  have localParameters : member.thenMap ordinary.family.projection = Map.identityMap P :=
    method_result_parameter domain point family shown method
  have oldParameters : selected.thenMap ambient.family.projection = Map.identityMap P :=
    Map.equal_of_apply_eq (memberInPrefix_parameter over (atPointCode domain point family) method.member)
  have localMember := method_result_reads domain point family shown method
  have displayedAt : reflexivity.thenMap (endpointPredicate domain point family shown method reading) =
      (member.thenMap ordinary.family.projection).thenMap shownAt :=
    (reflexivity_endpoint domain point family shown method reading).trans (congrArg (fun name => name.thenMap shownAt) localParameters.symm)
  have actualMember : reflexivity.thenMap (nativeMember domain point family shown method reading) =
      member.thenMap (Russell.decoded.reindexFamilyMap actual).value :=
    (reflexivity_member domain point family shown method reading).trans localMember.symm
  have computed := evaluate_agrees displayedAt actualMember
    (congrArg reflexivity.thenMap (endpoint_member_agrees domain point family shown method reading))
    (congrArg member.thenMap (congrArg ordinary.family.projection.thenMap (atPointPredicate_over domain point family shown).symm))
  have original := abstractWitness_apply actual (atPointBody domain point family shown) (Map.identityMap P) member localParameters
  have substituted := witness.apply_substitute selected ambient.family.projection value
    (SignatureKaposiKovacsDisplayedSmallIdentity.readRelativeMember_parameter over (atPointCode domain point family))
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
    (motivePredicate domain point family shown method reading).reindex (atReflexivity domain point family shown method reading) =
      (resultPredicate domain point family shown).reindex (methodPoint domain point family shown method) :=
  (decode_reindex _ _).trans ((congrArg Russell.decodeFibrant
    (reflexivity_predicate_code domain point family shown method reading)).trans (decode_reindex _ _).symm)

private theorem castTotal_over {X Y : Context.{u}} {A B : Fibrant.{u+1,u} Y} (same : A = B)
    (value : Map X A.family.total) :
    (show Map X B.family.total from same ▸ value).thenMap B.family.projection = value.thenMap A.family.projection := by
  cases same
  rfl

private noncomputable def oldMethodSection :
    Map P ((resultPredicate domain point family shown).reindex
      (methodPoint domain point family shown method)).family.total :=
  liftMap ((resultPredicate domain point family shown).family.reindexLift
    (methodPoint domain point family shown method)) (Map.identityMap P) method.lift
    (fun entry => congrArg (fun map => map.apply entry) method.projects)

private theorem oldMethodSection_projects :
    (oldMethodSection domain point family shown method).thenMap ((resultPredicate domain point family shown).reindex
      (methodPoint domain point family shown method)).family.projection = Map.identityMap P := by
  apply Map.equal_of_apply_eq
  intro d entry
  exact ((resultPredicate domain point family shown).family.reindexLift
    (methodPoint domain point family shown method)).lift_parameter entry (method.lift.apply entry)
      (congrArg (fun map => map.apply entry) method.projects)

private noncomputable def methodSection :
    Map P ((motivePredicate domain point family shown method reading).reindex
      (atReflexivity domain point family shown method reading)).family.total :=
  (reflexivity_predicate domain point family shown method reading).symm ▸ oldMethodSection domain point family shown method

/-- The method in the joint motive is constructed from the actual
displayed method of the source, with its checked reflexivity type. -/
noncomputable def methodWitness : Map P (motivePredicate domain point family shown method reading).family.total :=
  (methodSection domain point family shown method reading).thenMap
    ((motivePredicate domain point family shown method reading).family.reindexFamilyMap
      (atReflexivity domain point family shown method reading)).value

theorem methodWitness_projects :
    (methodWitness domain point family shown method reading).thenMap (motivePredicate domain point family shown method reading).family.projection =
      atReflexivity domain point family shown method reading := by
  have atParameter := (castTotal_over (reflexivity_predicate domain point family shown method reading).symm
    (oldMethodSection domain point family shown method)).trans (oldMethodSection_projects domain point family shown method)
  apply Map.equal_of_apply_eq
  intro d entry
  let reflexivity := atReflexivity domain point family shown method reading
  let value := (methodSection domain point family shown method reading).apply entry
  exact (((motivePredicate domain point family shown method reading).family.reindexFamilyMap reflexivity).over value).trans
    (congrArg reflexivity.apply (congrArg (fun map => map.apply entry) atParameter))

noncomputable def displayedMotive :
    MotiveDisplay (relativePointed domain point) (pointPredicate domain) point.lift (fun entry => congrArg (fun name => name.apply entry) point.projects)
      (relativeMotive domain point family shown method reading) :=
  ⟨motivePredicate domain point family shown method reading, methodWitness domain point family shown method reading,
    fun entry => congrArg (fun map => map.apply entry) (methodWitness_projects domain point family shown method reading)⟩

noncomputable abbrev totalMotive :=
  (displayedMotive domain point family shown method reading).totalMotive

noncomputable abbrev eraseMotive :=
  (displayedMotive domain point family shown method reading).motiveProjection

/-- A full displayed computation path, natural in the actual
displayed prefix and calculated using the chosen Kan operations. -/
noncomputable def displayedBeta : Map P (totalMotive domain point family shown method reading).betaLine.displayed.total where
  apply entry := ⟨entry, (totalMotive domain point family shown method reading).betaMember entry⟩
  natural entry sub := Sigma.ext rfl (PathLine.Member.heq_value rfl
    ((totalMotive domain point family shown method reading).beta_natural entry sub))

theorem displayedBeta_projects {d : Nat} (entry : P.At d) :
    let value := ((displayedBeta domain point family shown method reading).apply entry).2.value
    (relativeMotiveMap domain point family shown method reading).values.value.apply
      ((eraseMotive domain point family shown method reading).values.value.apply value) =
      reading.reading.data.betaLineValue (reading.reading.data.computation.apply (over.apply entry)) :=
  (congrArg (relativeMotiveMap domain point family shown method reading).values.value.apply
    ((eraseMotive domain point family shown method reading).beta entry)).trans
    (((relativeMotiveMap domain point family shown method reading).beta entry).trans
      (reading.reading.data.computation_line (over.apply entry)).symm)

theorem displayedBeta_faces {d : Nat} (entry : P.At d) :
    let displayed := totalMotive domain point family shown method reading
    let value := ((displayedBeta domain point family shown method reading).apply entry).2.value
    displayed.total.restrict value (CubeSub.close false) = displayed.eliminate ((displayedPointed domain point).reflValue entry) ∧
    displayed.total.restrict value (CubeSub.close true) = (methodWitness domain point family shown method reading).apply entry :=
  ⟨(totalMotive domain point family shown method reading).beta_lower entry,
    (totalMotive domain point family shown method reading).beta_upper entry⟩

theorem displayedBeta_substitution {Q : Context.{u}} (change : Map Q P) {d : Nat} (entry : Q.At d) :
    let displayed := totalMotive domain point family shown method reading
    let value := (displayed.reindexMap change).values.value.apply ((displayed.reindex change).beta entry)
    (relativeMotiveMap domain point family shown method reading).values.value.apply
      ((eraseMotive domain point family shown method reading).values.value.apply value) =
      reading.reading.data.betaLineValue (reading.reading.data.computation.apply ((change.thenMap over).apply entry)) :=
  (congrArg (fun value => (relativeMotiveMap domain point family shown method reading).values.value.apply
    ((eraseMotive domain point family shown method reading).values.value.apply value))
    ((totalMotive domain point family shown method reading).beta_reindex change entry)).trans
    (displayedBeta_projects domain point family shown method reading (change.apply entry))

end InterpretedMotive

end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedCompoundJ
