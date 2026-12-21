import CubicalSignatureNativeRawAutomaticDomains
import CubicalSignatureNativeRawMotiveProofName
import CubicalSignatureNativeRawDependentMemberJGuard
import CubicalSignatureNativeWrittenGuardedHead

namespace NatCubical.Glue.Sections.SignatureNativeRawDependentMemberJWrittenGuard

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsRecursiveTermReplay (ApplicationReads)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Shape Morphism indices)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions total projection)
open SignatureNativePrefixCheckedBoundaries (onFace)
open SignatureNativePrefixCheckedEndpointBoundaries (Target Clause Evidence)
open SignatureNativePrefixRuleCompilation (guardInclusion)
open SignatureNativeRawDependentMemberJFrontend (Checked)
open SignatureNativeRawDependentMemberJ (selectedArgument selected_index)
open SignatureNativeRawDependentMemberJGuard (onGuard onGuard_over selected resultFamily resultMotion selected_observes)
open SignatureNativeRawGuardedBoundaryFrontend (WrittenFace AtFace FaceResolver)
open SignatureNativePrefixResolvedMemberJCall (accepted)
open SignatureNativeResolutionLocalization (Roof)
open SignatureNativeLocalizedFillerEvaluation (evaluateLocalized evaluate_section)
open SignatureNativeGuardResolutionEndpoints (rule)
open SignatureNativePrefixGuardedEndpoints (Rule)
open SignatureNativeGuardResolutionExtension (nameGuard)
open SignatureBasedSourceReindex (kernelMember kernel_output)
open SignatureLexicalChartReindex (observeMember)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open SignatureNativeRawCodeFrontend (CodeSlots Read)
open SignatureNativeRawMemberSlotJ (MemberReader)
open SignatureNativeRawMemberSlotEnvironment (Slots)
open SignatureNativeRawAutomaticDomains (checkedDomainsAtIndices mem_checkedDomainsAtIndices indexCandidates)
open SignatureNativeCodeSlotResolver (Choices)
open SignatureNativeMixedRecipeCompiler (Positive)
open SignatureNativePrefixDecodedDeclarationCertificates (Requirements)
open SignatureNativeRawTapeCompiler (Represented)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths (applyPaths)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedCarrierReflection

universe u

noncomputable section
set_option maxHeartbeats 2000000

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {D : Shape P.paths} {entry : Endpoint D} {motion : Motions entry} {declared : RawTerm}
  (target : Target entry host site declared) (face : CofibrantParameterFace Cofibrations.original scope.base)
  {domain first motive method last proof : RawTerm}
  {type : SignatureNativePrefixSourceIdentity.CodeRead host site domain}
  (checked : Checked (first := first) (motive := motive) (source := method) (last := last) (proof := proof) type)

private abbrev written := RawTerm.memberJ domain first motive method last proof
private abbrev resultCode := checked.call.premises.data.atArguments checked.call.result.arguments.identity
private abbrev original := kernelMember checked.call.result
private abbrev entrance := guardInclusion site.input site.parameter face
private abbrev requested := (entrance (site := site) face).thenMap target.index
private abbrev atFace := onFace site face

private abbrev observation (X : P.models.Obj) :=
  (selected checked face X).thenMap (Russell.classifyTotal ((resultFamily checked).family X)).value

private theorem observes_original (X : P.models.Obj) :
    ((atFace face).chart X).thenMap (observeMember (original checked)) = observation face checked X := by
  have reads := selected_observes checked face X
  rw [kernel_output] at reads
  exact Option.some.inj reads

variable (converted : host.identity.converts (resultCode checked) target.code.name)

include converted in
private theorem fits (X : P.models.Obj) {d : Nat} (point : ((atFace (site := site) face).input.space X).At d) :
    Russell.decoded.projection.apply ((observation face checked X).apply point) =
      (entry.family X).classify.apply (((requested target face).map X).apply point) := by
  let name := ((atFace face).chart X).apply point
  let member := original checked
  rw [← observes_original face checked X]
  exact ((Russell.decoded.reindexFamilyMap (resultCode checked)).over (member.term.name.apply name)).trans
    ((congrArg (resultCode checked).apply (member.atParameter name)).trans
      ((congrArg (fun code => code.apply name) (host.identity.sound converted)).trans
        (congrArg (fun map => map.apply (((guardInclusion site.input site.parameter face).map X).apply point))
          (target.names X))))

/-- Read the actual selected filler in the declared family, retaining its
    original universal payload and the declared index on each model. -/
def selectedMap (X : P.models.Obj) : Map ((atFace (site := site) face).input.space X) (entry.family X).family.total :=
  liftMap (Russell.classifyLift (entry.family X)) ((requested target face).map X) (observation face checked X)
    (fits target face checked converted X)

private theorem map_index (X : P.models.Obj) :
    (selectedMap target face checked converted X).thenMap (entry.family X).family.projection =
      (requested target face).map X :=
  Map.equal_of_apply_eq fun point => (Russell.classifyLift (entry.family X)).lift_parameter _ _
    (fits target face checked converted X point)

private theorem selectedMap_observes (X : P.models.Obj) :
    (selectedMap target face checked converted X).thenMap (Russell.classifyTotal (entry.family X)).value =
      observation face checked X :=
  Map.equal_of_apply_eq fun point => (Russell.classifyLift (entry.family X)).lift_value _ _
    (fits target face checked converted X point)

/-- Compatibility is measured on the actual result maps. It can hold
    even when the source and target actions differ on other values. -/
structure Compatible {S : Shape P.paths}
    (candidate : ∀ X, Map (S.space X) (entry.family X).family.total) (motion : Motions entry) : Prop where
  natural : ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y),
    (candidate X).thenMap (entry.change f).value = (S.change f).thenMap (candidate Y)
  preserves : ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y),
    (candidate (P.paths f).apex).thenMap (motion.value f) = (S.motion f).thenMap (applyPaths (candidate Y))

private abbrev selectedLaws (motion : Motions entry) := Compatible (selectedMap target face checked converted) motion

/-- A compatible selected computation is an ordinary written face read,
    so the existing overlap checker can combine it with other clauses. -/
def atWrittenFace (laws : selectedLaws target face checked converted motion) :
    AtFace (motion := motion) target ⟨face, written (domain := domain) (first := first) (motive := motive)
      (method := method) (last := last) (proof := proof)⟩ := by
  let native : Morphism (atFace (site := site) face).input (total entry motion) :=
    ⟨selectedMap target face checked converted, laws.natural, laws.preserves⟩
  exact ⟨{
    lexical := (accepted type checked.start checked.call).output
    checked := checked.checks
    code := resultCode checked
    member := original checked
    erased := congrArg some (kernel_output checked.call.result)
    native := native
    observes X := (observes_original face checked X).trans (selectedMap_observes target face checked converted X).symm
  }, Morphism.ext (funext (map_index target face checked converted))⟩

/-- Use the host's original code conversion, then test the selected
    result against the target's arrows and whole paths. -/
def check : Option (AtFace (motion := motion) target ⟨face, .memberJ domain first motive method last proof⟩) := by
  letI := host.identity.decide (resultCode checked) target.code.name
  classical
  exact if converted : host.identity.converts (resultCode checked) target.code.name then
    if laws : selectedLaws target face checked converted motion then
      some (atWrittenFace target face checked converted laws)
    else none
  else none

theorem check_exact : (check (motion := motion) target face checked).isSome ↔
    ∃ converted : host.identity.converts (resultCode checked) target.code.name,
      selectedLaws target face checked converted motion := by
  classical
  unfold check
  split <;> simp_all

theorem check_replays (laws : selectedLaws target face checked converted motion) :
    check target face checked = some (atWrittenFace target face checked converted laws) := by
  classical
  simp only [check, dite_eq_left converted, dite_eq_left laws]

section Localized

private abbrev localRoof := onGuard checked face

private abbrev localIndex := (localRoof face checked).resolution.toArgument.thenMap (requested target face)

private abbrev localObservation (X : P.models.Obj) := ((localRoof face checked).read.map X).thenMap
  (Russell.classifyTotal ((resultFamily checked).family X)).value

include converted in
private theorem result_classifier (X : P.models.Obj) {d : Nat}
    (point : ((atFace (site := site) face).input.space X).At d) :
    ((resultFamily checked).family X).classify.apply (((entrance (site := site) face).map X).apply point) =
      (entry.family X).classify.apply (((requested target face).map X).apply point) := by
  let family := (resultFamily checked).family X
  let actual := (selected checked face X).apply point
  have atOriginal : family.family.projection.apply actual = (((entrance (site := site) face).map X).apply point) :=
    congrArg (fun map => map.apply (((entrance (site := site) face).map X).apply point))
      (selected_index type checked.start checked.call checked.motive.1 checked.motive.2 checked.method checked.methodSection
        checked.represented X)
  exact (congrArg family.classify.apply atOriginal.symm).trans
    (((Russell.classifyTotal family).over actual).symm.trans (fits target face checked converted X point))

include converted in
private theorem localFits (X : P.models.Obj) {d : Nat} (point : ((localRoof face checked).resolution.arity.space X).At d) :
    Russell.decoded.projection.apply ((localObservation face checked X).apply point) =
      (entry.family X).classify.apply (((localIndex target face checked).map X).apply point) := by
  let family := (resultFamily checked).family X
  let value := ((localRoof face checked).read.map X).apply point
  let input := ((localRoof face checked).resolution.toArgument.map X).apply point
  have atOriginal : family.family.projection.apply value = ((entrance (site := site) face).map X).apply input :=
    congrArg (fun map => (map.map X).apply point) (onGuard_over checked face)
  exact ((Russell.classifyTotal family).over value).trans
    ((congrArg family.classify.apply atOriginal).trans (result_classifier target face checked converted X input))

/-- Transport the whole original filler resolution into the written
    declared family, using the classifier forced by the kernel. -/
def resolvedMap (X : P.models.Obj) :
    Map ((localRoof face checked).resolution.arity.space X) (entry.family X).family.total :=
  liftMap (Russell.classifyLift (entry.family X)) ((localIndex target face checked).map X)
    (localObservation face checked X) (localFits target face checked converted X)

private theorem resolved_index (X : P.models.Obj) :
    (resolvedMap target face checked converted X).thenMap (entry.family X).family.projection =
      (localIndex target face checked).map X :=
  Map.equal_of_apply_eq fun point => (Russell.classifyLift (entry.family X)).lift_parameter _ _
    (localFits target face checked converted X point)

private theorem resolved_observes (X : P.models.Obj) :
    (resolvedMap target face checked converted X).thenMap (Russell.classifyTotal (entry.family X)).value =
      localObservation face checked X :=
  Map.equal_of_apply_eq fun point => (Russell.classifyLift (entry.family X)).lift_value _ _
    (localFits target face checked converted X point)

private abbrev resolvedLaws (motion : Motions entry) := Compatible (resolvedMap target face checked converted) motion

variable (laws : resolvedLaws target face checked converted motion)

def registeredRoof : Roof ((atFace (site := site) face).input) (total entry motion) :=
  ⟨(localRoof face checked).resolution, ⟨resolvedMap target face checked converted, laws.natural, laws.preserves⟩⟩

private theorem registered_index : (registeredRoof target face checked converted laws).read.thenMap (projection entry motion) =
    ((localRoof face checked).resolution.toArgument.thenMap (entrance (site := site) face)).thenMap target.index :=
  Morphism.ext (funext (resolved_index target face checked converted))

/-- The new strict boundary is placed on the resolution-extended
    arity and names the original guard through its canonical inverse. -/
def registeredRule : Rule entry motion :=
  rule site.parameter face (registeredRoof target face checked converted laws) target.index
    (registered_index target face checked converted laws)

theorem registered_reads :
    (nameGuard site.parameter face (localRoof face checked).resolution).thenMap
      (registeredRule target face checked converted laws).boundary =
      (registeredRoof target face checked converted laws).read :=
  SignatureNativeGuardResolutionEndpoints.boundary_reads site.parameter face
    (registeredRoof target face checked converted laws) target.index (registered_index target face checked converted laws)

private abbrev selectedAtSite (X : P.models.Obj) := selectedArgument type checked.start checked.call checked.motive.1
  checked.motive.2 checked.method checked.methodSection checked.represented X

private def selectedOnGuard (X : P.models.Obj) :
    Map ((atFace (site := site) face).input.space X) ((localRoof face checked).resolution.arity.space X) where
  apply sample := ⟨(sample, ((selectedAtSite checked X).apply (((entrance (site := site) face).map X).apply sample))), rfl⟩
  natural sample sub := Subtype.ext (Prod.ext rfl
    (((selectedAtSite checked X).natural (((entrance (site := site) face).map X).apply sample) sub).trans
      (congrArg (selectedAtSite checked X).apply (((entrance (site := site) face).map X).natural sample sub))))

/-- Localized evaluation of the registered rule is represented by the
    actual kernel choice in the written target, on every model. -/
theorem registered_evaluates (X : P.models.Obj) :
    (evaluateLocalized X).map (registeredRoof target face checked converted laws).localizedMap =
      Carrier.graph (selectedMap target face checked converted X) := by
  refine (evaluate_section (registeredRoof target face checked converted laws) X (selectedOnGuard face checked X) rfl).trans ?_
  apply congrArg Carrier.graph
  apply Map.equal_of_apply_eq
  intro d point
  let sample := (selectedOnGuard face checked X).apply point
  apply (Russell.classifyLift (entry.family X)).ext
  · exact (congrArg (fun map => map.apply sample) (resolved_index target face checked converted X)).trans
      (congrArg (fun map => map.apply point) (map_index target face checked converted X)).symm
  · exact (congrArg (fun map => map.apply sample) (resolved_observes target face checked converted X)).trans
      (congrArg (fun map => map.apply point) (selectedMap_observes target face checked converted X)).symm

/-- The localized branch tests compatibility on the entire native
    resolution and uses the host conversion at the written target. -/
def checkLocalized : Option (Rule entry motion) := by
  letI := host.identity.decide (resultCode checked) target.code.name
  classical
  exact if converted : host.identity.converts (resultCode checked) target.code.name then
    if laws : resolvedLaws target face checked converted motion then
      some (registeredRule target face checked converted laws)
    else none
  else none

theorem checkLocalized_replays : checkLocalized target face checked = some (registeredRule target face checked converted laws) := by
  classical
  simp only [checkLocalized, dite_eq_left converted, dite_eq_left laws]

theorem checkLocalized_exact : (checkLocalized (motion := motion) target face checked).isSome ↔
    ∃ converted : host.identity.converts (resultCode checked) target.code.name,
      resolvedLaws target face checked converted motion := by
  classical
  unfold checkLocalized
  split <;> simp_all

variable (own : Target (resultFamily checked) host site declared) (identity : own.index = Morphism.id site.input)
  (accepts : host.identity.converts (resultCode checked) own.code.name)

include identity in
private theorem resolvedMap_own (X : P.models.Obj) :
    resolvedMap own face checked accepts X = (localRoof face checked).read.map X := by
  apply Map.equal_of_apply_eq
  intro d point
  apply (Russell.classifyLift ((resultFamily checked).family X)).ext
  · have original := congrArg (fun map => (map.map X).apply point) (onGuard_over checked face)
    have moved := congrArg (fun map => map.apply point) (resolved_index own face checked accepts X)
    exact moved.trans ((congrArg (fun map =>
      ((((localRoof face checked).resolution.toArgument.thenMap (entrance (site := site) face)).thenMap map).map X).apply point)
      identity).trans original.symm)
  · exact congrArg (fun map => map.apply point) (resolved_observes own face checked accepts X)

include identity accepts in
/-- When the declaration uses the computed result itself, its strict
    laws come from the actual native roof. -/
theorem checkLocalized_own : (checkLocalized (motion := resultMotion checked) own face checked).isSome := by
  apply (checkLocalized_exact own face checked).mpr
  refine ⟨accepts, ⟨?_, ?_⟩⟩
  · intro X Y f
    rw [resolvedMap_own face checked own identity accepts X, resolvedMap_own face checked own identity accepts Y]
    exact (localRoof face checked).read.natural f
  · intro X Y f
    rw [resolvedMap_own face checked own identity accepts (P.paths f).apex, resolvedMap_own face checked own identity accepts Y]
    exact (localRoof face checked).read.preserves f

end Localized

section Written

variable (choices : Choices B host) (codes : CodeSlots host site) (members : Slots host site)
  {Admits : ∀ {next old : Context.{u}}, Map next old → Prop}
  (converts : ConversionReplay host.identity host.identity) (external : Kernel host host Admits)
  (applications : ApplicationReads host host Admits) (admitted : Admits (Map.identityMap scope.base))

structure CheckedCall (host : Host.{u}) (site : Site P.paths scope) (domain first motive method last proof : RawTerm) where
  type : CodeRead host site domain
  checked : Checked (first := first) (motive := motive) (source := method) (last := last) (proof := proof) type

private def atDomain {rawDomain rawFirst rawMotive rawMethod rawLast rawProof : RawTerm}
    (type : CodeRead host site rawDomain) : Option (CheckedCall host site rawDomain rawFirst rawMotive rawMethod rawLast rawProof) :=
  (SignatureNativeRawMotiveProofName.elaborate type converts external applications admitted choices codes members
    (first := rawFirst) (motive := rawMotive) (method := rawMethod) (last := rawLast) (proof := rawProof)).map
    fun checked => ⟨type, checked⟩

private def fromBinder {rawDomain rawFirst rawMotive rawMethod rawLast rawProof : RawTerm}
    {code : Term scope.total russellUniverse.{u}} : Positive host site rawDomain code →
    Option (CheckedCall host site rawDomain rawFirst rawMotive rawMethod rawLast rawProof)
  | .fibre type => atDomain choices codes members converts external applications admitted type
  | .relative _ _ _ => none

private def queryBinder (domain first motive method last proof : RawTerm) :
    Option (CheckedCall host site domain first motive method last proof) :=
  match (RawTerm.code host scope domain).attach with
  | none => none
  | some code =>
    match (choices.binders codes).positive site code.property with
    | some binder => fromBinder choices codes members converts external applications admitted binder
    | none => none

/-- Check the actual J against every structurally selected native index
    of its kernel-checked domain until both endpoints and the rest of the call fit. -/
def readCallAtIndices {rawDomain : RawTerm} (rawFirst rawMotive rawMethod rawLast rawProof : RawTerm)
    {code : Term scope.total russellUniverse.{u}} (source : RawTerm.code host scope rawDomain = some code)
    (candidates : List (Morphism site.input (indices P.paths))) :
    Option (CheckedCall host site rawDomain rawFirst rawMotive rawMethod rawLast rawProof) :=
  (checkedDomainsAtIndices source candidates).findSome?
    (atDomain choices codes members converts external applications admitted)

theorem readCallAtIndices_exact {code : Term scope.total russellUniverse.{u}}
    (source : RawTerm.code host scope domain = some code) (candidates : List (Morphism site.input (indices P.paths))) :
    (readCallAtIndices choices codes members converts external applications admitted
      first motive method last proof source candidates).isSome ↔
    ∃ type : CodeRead host site domain, type.index ∈ candidates ∧
      (SignatureNativeRawMotiveProofName.elaborate type converts external applications admitted choices codes members
        (first := first) (motive := motive) (method := method) (last := last) (proof := proof)).isSome := by
  simp only [readCallAtIndices, List.findSome?_isSome_iff, mem_checkedDomainsAtIndices, atDomain, Option.isSome_map]

def readCallAutomatic (domain first motive method last proof : RawTerm) :
    Option (CheckedCall host site domain first motive method last proof) :=
  match (RawTerm.code host scope domain).attach with
  | none => none
  | some code => readCallAtIndices choices codes members converts external applications admitted
    first motive method last proof code.property (indexCandidates site.generated)

/-- Every carrier index generated by the reached arity is included in
    the search. The native J checker itself decides which candidate fits. -/
theorem readCallAutomatic_exact :
    (readCallAutomatic choices codes members converts external applications admitted domain first motive method last proof).isSome ↔
    ∃ type : CodeRead host site domain, type.index ∈ indexCandidates site.generated ∧
      (SignatureNativeRawMotiveProofName.elaborate type converts external applications admitted choices codes members
        (first := first) (motive := motive) (method := method) (last := last) (proof := proof)).isSome := by
  constructor
  · intro accepted
    unfold readCallAutomatic at accepted
    cases found : RawTerm.code host scope domain with
    | none =>
      rw [Option.attach_eq_none_iff.mpr found] at accepted
      cases accepted
    | some code =>
      rw [Option.attach_eq_some _ ⟨code, found⟩] at accepted
      exact (readCallAtIndices_exact choices codes members converts external applications admitted found _).mp accepted
  · rintro ⟨type, present, accepted⟩
    unfold readCallAutomatic
    rw [Option.attach_eq_some _ ⟨type.code, type.checked⟩]
    exact (readCallAtIndices_exact choices codes members converts external applications admitted type.checked _).mpr
      ⟨type, present, accepted⟩

/-- Start with the structural indices of the original reached site.
    The existing binder query can resolve domains beyond that search. -/
def readCall (domain first motive method last proof : RawTerm) :
    Option (CheckedCall host site domain first motive method last proof) :=
  (readCallAutomatic choices codes members converts external applications admitted domain first motive method last proof).orElse
    fun _ => queryBinder choices codes members converts external applications admitted domain first motive method last proof

private def selectFromBinder {Output : Type (u+2)} {rawDomain rawFirst rawMotive rawMethod rawLast rawProof : RawTerm}
    (interpret : CodeRead host site rawDomain → Option (CheckedCall host site rawDomain rawFirst rawMotive rawMethod rawLast rawProof))
    (consume : CheckedCall host site rawDomain rawFirst rawMotive rawMethod rawLast rawProof → Option Output)
    {code : Term scope.total russellUniverse.{u}} : Positive host site rawDomain code → Option Output
  | .fibre reading => (interpret reading).bind consume
  | .relative _ _ _ => none

private def selectCallUsing {Output : Type (u+2)}
    (interpret : CodeRead host site domain → Option (CheckedCall host site domain first motive method last proof))
    (use : CheckedCall host site domain first motive method last proof → Option Output) : Option Output :=
  (RawTerm.code host scope domain).attach.bind fun original =>
    let candidates := checkedDomainsAtIndices original.property (indexCandidates site.generated)
    (candidates.findSome? fun type => (interpret type).bind use).orElse fun _ =>
      ((choices.binders codes).positive site original.property).bind (selectFromBinder interpret use)

private theorem selectCallUsing_automatic {Output : Type (u+2)}
    (interpret : CodeRead host site domain → Option (CheckedCall host site domain first motive method last proof))
    (use : CheckedCall host site domain first motive method last proof → Option Output)
    {call : CheckedCall host site domain first motive method last proof}
    (present : call.type.index ∈ indexCandidates site.generated)
    (found : interpret call.type = some call) (accepted : (use call).isSome) :
    (selectCallUsing choices codes interpret use).isSome := by
  have reaches : ((checkedDomainsAtIndices call.type.checked (indexCandidates site.generated)).findSome?
      (fun type => (interpret type).bind use)).isSome := by
    refine List.findSome?_isSome_iff.mpr
      ⟨call.type, (mem_checkedDomainsAtIndices call.type.checked _ call.type).mpr present, ?_⟩
    simpa only [found, Option.bind_some] using accepted
  obtain ⟨result, resultAt⟩ := Option.isSome_iff_exists.mp reaches
  simpa only [selectCallUsing, Option.attach_eq_some _ ⟨call.type.code, call.type.checked⟩,
    Option.bind_some, resultAt, Option.orElse_some] using (show (some result).isSome from rfl)

/-- Keep searching the actual carrier indices until a checked call also
    satisfies the consumer's required result geometry. -/
def selectCall {Output : Type (u+2)} (domain first motive method last proof : RawTerm)
    (use : CheckedCall host site domain first motive method last proof → Option Output) : Option Output :=
  selectCallUsing choices codes (atDomain choices codes members converts external applications admitted) use

theorem selectCall_automatic {Output : Type (u+2)}
    (use : CheckedCall host site domain first motive method last proof → Option Output)
    {call : CheckedCall host site domain first motive method last proof}
    (present : call.type.index ∈ indexCandidates site.generated)
    (found : SignatureNativeRawMotiveProofName.elaborate call.type converts external applications admitted choices codes members =
      some call.checked) (accepted : (use call).isSome) :
    (selectCall choices codes members converts external applications admitted domain first motive method last proof use).isSome := by
  apply selectCallUsing_automatic choices codes _ use present _ accepted
  cases call
  simp only [atDomain, found, Option.map_some]

private def atDomainWith (reads : MemberReader host site) (type : CodeRead host site domain) :
    Option (CheckedCall host site domain first motive method last proof) :=
  (SignatureNativeRawMotiveProofName.elaborateWith type converts external applications admitted choices codes members reads).map
    fun checked => ⟨type, checked⟩

/-- Search the same checked domains using the reached evaluator's child sections. -/
def selectCallWith {Output : Type (u+2)} (reads : MemberReader host site) (domain first motive method last proof : RawTerm)
    (use : CheckedCall host site domain first motive method last proof → Option Output) : Option Output :=
  selectCallUsing choices codes (atDomainWith choices codes members converts external applications admitted reads) use

theorem selectCallWith_automatic {Output : Type (u+2)} (reads : MemberReader host site)
    (use : CheckedCall host site domain first motive method last proof → Option Output)
    {call : CheckedCall host site domain first motive method last proof}
    (present : call.type.index ∈ indexCandidates site.generated)
    (found : SignatureNativeRawMotiveProofName.elaborateWith call.type converts external applications admitted choices codes members reads =
      some call.checked) (accepted : (use call).isSome) :
    (selectCallWith choices codes members converts external applications admitted reads domain first motive method last proof use).isSome := by
  apply selectCallUsing_automatic choices codes _ use present _ accepted
  cases call
  simp only [atDomainWith, found, Option.map_some]

theorem readCall_automatic {call : CheckedCall host site domain first motive method last proof}
    (found : readCallAutomatic choices codes members converts external applications admitted domain first motive method last proof =
      some call) : readCall choices codes members converts external applications admitted domain first motive method last proof = some call := by
  simp only [readCall, found, Option.orElse_some]

theorem readCall_replays
    (missing : readCallAutomatic choices codes members converts external applications admitted domain first motive method last proof = none)
    (binder : (choices.binders codes).positive site type.checked = some (.fibre type))
    (found : SignatureNativeRawMotiveProofName.elaborate type converts external applications admitted choices codes members = some checked) :
    readCall choices codes members converts external applications admitted domain first motive method last proof =
      some ⟨type, checked⟩ := by
  simp only [readCall, missing, Option.orElse_none]
  unfold queryBinder
  rw [Option.attach_eq_some _ ⟨type.code, type.checked⟩]
  simp only [binder, fromBinder, atDomain, found, Option.map_some]

def readMemberJ (domain first motive method last proof : RawTerm) :
    Option (AtFace (motion := motion) target ⟨face, .memberJ domain first motive method last proof⟩) :=
  (readCall choices codes members converts external applications admitted domain first motive method last proof).bind
    fun call => check target face call.checked

theorem readMemberJ_replays
    (found : readCall choices codes members converts external applications admitted domain first motive method last proof =
      some ⟨type, checked⟩)
    (laws : selectedLaws target face checked converted motion) :
    readMemberJ target face choices codes members converts external applications admitted domain first motive method last proof =
      some (atWrittenFace target face checked converted laws) := by
  simp only [readMemberJ, found, Option.bind_some]
  exact check_replays target face checked converted laws

/-- Read a localized written J boundary directly from the ordinary
    lexical tables. The resolution remembers all admissible fillers. -/
def readLocalized : WrittenFace scope.base → Option (Rule entry motion)
  | ⟨face, .memberJ domain first motive method last proof⟩ =>
    (readCall choices codes members converts external applications admitted domain first motive method last proof).bind
      fun call => checkLocalized target face call.checked
  | _ => none

theorem readLocalized_replays
    (found : readCall choices codes members converts external applications admitted domain first motive method last proof =
      some ⟨type, checked⟩)
    (laws : resolvedLaws target face checked converted motion) :
    readLocalized target choices codes members converts external applications admitted
      ⟨face, .memberJ domain first motive method last proof⟩ = some (registeredRule target face checked converted laws) := by
  simp only [readLocalized, found, Option.bind_some]
  exact checkLocalized_replays target face checked converted laws

/-- A structurally resolved call can supply its own declared guard
    without a binder query or a separately supplied motion comparison. -/
theorem readLocalized_automatic_own
    (found : readCallAutomatic choices codes members converts external applications admitted domain first motive method last proof =
      some ⟨type, checked⟩)
    (own : Target (resultFamily checked) host site declared) (identity : own.index = Morphism.id site.input)
    (accepts : host.identity.converts (resultCode checked) own.code.name) :
    (readLocalized (motion := resultMotion checked) own choices codes members converts external applications admitted
      ⟨face, .memberJ domain first motive method last proof⟩).isSome := by
  have accepted := readCall_automatic choices codes members converts external applications admitted found
  simp only [readLocalized, accepted, Option.bind_some]
  exact checkLocalized_own face checked own identity accepts

/-- Extend the existing face lookup with the native dependent member-J
    reader at the original written syntax. -/
def lookup (other : FaceResolver (motion := motion) target) : FaceResolver (motion := motion) target
  | ⟨face, .memberJ domain first motive method last proof⟩ =>
    (readMemberJ (motion := motion) target face choices codes members converts external applications admitted
      domain first motive method last proof).orElse fun _ => other ⟨face, .memberJ domain first motive method last proof⟩
  | source => other source

end Written

section Install

variable {code : RawTerm} (read : Read host site code) (requirements : Requirements read.tree read.leaves)
  (choices : Choices B host) (codes : CodeSlots host site) (members : Slots host site)
  {Admits : ∀ {next old : Context.{u}}, Map next old → Prop}
  (converts : ConversionReplay host.identity host.identity) (external : Kernel host host Admits)
  (applications : ApplicationReads host host Admits) (admitted : Admits (Map.identityMap scope.base))

open SignatureNativeWrittenGuardedHead (result)

/-- Install a finite written guard system through the ordinary guarded
    constructor compiler, including its actual J clauses and overlaps. -/
def compileHead (written : List (WrittenFace scope.base))
    (other : FaceResolver (motion := SignatureNativeWrittenGuardedHead.motion read) (result read))
    (corners : ∀ lhs rhs : Clause (result read) (SignatureNativeWrittenGuardedHead.motion read), Option (Evidence lhs rhs)) :
    Option (Represented host site code) :=
  SignatureNativeWrittenGuardedHead.compileHead read requirements
    (lookup (result read) choices codes members converts external applications admitted other) corners written

end Install

end
end NatCubical.Glue.Sections.SignatureNativeRawDependentMemberJWrittenGuard
