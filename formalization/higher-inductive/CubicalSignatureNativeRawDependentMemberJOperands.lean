import CubicalSignatureNativeRawDependentMemberJWrittenGuard
import CubicalSignatureNativePrefixRawCodeElimination

namespace NatCubical.Glue.Sections.SignatureNativeRawDependentMemberJOperands

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsRecursiveTermReplay (ApplicationReads)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions total projection)
open SignatureNativePrefixCheckedEndpointBoundaries (ValueRead)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixComputedCodeIdentitySource (Action)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativePrefixTermExpressions (Member)
open SignatureNativePrefixNativePullbackDisplays (meaning meaningPullback)
open SignatureNativeRawDependentMemberJ (selectedValue selected_index selected_reads)
open SignatureNativeRawDependentMemberJGuard (resultFamily resultMotion)
open SignatureNativeRawDependentMemberJWrittenGuard (CheckedCall Compatible selectCall selectCallWith selectCall_automatic selectCallWith_automatic)
open SignatureNativePrefixCodeJSource (Elimination readCodeJ)
open SignatureNativePrefixRawCodeElimination (jCode jMember jErased)
open SignatureNativePrefixResolvedMemberJCall (accepted)
open SignatureBasedSourceReindex (kernelMember kernel_output)
open SignatureLexicalChartReindex (observeMember)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open SignatureNativeRawMemberIdentity (SectionRead)
open SignatureNativeRawMemberSectionTransport (retagRead)
open SignatureNativeRawMemberSlotTransport (MemberRead)
open SignatureNativeRawMemberSlotJ (MemberReader)
open SignatureNativeRawMemberSlotEnvironment (Slots)
open SignatureNativeRawCodeFrontend (CodeSlots Read)
open SignatureNativeRawMemberCarrierBridge (project project_index)
open SignatureNativeRawAutomaticDomains (automaticDomains)
open SignatureNativeRawMemberSlotIdentityCompiler (ScopedOperands ScopedMembers nativeOperands)
open SignatureNativeCodeSlotResolver (Choices)

universe u

noncomputable section
set_option maxHeartbeats 2000000

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {domain first motive method last proof : RawTerm} (call : CheckedCall host site domain first motive method last proof)

private abbrev written := RawTerm.memberJ domain first motive method last proof
private abbrev code := call.checked.call.premises.data.atArguments call.checked.call.result.arguments.identity
private abbrev member := kernelMember call.checked.call.result
private abbrev family := resultFamily call.checked
private abbrev paths := resultMotion call.checked

private abbrev selected (X : P.models.Obj) := selectedValue call.type call.checked.start call.checked.call
  call.checked.motive.1 call.checked.motive.2 call.checked.method call.checked.methodSection call.checked.represented X

private abbrev payload (X : P.models.Obj) := (selected call X).thenMap
  (Russell.classifyTotal ((family call).family X)).value

private theorem reads_payload (X : P.models.Obj) :
    (site.chart X).thenMap (observeMember (member call)) = payload call X := by
  have reads := selected_reads call.type call.checked.start call.checked.call call.checked.motive.1 call.checked.motive.2
    call.checked.method call.checked.methodSection call.checked.represented X
  rw [kernel_output] at reads
  exact Option.some.inj reads

private theorem chosen_index (X : P.models.Obj) :
    (selected call X).thenMap ((family call).family X).family.projection = Map.identityMap _ :=
  selected_index call.type call.checked.start call.checked.call call.checked.motive.1 call.checked.motive.2
    call.checked.method call.checked.methodSection call.checked.represented X

private theorem observation_code (X : P.models.Obj) :
    (payload call X).thenMap Russell.decoded.projection = (site.chart X).thenMap (code call) := by
  rw [← reads_payload call X]
  apply Map.equal_of_apply_eq
  intro d point
  let name := (site.chart X).apply point
  exact ((Russell.decoded.reindexFamilyMap (code call)).over ((member call).term.name.apply name)).trans
    (congrArg (code call).apply ((member call).atParameter name))

theorem result_names (X : P.models.Obj) :
    ((family call).family X).classify = (site.chart X).thenMap (code call) := by
  apply Map.equal_of_apply_eq
  intro d point
  have atInput := congrArg (fun map => map.apply point) (chosen_index call X)
  exact (congrArg ((family call).family X).classify.apply atInput.symm).trans
    (((Russell.classifyTotal ((family call).family X)).over ((selected call X).apply point)).symm.trans
      (congrArg (fun map => map.apply point) (observation_code call X)))

abbrev AtSite (host : Host.{u}) {result : Endpoint site.input} (motion : Motions result) (source : RawTerm) :=
  {value : ValueRead motion host site source // value.index = Morphism.id site.input}

section Strict

variable {result : Endpoint site.input} (motion : Motions result)
  (candidate : ∀ X, Map (site.input.space X) (result.family X).family.total)
  (over : ∀ X, (candidate X).thenMap (result.family X).family.projection = Map.identityMap _)
  (observes : ∀ X, (candidate X).thenMap (Russell.classifyTotal (result.family X)).value = payload call X)

private def fromCompatible (laws : Compatible candidate motion) :
    AtSite host motion (written (domain := domain) (first := first) (motive := motive) (method := method) (last := last) (proof := proof)) :=
  ⟨{ lexical := (accepted call.type call.checked.start call.checked.call).output
     checked := call.checked.checks
     code := code call
     member := member call
     erased := congrArg some (kernel_output call.checked.call.result)
     native := ⟨candidate, laws.natural, laws.preserves⟩
     observes := fun X => (reads_payload call X).trans (observes X).symm }, Morphism.ext (funext over)⟩

private def checkMaps : Option (AtSite host motion (.memberJ domain first motive method last proof)) := by
  classical
  exact if laws : Compatible candidate motion then some (fromCompatible call motion candidate over observes laws) else none

private theorem checkMaps_exact : (checkMaps call motion candidate over observes).isSome ↔ Compatible candidate motion := by
  classical
  unfold checkMaps
  split <;> simp_all

end Strict

/-- Read the selected kernel value as a strict section of the actual
    result family and its whole motion when it preserves both laws. -/
def readOwn : Option (AtSite host (paths call) (.memberJ domain first motive method last proof)) :=
  checkMaps call (paths call) (selected call) (chosen_index call) (fun _ => rfl)

theorem readOwn_exact : (readOwn call).isSome ↔ Compatible (selected call) (paths call) :=
  checkMaps_exact call (paths call) (selected call) (chosen_index call) (fun _ => rfl)

section Displayed

variable {annotation : RawTerm} (display : Meaning host site annotation) (motion : Motions display.endpoint)
  (converts : host.identity.converts (code call) display.code.name)

include converts in
private theorem fits (X : P.models.Obj) {d : Nat} (point : (site.input.space X).At d) :
    Russell.decoded.projection.apply ((payload call X).apply point) =
      (display.endpoint.family X).classify.apply point := by
  have name := congrArg (fun code => ((site.chart X).thenMap code).apply point) (host.identity.sound converts)
  exact (congrArg (fun map => map.apply point) (observation_code call X)).trans
    (name.trans (congrArg (fun map => map.apply point) (Russell.classify_decodeFibrant _)).symm)

private def inDisplay (X : P.models.Obj) : Map (site.input.space X) (display.endpoint.family X).family.total :=
  liftMap (Russell.classifyLift (display.endpoint.family X)) (Map.identityMap _) (payload call X)
    (fits call display converts X)

private theorem inDisplay_index (X : P.models.Obj) :
    (inDisplay call display converts X).thenMap (display.endpoint.family X).family.projection = Map.identityMap _ :=
  Map.equal_of_apply_eq fun point => (Russell.classifyLift (display.endpoint.family X)).lift_parameter _ _
    (fits call display converts X point)

private theorem inDisplay_payload (X : P.models.Obj) :
    (inDisplay call display converts X).thenMap (Russell.classifyTotal (display.endpoint.family X)).value = payload call X :=
  Map.equal_of_apply_eq fun point => (Russell.classifyLift (display.endpoint.family X)).lift_value _ _
    (fits call display converts X point)

private def sectionInDisplay : Option (AtSite host motion (.memberJ domain first motive method last proof)) :=
  checkMaps call motion (inDisplay call display converts) (inDisplay_index call display converts)
    (inDisplay_payload call display converts)

/-- When the lexical annotation is already available, interpret J at
    its actual declared action by checking only the selected result. -/
def readAtDisplay : Option (SectionRead display motion (.memberJ domain first motive method last proof)) := by
  letI := host.identity.decide (code call) display.code.name
  exact if converts : host.identity.converts (code call) display.code.name then
    (sectionInDisplay call display motion converts).map fun read => ⟨read.val, read.property⟩
  else none

end Displayed

section OwnName

variable {annotation : RawTerm} {declared : Term scope.total russellUniverse.{u}}
  (checked : RawTerm.code host scope annotation = some declared)
  (converts : host.identity.converts (code call) declared.name)

include converts in
private theorem own_names (X : P.models.Obj) :
    ((family call).family X).classify = (site.chart X).thenMap declared.name :=
  (result_names call X).trans (congrArg (site.chart X).thenMap (host.identity.sound converts))

private def ownMeaning : Meaning host site annotation :=
  ⟨declared, checked, Action.ofEndpoint site (family call) (own_names call converts)⟩

private theorem own_endpoint : (ownMeaning call checked converts).endpoint = family call :=
  Action.ofEndpoint_exact site (family call) (own_names call converts)

/-- A checked lexical name makes the strict own result available to
    the member table with exactly the original checked whole motion. -/
def readOwnNamed : Option (MemberRead host site (.memberJ domain first motive method last proof)) :=
  (readOwn call).map fun read =>
    let same := (own_endpoint call checked converts).symm
    let carried := retagRead same read.val read.property
    ⟨annotation, ownMeaning call checked converts, same ▸ paths call, ⟨carried.val, carried.property⟩⟩

theorem readOwnNamed_exact : (readOwnNamed call checked converts).isSome ↔ Compatible (selected call) (paths call) := by
  simpa only [readOwnNamed, Option.isSome_map] using readOwn_exact call

end OwnName

section Carrier

variable {annotation : RawTerm} (target : CodeRead host site annotation)

private abbrev carrierMeaning := meaning site target.code target.checked target.index target.agrees
private abbrev carrierDisplay := meaningPullback site target.code target.checked target.index target.agrees

/-- Keep the exact checked J and project a strict section into the
    native carrier at the actual selected result index. -/
def readAtCarrier : Option {value : Member host site (.memberJ domain first motive method last proof) //
    value.index = target.index} :=
  (readAtDisplay call (carrierMeaning target) (carrierDisplay target).motion).map fun read =>
    ⟨project (carrierDisplay target) read, project_index (carrierDisplay target) read⟩

end Carrier

section Reached

variable (choices : Choices B host) (codes : CodeSlots host site) (members : Slots host site)
  {Admits : ∀ {next old : Context.{u}}, Map next old → Prop}
  (converts : ConversionReplay host.identity host.identity) (external : Kernel host host Admits)
  (applications : ApplicationReads host host Admits) (admitted : Admits (Map.identityMap scope.base))

private structure Display where
  annotation : RawTerm
  meaning : Meaning host site annotation
  motion : Motions meaning.endpoint

private def atAddress (address : Nat) : List (Display (host := host) (site := site)) :=
  ((codes.variableAt address).map (fun read => ⟨.variable address, read.tree.evaluate, read.tree.motions read.leaves⟩)).toList ++
    ((members.memberAt address).map (fun member => ⟨member.typeSource, member.type, member.paths⟩)).toList

private abbrev retainedDisplays := (List.range scope.locals.length).flatMap (atAddress codes members)

section CodeJ

variable {start body branch endpoint path : RawTerm}
  (found : Elimination host scope start body branch endpoint path) (display : Display (host := host) (site := site))

private abbrev codePayload (X : P.models.Obj) := (site.chart X).thenMap (observeMember (jMember found))

private theorem codeFits (converts : host.identity.converts (jCode found) display.meaning.code.name)
    (X : P.models.Obj) {d : Nat} (point : (site.input.space X).At d) :
    Russell.decoded.projection.apply ((codePayload (site := site) found X).apply point) =
      (display.meaning.endpoint.family X).classify.apply point := by
  let name := (site.chart X).apply point
  have declared := congrArg (fun map => map.apply point)
    (Russell.classify_decodeFibrant ((site.chart X).thenMap display.meaning.code.name))
  exact ((Russell.decoded.reindexFamilyMap (jCode found)).over ((jMember found).term.name.apply name)).trans
    ((congrArg (jCode found).apply ((jMember found).atParameter name)).trans
      ((congrArg (fun code => code.apply name) (host.identity.sound converts)).trans declared.symm))

private def codeJAtDisplay : Option (SectionRead display.meaning display.motion (.codeJ start body branch endpoint path)) := by
  classical
  letI := host.identity.decide (jCode found) display.meaning.code.name
  exact if converts : host.identity.converts (jCode found) display.meaning.code.name then
    let candidate := fun X => liftMap (Russell.classifyLift (display.meaning.endpoint.family X)) (Map.identityMap _)
      (codePayload (site := site) found X) (codeFits found display converts X)
    if laws : Compatible candidate display.motion then
      some ⟨{ lexical := found.output
              checked := found.checks
              code := jCode found
              member := jMember found
              erased := jErased found
              native := ⟨candidate, laws.natural, laws.preserves⟩
              observes := fun X => (Map.equal_of_apply_eq fun point =>
                (Russell.classifyLift (display.meaning.endpoint.family X)).lift_value _ _
                  (codeFits found display converts X point)).symm },
            Morphism.ext (funext fun X => Map.equal_of_apply_eq fun point =>
              (Russell.classifyLift (display.meaning.endpoint.family X)).lift_parameter _ _
                (codeFits found display converts X point))⟩
    else none
  else none

/-- Read the selected result of an already checked kernel call in an
    actual reached display. The section must preserve its whole motion. -/
def readCodeJElimination {start body branch endpoint path : RawTerm}
    (found : Elimination host scope start body branch endpoint path) :
    Option (MemberRead host site (.codeJ start body branch endpoint path)) :=
  (retainedDisplays codes members).findSome? fun display =>
    (codeJAtDisplay found display).map fun value => ⟨display.annotation, display.meaning, display.motion, value⟩

def readCodeJMember (start body branch endpoint path : RawTerm) :
    Option (MemberRead host site (.codeJ start body branch endpoint path)) :=
  (readCodeJ host scope start body branch endpoint path).bind (readCodeJElimination codes members)

end CodeJ

private def nameOwn (display : Display (host := host) (site := site)) :
    Option (MemberRead host site (.memberJ domain first motive method last proof)) := by
  letI := host.identity.decide (code call) display.meaning.code.name
  exact if converts : host.identity.converts (code call) display.meaning.code.name then
    readOwnNamed call display.meaning.checked converts
  else none

private def asDisplayed (display : Display (host := host) (site := site)) :
    Option (MemberRead host site (.memberJ domain first motive method last proof)) :=
  (readAtDisplay call display.meaning display.motion).map fun value => ⟨display.annotation, display.meaning, display.motion, value⟩

private def readWith {Output : RawTerm → Type (u+2)} (reached : Option (MemberReader host site))
    (use : ∀ {rawDomain rawFirst rawMotive rawMethod rawLast rawProof},
      CheckedCall host site rawDomain rawFirst rawMotive rawMethod rawLast rawProof →
        Option (Output (.memberJ rawDomain rawFirst rawMotive rawMethod rawLast rawProof))) :
    (source : RawTerm) → Option (Output source)
  | .memberJ domain first motive method last proof =>
    let withChildren := reached.bind fun reads =>
      selectCallWith choices codes members converts external applications admitted
        (fun child => (reads child).orElse fun _ => SignatureNativeRawMemberSlotIdentityCompiler.readMember choices codes members child)
        domain first motive method last proof use
    withChildren.orElse fun _ =>
      selectCall choices codes members converts external applications admitted domain first motive method last proof use
  | _ => none

private def readOwnUsing (reached : Option (MemberReader host site)) : (source : RawTerm) → Option (MemberRead host site source) :=
  readWith choices codes members converts external applications admitted reached fun call =>
    (retainedDisplays codes members).findSome? (nameOwn call)

/-- Recover the strict result in its own action, using an original
    checked type name from the reached code or member table. -/
abbrev readOwnMember := readOwnUsing choices codes members converts external applications admitted none

/-- Recover a strict result in its own action using reached child sections. -/
abbrev readOwnMemberWith (reached : MemberReader host site) :=
  readOwnUsing choices codes members converts external applications admitted (some reached)

/-- The reached child sections suffice when their checked call has a
    retained result name and its selected value preserves the whole motion. -/
theorem readOwnMemberWith_automatic (reached : MemberReader host site)
    (present : call.type.index ∈ SignatureNativeRawAutomaticDomains.indexCandidates site.generated)
    (found : SignatureNativeRawMotiveProofName.elaborateWith call.type converts external applications admitted choices codes members
      (fun child => (reached child).orElse fun _ => SignatureNativeRawMemberSlotIdentityCompiler.readMember choices codes members child) =
        some call.checked)
    {address : Nat} (within : address < scope.locals.length) {old : Read host site (.variable address)}
    (codeAt : codes.variableAt address = some old)
    (convertible : host.identity.converts (code call) old.tree.evaluate.code.name)
    (strict : Compatible (selected call) (paths call)) :
    (readOwnMemberWith choices codes members converts external applications admitted reached
      (.memberJ domain first motive method last proof)).isSome := by
  let display : Display (host := host) (site := site) :=
    ⟨.variable address, old.tree.evaluate, old.tree.motions old.leaves⟩
  have retained : display ∈ retainedDisplays codes members := by
    refine List.mem_flatMap.mpr ⟨address, List.mem_range.mpr within, ?_⟩
    simp [atAddress, codeAt, display]
  have named : (nameOwn call display).isSome := by
    change host.identity.converts (code call) display.meaning.code.name at convertible
    simpa only [nameOwn, dite_eq_left convertible] using
      (readOwnNamed_exact call display.meaning.checked convertible).mpr strict
  have accepts : ((retainedDisplays codes members).findSome? (nameOwn call)).isSome :=
    List.findSome?_isSome_iff.mpr ⟨display, retained, named⟩
  obtain ⟨_, selected⟩ := Option.isSome_iff_exists.mp
    (selectCallWith_automatic choices codes members converts external applications admitted _
      (fun candidate => (retainedDisplays codes members).findSome? (nameOwn candidate)) present found accepts)
  simp only [readOwnMemberWith, readOwnUsing, readWith, Option.bind_some, selected, Option.orElse_some, Option.isSome_some]

private def readMemberUsing (reached : Option (MemberReader host site)) :
    (source : RawTerm) → Option (MemberRead host site source)
  | .codeJ start body branch endpoint path => readCodeJMember codes members start body branch endpoint path
  | source => (readWith choices codes members converts external applications admitted reached
      (fun call => (retainedDisplays codes members).findSome? (asDisplayed call)) source).orElse
      fun _ => readOwnUsing choices codes members converts external applications admitted reached source

/-- Try the original interpreted displays before naming the result in
    its own action. This keeps the checked result available to later terms. -/
abbrev readMember := readMemberUsing choices codes members converts external applications admitted none

/-- Read the reached J call from its actual interpreted children. -/
abbrev readMemberWith (reached : MemberReader host site) :=
  readMemberUsing choices codes members converts external applications admitted (some reached)

/-- Ask for the result directly at the expected checked type and
    motion of a subsequent identity or other exact section reader. -/
def readAtType {annotation : RawTerm} (expected : Read host site annotation) :
    (source : RawTerm) → Option (SectionRead expected.tree.evaluate (expected.tree.motions expected.leaves) source)
  | .codeJ start body branch endpoint path => (readCodeJ host scope start body branch endpoint path).bind fun found =>
    codeJAtDisplay found ⟨annotation, expected.tree.evaluate, expected.tree.motions expected.leaves⟩
  | source => (readWith choices codes members converts external applications admitted none fun call =>
      readAtDisplay call expected.tree.evaluate (expected.tree.motions expected.leaves)) source

/-- A compatible checked call at any reached index supplies the actual
    strict section at the expected type. -/
theorem readAtType_automatic {annotation : RawTerm} (expected : Read host site annotation)
    (present : call.type.index ∈ SignatureNativeRawAutomaticDomains.indexCandidates site.generated)
    (found : SignatureNativeRawMotiveProofName.elaborate call.type converts external applications admitted choices codes members =
      some call.checked)
    (accepted : (readAtDisplay call expected.tree.evaluate (expected.tree.motions expected.leaves)).isSome) :
    (readAtType choices codes members converts external applications admitted expected
      (.memberJ domain first motive method last proof)).isSome :=
  selectCall_automatic choices codes members converts external applications admitted
    (fun candidate => readAtDisplay candidate expected.tree.evaluate (expected.tree.motions expected.leaves)) present found accepted

/-- A member selected from the reached tables retains the original raw elaboration. -/
theorem readMember_checks {source : RawTerm} {value : MemberRead host site source}
    (_found : readMember choices codes members converts external applications admitted source = some value) :
    RawTerm.elaborate host scope source = some value.sectionRead.value.lexical :=
  value.sectionRead.value.checked

end Reached

section Applications

variable (choices : Choices B host) {Admits : ∀ {next old : Context.{u}}, Map next old → Prop}
  (converts : ConversionReplay host.identity host.identity) (external : Kernel host host Admits)
  (applications : ApplicationReads host host Admits) (identity : ∀ base : Context.{u}, Admits (Map.identityMap base))

/-- Resolve a strict J section at the code and member tables of each scope. -/
def scopedMembers : ScopedMembers B host := fun {_ current _} codes members source =>
  readMember choices codes members converts external applications (identity current.base) source

/-- Resolve J at the current site with strict reads of its immediate children. -/
def scopedMembersWith :
    ∀ {P : Prefix B} {current : Scope.{u}} {there : Site P.paths current},
      CodeSlots host there → Slots host there → MemberReader host there → MemberReader host there :=
  fun {_ current _} codes members reached =>
    readMemberWith choices codes members converts external applications (identity current.base) reached

private def readCarrier (codes : CodeSlots host site) (members : Slots host site) :
    (source : RawTerm) → Option (Member host site source) :=
  readWith choices codes members converts external applications (identity scope.base) none fun call =>
    (automaticDomains codes members).findSome? fun target =>
      (readAtCarrier call target.2).map Subtype.val

/-- Let the ordinary positive application reader consume the strict
    J result at the actual reached code and member tables. -/
def operands : ScopedOperands B host := fun codes members source =>
  (readCarrier choices converts external applications identity codes members source).orElse
    fun _ => nativeOperands codes members source

end Applications

end
end NatCubical.Glue.Sections.SignatureNativeRawDependentMemberJOperands
