import CubicalRawGlueSubstitutionReplay

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Raw.PathAbstractionSubstitution

open ScheduledRussellProducts (Small)
open FormationCompiler (Comparison Derivation)
open DependentPaths (endpointComparison endpointSite)
open MixedSubstitution (Code liftDimension)

variable {context next : Presheaf.{0}} {scope : Telescope context count}
variable {baseRegistry registry : Conversions}

def pullIso {type : Small context} {localType : Small next} {form : Derivation context type}
    {term : Raw scope} (picked : SelectedArgument baseRegistry form term) {change : Map next context}
    (comparison : Comparison localType type change) : FibrantIso (picked.inferred.type.reindex change) localType :=
  (picked.offeredIso.reindex change).thenIso (CutFreeJudgement.reverseIso comparison.iso)

def operandRequirement {type : Small context} {localType : Small next} {form : Derivation context type}
    {term : Raw scope} (picked : SelectedArgument baseRegistry form term) {change : Map next context}
    (comparison : Comparison localType type change) (targetForm : Derivation next localType) : ConversionRequirement :=
  ⟨⟨next, picked.inferred.type.reindex change, localType, .pull picked.inferred.checked.derivation.formation change, targetForm⟩,
    pullIso picked comparison⟩

private theorem converted_member {type : Small context} {localType : Small next} {form : Derivation context type}
    {term : Raw scope} (picked : SelectedArgument baseRegistry form term) {change : Map next context}
    (comparison : Comparison localType type change) :
    convert (pullIso picked comparison) (picked.inferred.checked.member.pull change) =
      Section.recover comparison (picked.checked.member.along change) := by
  change convert (CutFreeJudgement.reverseIso comparison.iso)
    (convert (picked.offeredIso.reindex change) (picked.inferred.checked.member.pull change)) = _
  rw [CutFreeJudgement.convert_pull, ← picked.chosen_member]
  exact section_eq_of_member (Section.recover_unique comparison (picked.checked.member.along change) _
    (CutFreeJudgement.localize_compares comparison picked.checked.member))

private theorem member_cast {type : Small context} {before after : Section type} (equal : before = after)
    (checked : Judgement scope before) :
    (⟨after, cast (congrArg (fun member : Section type => Judgement scope member) equal) checked⟩ : TypedAt scope type) =
      ⟨before, checked⟩ := by
  subst after
  rfl

def pullSelected {type : Small context} {localType : Small next} {form : Derivation context type}
    {term : Raw scope} (picked : SelectedArgument baseRegistry form term) (target : Telescope next nextCount)
    {change : Map next context} (written : Code next scope change)
    (comparison : Comparison localType type change) (targetForm : Derivation next localType)
    (preserves : baseRegistry.Extends registry)
    (offer : registry.readKey (operandRequirement picked comparison targetForm).key = some (pullIso picked comparison)) :
    SelectedArgument registry targetForm (.substitute target written term) :=
  let pulled := Typed.substitute target written picked.inferred
  let actual := Section.recover comparison (picked.checked.member.along change)
  let newProof := Judgement.convert targetForm (pullIso picked comparison) pulled.checked.derivation
  let retag := converted_member picked comparison
  let accepted := cast (congrArg (fun member : Section localType => Judgement target member) retag) newProof
  ⟨pulled, ⟨actual, accepted⟩, .substitute target written (picked.read.extendConversionRegistry preserves),
    (pulled.coerceTo_exact registry targetForm _).mpr ⟨_, offer, member_cast retag newProof⟩⟩

/-- Transport the ambient formation under the actual lift of the mixed substitution. -/
abbrev rebuiltAmbient (written : WrittenPathAbstraction context) (change : Map next context) :=
  written.formation.rebuild (liftDimension change)

def moved (written : WrittenPathAbstraction context) (change : Map next context)
    (boundary : DependentPaths.BoundaryCheck (rebuiltAmbient written change).value) : WrittenPathAbstraction next :=
  ⟨_, (rebuiltAmbient written change).tree, boundary⟩

private abbrev EndpointMap (ambient : DependentPaths.Ambient next) (side : Bool) :=
  Map next (ambient.reindex (endpointSite next side)).family.total

/-- Equality decisions for the natural maps in the two endpoint fibres supply an exact
boundary checker by conjunction. -/
def boundaryOfEndpointDecisions (ambient : DependentPaths.Ambient next)
    (decideEqual : ∀ side (first last : EndpointMap ambient side), Decidable (first = last)) :
    DependentPaths.BoundaryCheck ambient where
  test body ends :=
    @decide _ (decideEqual false (DependentPaths.computedEndpoints body false).member (ends false).member) &&
    @decide _ (decideEqual true (DependentPaths.computedEndpoints body true).member (ends true).member)
  exact body ends := by
    rw [Bool.and_eq_true]
    exact ⟨fun checks side => by
        cases side
        · exact of_decide_eq_true checks.1
        · exact of_decide_eq_true checks.2,
      fun fits => ⟨decide_eq_true (fits false), decide_eq_true (fits true)⟩⟩

/-- Push the actual mixed cut into both endpoint terms and under the new dimension. -/
def pushed (old : WrittenPathAbstraction context) (target : Telescope next nextCount) {change : Map next context}
    (written : Code next scope change) (boundary : DependentPaths.BoundaryCheck (rebuiltAmbient old change).value)
    (lower upper : Raw scope) (body : Raw (.dimension scope)) : Raw target :=
  .pathAbstractAt (moved old change boundary) (.substitute target written lower) (.substitute target written upper)
    (.substitute (.dimension target) written.underDimension body)

/-- The actual three independently checked premises of the original declared abstraction. -/
structure Inputs (registry : Conversions) (written : WrittenPathAbstraction context)
    (lower upper : Raw scope) (body : Raw (.dimension scope)) where
  lowerRead : SelectedArgument registry (written.endpointFormation false) lower
  upperRead : SelectedArgument registry (written.endpointFormation true) upper
  bodyRead : SelectedArgument registry written.formation body
  checked : written.boundary.test bodyRead.checked.member (written.endpoints lowerRead.checked.member upperRead.checked.member) = true

namespace Inputs

variable {written : WrittenPathAbstraction context} {lower upper : Raw scope} {body : Raw (.dimension scope)}

def result (inputs : Inputs baseRegistry written lower upper body) : Typed scope :=
  Typed.pathAbstractAt written inputs.lowerRead.checked inputs.upperRead.checked inputs.bodyRead.checked inputs.checked

theorem elaborates (inputs : Inputs baseRegistry written lower upper body) :
    Elaborates baseRegistry (.pathAbstractAt written lower upper body) inputs.result :=
  .pathAbstractAt written inputs.lowerRead.read inputs.upperRead.read inputs.bodyRead.read inputs.lowerRead.chosen
    inputs.upperRead.chosen inputs.bodyRead.chosen inputs.checked

theorem of_elaboration {value : Typed scope} (accepted : Elaborates baseRegistry (.pathAbstractAt written lower upper body) value) :
    ∃ inputs : Inputs baseRegistry written lower upper body, inputs.result = value := by
  cases accepted with
  | pathAbstractAt _ lowerRead upperRead bodyRead lowerFits upperFits bodyFits boundary =>
    exact ⟨⟨⟨_, _, lowerRead, lowerFits⟩, ⟨_, _, upperRead, upperFits⟩, ⟨_, _, bodyRead, bodyFits⟩, boundary⟩, rfl⟩

abbrev oldEnds (inputs : Inputs baseRegistry written lower upper body) :=
  written.endpoints inputs.lowerRead.checked.member inputs.upperRead.checked.member

abbrev localEnds (inputs : Inputs baseRegistry written lower upper body) (change : Map next context) :=
  DependentPaths.pullDeclaredEndpoints change (rebuiltAmbient written change).comparison inputs.oldEnds

abbrev localBody (inputs : Inputs baseRegistry written lower upper body) (change : Map next context) :=
  inputs.bodyRead.checked.member.rebuilt written.formation (liftDimension change)

theorem localBoundary (inputs : Inputs baseRegistry written lower upper body) (change : Map next context) :
    DependentPaths.BoundaryMatches (inputs.localBody change) (inputs.localEnds change) :=
  DependentPaths.boundary_substitute change (rebuiltAmbient written change).comparison inputs.bodyRead.checked.member
    (inputs.localBody change) (Section.recover_compares (rebuiltAmbient written change).comparison inputs.bodyRead.checked.member)
    inputs.oldEnds ((written.boundary.exact _ _).mp inputs.checked)

abbrev localMember (inputs : Inputs baseRegistry written lower upper body) (change : Map next context) :=
  DependentPaths.abstractAt (inputs.localBody change) (inputs.localEnds change) (inputs.localBoundary change)

def localFormation (inputs : Inputs baseRegistry written lower upper body) (change : Map next context) :=
  DependentPaths.formPath (rebuiltAmbient written change).tree (inputs.localEnds change)

def comparison (inputs : Inputs baseRegistry written lower upper body) (change : Map next context) :
    Comparison (DependentPaths.pathType (inputs.localEnds change)) inputs.result.type change :=
  DependentPaths.declaredPathComparison change (rebuiltAmbient written change).comparison
    inputs.oldEnds (inputs.localEnds change)
    (DependentPaths.pullDeclaredEndpoints_compares change (rebuiltAmbient written change).comparison inputs.oldEnds)

theorem comparison_reads (inputs : Inputs baseRegistry written lower upper body) (change : Map next context) :
    Section.Compares (inputs.comparison change) inputs.result.checked.member (inputs.localMember change) :=
  DependentPaths.abstractAt_compares_declared change (rebuiltAmbient written change).comparison
    inputs.bodyRead.checked.member (inputs.localBody change)
    (Section.recover_compares (rebuiltAmbient written change).comparison inputs.bodyRead.checked.member)
    inputs.oldEnds (inputs.localEnds change)
    (DependentPaths.pullDeclaredEndpoints_compares change (rebuiltAmbient written change).comparison inputs.oldEnds)
    ((written.boundary.exact _ _).mp inputs.checked) (inputs.localBoundary change)

inductive OperandSlot where
  | lower
  | upper
  | body

inductive QuerySlot where
  | operand (position : OperandSlot)
  | restore

def operandRequests (inputs : Inputs baseRegistry written lower upper body) (change : Map next context) :
    OperandSlot → ConversionRequirement
  | .lower => operandRequirement inputs.lowerRead (endpointComparison change (rebuiltAmbient written change).comparison false)
      (.pull (rebuiltAmbient written change).tree (endpointSite next false))
  | .upper => operandRequirement inputs.upperRead (endpointComparison change (rebuiltAmbient written change).comparison true)
      (.pull (rebuiltAmbient written change).tree (endpointSite next true))
  | .body => operandRequirement inputs.bodyRead (rebuiltAmbient written change).comparison (rebuiltAmbient written change).tree

def requests (inputs : Inputs baseRegistry written lower upper body) (change : Map next context) : QuerySlot → ConversionRequirement
  | .operand position => inputs.operandRequests change position
  | .restore => ⟨⟨next, DependentPaths.pathType (inputs.localEnds change), inputs.result.type.reindex change,
      inputs.localFormation change, .pull inputs.result.checked.derivation.formation change⟩, (inputs.comparison change).iso⟩

private theorem given_abstraction_eq {ambient : DependentPaths.Ambient next} (form : Derivation _ ambient)
    {target : Telescope next targetCount} {first last : DependentPaths.Endpoints ambient} (equal : first = last)
    (body : Section ambient) (fitFirst : DependentPaths.BoundaryMatches body first) (fitLast : DependentPaths.BoundaryMatches body last) :
    Typed.given (scope := target) (DependentPaths.formPath form first) (DependentPaths.abstractAt body first fitFirst) =
      Typed.given (DependentPaths.formPath form last) (DependentPaths.abstractAt body last fitLast) := by
  subst last
  rfl

/-- The actual pushed abstraction checks using the three transported operand offers.
The old boundary entails the new one in the independently checked endpoint fibres. -/
theorem recheck_pushed (inputs : Inputs baseRegistry written lower upper body) (target : Telescope next targetCount)
    {change : Map next context} (cut : Code next scope change)
    (boundary : DependentPaths.BoundaryCheck (rebuiltAmbient written change).value) (preserves : baseRegistry.Extends registry)
    (lowOffer : registry.readKey (inputs.operandRequests change .lower).key = some (inputs.operandRequests change .lower).answer)
    (highOffer : registry.readKey (inputs.operandRequests change .upper).key = some (inputs.operandRequests change .upper).answer)
    (bodyOffer : registry.readKey (inputs.operandRequests change .body).key = some (inputs.operandRequests change .body).answer) :
    Elaborates registry (pushed written target cut boundary lower upper body)
      (.given (inputs.localFormation change) (inputs.localMember change)) := by
  let targetWritten := moved written change boundary
  let ambient := (rebuiltAmbient written change).comparison
  let low := pullSelected inputs.lowerRead target cut (endpointComparison change ambient false)
    (targetWritten.endpointFormation false) preserves lowOffer
  let high := pullSelected inputs.upperRead target cut (endpointComparison change ambient true)
    (targetWritten.endpointFormation true) preserves highOffer
  let principal := pullSelected inputs.bodyRead (.dimension target) cut.underDimension ambient targetWritten.formation preserves bodyOffer
  have endEq : targetWritten.endpoints low.checked.member high.checked.member = inputs.localEnds change := by
    funext side
    cases side <;> rfl
  have fit : DependentPaths.BoundaryMatches principal.checked.member
      (targetWritten.endpoints low.checked.member high.checked.member) := by
    rw [endEq]
    exact inputs.localBoundary change
  let success := (boundary.exact _ _).mpr fit
  have actual : Elaborates registry (pushed written target cut boundary lower upper body)
      (.pathAbstractAt targetWritten low.checked high.checked principal.checked success) :=
    .pathAbstractAt targetWritten low.read high.read principal.read low.chosen high.chosen principal.chosen success
  have equal := given_abstraction_eq (target := target) targetWritten.formation endEq principal.checked.member
    ((boundary.exact _ _).mp success) (inputs.localBoundary change)
  exact equal ▸ actual

/-- Once restored at the literal outer-cut formation, the syntax-directed and outer-cut
routes are independently checked with the same full typed reading. -/
theorem recheck_routes (inputs : Inputs baseRegistry written lower upper body) (target : Telescope next targetCount)
    {change : Map next context} (cut : Code next scope change)
    (boundary : DependentPaths.BoundaryCheck (rebuiltAmbient written change).value) (preserves : baseRegistry.Extends registry)
    (offers : ConversionRequirement.Satisfied (inputs.requests change) registry) :
    ∃ outside inside, Elaborates registry (.substitute target cut (.pathAbstractAt written lower upper body)) outside ∧
      Elaborates registry (.ascribe (.pull inputs.result.checked.derivation.formation change)
        (pushed written target cut boundary lower upper body)) inside ∧ outside.inferredMember = inside.inferredMember := by
  let code := Derivation.pull inputs.result.checked.derivation.formation change
  let built : Typed target := .given (inputs.localFormation change) (inputs.localMember change)
  let iso := (inputs.comparison change).iso
  let selected : TypedAt target (inputs.result.type.reindex change) :=
    ⟨convert iso built.checked.member, .convert code iso built.checked.derivation⟩
  have restored : built.coerceTo registry code = some selected :=
    (built.coerceTo_exact registry code selected).mpr ⟨iso, offers .restore, rfl⟩
  have pushedRead := inputs.recheck_pushed target cut boundary preserves
    (offers (.operand .lower)) (offers (.operand .upper)) (offers (.operand .body))
  refine ⟨_, _, .substitute target cut (inputs.elaborates.extendConversionRegistry preserves),
    .ascribe code pushedRead restored, ?_⟩
  exact congrArg (fun value => InferredMember.mk _ value code) (CutFreeJudgement.convert_to_pull _ (inputs.comparison_reads change)).symm

private def formationIsPull {site : Presheaf.{0}} {type : Small site} : Derivation site type → Bool
  | .pull _ _ => true
  | _ => false

private theorem operandKey_ne_restoration (inputs : Inputs baseRegistry written lower upper body) (change : Map next context)
    (position : OperandSlot) : (inputs.operandRequests change position).key ≠ (inputs.requests change .restore).key := by
  intro equal
  have classified := congrArg (fun key : ConversionKey => formationIsPull key.source) equal
  cases position <;> cases classified

/-- The restoration source is Path-headed, and each operand source is an explicit pull.
Consequently coherence only has to be checked among the three actual operand keys. -/
theorem requests_coherent_iff (inputs : Inputs baseRegistry written lower upper body) (change : Map next context) :
    ConversionRequirement.Coherent (inputs.requests change) ↔
      ConversionRequirement.Coherent (inputs.operandRequests change) := by
  constructor
  · intro coherent first last equal
    exact coherent (.operand first) (.operand last) equal
  · intro coherent first last equal
    cases first with
    | operand first =>
      cases last with
      | operand last => exact coherent first last equal
      | restore => exact (inputs.operandKey_ne_restoration change first equal).elim
    | restore =>
      cases last with
      | operand last => exact (inputs.operandKey_ne_restoration change last equal.symm).elim
      | restore => rfl

theorem admits_conservatively_iff (inputs : Inputs baseRegistry written lower upper body) (change : Map next context) :
    (∃ registry, baseRegistry.Extends registry ∧ ConversionRequirement.Satisfied (inputs.requests change) registry ∧
      ConversionRequirement.Retains (inputs.requests change) baseRegistry registry) ↔
      ConversionRequirement.Coherent (inputs.operandRequests change) ∧
        ConversionRequirement.OldAnswersAgree (inputs.requests change) baseRegistry := by
  constructor
  · rintro ⟨candidate, retains, offered, fallback⟩
    have coherent := ConversionRequirement.coherent_of_satisfied _ offered
    exact ⟨(inputs.requests_coherent_iff change).mp coherent,
      (ConversionRequirement.conservative_installation_iff _ baseRegistry coherent).mp ⟨candidate, retains, offered, fallback⟩⟩
  · rintro ⟨operandCoherence, prior⟩
    exact (ConversionRequirement.conservative_installation_iff _ baseRegistry
      ((inputs.requests_coherent_iff change).mpr operandCoherence)).mpr prior

/-- Install the actual transported Path requests without changing old successful queries.
The operational checker then verifies both source routes at their common full formation. -/
theorem install_replay (inputs : Inputs baseRegistry written lower upper body) (target : Telescope next targetCount)
    {change : Map next context} (cut : Code next scope change)
    (boundary : DependentPaths.BoundaryCheck (rebuiltAmbient written change).value)
    (coherent : ConversionRequirement.Coherent (inputs.operandRequests change))
    (prior : ConversionRequirement.OldAnswersAgree (inputs.requests change) baseRegistry) :
    let registry := ConversionRequirement.install (inputs.requests change) baseRegistry
    ∃ outside inside,
      (.substitute target cut (.pathAbstractAt written lower upper body) : Raw target).infer registry = some outside ∧
      (Raw.ascribe (.pull inputs.result.checked.derivation.formation change)
        (pushed written target cut boundary lower upper body)).infer registry = some inside ∧
      outside.inferredMember = inside.inferredMember := by
  have all := (inputs.requests_coherent_iff change).mpr coherent
  have preserves := ConversionRequirement.install_extends_of_agree _ baseRegistry all prior
  have offers := ConversionRequirement.install_satisfies _ baseRegistry all
  obtain ⟨outside, inside, outerRead, innerRead, same⟩ := inputs.recheck_routes target cut boundary preserves offers
  exact ⟨outside, inside, (Raw.infer_iff _ _ _).mpr outerRead, (Raw.infer_iff _ _ _).mpr innerRead, same⟩

end Inputs

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Raw.PathAbstractionSubstitution
