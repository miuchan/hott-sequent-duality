import CubicalParameterUnifiedReduction

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ParameterRaw

open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)

/-- Administrative moves retain the exact conversion already chosen
by the checker. Fusion additionally requires the direct query to
choose the composite of the two written conversions. -/
inductive AdministrativeRootStep (registry : Conversions) :
    {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    ParameterRaw scope → ParameterRaw scope → Prop
  | ascribedVariable {context : Presheaf.{0}} {scope : Telescope context count} {type : Small context}
      (form : Derivation context type) (index : Fin count)
      (picked : ParameterSelectedArgument registry form (.variable scope index)) :
      AdministrativeRootStep registry (.ascribe form (.variable scope index)) (.given form picked.checked.member)
  | fuseAscriptions {context : Presheaf.{0}} {scope : Telescope context count} {middle after : Small context}
      (middleForm : Derivation context middle) (finalForm : Derivation context after)
      (body : ParameterRaw scope) (read : Typed scope) (checked : ParameterElaborates registry body read)
      (first : FibrantIso read.type middle) (second : FibrantIso middle after)
      (middleFits : registry.query read.checked.derivation.formation middleForm = some first)
      (finalFits : registry.query middleForm finalForm = some second)
      (directFits : registry.query read.checked.derivation.formation finalForm = some (first.thenIso second)) :
      AdministrativeRootStep registry (.ascribe finalForm (.ascribe middleForm body)) (.ascribe finalForm body)

private theorem coercion_exact {context : Presheaf.{0}} {scope : Telescope context count} {type : Small context}
    {registry : Conversions} {old : Typed scope} {form : Derivation context type} {iso : FibrantIso old.type type}
    (chosen : registry.query old.checked.derivation.formation form = some iso) :
    old.coerceTo registry form = some
      ⟨convert iso old.checked.member, .convert form iso old.checked.derivation⟩ :=
  (old.coerceTo_exact registry form _).mpr ⟨iso, chosen, rfl⟩

private theorem convert_then {context : Presheaf.{0}} {before middle after : Small context}
    (member : Section before) (first : FibrantIso before middle) (next : FibrantIso middle after) :
    convert next (convert first member) = convert (first.thenIso next) member :=
  rfl

theorem AdministrativeRootStep.preserve {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {before after : ParameterRaw scope} {input : Typed scope}
    (move : AdministrativeRootStep registry before after) (accepted : ParameterElaborates registry before input) :
    ∃ output, ParameterElaborates registry after output ∧ input.inferredMember = output.inferredMember := by
  cases move with
  | ascribedVariable form index picked =>
    cases accepted with
    | ascribe _ read fits =>
      have actual := picked.exact read fits
      cases actual
      obtain ⟨_, _, same⟩ := (picked.inferred.coerceTo_exact registry form _).mp picked.chosen
      refine ⟨_, .given form picked.checked.member, ?_⟩
      rw [same]
      rfl
  | fuseAscriptions middleForm finalForm body read checked first second middleFits finalFits directFits =>
    cases accepted with
    | ascribe _ inner outerChoice =>
      cases inner with
      | ascribe _ bodyRead innerChoice =>
        have underneath := bodyRead.unique checked
        cases underneath
        have foundMiddle := coercion_exact middleFits
        have sameMiddle := Option.some.inj (innerChoice.symm.trans foundMiddle)
        cases sameMiddle
        let intermediate : Typed scope :=
          ⟨_, ⟨convert first read.checked.member, .convert middleForm first read.checked.derivation⟩⟩
        have foundFinal : intermediate.coerceTo registry finalForm =
            some ⟨convert second (convert first read.checked.member),
              .convert finalForm second (.convert middleForm first read.checked.derivation)⟩ :=
          coercion_exact (old := intermediate) finalFits
        have sameFinal := Option.some.inj (outerChoice.symm.trans foundFinal)
        cases sameFinal
        exact ⟨_, .ascribe finalForm checked (coercion_exact directFits),
          congrArg (fun member => InferredMember.mk _ member finalForm) (convert_then read.checked.member first second)⟩

theorem AdministrativeRootStep.decreases {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {before after : ParameterRaw scope} (move : AdministrativeRootStep registry before after) :
    after.reductionSize < before.reductionSize := by
  cases move <;> simp only [reductionSize] <;> omega

def administrativeRule (registry : Conversions) : RootRule :=
  ⟨fun first next => PrincipalStep registry first next ∨ AdministrativeRootStep registry first next⟩

abbrev AdministrativeStep {context : Presheaf.{0}} {scope : Telescope context count} (registry : Conversions) :
    ParameterRaw scope → ParameterRaw scope → Prop :=
  ContextStep (administrativeRule registry)

abbrev AdministrativeSteps {context : Presheaf.{0}} {scope : Telescope context count} (registry : Conversions) :
    ParameterRaw scope → ParameterRaw scope → Prop :=
  ContextSteps (administrativeRule registry)

theorem administrative_preserves (registry : Conversions) :
    CheckPreserving (administrativeRule registry) registry := by
  intro _ _ _ _ _ move _ accepted
  rcases move with principal | administrative
  · exact principalRule_preserves registry principal accepted
  · exact administrative.preserve accepted

theorem administrative_decreases (registry : Conversions) : RootDecreasing (administrativeRule registry) := by
  intro _ _ _ _ _ move
  rcases move with principal | administrative
  · exact principalRule_decreases registry principal
  · exact administrative.decreases

theorem administrative_stronglyNormalizing {context : Presheaf.{0}} (scope : Telescope context count)
    (registry : Conversions) : WellFounded (fun next first : ParameterRaw scope => AdministrativeStep registry first next) :=
  ContextStep.stronglyNormalizing (administrative_decreases registry)

theorem AdministrativeSteps.recheck {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {before after : ParameterRaw scope} {input : Typed scope}
    (path : AdministrativeSteps registry before after) (accepted : before.infer registry = some input) :
    ∃ output, after.infer registry = some output ∧ input.inferredMember = output.inferredMember :=
  ContextSteps.recheck path (administrative_preserves registry) accepted

theorem administrative_given_terminal {context : Presheaf.{0}} {scope : Telescope context count}
    (registry : Conversions) {type : Small context} (form : Derivation context type) (member : Section type) :
    Terminal (administrativeRule registry) (.given (scope := scope) form member) := by
  intro next move
  cases move with
  | root head =>
    change PrincipalStep registry _ _ ∨ AdministrativeRootStep registry _ _ at head
    rcases head with principal | administrative
    · exact given_terminal registry form member next (.root principal)
    · cases administrative

theorem UnifiedStep.administrative {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {first next : ParameterRaw scope} (step : UnifiedStep registry first next) :
    AdministrativeStep registry first next := by
  induction step with
  | root head => exact .root (.inl head)
  | lambda form _ ih => exact .lambda form ih
  | abstract _ ih => exact .abstract ih
  | declaredLower form upper body _ ih => exact .declaredLower form upper body ih
  | declaredUpper form lower body _ ih => exact .declaredUpper form lower body ih
  | declaredBody form lower upper _ ih => exact .declaredBody form lower upper ih
  | application position _ ih => exact .application position ih
  | substitute target written _ ih => exact .substitute target written ih
  | ascribe form _ ih => exact .ascribe form ih
  | composeCap written walls _ ih => exact .composeCap written walls ih
  | composeWall written cap index _ others ih => exact .composeWall written cap index ih others
  | applyFn head tail argument _ ih => exact .applyFn head tail argument ih
  | applyArg head tail function _ ih => exact .applyArg head tail function ih
  | pairLeft head tail right _ ih => exact .pairLeft head tail right ih
  | pairRight head tail left _ ih => exact .pairRight head tail left ih
  | projectFirst head tail _ ih => exact .projectFirst head tail ih
  | projectSecond head tail _ ih => exact .projectSecond head tail ih
  | glueBase form agreement part _ ih => exact .glueBase form agreement part ih
  | gluePart form agreement base _ ih => exact .gluePart form agreement base ih
  | unglue _ ih => exact .unglue ih
  | russellCode form meaning value _ ih => exact .russellCode form meaning value ih
  | russellValue form meaning code _ ih => exact .russellValue form meaning code ih

theorem UnifiedSteps.administrative {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {first next : ParameterRaw scope} (path : UnifiedSteps registry first next) :
    AdministrativeSteps registry first next := by
  induction path with
  | refl => exact .refl _
  | more move _ ih => exact .more (UnifiedStep.administrative move) ih

/-- The source checker chooses the conversion for a contextual
variable. The selected section is installed at the original ascription. -/
def chooseAscribedVariable {context : Presheaf.{0}} {scope : Telescope context count} {type : Small context}
    (registry : Conversions) (form : Derivation context type) (index : Fin count) :
    Option {target : ParameterRaw scope //
      AdministrativeRootStep registry (.ascribe form (.variable scope index)) target} :=
  (ParameterSelectedArgument.select registry form (.variable scope index)).map fun picked =>
    ⟨_, .ascribedVariable form index picked⟩

theorem chooseAscribedVariable_exact {context : Presheaf.{0}} {scope : Telescope context count} {type : Small context}
    (registry : Conversions) (form : Derivation context type) (index : Fin count) (target : ParameterRaw scope) :
    (chooseAscribedVariable registry form index).map Subtype.val = some target ↔
      AdministrativeRootStep registry (.ascribe form (.variable scope index)) target := by
  constructor
  · intro selected
    obtain ⟨result, _, rfl⟩ := Option.map_eq_some_iff.mp selected
    exact result.property
  · intro move
    cases move with
    | ascribedVariable _ _ picked =>
      simp only [chooseAscribedVariable, picked.select_complete, Option.map_some]

def IsLeaf {context : Presheaf.{0}} {scope : Telescope context count} : ParameterRaw scope → Prop
  | .given _ _ | .variable _ _ => True
  | _ => False

def suppliedReading {context : Presheaf.{0}} {scope : Telescope context count}
    (reading : InferredMember context) : ParameterRaw scope :=
  .given reading.formation reading.member

private theorem selected_formation {context : Presheaf.{0}} {scope : Telescope context count} {type : Small context}
    {registry : Conversions} {input : Typed scope} {form : Derivation context type} {chosen : TypedAt scope type}
    (found : input.coerceTo registry form = some chosen) : chosen.derivation.formation = form := by
  obtain ⟨_, _, rfl⟩ := (input.coerceTo_exact registry form chosen).mp found
  rfl

theorem ascription_reduces_to_leaf {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {type : Small context} {form : Derivation context type}
    {body : ParameterRaw scope} {input : Typed scope} (leaf : body.IsLeaf)
    (accepted : (ParameterRaw.ascribe form body).infer registry = some input) :
    AdministrativeStep registry (.ascribe form body) (suppliedReading input.inferredMember) := by
  have checked := ParameterRaw.infer_sound accepted
  cases checked with
  | ascribe _ read fits =>
    rename_i original member
    have formed := selected_formation fits
    change AdministrativeStep registry (.ascribe form body) (.given member.derivation.formation member.member)
    rw [formed]
    cases read with
    | given source value =>
      exact .root (.inl (.leaf (.ascribed source value form ⟨_, _, .given source value, fits⟩)))
    | «variable» scope index =>
      exact .root (.inr (.ascribedVariable form index ⟨_, _, .variable scope index, fits⟩))
    | _ => cases leaf

theorem substituted_ascription_reduces_to_leaf {context new : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {type : Small context} {form : Derivation context type}
    {body : ParameterRaw scope} {newScope : Telescope new newCount} {change : Map new context}
    {written : MixedSubstitution.Code new scope change} {input : Typed newScope} (leaf : body.IsLeaf)
    (accepted : (ParameterRaw.substitute newScope written (.ascribe form body)).infer registry = some input) :
    AdministrativeSteps registry (.substitute newScope written (.ascribe form body)) (suppliedReading input.inferredMember) := by
  have checked := ParameterRaw.infer_sound accepted
  cases checked with
  | substitute _ _ read =>
    rename_i observed
    have inner := ascription_reduces_to_leaf leaf ((ParameterRaw.infer_iff _ _ _).mpr read)
    refine .more (.substitute newScope written inner) (.single ?_)
    exact .root (.inl (.leaf (.given newScope written observed.inferredMember.formation observed.inferredMember.member)))

private theorem ascribe_path {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {type : Small context} (form : Derivation context type)
    {before after : ParameterRaw scope} (path : AdministrativeSteps registry before after) :
    AdministrativeSteps registry (.ascribe form before) (.ascribe form after) := by
  induction path with
  | refl => exact .refl _
  | more step _ ih => exact .more (.ascribe form step) ih

private theorem substitute_path {context new : Presheaf.{0}} {scope : Telescope context count} {registry : Conversions}
    {before after : ParameterRaw scope} (newScope : Telescope new newCount)
    {change : Map new context} (cut : MixedSubstitution.Code new scope change)
    (path : AdministrativeSteps registry before after) :
    AdministrativeSteps registry (.substitute newScope cut before) (.substitute newScope cut after) := by
  induction path with
  | refl => exact .refl _
  | more step _ ih => exact .more (.substitute newScope cut step) ih

/-- The declared-endpoint branches join if the body and selected
endpoint reduce to leaves in their own scopes. -/
theorem declared_endpoint_join {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {written : WrittenPathAbstraction context}
    {lower upper : ParameterRaw scope} {body : ParameterRaw (.dimension scope)}
    {position : WrittenPosition scope} {side : Bool} (endpoint : Geometry.AtEndpoint position side)
    {localBody : ParameterRaw (.dimension scope)} {localEndpoint : ParameterRaw scope}
    (bodySteps : AdministrativeSteps registry body localBody)
    (endpointSteps : AdministrativeSteps registry (if side then upper else lower) localEndpoint)
    (bodyLeaf : localBody.IsLeaf) (endpointLeaf : localEndpoint.IsLeaf) {input : Typed scope}
    (accepted : (ParameterRaw.pathApply (.pathAbstractAt written lower upper body) position).infer registry = some input) :
    AdministrativeSteps registry (instantiatePosition position (.ascribe written.formation body))
      (suppliedReading input.inferredMember) ∧
    AdministrativeSteps registry (declaredEndpoint written lower upper side) (suppliedReading input.inferredMember) ∧
    Terminal (administrativeRule registry) (suppliedReading (scope := scope) input.inferredMember) := by
  obtain ⟨betaRead, betaAccepted, betaSame⟩ :=
    (PathRootStep.declaredBeta written lower upper body position).recheck accepted
  obtain ⟨endpointRead, endpointAccepted, endpointSame⟩ :=
    (PathRootStep.endpoint written lower upper body position side endpoint).recheck accepted
  let cut := (MixedSubstitution.Code.factor scope (Map.identityMap context)).dimension position.interpret
  have betaPrefix := substitute_path scope cut (ascribe_path written.formation bodySteps)
  obtain ⟨bodyRead, bodyAccepted, bodySame⟩ := AdministrativeSteps.recheck betaPrefix betaAccepted
  have betaPath := betaPrefix.trans (substituted_ascription_reduces_to_leaf bodyLeaf bodyAccepted)
  have endPrefix : AdministrativeSteps registry (declaredEndpoint written lower upper side)
      (.ascribe (written.endpointFormation side) localEndpoint) := by
    cases side
    · exact ascribe_path (written.endpointFormation false) endpointSteps
    · exact ascribe_path (written.endpointFormation true) endpointSteps
  obtain ⟨value, valueAccepted, valueSame⟩ := AdministrativeSteps.recheck endPrefix endpointAccepted
  have endPath := endPrefix.trans (.single (ascription_reduces_to_leaf endpointLeaf valueAccepted))
  rw [← bodySame, ← betaSame] at betaPath
  rw [← valueSame, ← endpointSame] at endPath
  exact ⟨betaPath, endPath,
    administrative_given_terminal registry input.inferredMember.formation input.inferredMember.member⟩

theorem declared_endpoint_join_of_leaves {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {written : WrittenPathAbstraction context}
    {lower upper : ParameterRaw scope} {body : ParameterRaw (.dimension scope)}
    {position : WrittenPosition scope} {side : Bool} (endpoint : Geometry.AtEndpoint position side)
    (bodyLeaf : body.IsLeaf) (endpointLeaf : (if side then upper else lower).IsLeaf) {input : Typed scope}
    (accepted : (ParameterRaw.pathApply (.pathAbstractAt written lower upper body) position).infer registry = some input) :
    AdministrativeSteps registry (instantiatePosition position (.ascribe written.formation body))
      (suppliedReading input.inferredMember) ∧
    AdministrativeSteps registry (declaredEndpoint written lower upper side) (suppliedReading input.inferredMember) ∧
    Terminal (administrativeRule registry) (suppliedReading (scope := scope) input.inferredMember) :=
  declared_endpoint_join endpoint (.refl _) (.refl _) bodyLeaf endpointLeaf accepted

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ParameterRaw
