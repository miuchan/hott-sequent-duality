import CubicalRawGeometryElaboration
import CubicalRawReductionMeasure

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma

open FormationCompiler (Comparison Derivation)
open ScheduledRussellProducts (Small)
open DependentPaths (Ambient Endpoints Interval scopedPosition siteMap endpointSite endpointPosition
  abstractAt computedEndpoints pathType line evaluationSite applyHead)
open MixedSubstitution (Code liftDimension)

namespace Geometry

variable {context : Presheaf.{0}} {scope : Telescope context count}

/-- The endpoint test is a condition on the actual written canonical
code family, including at sites that have no scoped dimension names. -/
def AtEndpoint (position : WrittenPosition scope) (side : Bool) : Prop :=
  position = WrittenPosition.reflect scope (endpointPosition context side)

theorem atEndpoint_iff (position : WrittenPosition scope) (side : Bool) :
    AtEndpoint position side ↔ position.interpret = endpointPosition context side := by
  constructor
  · intro exact
    exact (congrArg WrittenPosition.interpret exact).trans (WrittenPosition.interpret_reflect _ _)
  · intro interpreted
    exact (WrittenPosition.reflect_interpret position).symm.trans (congrArg (WrittenPosition.reflect scope) interpreted)

theorem AtEndpoint.substitute {new : Presheaf.{0}} {position : WrittenPosition scope} {side : Bool}
    (atEnd : AtEndpoint position side) (newScope : Telescope new newCount) {change : Map new context}
    (cut : Code new scope change) :
    AtEndpoint (position.substitute newScope cut) side := by
  apply (atEndpoint_iff _ _).mpr
  rw [WrittenPosition.interpret_substitute, (atEndpoint_iff _ _).mp atEnd]
  rfl

/-- Specialization uses the actual interval element over the base.
The pull of the position and the lift of the cut form a strict square. -/
theorem specialize_substitute {new : Presheaf.{0}} (position : WrittenPosition scope)
    (newScope : Telescope new newCount) {change : Map new context} (cut : Code new scope change) :
    (siteMap (position.substitute newScope cut).interpret).thenMap (liftDimension change) =
      change.thenMap (siteMap position.interpret) := rfl

end Geometry

namespace Raw

def instantiateWrittenPosition {context : Presheaf.{0}} {scope : Telescope context count}
    (position : WrittenPosition scope) (body : Raw (.dimension scope)) : Raw scope :=
  .substitute scope (.dimension (Code.factor scope (Map.identityMap context)) position.interpret) body

inductive WrittenPathRoot {context : Presheaf.{0}} {scope : Telescope context count}
    (position : WrittenPosition scope) : Raw scope → Raw scope → Prop
  | beta (body : Raw (.dimension scope)) :
      WrittenPathRoot position (.pathAbstract body) (instantiateWrittenPosition position body)
  | declaredBeta (written : WrittenPathAbstraction context) (lower upper : Raw scope) (body : Raw (.dimension scope)) :
      WrittenPathRoot position (.pathAbstractAt written lower upper body)
        (instantiateWrittenPosition position (.ascribe written.formation body))
  | endpoint (written : WrittenPathAbstraction context) (lower upper : Raw scope) (body : Raw (.dimension scope))
      (side : Bool) (atEnd : Geometry.AtEndpoint position side) :
      WrittenPathRoot position (.pathAbstractAt written lower upper body) (declaredEndpoint written lower upper side)

end Raw

private def pulledRead {context lineContext : Presheaf.{0}} {type : Small lineContext}
    (form : Derivation lineContext type) (map : Map context lineContext) (member : Section (type.reindex map)) :
    InferredMember context :=
  ⟨_, member, .pull form map⟩

private theorem compare_pulled {context lineContext : Presheaf.{0}} {type : Small lineContext}
    (form : Derivation lineContext type) {first next : Map context lineContext} (same : first = next)
    (left : Section (type.reindex first)) (right : Section (type.reindex next))
    (projects : ∀ {d} (site : context.At d), (type.family.reindexFamilyMap first).value.apply (left.member.apply site) =
      (type.family.reindexFamilyMap next).value.apply (right.member.apply site)) :
    pulledRead form first left = pulledRead form next right := by
  subst next
  have sameMap : left.member = right.member := Map.equal_of_apply_eq fun site =>
    (type.family.reindexLift first).ext ((left.indexed site).trans (right.indexed site).symm) (projects site)
  cases left
  cases right
  cases sameMap
  rfl

private def applicationReading {context : Presheaf.{0}} {scope : Telescope context count} {ambient : Ambient context}
    (form : Derivation _ ambient) (ends : Endpoints ambient) (path : Section (pathType ends))
    (position : WrittenPosition scope) : Typed scope :=
  let map := position.interpret
  .given (.pull form (evaluationSite (line ends) map)) (applyHead (line ends) path map)

private theorem application_beta {context : Presheaf.{0}} {scope : Telescope context count} {ambient : Ambient context}
    (form : Derivation _ ambient) (body : Section ambient) (ends : Endpoints ambient)
    (fit : DependentPaths.BoundaryMatches body ends) (position : WrittenPosition scope) :
    (applicationReading form ends (abstractAt body ends fit) position).inferredMember =
      pulledRead form (siteMap position.interpret) (body.pull (siteMap position.interpret)) := by
  apply compare_pulled form (DependentPaths.expectedSite (endpoints := ends) position.interpret)
  intro d site
  let actualSite := siteMap position.interpret
  exact (DependentPaths.abstractAt_apply_value body ends fit position.interpret site).trans
    (Section.recover_value (Comparison.canonical ambient actualSite) (body.along actualSite) site).symm

private theorem application_endpoint {context : Presheaf.{0}} {scope : Telescope context count} {ambient : Ambient context}
    (form : Derivation _ ambient) (ends : Endpoints ambient) (path : Section (pathType ends))
    (position : WrittenPosition scope) (side : Bool) (atEnd : Geometry.AtEndpoint position side) :
    (applicationReading form ends path position).inferredMember = pulledRead form (endpointSite context side) (ends side) := by
  unfold applicationReading
  rw [(Geometry.atEndpoint_iff _ _).mp atEnd]
  apply compare_pulled form (DependentPaths.expectedSite (endpoints := ends) (endpointPosition context side))
  exact fun site => DependentPaths.applyHead_endpoint (line ends) path side site

private theorem converted_formation {context : Presheaf.{0}} {scope : Telescope context count}
    {type : Small context} {registry : Conversions} {input : Typed scope}
    {form : Derivation context type} {checked : TypedAt scope type}
    (selected : input.coerceTo registry form = some checked) :
    checked.derivation.formation = form := by
  obtain ⟨_, _, rfl⟩ := (input.coerceTo_exact registry form checked).mp selected
  rfl

namespace Raw.WrittenPathRoot

/-- Recheck the written reduct with exactly the original inferred
type, section and formation tree. -/
theorem preserve {context : Presheaf.{0}} {scope : Telescope context count} {registry : Conversions}
    {position : WrittenPosition scope} {first next : Raw scope} {input : Typed scope}
    (step : WrittenPathRoot position first next) (accepted : inferWrittenPath registry first position = some input) :
    ∃ output, Elaborates registry next output ∧ input.inferredMember = output.inferredMember := by
  obtain ⟨original, read, selected⟩ := (inferWrittenPath_exact registry first position input).mp accepted
  cases step with
  | beta body =>
    cases read with
    | pathAbstract premise =>
      rename_i found
      let form := found.checked.derivation.formation
      let member := found.checked.member
      let ends := computedEndpoints member
      have direct : (Typed.pathAbstract found).pathApplyWritten position =
          some (applicationReading form ends (DependentPaths.abstract member) position) := rfl
      have same := Option.some.inj (selected.symm.trans direct)
      exact ⟨_, .substitute scope _ premise,
        (congrArg Typed.inferredMember same).trans (application_beta form member ends (fun _ => rfl) position)⟩
  | declaredBeta written lower upper body =>
    cases read with
    | pathAbstractAt _ lowerRead upperRead bodyRead lowerFits upperFits bodyFits boundary =>
      rename_i rawLower rawUpper rawBody lowerChecked upperChecked bodyChecked
      let ends := written.endpoints lowerChecked.member upperChecked.member
      let fit := (written.boundary.exact bodyChecked.member ends).mp boundary
      have direct : (Typed.pathAbstractAt written lowerChecked upperChecked bodyChecked boundary).pathApplyWritten position =
          some (applicationReading written.formation ends (abstractAt bodyChecked.member ends fit) position) := rfl
      have same := Option.some.inj (selected.symm.trans direct)
      refine ⟨_, .substitute scope _ (.ascribe written.formation bodyRead bodyFits),
        (congrArg Typed.inferredMember same).trans ?_⟩
      change _ = pulledRead bodyChecked.derivation.formation (siteMap position.interpret)
        (bodyChecked.member.pull (siteMap position.interpret))
      rw [converted_formation bodyFits]
      exact application_beta written.formation bodyChecked.member ends fit position
  | endpoint written lower upper body side atEnd =>
    cases read with
    | pathAbstractAt _ lowerRead upperRead bodyRead lowerFits upperFits bodyFits boundary =>
      rename_i rawLower rawUpper rawBody lowerChecked upperChecked bodyChecked
      let ends := written.endpoints lowerChecked.member upperChecked.member
      let path := abstractAt bodyChecked.member ends ((written.boundary.exact bodyChecked.member ends).mp boundary)
      have direct : (Typed.pathAbstractAt written lowerChecked upperChecked bodyChecked boundary).pathApplyWritten position =
          some (applicationReading written.formation ends path position) := rfl
      have same := Option.some.inj (selected.symm.trans direct)
      have reading := (congrArg Typed.inferredMember same).trans
        (application_endpoint written.formation ends path position side atEnd)
      cases side
      · exact ⟨_, .ascribe (written.endpointFormation false) lowerRead lowerFits,
          reading.trans (congrArg (InferredMember.mk _ lowerChecked.member) (converted_formation lowerFits).symm)⟩
      · exact ⟨_, .ascribe (written.endpointFormation true) upperRead upperFits,
          reading.trans (congrArg (InferredMember.mk _ upperChecked.member) (converted_formation upperFits).symm)⟩

theorem recheck {context : Presheaf.{0}} {scope : Telescope context count} {registry : Conversions}
    {position : WrittenPosition scope} {first next : Raw scope} {input : Typed scope}
    (step : WrittenPathRoot position first next) (accepted : inferWrittenPath registry first position = some input) :
    ∃ output, next.infer registry = some output ∧ input.inferredMember = output.inferredMember := by
  obtain ⟨out, read, same⟩ := step.preserve accepted
  exact ⟨out, (Raw.infer_iff _ _ _).mpr read, same⟩

theorem decreases {context : Presheaf.{0}} {scope : Telescope context count}
    {position : WrittenPosition scope} {first next : Raw scope} (step : WrittenPathRoot position first next) :
    next.reductionSize < first.reductionSize + 1 := by
  cases step with
  | beta _ => simp only [instantiateWrittenPosition, reductionSize]; omega
  | declaredBeta _ lower _ _ =>
    have positive := lower.reductionSize_pos
    simp only [instantiateWrittenPosition, reductionSize]
    omega
  | endpoint _ _ _ _ side _ => cases side <;> simp only [declaredEndpoint, reductionSize] <;> omega

theorem endpoint_overlap {context : Presheaf.{0}} {scope : Telescope context count} {registry : Conversions}
    {position : WrittenPosition scope} {written : WrittenPathAbstraction context}
    {lower upper : Raw scope} {body : Raw (.dimension scope)} {side : Bool}
    (atEnd : Geometry.AtEndpoint position side) {input : Typed scope}
    (accepted : inferWrittenPath registry (.pathAbstractAt written lower upper body) position = some input) :
    ∃ bodyResult endResult,
      (instantiateWrittenPosition position (.ascribe written.formation body)).infer registry = some bodyResult ∧
      (declaredEndpoint written lower upper side).infer registry = some endResult ∧
      bodyResult.inferredMember = endResult.inferredMember := by
  obtain ⟨left, rechecked, same⟩ := (WrittenPathRoot.declaredBeta (position := position) written lower upper body).recheck accepted
  obtain ⟨right, selected, exact⟩ := (WrittenPathRoot.endpoint written lower upper body side atEnd).recheck accepted
  exact ⟨left, right, rechecked, selected, same.symm.trans exact⟩

end Raw.WrittenPathRoot

theorem Raw.inferWrittenPath_context {context : Presheaf.{0}} {scope : Telescope context count}
    {root : Raw.RootRule} {registry : Conversions} (checks : Raw.CheckPreserving root registry)
    {before after : Raw scope} (step : Raw.ContextStep root before after) (position : WrittenPosition scope)
    {output : Typed scope} (accepted : Raw.inferWrittenPath registry before position = some output) :
    Raw.inferWrittenPath registry after position = some output := by
  obtain ⟨input, read, chosen⟩ := (Raw.inferWrittenPath_exact registry before position output).mp accepted
  obtain ⟨localResult, rechecked, same⟩ := step.preserve checks read
  have applySame : input.pathApplyWritten position = localResult.pathApplyWritten position :=
    congrArg (fun seen : InferredMember context => (seen.restore scope).pathApplyWritten position) same
  exact (Raw.inferWrittenPath_exact registry after position output).mpr ⟨localResult, rechecked, applySame.symm.trans chosen⟩

private theorem coerce_same_member {context : Presheaf.{0}} {scope : Telescope context count} {type : Small context}
    {registry : Conversions} {first next : Typed scope} {form : Derivation context type} {selected : TypedAt scope type}
    (same : first.inferredMember = next.inferredMember) (chosen : first.coerceTo registry form = some selected) :
    ∃ replacement, next.coerceTo registry form = some replacement ∧ selected.member = replacement.member := by
  obtain ⟨before, ⟨left, leftProof⟩⟩ := first
  obtain ⟨after, ⟨right, rightProof⟩⟩ := next
  simp only [Typed.inferredMember, InferredMember.mk.injEq] at same
  obtain ⟨rfl, value, formation⟩ := same
  cases eq_of_heq value
  have sameFormation := eq_of_heq formation
  obtain ⟨iso, queried, rfl⟩ := (Typed.coerceTo_exact _ registry form selected).mp chosen
  refine ⟨⟨_, .convert form iso rightProof⟩, ?_, rfl⟩
  exact (Typed.coerceTo_exact _ registry form _).mpr
    ⟨iso, (congrArg (fun tree => registry.query tree form) sameFormation).symm.trans queried, rfl⟩

private theorem argument_recheck {context : Presheaf.{0}} {scope : Telescope context count} {type : Small context}
    {root : Raw.RootRule} {registry : Conversions} (checks : Raw.CheckPreserving root registry)
    {first next : Raw scope} {form : Derivation context type} (picked : SelectedArgument registry form first)
    (moves : first = next ∨ Raw.ContextStep root first next) :
    ∃ result : SelectedArgument registry form next, picked.checked.member = result.checked.member := by
  rcases moves with rfl | changed
  · exact ⟨picked, rfl⟩
  · obtain ⟨observed, read, same⟩ := changed.preserve checks picked.read
    obtain ⟨selected, fits, agrees⟩ := coerce_same_member same picked.chosen
    exact ⟨⟨observed, selected, read, fits⟩, agrees⟩

namespace CodedComposition

open BoundSides (CubeSub)
open MixedSubstitution (TermField)
open DependentPaths (genericSite generic_endpoint)

variable {context : Presheaf.{0}} {scope : Telescope context count} {arity : Nat}
variable (written : CodedComposition scope arity)

abbrev Full (index : Fin arity) := ∀ {d} (site : context.At d), (written.faces index).face.holds site

private def upperField (index : Fin arity) (full : written.Full index) (side : Section (written.sideType index)) :
    TermField written.ambient (endpointSite context true) where
  member :=
    { apply := fun site => written.ambient.family.total.restrict
        (DependentKan.sideLine (written.faces index) side ⟨site, full site⟩) (CubeSub.close true)
      natural := fun site sub => by
        rw [written.ambient.family.total.compose, ← CubeSub.lift_close, ← written.ambient.family.total.compose]
        exact congrArg (fun value => written.ambient.family.total.restrict value (CubeSub.close true))
          (DependentKan.sideLine_restrict (written.faces index) side ⟨site, full site⟩ sub) }
  indexed site :=
    ((written.ambient.family.projection.natural _ _).symm.trans
      (congrArg (fun value => (Russell.UATransport.intervalProduct context).restrict value (CubeSub.close true))
        (DependentKan.sideLine_parameter (written.faces index) side ⟨site, full site⟩))).trans
        (generic_endpoint context site true)

def upperWall (index : Fin arity) (full : written.Full index) (side : Section (written.sideType index)) :
    Section written.resultType :=
  Section.recover (Comparison.canonical written.ambient (endpointSite context true)) (written.upperField index full side)

private theorem section_same {type : Small context} {first next : Section type} (same : first.member = next.member) :
    first = next := by
  cases first
  cases next
  cases same
  rfl

theorem compose_full {cap : Section written.capType} {sides : DependentKan.Sides written.faces written.ambient}
    (checked : DependentKan.Valid written.faces cap sides) (index : Fin arity) (full : written.Full index) :
    DependentKan.compose checked = written.upperWall index full (sides index) := by
  apply section_same
  apply Section.recover_unique (Comparison.canonical written.ambient (endpointSite context true))
  intro d site
  have upper := DependentKan.compose_on_row checked site (CubeSub.identity : CubeSub d d) index
    (full (context.restrict site CubeSub.identity))
  rw [written.ambient.family.total.identity] at upper
  have sameSite : (⟨context.restrict site CubeSub.identity, full (context.restrict site CubeSub.identity)⟩ :
      (written.faces index).face.context.At d) = ⟨site, full site⟩ := Subtype.ext (context.identity site)
  rw [sameSite] at upper
  exact upper

namespace Inputs

variable {written : CodedComposition scope arity} {registry : Conversions}
variable {cap : Raw scope} {walls : (i : Fin arity) → Raw (written.sideScope i)}
variable (input : written.Inputs registry cap walls)

private def computedField (kernel : KanKernel written.ambient) : TermField written.ambient (endpointSite context true) where
  member :=
    { apply := fun site => kernel.run (DependentKan.box input.valid site) (DependentKan.boxAllowed input.valid site)
      natural := fun site sub => by
        rw [kernel.exact, kernel.exact]
        exact (written.ambient.kan.natural (DependentKan.box input.valid site) _ sub).trans
          (written.ambient.kan.compose_equal (DependentKan.box_pull input.valid site sub) _ _) }
  indexed site :=
    (kernel.atUpper (DependentKan.box input.valid site) _).trans (generic_endpoint context site true)

def computed (kernel : KanKernel written.ambient) : Section written.resultType :=
  Section.recover (Comparison.canonical written.ambient (endpointSite context true)) (input.computedField kernel)

theorem computed_exact (kernel : KanKernel written.ambient) :
    input.computed kernel = input.result.checked.member := by
  have same : DependentKan.compose input.valid = input.computed kernel := by
    apply section_same
    apply Section.recover_unique (Comparison.canonical written.ambient (endpointSite context true))
    intro d site
    exact (DependentKan.compose_exact input.valid site).trans (kernel.exact _ _).symm
  exact same.symm

end Inputs

private theorem result_same {written : CodedComposition scope arity} {registry : Conversions}
    {cap nextCap : Raw scope} {walls nextWalls : (i : Fin arity) → Raw (written.sideScope i)}
    (first : written.Inputs registry cap walls) (next : written.Inputs registry nextCap nextWalls)
    (sameCap : first.capRead.checked.member = next.capRead.checked.member)
    (sameWalls : (fun i => (first.wallReads i).checked.member) = fun i => (next.wallReads i).checked.member) :
    first.result = next.result := by
  let build := fun (cap : Section written.capType) (walls : DependentKan.Sides written.faces written.ambient)
      (valid : DependentKan.Valid written.faces cap walls) =>
    Typed.given (scope := scope) written.resultFormation (DependentKan.compose valid)
  have agrees {left right : Section written.capType} {leftWalls rightWalls : DependentKan.Sides written.faces written.ambient}
      (caps : left = right) (sides : leftWalls = rightWalls)
      (checkedLeft : DependentKan.Valid written.faces left leftWalls)
      (checkedRight : DependentKan.Valid written.faces right rightWalls) :
      build left leftWalls checkedLeft = build right rightWalls checkedRight := by
    cases caps
    cases sides
    rfl
  exact agrees sameCap sameWalls first.valid next.valid

/-- The old compatible reductions act in the actual operands of a
charted box, including inside any whole wall. Its inference result
is retained literally, so no new conversion search is required. -/
theorem infer_context {written : CodedComposition scope arity}
    {root : Raw.RootRule} {registry : Conversions} (checks : Raw.CheckPreserving root registry)
    {cap nextCap : Raw scope} {walls nextWalls : (i : Fin arity) → Raw (written.sideScope i)}
    (capMoves : cap = nextCap ∨ Raw.ContextStep root cap nextCap)
    (wallMoves : ∀ i, walls i = nextWalls i ∨ Raw.ContextStep root (walls i) (nextWalls i))
    {result : Typed scope} (accepted : written.infer registry cap walls = some result) :
    written.infer registry nextCap nextWalls = some result := by
  obtain ⟨input, seen⟩ := (written.infer_exact registry cap walls result).mp accepted
  obtain ⟨newCap, capSame⟩ := argument_recheck checks input.capRead capMoves
  have rechecked i := argument_recheck checks (input.wallReads i) (wallMoves i)
  let newWalls i := Classical.choose (rechecked i)
  have wallSame : (fun i => (input.wallReads i).checked.member) = fun i => (newWalls i).checked.member :=
    funext fun i => Classical.choose_spec (rechecked i)
  let valid : written.boundary.test newCap.checked.member (fun i => (newWalls i).checked.member) = true :=
    capSame ▸ wallSame ▸ input.checked
  let rebuilt : written.Inputs registry nextCap nextWalls := ⟨newCap, newWalls, valid⟩
  exact (written.infer_exact registry nextCap nextWalls result).mpr
    ⟨rebuilt, (result_same input rebuilt capSame wallSame).symm.trans seen⟩

def rootSize {written : CodedComposition scope arity} (cap : Raw scope)
    (walls : (i : Fin arity) → Raw (written.sideScope i)) : Nat :=
  cap.reductionSize + ((List.finRange arity).map fun i => (walls i).reductionSize).sum + 1

/-- The two ways to contract a checked chart-coded Kan head.
Both targets retain its original upper-endpoint formation. -/
inductive HeadStep (registry : Conversions) (written : CodedComposition scope arity)
    (cap : Raw scope) (walls : (i : Fin arity) → Raw (written.sideScope i)) : Raw scope → Prop
  | typed (input : written.Inputs registry cap walls)
      (kernel : KanKernel written.ambient) (choice : selectKanKernel written.formed = some kernel) :
      HeadStep registry written cap walls (.given written.resultFormation (input.computed kernel))
  | full (input : written.Inputs registry cap walls) (index : Fin arity) (full : written.Full index) :
      HeadStep registry written cap walls
        (.given written.resultFormation (written.upperWall index full (input.wallReads index).checked.member))

namespace HeadStep

variable {written : CodedComposition scope arity} {registry : Conversions}
variable {cap : Raw scope} {walls : (i : Fin arity) → Raw (written.sideScope i)}
variable {next : Raw scope} {before : Typed scope}

theorem target (step : HeadStep registry written cap walls next) (accepted : written.infer registry cap walls = some before) :
    next = Raw.given before.inferredMember.formation before.inferredMember.member := by
  cases step with
  | typed input kernel choice =>
    have observed := (written.infer_exact registry cap walls input.result).mpr ⟨input, rfl⟩
    have same := Option.some.inj (observed.symm.trans accepted)
    rw [← same, input.computed_exact kernel]
    rfl
  | full input index full =>
    have observed := (written.infer_exact registry cap walls input.result).mpr ⟨input, rfl⟩
    have same := Option.some.inj (observed.symm.trans accepted)
    rw [← same, ← written.compose_full input.valid index full]
    rfl

theorem recheck (step : HeadStep registry written cap walls next) (accepted : written.infer registry cap walls = some before) :
    ∃ after, next.infer registry = some after ∧ before.inferredMember = after.inferredMember := by
  rw [step.target accepted]
  exact ⟨.given before.inferredMember.formation before.inferredMember.member, rfl, rfl⟩

theorem unique_target {left right : Raw scope}
    (first : HeadStep registry written cap walls left) (second : HeadStep registry written cap walls right)
    (accepted : written.infer registry cap walls = some before) : left = right :=
  (first.target accepted).trans (second.target accepted).symm

theorem decreases (step : HeadStep registry written cap walls next) : next.reductionSize < rootSize cap walls := by
  have positive := cap.reductionSize_pos
  cases step <;> simp only [rootSize, Raw.reductionSize] <;> omega

/-- A checked contextual change can replay either head branch once
the inferred reading of the rebuilt box is preserved. -/
theorem replay {newCap : Raw scope} {newWalls : (i : Fin arity) → Raw (written.sideScope i)}
    {changed : Typed scope} (step : HeadStep registry written cap walls next)
    (accepted : written.infer registry cap walls = some before)
    (changedAccepted : written.infer registry newCap newWalls = some changed)
    (same : before.inferredMember = changed.inferredMember) :
    HeadStep registry written newCap newWalls next := by
  have oldTarget := step.target accepted
  obtain ⟨newInputs, _⟩ := (written.infer_exact registry newCap newWalls changed).mp changedAccepted
  have transport {other : Raw scope} (now : HeadStep registry written newCap newWalls other) :
      HeadStep registry written newCap newWalls next := by
    have newTarget := now.target changedAccepted
    have sameLeaf := congrArg (fun member : InferredMember context =>
      Raw.given (scope := scope) member.formation member.member) same
    exact (newTarget.trans (sameLeaf.symm.trans oldTarget.symm)) ▸ now
  cases step with
  | typed _ kernel choice => exact transport (.typed newInputs kernel choice)
  | full _ index full => exact transport (.full newInputs index full)

theorem replay_context {root : Raw.RootRule} (checks : Raw.CheckPreserving root registry)
    {newCap : Raw scope} {newWalls : (i : Fin arity) → Raw (written.sideScope i)}
    (capMoves : cap = newCap ∨ Raw.ContextStep root cap newCap)
    (wallMoves : ∀ i, walls i = newWalls i ∨ Raw.ContextStep root (walls i) (newWalls i))
    (step : HeadStep registry written cap walls next)
    (accepted : written.infer registry cap walls = some before) :
    HeadStep registry written newCap newWalls next :=
  step.replay accepted (infer_context checks capMoves wallMoves accepted) rfl

end HeadStep

end CodedComposition

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma
