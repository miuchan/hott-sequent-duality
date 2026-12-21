import CubicalRawPiSigmaElaboration

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma

open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)
open MixedSubstitution (Code)
open BoundSides (Dimension)
open DependentPaths (Ambient Endpoints BoundaryMatches scopedPosition siteMap endpointSite endpointPosition
  abstractAt computedEndpoints pathType line evaluationSite applyHead)

namespace Raw

/-- Specialization is an actual mixed substitution. Its new coordinate
is interpreted from the written scope, while its prefix is the identity. -/
def instantiateDimension {context : Presheaf.{0}} {scope : Telescope context count}
    (position : Dimension scope.dimensionCount) (body : Raw (.dimension scope)) : Raw scope :=
  .substitute scope (.dimension (Code.factor scope (Map.identityMap context)) (scopedPosition scope position)) body

def endpointExpression {d : Nat} (side : Bool) : Dimension d :=
  if side then .top else .bottom

/-- A signed expression selects the endpoint when its single-coordinate
cube map equals the constant map in the free De Morgan cube category. -/
def EndpointArgument (position : Dimension d) (side : Bool) : Prop :=
  CubeEquivalent (fun _ : Fin 1 => position) (fun _ => endpointExpression side)

theorem EndpointArgument.scoped {context : Presheaf.{0}} (scope : Telescope context count)
    {position : Dimension scope.dimensionCount} {side : Bool} (selects : EndpointArgument position side) :
    scopedPosition scope position = endpointPosition context side := by
  have selected : scopedPosition scope position = scopedPosition scope (endpointExpression side) :=
    Map.equal_of_apply_eq fun site => Quot.sound (selects.after (scope.dimensionSub site))
  exact selected.trans (by cases side <;> rfl)

def declaredEndpoint {context : Presheaf.{0}} {scope : Telescope context count}
    (written : WrittenPathAbstraction context) (lower upper : Raw scope) : Bool → Raw scope
  | false => .ascribe (written.endpointFormation false) lower
  | true => .ascribe (written.endpointFormation true) upper

/-- Principal rules are on the written source. The checked ascriptions
retain exactly the conversions already used for the path introduction. -/
inductive PathRootStep : {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    Raw scope → Raw scope → Prop
  | inferredBeta {context : Presheaf.{0}} {scope : Telescope context count}
      (body : Raw (.dimension scope)) (position : Dimension scope.dimensionCount) :
      PathRootStep (.pathApply (.pathAbstract body) position) (instantiateDimension position body)
  | declaredBeta {context : Presheaf.{0}} {scope : Telescope context count}
      (written : WrittenPathAbstraction context) (lower upper : Raw scope) (body : Raw (.dimension scope))
      (position : Dimension scope.dimensionCount) :
      PathRootStep (.pathApply (.pathAbstractAt written lower upper body) position)
        (instantiateDimension position (.ascribe written.formation body))
  | signedEndpoint {context : Presheaf.{0}} {scope : Telescope context count}
      (written : WrittenPathAbstraction context) (lower upper : Raw scope) (body : Raw (.dimension scope))
      (position : Dimension scope.dimensionCount) (side : Bool) (selects : EndpointArgument position side) :
      PathRootStep (.pathApply (.pathAbstractAt written lower upper body) position)
        (declaredEndpoint written lower upper side)

theorem PathRootStep.endpoint {context : Presheaf.{0}} {scope : Telescope context count}
    (written : WrittenPathAbstraction context) (lower upper : Raw scope) (body : Raw (.dimension scope))
    (side : Bool) :
    PathRootStep (.pathApply (.pathAbstractAt written lower upper body) (endpointExpression side))
      (declaredEndpoint written lower upper side) :=
  .signedEndpoint written lower upper body _ side (fun _ _ => rfl)

end Raw

/-- The part of inference read by later checks. Formation trees are
retained, since the supplied registry can distinguish their presentations. -/
structure InferredMember (context : Presheaf.{0}) where
  type : Small context
  member : Section type
  formation : Derivation context type

def Typed.inferredMember {context : Presheaf.{0}} {scope : Telescope context count}
    (typed : Typed scope) : InferredMember context :=
  ⟨typed.type, typed.checked.member, typed.checked.derivation.formation⟩

private theorem coerceTo_formation {context : Presheaf.{0}} {scope : Telescope context count}
    {type : Small context} {registry : Conversions} {input : Typed scope}
    {formation : Derivation context type} {output : TypedAt scope type}
    (selected : input.coerceTo registry formation = some output) :
    output.derivation.formation = formation := by
  obtain ⟨_, _, rfl⟩ := input.coerceTo_exact registry formation output |>.mp selected
  rfl

private def pulledMember {context ambientContext : Presheaf.{0}}
    {type : Small ambientContext} (formation : Derivation ambientContext type)
    (map : Map context ambientContext) (member : Section (type.reindex map)) : InferredMember context :=
  ⟨_, member, .pull formation map⟩

theorem pulledMember_eq {context ambientContext : Presheaf.{0}}
    {type : Small ambientContext} (formation : Derivation ambientContext type)
    {first next : Map context ambientContext} (same : first = next)
    (left : Section (type.reindex first)) (right : Section (type.reindex next))
    (projected : ∀ {d} (site : context.At d),
      (type.family.reindexFamilyMap first).value.apply (left.member.apply site) =
        (type.family.reindexFamilyMap next).value.apply (right.member.apply site)) :
    pulledMember formation first left = pulledMember formation next right := by
  subst next
  have exact : left.member = right.member := Map.equal_of_apply_eq fun site =>
    (type.family.reindexLift first).ext ((left.indexed site).trans (right.indexed site).symm) (projected site)
  have equal : left = right := by
    cases left
    cases right
    cases exact
    rfl
  cases equal
  rfl

private def appliedResult {context : Presheaf.{0}} {scope : Telescope context count} {ambient : Ambient context}
    (formation : Derivation _ ambient) (ends : Endpoints ambient) (path : Section (pathType ends))
    (position : Dimension scope.dimensionCount) : Typed scope :=
  let coordinate := scopedPosition scope position
  .given (.pull formation (evaluationSite (line ends) coordinate)) (applyHead (line ends) path coordinate)

private theorem appliedResult_reads {context : Presheaf.{0}} {scope : Telescope context count} {ambient : Ambient context}
    (formation : Derivation _ ambient) (ends : Endpoints ambient) (path : Section (pathType ends))
    (position : Dimension scope.dimensionCount) :
    (Typed.given (scope := scope) (DependentPaths.formPath formation ends) path).pathApply position =
      some (appliedResult formation ends path position) := rfl

private theorem appliedResult_beta {context : Presheaf.{0}} {scope : Telescope context count} {ambient : Ambient context}
    (formation : Derivation _ ambient) (body : Section ambient) (ends : Endpoints ambient)
    (fit : BoundaryMatches body ends) (position : Dimension scope.dimensionCount) :
    (appliedResult (scope := scope) formation ends (abstractAt body ends fit) position).inferredMember =
      pulledMember formation (siteMap (scopedPosition scope position)) (body.pull (siteMap (scopedPosition scope position))) := by
  apply pulledMember_eq formation (DependentPaths.expectedSite (endpoints := ends) (scopedPosition scope position))
  intro d site
  let actualSite := siteMap (scopedPosition scope position)
  exact (DependentPaths.abstractAt_apply_value body ends fit (scopedPosition scope position) site).trans
    (Section.recover_value (FormationCompiler.Comparison.canonical ambient actualSite) (body.along actualSite) site).symm

private theorem appliedResult_endpoint {context : Presheaf.{0}} {scope : Telescope context count} {ambient : Ambient context}
    (formation : Derivation _ ambient) (ends : Endpoints ambient) (path : Section (pathType ends))
    {position : Dimension scope.dimensionCount} {side : Bool} (exposes : Raw.EndpointArgument position side) :
    (appliedResult (scope := scope) formation ends path position).inferredMember =
      pulledMember formation (endpointSite context side) (ends side) := by
  unfold appliedResult
  rw [exposes.scoped scope]
  apply pulledMember_eq formation (DependentPaths.expectedSite (endpoints := ends) (endpointPosition context side))
  exact fun site => DependentPaths.applyHead_endpoint (line ends) path side site

namespace Raw.PathRootStep

/-- After a principal step, rechecking the written reduct succeeds
with the same type, section and formation tree. -/
theorem preserve {context : Presheaf.{0}} {scope : Telescope context count}
    {first next : Raw scope} (step : PathRootStep first next) {registry : Conversions} {input : Typed scope}
    (checked : Elaborates registry first input) :
    ∃ output, Elaborates registry next output ∧ input.inferredMember = output.inferredMember := by
  cases step with
  | inferredBeta body position =>
    cases checked with
    | pathApply _ pathRead selected =>
      cases pathRead with
      | pathAbstract bodyRead =>
        rename_i found
        let formation := found.checked.derivation.formation
        let member := found.checked.member
        let ends := computedEndpoints member
        have appReads := appliedResult_reads (scope := scope) formation ends (DependentPaths.abstract member) position
        change (Typed.pathAbstract found).pathApply position = _ at appReads
        cases Option.some.inj (appReads.symm.trans selected)
        exact ⟨_, .substitute scope _ bodyRead, appliedResult_beta formation member ends (fun _ => rfl) position⟩
  | declaredBeta written lower upper body position =>
    cases checked with
    | pathApply _ pathRead selected =>
      cases pathRead with
      | pathAbstractAt _ lowerRead upperRead bodyRead lowerFits upperFits bodyFits boundary =>
        rename_i rawLower rawUpper rawBody lowerChecked upperChecked bodyChecked
        let ends := written.endpoints lowerChecked.member upperChecked.member
        let fit := (written.boundary.exact bodyChecked.member ends).mp boundary
        have appReads := appliedResult_reads written.formation ends (abstractAt bodyChecked.member ends fit) position
        change (Typed.pathAbstractAt written lowerChecked upperChecked bodyChecked boundary).pathApply position = _ at appReads
        cases Option.some.inj (appReads.symm.trans selected)
        refine ⟨_, .substitute scope _ (.ascribe written.formation bodyRead bodyFits), ?_⟩
        change _ = pulledMember bodyChecked.derivation.formation (siteMap (scopedPosition scope position))
          (bodyChecked.member.pull (siteMap (scopedPosition scope position)))
        rw [coerceTo_formation bodyFits]
        exact appliedResult_beta written.formation bodyChecked.member ends fit position
  | signedEndpoint written lower upper body position side selectedEndpoint =>
    cases checked with
    | pathApply _ pathRead selected =>
      cases pathRead with
      | pathAbstractAt _ lowerRead upperRead bodyRead lowerFits upperFits bodyFits boundary =>
        rename_i rawLower rawUpper rawBody lowerChecked upperChecked bodyChecked
        let ends := written.endpoints lowerChecked.member upperChecked.member
        let path := abstractAt bodyChecked.member ends ((written.boundary.exact bodyChecked.member ends).mp boundary)
        have appReads := appliedResult_reads (scope := scope) written.formation ends path position
        change (Typed.pathAbstractAt written lowerChecked upperChecked bodyChecked boundary).pathApply position = _ at appReads
        cases Option.some.inj (appReads.symm.trans selected)
        have retained := appliedResult_endpoint (scope := scope) written.formation ends path selectedEndpoint
        cases side
        · refine ⟨_, .ascribe (written.endpointFormation false) lowerRead lowerFits, ?_⟩
          exact retained.trans (congrArg (InferredMember.mk _ lowerChecked.member) (coerceTo_formation lowerFits).symm)
        · refine ⟨_, .ascribe (written.endpointFormation true) upperRead upperFits, ?_⟩
          exact retained.trans (congrArg (InferredMember.mk _ upperChecked.member) (coerceTo_formation upperFits).symm)

theorem recheck {context : Presheaf.{0}} {scope : Telescope context count} {first next : Raw scope}
    (step : PathRootStep first next) {registry : Conversions} {input : Typed scope}
    (accepted : first.infer registry = some input) :
    ∃ output, next.infer registry = some output ∧ input.inferredMember = output.inferredMember := by
  obtain ⟨output, elaborated, same⟩ := step.preserve (Raw.infer_sound accepted)
  exact ⟨output, (Raw.infer_iff _ _ _).mpr elaborated, same⟩

/-- The two principal choices on a signed endpoint have the same
checked reading, including the presentation used for later type queries. -/
theorem endpoint_branch_agreement {context : Presheaf.{0}} {scope : Telescope context count}
    {written : WrittenPathAbstraction context} {lower upper : Raw scope} {body : Raw (.dimension scope)}
    {position : Dimension scope.dimensionCount} {side : Bool} (selects : EndpointArgument position side)
    {registry : Conversions} {input : Typed scope}
    (accepted : (Raw.pathApply (.pathAbstractAt written lower upper body) position).infer registry = some input) :
    ∃ byBody byEndpoint,
      (instantiateDimension position (.ascribe written.formation body)).infer registry = some byBody ∧
      (declaredEndpoint written lower upper side).infer registry = some byEndpoint ∧
      byBody.inferredMember = byEndpoint.inferredMember := by
  obtain ⟨byBody, bodyRead, bodySame⟩ := (PathRootStep.declaredBeta written lower upper body position).recheck accepted
  obtain ⟨byEndpoint, endRead, endSame⟩ :=
    (PathRootStep.signedEndpoint written lower upper body position side selects).recheck accepted
  exact ⟨byBody, byEndpoint, bodyRead, endRead, bodySame.symm.trans endSame⟩

end Raw.PathRootStep

def InferredMember.restore {context : Presheaf.{0}} (observed : InferredMember context)
    (scope : Telescope context count) : Typed scope :=
  .given observed.formation observed.member

theorem Typed.lambda_observation_eq {context : Presheaf.{0}} {scope : Telescope context count}
    {domain : Small context} (formed : Derivation context domain)
    {first next : Typed (.term scope domain)} (same : first.inferredMember = next.inferredMember) :
    (Typed.lambda formed first).inferredMember = (Typed.lambda formed next).inferredMember :=
  congrArg (fun (seen : InferredMember domain.family.total) =>
    (Typed.lambda formed (seen.restore (.term scope domain))).inferredMember) same

theorem Typed.pathAbstract_observation_eq {context : Presheaf.{0}} {scope : Telescope context count}
    {first next : Typed (.dimension scope)} (same : first.inferredMember = next.inferredMember) :
    (Typed.pathAbstract first).inferredMember = (Typed.pathAbstract next).inferredMember :=
  congrArg (fun (seen : InferredMember (Russell.UATransport.intervalProduct context)) =>
    (Typed.pathAbstract (seen.restore (.dimension scope))).inferredMember) same

private theorem pathApply_read_same {context : Presheaf.{0}} {scope : Telescope context count}
    {first next : Typed scope} (same : first.inferredMember = next.inferredMember)
    (position : Dimension scope.dimensionCount) : first.pathApply position = next.pathApply position :=
  congrArg (fun (seen : InferredMember context) => (seen.restore scope).pathApply position) same

theorem Typed.unglueValue_observation_eq {context : Presheaf.{0}} {scope : Telescope context count}
    {first next : Typed scope} (same : first.inferredMember = next.inferredMember) :
    first.unglueValue = next.unglueValue :=
  congrArg (fun (seen : InferredMember context) => (seen.restore scope).unglueValue) same

theorem Typed.substitute_observation_eq {context new : Presheaf.{0}} {scope : Telescope context count}
    (newScope : Telescope new newCount) {change : Map new context} (written : Code new scope change)
    {first next : Typed scope} (same : first.inferredMember = next.inferredMember) :
    (Typed.substitute newScope written first).inferredMember = (Typed.substitute newScope written next).inferredMember :=
  congrArg (fun (seen : InferredMember context) =>
    (Typed.substitute newScope written (seen.restore scope)).inferredMember) same

theorem TypedAt.observed_member_eq {context : Presheaf.{0}} {scope : Telescope context count}
    {type : Small context} {first next : TypedAt scope type}
    (same : (⟨type, first⟩ : Typed scope).inferredMember = (⟨type, next⟩ : Typed scope).inferredMember) :
    first.member = next.member :=
  eq_of_heq ((InferredMember.mk.injEq ..).mp same).2.1

theorem TypedAt.observed_formation_eq {context : Presheaf.{0}} {scope : Telescope context count}
    {type : Small context} {first next : TypedAt scope type}
    (same : (⟨type, first⟩ : Typed scope).inferredMember = (⟨type, next⟩ : Typed scope).inferredMember) :
    first.derivation.formation = next.derivation.formation :=
  eq_of_heq ((InferredMember.mk.injEq ..).mp same).2.2

theorem Typed.replayConversion {context : Presheaf.{0}} {scope : Telescope context count}
    {type : Small context} {registry : Conversions} {first next : Typed scope}
    {formation : Derivation context type} {checked : TypedAt scope type}
    (same : first.inferredMember = next.inferredMember)
    (selected : first.coerceTo registry formation = some checked) :
    ∃ replacement, next.coerceTo registry formation = some replacement ∧
      (⟨type, checked⟩ : Typed scope).inferredMember = (⟨type, replacement⟩ : Typed scope).inferredMember := by
  obtain ⟨firstType, ⟨firstMember, firstProof⟩⟩ := first
  obtain ⟨nextType, ⟨nextMember, nextProof⟩⟩ := next
  simp only [Typed.inferredMember, InferredMember.mk.injEq] at same
  obtain ⟨rfl, value, formed⟩ := same
  cases eq_of_heq value
  have formationSame := eq_of_heq formed
  obtain ⟨iso, queried, rfl⟩ := (Typed.coerceTo_exact _ registry formation checked).mp selected
  refine ⟨⟨_, .convert formation iso nextProof⟩, ?_, rfl⟩
  exact (Typed.coerceTo_exact _ registry formation _).mpr
    ⟨iso, (congrArg (fun tree => registry.query tree formation) formationSame).symm.trans queried, rfl⟩

namespace Raw

/-- Compatible closure includes scope changes and reaches the
whole wall term under its own face and dimension binders. -/
structure RootRule where
  moves : {context : Presheaf.{0}} → {count : Nat} →
    {scope : Telescope context count} → Raw scope → Raw scope → Prop

def CheckPreserving (root : RootRule) (registry : Conversions) : Prop :=
  ∀ {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count} {first next : Raw scope},
    root.moves first next → ∀ {input : Typed scope}, Elaborates registry first input →
      ∃ output, Elaborates registry next output ∧ input.inferredMember = output.inferredMember

inductive ContextStep (rule : RootRule) : {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    Raw scope → Raw scope → Prop
  | root {context : Presheaf.{0}} {scope : Telescope context count} {first next : Raw scope} :
      rule.moves first next → ContextStep rule first next
  | lambda {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
      (formed : Derivation context domain) {first next : Raw (.term scope domain)} :
      ContextStep rule first next → ContextStep rule (.lambda formed first) (.lambda formed next)
  | abstract {context : Presheaf.{0}} {scope : Telescope context count} {first next : Raw (.dimension scope)} :
      ContextStep rule first next → ContextStep rule (.pathAbstract first) (.pathAbstract next)
  | declaredLower {context : Presheaf.{0}} {scope : Telescope context count}
      (written : WrittenPathAbstraction context) (upper : Raw scope) (body : Raw (.dimension scope))
      {first next : Raw scope} :
      ContextStep rule first next →
      ContextStep rule (.pathAbstractAt written first upper body) (.pathAbstractAt written next upper body)
  | declaredUpper {context : Presheaf.{0}} {scope : Telescope context count}
      (written : WrittenPathAbstraction context) (lower : Raw scope) (body : Raw (.dimension scope))
      {first next : Raw scope} :
      ContextStep rule first next →
      ContextStep rule (.pathAbstractAt written lower first body) (.pathAbstractAt written lower next body)
  | declaredBody {context : Presheaf.{0}} {scope : Telescope context count}
      (written : WrittenPathAbstraction context) (lower upper : Raw scope) {first next : Raw (.dimension scope)} :
      ContextStep rule first next →
      ContextStep rule (.pathAbstractAt written lower upper first) (.pathAbstractAt written lower upper next)
  | application {context : Presheaf.{0}} {scope : Telescope context count} {first next : Raw scope}
      (position : Dimension scope.dimensionCount) :
      ContextStep rule first next → ContextStep rule (.pathApply first position) (.pathApply next position)
  | substitute {context new : Presheaf.{0}} {scope : Telescope context count}
      (newScope : Telescope new newCount) {change : Map new context} (written : Code new scope change)
      {first next : Raw scope} : ContextStep rule first next →
      ContextStep rule (.substitute newScope written first) (.substitute newScope written next)
  | ascribe {context : Presheaf.{0}} {scope : Telescope context count} {type : Small context}
      (formation : Derivation context type) {first next : Raw scope} :
      ContextStep rule first next → ContextStep rule (.ascribe formation first) (.ascribe formation next)
  | composeCap {context : Presheaf.{0}} {scope : Telescope context count} {arity : Nat}
      (written : WrittenComposition scope arity) (walls : (index : Fin arity) → Raw (written.sideScope index))
      {first next : Raw scope} :
      ContextStep rule first next → ContextStep rule (.compose written first walls) (.compose written next walls)
  | composeWall {context : Presheaf.{0}} {scope : Telescope context count} {arity : Nat}
      (written : WrittenComposition scope arity) (cap : Raw scope)
      {first next : (index : Fin arity) → Raw (written.sideScope index)} (index : Fin arity)
      (move : ContextStep rule (first index) (next index)) (others : ∀ i, i ≠ index → first i = next i) :
      ContextStep rule (.compose written cap first) (.compose written cap next)
  | applyFn {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
      {bodyType : Small domain.family.total} (head : Derivation context domain)
      (tail : Derivation _ bodyType) (argument : Raw scope) {first next : Raw scope} :
      ContextStep rule first next →
      ContextStep rule (.apply head tail first argument) (.apply head tail next argument)
  | applyArg {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
      {bodyType : Small domain.family.total} (head : Derivation context domain)
      (tail : Derivation _ bodyType) (function : Raw scope) {first next : Raw scope} :
      ContextStep rule first next →
      ContextStep rule (.apply head tail function first) (.apply head tail function next)
  | pairLeft {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
      {bodyType : Small domain.family.total} (head : Derivation context domain)
      (tail : Derivation _ bodyType) (right : Raw scope) {first next : Raw scope} :
      ContextStep rule first next → ContextStep rule (.pair head tail first right) (.pair head tail next right)
  | pairRight {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
      {bodyType : Small domain.family.total} (head : Derivation context domain)
      (tail : Derivation _ bodyType) (left : Raw scope) {first next : Raw scope} :
      ContextStep rule first next → ContextStep rule (.pair head tail left first) (.pair head tail left next)
  | projectFirst {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
      {bodyType : Small domain.family.total} (head : Derivation context domain)
      (tail : Derivation _ bodyType) {first next : Raw scope} :
      ContextStep rule first next → ContextStep rule (.first head tail first) (.first head tail next)
  | projectSecond {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
      {bodyType : Small domain.family.total} (head : Derivation context domain)
      (tail : Derivation _ bodyType) {first next : Raw scope} :
      ContextStep rule first next → ContextStep rule (.second head tail first) (.second head tail next)
  | glueBase {context : Presheaf.{0}} {scope : Telescope context count}
      (formed : DependentGlue.Formation context) (agreement : DependentGlue.BoundaryCheck formed.input)
      (part : Raw (.face scope formed.input.face)) {first next : Raw scope} :
      ContextStep rule first next → ContextStep rule (.glue formed agreement first part) (.glue formed agreement next part)
  | gluePart {context : Presheaf.{0}} {scope : Telescope context count}
      (formed : DependentGlue.Formation context) (agreement : DependentGlue.BoundaryCheck formed.input)
      (base : Raw scope) {first next : Raw (.face scope formed.input.face)} :
      ContextStep rule first next → ContextStep rule (.glue formed agreement base first) (.glue formed agreement base next)
  | unglue {context : Presheaf.{0}} {scope : Telescope context count} {first next : Raw scope} :
      ContextStep rule first next → ContextStep rule (.unglue first) (.unglue next)
  | russellCode {context : Presheaf.{0}} {scope : Telescope context count} {carrier : Small context}
      (formed : Derivation context carrier) (meaning : Map carrier.family.total russellUniverse.{0})
      (value : Raw scope) {first next : Raw scope} :
      ContextStep rule first next →
      ContextStep rule (.ascribeRussell formed meaning first value) (.ascribeRussell formed meaning next value)
  | russellValue {context : Presheaf.{0}} {scope : Telescope context count} {carrier : Small context}
      (formed : Derivation context carrier) (meaning : Map carrier.family.total russellUniverse.{0})
      (code : Raw scope) {first next : Raw scope} :
      ContextStep rule first next →
      ContextStep rule (.ascribeRussell formed meaning code first) (.ascribeRussell formed meaning code next)


def pathRootRule : RootRule := ⟨@PathRootStep⟩

abbrev PathStep {context : Presheaf.{0}} {scope : Telescope context count} : Raw scope → Raw scope → Prop :=
  ContextStep pathRootRule

namespace PathStep

@[match_pattern] abbrev root := @ContextStep.root pathRootRule
@[match_pattern] abbrev lambda := @ContextStep.lambda pathRootRule
@[match_pattern] abbrev abstract := @ContextStep.abstract pathRootRule
@[match_pattern] abbrev declaredLower := @ContextStep.declaredLower pathRootRule
@[match_pattern] abbrev declaredUpper := @ContextStep.declaredUpper pathRootRule
@[match_pattern] abbrev declaredBody := @ContextStep.declaredBody pathRootRule
@[match_pattern] abbrev application := @ContextStep.application pathRootRule
@[match_pattern] abbrev substitute := @ContextStep.substitute pathRootRule
@[match_pattern] abbrev ascribe := @ContextStep.ascribe pathRootRule
@[match_pattern] abbrev composeCap := @ContextStep.composeCap pathRootRule
@[match_pattern] abbrev composeWall := @ContextStep.composeWall pathRootRule

end PathStep

end Raw

theorem Typed.pathAbstractAt_eq_of_members {context : Presheaf.{0}} {scope : Telescope context count}
    (written : WrittenPathAbstraction context)
    {lower nextLower : TypedAt scope (written.endpointType false)}
    {upper nextUpper : TypedAt scope (written.endpointType true)}
    {body nextBody : TypedAt (.dimension scope) written.ambient}
    (sameLower : lower.member = nextLower.member) (sameUpper : upper.member = nextUpper.member)
    (sameBody : body.member = nextBody.member)
    (fits : written.boundary.test body.member (written.endpoints lower.member upper.member) = true)
    (nextFits : written.boundary.test nextBody.member (written.endpoints nextLower.member nextUpper.member) = true) :
    Typed.pathAbstractAt written lower upper body fits =
      Typed.pathAbstractAt written nextLower nextUpper nextBody nextFits := by
  let assemble := fun (base : Section (written.endpointType false)) (tip : Section (written.endpointType true))
      (member : Section written.ambient) (valid : written.boundary.test member (written.endpoints base tip) = true) =>
    Typed.given (scope := scope) (DependentPaths.formPath written.formation (written.endpoints base tip))
      (abstractAt member (written.endpoints base tip) ((written.boundary.exact _ _).mp valid))
  change assemble _ _ _ fits = assemble _ _ _ nextFits
  generalize lower.member = leftLower at *
  generalize nextLower.member = rightLower at *
  generalize upper.member = leftUpper at *
  generalize nextUpper.member = rightUpper at *
  generalize body.member = leftBody at *
  generalize nextBody.member = rightBody at *
  cases sameLower
  cases sameUpper
  cases sameBody
  rfl

private theorem nativeCompose_same {context : Presheaf.{0}} {scope : Telescope context count} {arity : Nat}
    (written : WrittenComposition scope arity)
    {firstCap nextCap : TypedAt scope written.capType}
    {firstWalls nextWalls : (index : Fin arity) → TypedAt (written.sideScope index) (written.sideType index)}
    (sameCap : firstCap.member = nextCap.member)
    (sameWalls : (fun i => (firstWalls i).member) = fun i => (nextWalls i).member)
    (fits : written.boundary.test firstCap.member (fun i => (firstWalls i).member) = true)
    (nextFits : written.boundary.test nextCap.member (fun i => (nextWalls i).member) = true) :
    Typed.nativeCompose written firstCap firstWalls fits = Typed.nativeCompose written nextCap nextWalls nextFits := by
  let assemble := fun (cap : Section written.capType) (walls : (index : Fin arity) → Section (written.sideType index))
      (valid : written.boundary.test cap walls = true) =>
    Typed.given (scope := scope) written.resultFormation
      (DependentKan.compose ((written.boundary.exact _ _).mp valid))
  change assemble _ _ fits = assemble _ _ nextFits
  generalize firstCap.member = left at *
  generalize nextCap.member = right at *
  generalize (fun i => (firstWalls i).member) = walls at *
  generalize (fun i => (nextWalls i).member) = replacement at *
  cases sameCap
  cases sameWalls
  rfl

theorem Typed.glueValue_eq_of_members {context : Presheaf.{0}} {scope : Telescope context count}
    (formed : DependentGlue.Formation context)
    {base nextBase : TypedAt scope formed.input.base}
    {part nextPart : TypedAt (.face scope formed.input.face) formed.input.part}
    (sameBase : base.member = nextBase.member) (samePart : part.member = nextPart.member)
    (fit : DependentGlue.Compatible formed.input base.member part.member)
    (nextFit : DependentGlue.Compatible formed.input nextBase.member nextPart.member) :
    Typed.glueValue formed base part fit = Typed.glueValue formed nextBase nextPart nextFit := by
  let assemble := fun (a : Section formed.input.base) (b : Section formed.input.part)
      (ok : DependentGlue.Compatible formed.input a b) =>
    Typed.given (scope := scope) formed.tree (DependentGlue.introduce formed.input formed.extension a b ok)
  change assemble _ _ fit = assemble _ _ nextFit
  generalize base.member = a at *
  generalize nextBase.member = a' at *
  generalize part.member = b at *
  generalize nextPart.member = b' at *
  cases sameBase
  cases samePart
  rfl

namespace Raw.ContextStep

set_option maxHeartbeats 1400000 in
theorem preserve {context : Presheaf.{0}} {scope : Telescope context count}
    {first next : Raw scope} {rule : RootRule} (step : ContextStep rule first next) {registry : Conversions}
    (rootChecks : CheckPreserving rule registry) :
    ∀ {input : Typed scope}, Elaborates registry first input →
      ∃ output, Elaborates registry next output ∧ input.inferredMember = output.inferredMember := by
  induction step with
  | root move => exact rootChecks move
  | lambda formed _ inductionHypothesis =>
    intro input checked
    cases checked with
    | lambda _ body =>
      obtain ⟨nextBody, read, same⟩ := inductionHypothesis body
      exact ⟨Typed.lambda formed nextBody, .lambda formed read, Typed.lambda_observation_eq formed same⟩
  | abstract _ inductionHypothesis =>
    intro input checked
    cases checked with
    | pathAbstract body =>
      obtain ⟨nextBody, read, same⟩ := inductionHypothesis body
      exact ⟨Typed.pathAbstract nextBody, .pathAbstract read, Typed.pathAbstract_observation_eq same⟩
  | declaredLower written _ _ _ inductionHypothesis =>
    intro input checked
    cases checked with
    | pathAbstractAt _ lowerRead upperRead bodyRead lowerFits upperFits bodyFits boundary =>
      rename_i rawLower rawUpper rawBody lowerChecked upperChecked bodyChecked
      obtain ⟨_, newLower, same⟩ := inductionHypothesis lowerRead
      obtain ⟨replacement, coercion, outputSame⟩ := Typed.replayConversion same lowerFits
      have sameLower := TypedAt.observed_member_eq outputSame
      have newBoundary : written.boundary.test bodyChecked.member
          (written.endpoints replacement.member upperChecked.member) = true := sameLower ▸ boundary
      exact ⟨_, .pathAbstractAt written newLower upperRead bodyRead coercion upperFits bodyFits newBoundary,
        congrArg Typed.inferredMember (Typed.pathAbstractAt_eq_of_members written sameLower rfl rfl boundary newBoundary)⟩
  | declaredUpper written _ _ _ inductionHypothesis =>
    intro input checked
    cases checked with
    | pathAbstractAt _ lowerRead upperRead bodyRead lowerFits upperFits bodyFits boundary =>
      rename_i rawLower rawUpper rawBody lowerChecked upperChecked bodyChecked
      obtain ⟨_, newUpper, same⟩ := inductionHypothesis upperRead
      obtain ⟨replacement, coercion, outputSame⟩ := Typed.replayConversion same upperFits
      have sameUpper := TypedAt.observed_member_eq outputSame
      have newBoundary : written.boundary.test bodyChecked.member
          (written.endpoints lowerChecked.member replacement.member) = true := sameUpper ▸ boundary
      exact ⟨_, .pathAbstractAt written lowerRead newUpper bodyRead lowerFits coercion bodyFits newBoundary,
        congrArg Typed.inferredMember (Typed.pathAbstractAt_eq_of_members written rfl sameUpper rfl boundary newBoundary)⟩
  | declaredBody written _ _ _ inductionHypothesis =>
    intro input checked
    cases checked with
    | pathAbstractAt _ lowerRead upperRead bodyRead lowerFits upperFits bodyFits boundary =>
      rename_i rawLower rawUpper rawBody lowerChecked upperChecked bodyChecked
      obtain ⟨_, newBody, same⟩ := inductionHypothesis bodyRead
      obtain ⟨replacement, coercion, outputSame⟩ := Typed.replayConversion same bodyFits
      have sameBody := TypedAt.observed_member_eq outputSame
      have newBoundary : written.boundary.test replacement.member
          (written.endpoints lowerChecked.member upperChecked.member) = true := sameBody ▸ boundary
      exact ⟨_, .pathAbstractAt written lowerRead upperRead newBody lowerFits upperFits coercion newBoundary,
        congrArg Typed.inferredMember (Typed.pathAbstractAt_eq_of_members written rfl rfl sameBody boundary newBoundary)⟩
  | application position _ inductionHypothesis =>
    intro input checked
    cases checked with
    | pathApply _ path selected =>
      obtain ⟨newPath, read, same⟩ := inductionHypothesis path
      have selectedNext : newPath.pathApply position = some input :=
        (pathApply_read_same same position).symm.trans selected
      exact ⟨input, .pathApply position read selectedNext, rfl⟩
  | substitute newScope written _ inductionHypothesis =>
    intro input checked
    cases checked with
    | substitute _ _ body =>
      obtain ⟨nextBody, read, same⟩ := inductionHypothesis body
      exact ⟨Typed.substitute newScope written nextBody, .substitute newScope written read,
        Typed.substitute_observation_eq newScope written same⟩
  | ascribe formed _ inductionHypothesis =>
    intro input checked
    cases checked with
    | ascribe _ body selected =>
      obtain ⟨_, read, same⟩ := inductionHypothesis body
      obtain ⟨_, coercion, outputSame⟩ := Typed.replayConversion same selected
      exact ⟨_, .ascribe formed read coercion, outputSame⟩
  | composeCap written walls _ inductionHypothesis =>
    intro input checked
    cases checked with
    | compose _ capRead wallReads capFits wallsFit boundary =>
      rename_i rawCap capChecked rawWalls wallChecks
      obtain ⟨_, newCap, same⟩ := inductionHypothesis capRead
      obtain ⟨replacement, coercion, outputSame⟩ := Typed.replayConversion same capFits
      have sameCap := TypedAt.observed_member_eq outputSame
      have newBoundary : written.boundary.test replacement.member (fun i => (wallChecks i).member) = true :=
        sameCap ▸ boundary
      exact ⟨_, .compose written newCap wallReads coercion wallsFit newBoundary,
        congrArg Typed.inferredMember (nativeCompose_same written sameCap rfl boundary newBoundary)⟩
  | composeWall written cap index move others inductionHypothesis =>
    rename_i first next
    intro input checked
    cases checked with
    | compose _ capRead wallReads capFits wallsFit boundary =>
      rename_i rawCap capChecked rawWalls wallChecks
      have each : ∀ i, ∃ (raw : Typed (written.sideScope i)) (wall : TypedAt (written.sideScope i) (written.sideType i)),
          Elaborates registry (next i) raw ∧
            raw.coerceTo registry (written.sideFormation i) = some wall ∧ (wallChecks i).member = wall.member := by
        intro i
        by_cases selected : i = index
        · subst i
          obtain ⟨typed, read, same⟩ := inductionHypothesis (wallReads index)
          obtain ⟨wall, fits, sameWall⟩ := Typed.replayConversion same (wallsFit index)
          exact ⟨typed, wall, read, fits, TypedAt.observed_member_eq sameWall⟩
        · exact ⟨rawWalls i, wallChecks i, others i selected ▸ wallReads i, wallsFit i, rfl⟩
      let rawReplacement i := Classical.choose (each i)
      let wallReplacement i := Classical.choose (Classical.choose_spec (each i))
      have properties i : Elaborates registry (next i) (rawReplacement i) ∧
          (rawReplacement i).coerceTo registry (written.sideFormation i) = some (wallReplacement i) ∧
          (wallChecks i).member = (wallReplacement i).member :=
        Classical.choose_spec (Classical.choose_spec (each i))
      have reads i := (properties i).1
      have fits i := (properties i).2.1
      have agrees i := (properties i).2.2
      have sameWalls : (fun i => (wallChecks i).member) = fun i => (wallReplacement i).member := funext agrees
      have newBoundary : written.boundary.test capChecked.member (fun i => (wallReplacement i).member) = true :=
        sameWalls ▸ boundary
      exact ⟨_, .compose written capRead reads capFits fits newBoundary,
        congrArg Typed.inferredMember (nativeCompose_same written rfl sameWalls boundary newBoundary)⟩
  | applyFn head tail _ _ inductionHypothesis =>
    intro input checked
    cases checked with
    | apply _ _ fnRead argRead fnFits argFits =>
      obtain ⟨_, read, same⟩ := inductionHypothesis fnRead
      obtain ⟨_, fits, observed⟩ := Typed.replayConversion same fnFits
      refine ⟨_, .apply head tail read argRead fits argFits, ?_⟩
      simp only [Typed.apply, Typed.inferredMember, Judgement.formation]
      rw [TypedAt.observed_member_eq observed]
  | applyArg head tail _ _ inductionHypothesis =>
    intro input checked
    cases checked with
    | apply _ _ fnRead argRead fnFits argFits =>
      obtain ⟨_, read, same⟩ := inductionHypothesis argRead
      obtain ⟨_, fits, observed⟩ := Typed.replayConversion same argFits
      refine ⟨_, .apply head tail fnRead read fnFits fits, ?_⟩
      simp only [Typed.apply, Typed.inferredMember, Judgement.formation]
      rw [TypedAt.observed_member_eq observed]
  | pairLeft head tail _ _ inductionHypothesis =>
    intro input checked
    cases checked with
    | pair _ _ leftRead rightRead leftFits rightFits =>
      rename_i rawFirst rawSecond firstChecked secondChecked
      obtain ⟨_, read, same⟩ := inductionHypothesis leftRead
      obtain ⟨replacement, fits, observed⟩ := Typed.replayConversion same leftFits
      have sameValue := TypedAt.observed_member_eq observed
      have sameFormation := TypedAt.observed_formation_eq observed
      cases firstChecked with
      | mk old oldTree =>
        cases replacement with
        | mk next nextTree =>
          change old = next at sameValue
          subst next
          refine ⟨_, .pair head tail read rightRead fits rightFits, ?_⟩
          simp only [Typed.pair, Typed.inferredMember, Judgement.formation] at *
          rw [sameFormation]
  | pairRight head tail _ _ inductionHypothesis =>
    intro input checked
    cases checked with
    | pair _ _ leftRead rightRead leftFits rightFits =>
      obtain ⟨_, read, same⟩ := inductionHypothesis rightRead
      obtain ⟨_, fits, observed⟩ := Typed.replayConversion same rightFits
      refine ⟨_, .pair head tail leftRead read leftFits fits, ?_⟩
      simp only [Typed.pair, Typed.inferredMember, Judgement.formation]
      rw [TypedAt.observed_member_eq observed]
  | projectFirst head tail _ inductionHypothesis =>
    intro input checked
    cases checked with
    | first _ _ source selected =>
      obtain ⟨_, read, same⟩ := inductionHypothesis source
      obtain ⟨_, fits, observed⟩ := Typed.replayConversion same selected
      refine ⟨_, .first head tail read fits, ?_⟩
      simp only [Typed.first, Typed.inferredMember, Judgement.formation]
      rw [TypedAt.observed_member_eq observed]
  | projectSecond head tail _ inductionHypothesis =>
    intro input checked
    cases checked with
    | second _ _ source selected =>
      obtain ⟨_, read, same⟩ := inductionHypothesis source
      obtain ⟨_, fits, observed⟩ := Typed.replayConversion same selected
      refine ⟨_, .second head tail read fits, ?_⟩
      simp only [Typed.second, Typed.inferredMember, Judgement.formation]
      rw [TypedAt.observed_member_eq observed]
  | glueBase formed agreement _ _ inductionHypothesis =>
    intro input checked
    cases checked with
    | glue _ _ baseRead partRead baseFits partFits old =>
      rename_i _ _ baseChecked partChecked
      obtain ⟨_, read, same⟩ := inductionHypothesis baseRead
      obtain ⟨replacement, fits, observed⟩ := Typed.replayConversion same baseFits
      have sameBase := TypedAt.observed_member_eq observed
      have new : agreement.test replacement.member partChecked.member = true := sameBase ▸ old
      exact ⟨_, .glue formed agreement read partRead fits partFits new,
        congrArg Typed.inferredMember (Typed.glueValue_eq_of_members formed sameBase rfl _ _)⟩
  | gluePart formed agreement _ _ inductionHypothesis =>
    intro input checked
    cases checked with
    | glue _ _ baseRead partRead baseFits partFits old =>
      rename_i _ _ baseChecked partChecked
      obtain ⟨_, read, same⟩ := inductionHypothesis partRead
      obtain ⟨replacement, fits, observed⟩ := Typed.replayConversion same partFits
      have samePart := TypedAt.observed_member_eq observed
      have new : agreement.test baseChecked.member replacement.member = true := samePart ▸ old
      exact ⟨_, .glue formed agreement baseRead read baseFits fits new,
        congrArg Typed.inferredMember (Typed.glueValue_eq_of_members formed rfl samePart _ _)⟩
  | unglue _ inductionHypothesis =>
    intro input checked
    cases checked with
    | unglue term selected =>
      obtain ⟨_, read, same⟩ := inductionHypothesis term
      have equal := Typed.unglueValue_observation_eq same
      exact ⟨input, .unglue read (equal.symm.trans selected), rfl⟩
  | russellCode formed meaning _ _ inductionHypothesis =>
    intro input checked
    cases checked with
    | ascribeRussell _ _ codeRead valueRead codeFits selected =>
      obtain ⟨_, read, same⟩ := inductionHypothesis codeRead
      obtain ⟨_, fits, observed⟩ := Typed.replayConversion same codeFits
      have new := selected
      unfold Typed.ascribeDecoded at new
      rw [TypedAt.observed_member_eq observed] at new
      exact ⟨input, .ascribeRussell formed meaning read valueRead fits new, rfl⟩
  | russellValue formed meaning _ _ inductionHypothesis =>
    intro input checked
    cases checked with
    | ascribeRussell _ _ codeRead valueRead codeFits selected =>
      obtain ⟨_, read, same⟩ := inductionHypothesis valueRead
      unfold Typed.ascribeDecoded at selected
      obtain ⟨_, old, rfl⟩ := Option.map_eq_some_iff.mp selected
      obtain ⟨_, fits, observed⟩ := Typed.replayConversion same old
      exact ⟨_, .ascribeRussell formed meaning codeRead read codeFits
        (Option.map_eq_some_iff.mpr ⟨_, fits, rfl⟩), observed⟩

theorem recheck {context : Presheaf.{0}} {scope : Telescope context count} {first next : Raw scope}
    {rule : RootRule} (step : ContextStep rule first next) {registry : Conversions}
    (rootChecks : CheckPreserving rule registry) {input : Typed scope}
    (accepted : first.infer registry = some input) :
    ∃ output, next.infer registry = some output ∧ input.inferredMember = output.inferredMember := by
  obtain ⟨output, elaborated, same⟩ := step.preserve rootChecks (Raw.infer_sound accepted)
  exact ⟨output, (Raw.infer_iff _ _ _).mpr elaborated, same⟩

end Raw.ContextStep


namespace Raw.PathStep

theorem preserve {context : Presheaf.{0}} {scope : Telescope context count}
    {first next : Raw scope} (step : PathStep first next) {registry : Conversions} :
    ∀ {input : Typed scope}, Elaborates registry first input →
      ∃ output, Elaborates registry next output ∧ input.inferredMember = output.inferredMember :=
  ContextStep.preserve step (fun move => PathRootStep.preserve move)

theorem recheck {context : Presheaf.{0}} {scope : Telescope context count}
    {first next : Raw scope} (step : PathStep first next) {registry : Conversions} {input : Typed scope}
    (accepted : first.infer registry = some input) :
    ∃ output, next.infer registry = some output ∧ input.inferredMember = output.inferredMember :=
  ContextStep.recheck step (fun move => PathRootStep.preserve move) accepted

end Raw.PathStep

namespace Raw

inductive PathSteps {context : Presheaf.{0}} {scope : Telescope context count} : Raw scope → Raw scope → Prop
  | refl (term : Raw scope) : PathSteps term term
  | more {first next last : Raw scope} : PathStep first next → PathSteps next last → PathSteps first last

theorem PathSteps.recheck {context : Presheaf.{0}} {scope : Telescope context count}
    {first last : Raw scope} (moves : PathSteps first last) {registry : Conversions} :
    ∀ {input : Typed scope}, first.infer registry = some input →
      ∃ output, last.infer registry = some output ∧ input.inferredMember = output.inferredMember := by
  induction moves with
  | refl _ =>
    intro input accepted
    exact ⟨input, accepted, rfl⟩
  | more move _ inductionHypothesis =>
    intro input accepted
    obtain ⟨middle, middleRead, firstSame⟩ := move.recheck accepted
    obtain ⟨output, lastRead, nextSame⟩ := inductionHypothesis middleRead
    exact ⟨output, lastRead, firstSame.trans nextSame⟩

end Raw

namespace PathReductionExample

open PresheafNat (terminal fibrantNat)

private abbrev emptyScope := Telescope.empty terminal
private abbrev exterior := Telescope.dimension emptyScope
private abbrev underPath := Telescope.dimension exterior

private def signed : Dimension exterior.dimensionCount :=
  .join (.literal (0 : Fin 1) true) (.literal (0 : Fin 1) false)

private def exposed : Dimension exterior.dimensionCount :=
  .join (.literal (0 : Fin 1) false) .top

theorem signed_exposes_top : Raw.EndpointArgument exposed true := by
  intro _ valuation
  change (_ || true) = true
  exact Bool.or_true _

theorem signed_excluded_middle_is_open : ¬ Raw.EndpointArgument signed true := by
  intro resolved
  exact Bool.noConfusion (resolved 0 (fun _ => false))

private def sampleBody : Raw underPath :=
  let type := fibrantNat.reindex ((forgetDimension _).thenMap (forgetDimension terminal))
  .given (.given type) ⟨⟨fun site => ⟨site, (7 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

private def noConversions : Conversions :=
  ⟨fun _ _ => none⟩

private def redex : Raw exterior := .pathApply (.pathAbstract sampleBody) signed

private def reduct : Raw exterior := Raw.instantiateDimension signed sampleBody

#guard (redex.infer noConversions).isSome
#guard (reduct.infer noConversions).isSome

theorem checked_signed_beta :
    ∃ before after, redex.infer noConversions = some before ∧ reduct.infer noConversions = some after ∧
      before.inferredMember = after.inferredMember := by
  cases checked : redex.infer noConversions with
  | none =>
    have accepted : (redex.infer noConversions).isSome = true := rfl
    rw [checked] at accepted
    contradiction
  | some result =>
    obtain ⟨after, rechecked, same⟩ :=
      (Raw.PathRootStep.inferredBeta sampleBody signed).recheck checked
    exact ⟨result, after, rfl, rechecked, same⟩

end PathReductionExample

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma
