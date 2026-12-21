import CubicalParameterRaw
import CubicalRawGeometryReduction

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma

open FormationCompiler (Comparison Derivation)
open ScheduledRussellProducts (Small)
open MixedSubstitution (Code)
open DependentPaths (Ambient Endpoints abstractAt computedEndpoints pathType line evaluationSite applyHead
  siteMap endpointSite endpointPosition)

namespace ParameterRaw

/-- Specialize the written body by supplying the actual position in
the bound dimension, over the identity on its exterior telescope. -/
def instantiatePosition {context : Presheaf.{0}} {scope : Telescope context count}
    (position : WrittenPosition scope) (body : ParameterRaw (.dimension scope)) : ParameterRaw scope :=
  .substitute scope (.dimension (Code.factor scope (Map.identityMap context)) position.interpret) body

def declaredEndpoint {context : Presheaf.{0}} {scope : Telescope context count}
    (written : WrittenPathAbstraction context) (lower upper : ParameterRaw scope) : Bool → ParameterRaw scope
  | false => .ascribe (written.endpointFormation false) lower
  | true => .ascribe (written.endpointFormation true) upper

/-- These principal rules work inside the recursive parameter-coded
grammar. Their right-hand sides contain the original written operands. -/
inductive PathRootStep {context : Presheaf.{0}} {scope : Telescope context count} :
    ParameterRaw scope → ParameterRaw scope → Prop
  | inferredBeta (body : ParameterRaw (.dimension scope)) (position : WrittenPosition scope) :
      PathRootStep (.pathApply (.pathAbstract body) position) (instantiatePosition position body)
  | declaredBeta (written : WrittenPathAbstraction context) (lower upper : ParameterRaw scope)
      (body : ParameterRaw (.dimension scope)) (position : WrittenPosition scope) :
      PathRootStep (.pathApply (.pathAbstractAt written lower upper body) position)
        (instantiatePosition position (.ascribe written.formation body))
  | endpoint (written : WrittenPathAbstraction context) (lower upper : ParameterRaw scope)
      (body : ParameterRaw (.dimension scope)) (position : WrittenPosition scope)
      (side : Bool) (selected : Geometry.AtEndpoint position side) :
      PathRootStep (.pathApply (.pathAbstractAt written lower upper body) position)
        (declaredEndpoint written lower upper side)

end ParameterRaw

private def pulledReading {context base : Presheaf.{0}} {type : Small base}
    (form : Derivation base type) (map : Map context base) (member : Section (type.reindex map)) :
    InferredMember context :=
  ⟨_, member, .pull form map⟩

private theorem pulled_reading_eq {context base : Presheaf.{0}} {type : Small base}
    (form : Derivation base type) {first next : Map context base} (same : first = next)
    (left : Section (type.reindex first)) (right : Section (type.reindex next))
    (projects : ∀ {d} (site : context.At d),
      (type.family.reindexFamilyMap first).value.apply (left.member.apply site) =
        (type.family.reindexFamilyMap next).value.apply (right.member.apply site)) :
    pulledReading form first left = pulledReading form next right := by
  subst next
  have read := Map.equal_of_apply_eq (fun site =>
    (type.family.reindexLift first).ext ((left.indexed site).trans (right.indexed site).symm) (projects site))
  cases left
  cases right
  cases read
  rfl

private def writtenReading {context : Presheaf.{0}} {scope : Telescope context count} {ambient : Ambient context}
    (form : Derivation _ ambient) (ends : Endpoints ambient) (path : Section (pathType ends))
    (position : WrittenPosition scope) : Typed scope :=
  .given (.pull form (evaluationSite (line ends) position.interpret)) (applyHead (line ends) path position.interpret)

private theorem read_beta {context : Presheaf.{0}} {scope : Telescope context count} {ambient : Ambient context}
    (form : Derivation _ ambient) (body : Section ambient) (ends : Endpoints ambient)
    (fits : DependentPaths.BoundaryMatches body ends) (position : WrittenPosition scope) :
    (writtenReading form ends (abstractAt body ends fits) position).inferredMember =
      pulledReading form (siteMap position.interpret) (body.pull (siteMap position.interpret)) := by
  apply pulled_reading_eq form (DependentPaths.expectedSite (endpoints := ends) position.interpret)
  intro d site
  let coordinate := siteMap position.interpret
  exact (DependentPaths.abstractAt_apply_value body ends fits position.interpret site).trans
    (Section.recover_value (Comparison.canonical ambient coordinate) (body.along coordinate) site).symm

private theorem read_endpoint {context : Presheaf.{0}} {scope : Telescope context count} {ambient : Ambient context}
    (form : Derivation _ ambient) (ends : Endpoints ambient) (path : Section (pathType ends))
    (position : WrittenPosition scope) (side : Bool) (selected : Geometry.AtEndpoint position side) :
    (writtenReading form ends path position).inferredMember = pulledReading form (endpointSite context side) (ends side) := by
  unfold writtenReading
  rw [(Geometry.atEndpoint_iff _ _).mp selected]
  apply pulled_reading_eq form (DependentPaths.expectedSite (endpoints := ends) (endpointPosition context side))
  exact fun site => DependentPaths.applyHead_endpoint (line ends) path side site

private theorem conversion_formation {context : Presheaf.{0}} {scope : Telescope context count} {type : Small context}
    {registry : Conversions} {input : Typed scope} {form : Derivation context type} {checked : TypedAt scope type}
    (selected : input.coerceTo registry form = some checked) :
    checked.derivation.formation = form := by
  obtain ⟨_, _, rfl⟩ := (input.coerceTo_exact registry form checked).mp selected
  rfl

namespace ParameterRaw.PathRootStep

theorem preserve {context : Presheaf.{0}} {scope : Telescope context count} {registry : Conversions}
    {first next : ParameterRaw scope} {input : Typed scope}
    (move : PathRootStep first next) (accepted : ParameterElaborates registry first input) :
    ∃ output, ParameterElaborates registry next output ∧ input.inferredMember = output.inferredMember := by
  cases move with
  | inferredBeta body position =>
    cases accepted with
    | pathApply _ abstraction selected =>
      cases abstraction with
      | pathAbstract bodyRead =>
        rename_i actual
        let form := actual.checked.derivation.formation
        let member := actual.checked.member
        let bounds := computedEndpoints member
        have head : (Typed.pathAbstract actual).pathApplyWritten position =
            some (writtenReading form bounds (DependentPaths.abstract member) position) := rfl
        have same := Option.some.inj (selected.symm.trans head)
        exact ⟨_, .substitute scope _ bodyRead,
          (congrArg Typed.inferredMember same).trans (read_beta form member bounds (fun _ => rfl) position)⟩
  | declaredBeta written lower upper body position =>
    cases accepted with
    | pathApply _ abstraction selected =>
      cases abstraction with
      | pathAbstractAt _ lowerRead upperRead bodyRead lowerFits upperFits bodyFits boundary =>
        rename_i rawLower rawUpper rawBody lowerChecked upperChecked bodyChecked
        let bounds := written.endpoints lowerChecked.member upperChecked.member
        let fit := (written.boundary.exact bodyChecked.member bounds).mp boundary
        have head : (Typed.pathAbstractAt written lowerChecked upperChecked bodyChecked boundary).pathApplyWritten position =
            some (writtenReading written.formation bounds (abstractAt bodyChecked.member bounds fit) position) := rfl
        have same := Option.some.inj (selected.symm.trans head)
        refine ⟨_, .substitute scope _ (.ascribe written.formation bodyRead bodyFits),
          (congrArg Typed.inferredMember same).trans ?_⟩
        change _ = pulledReading bodyChecked.derivation.formation (siteMap position.interpret)
          (bodyChecked.member.pull (siteMap position.interpret))
        rw [conversion_formation bodyFits]
        exact read_beta written.formation bodyChecked.member bounds fit position
  | endpoint written lower upper body position side atEnd =>
    cases accepted with
    | pathApply _ abstraction selected =>
      cases abstraction with
      | pathAbstractAt _ lowerRead upperRead bodyRead lowerFits upperFits bodyFits boundary =>
        rename_i rawLower rawUpper rawBody lowerChecked upperChecked bodyChecked
        let bounds := written.endpoints lowerChecked.member upperChecked.member
        let path := abstractAt bodyChecked.member bounds ((written.boundary.exact bodyChecked.member bounds).mp boundary)
        have head : (Typed.pathAbstractAt written lowerChecked upperChecked bodyChecked boundary).pathApplyWritten position =
            some (writtenReading written.formation bounds path position) := rfl
        have same := Option.some.inj (selected.symm.trans head)
        have reading := (congrArg Typed.inferredMember same).trans
          (read_endpoint written.formation bounds path position side atEnd)
        cases side
        · exact ⟨_, .ascribe (written.endpointFormation false) lowerRead lowerFits,
            reading.trans (congrArg (InferredMember.mk _ lowerChecked.member) (conversion_formation lowerFits).symm)⟩
        · exact ⟨_, .ascribe (written.endpointFormation true) upperRead upperFits,
            reading.trans (congrArg (InferredMember.mk _ upperChecked.member) (conversion_formation upperFits).symm)⟩

theorem recheck {context : Presheaf.{0}} {scope : Telescope context count} {registry : Conversions}
    {first next : ParameterRaw scope} {input : Typed scope}
    (move : PathRootStep first next) (accepted : first.infer registry = some input) :
    ∃ output, next.infer registry = some output ∧ input.inferredMember = output.inferredMember := by
  obtain ⟨output, newProof, same⟩ := move.preserve (ParameterRaw.infer_sound accepted)
  exact ⟨output, (ParameterRaw.infer_iff _ _ _).mpr newProof, same⟩

theorem endpoint_overlap {context : Presheaf.{0}} {scope : Telescope context count} {registry : Conversions}
    {position : WrittenPosition scope} {written : WrittenPathAbstraction context}
    {lower upper : ParameterRaw scope} {body : ParameterRaw (.dimension scope)} {side : Bool}
    (atEnd : Geometry.AtEndpoint position side) {input : Typed scope}
    (accepted : (ParameterRaw.pathApply (.pathAbstractAt written lower upper body) position).infer registry = some input) :
    ∃ fromBody fromEnd,
      (instantiatePosition position (.ascribe written.formation body)).infer registry = some fromBody ∧
      (declaredEndpoint written lower upper side).infer registry = some fromEnd ∧
      fromBody.inferredMember = fromEnd.inferredMember := by
  obtain ⟨left, leftRead, sameLeft⟩ := (PathRootStep.declaredBeta written lower upper body position).recheck accepted
  obtain ⟨right, rightRead, sameRight⟩ := (PathRootStep.endpoint written lower upper body position side atEnd).recheck accepted
  exact ⟨left, right, leftRead, rightRead, sameLeft.symm.trans sameRight⟩

end ParameterRaw.PathRootStep

namespace NestedParameterPathExample

open PresheafNat (terminal fibrantNat)
open Russell.UATransport (intervalProduct)
open MixedSubstitution (dimComponent)

private abbrev context := intervalProduct terminal
private abbrev scope := Telescope.empty context
private abbrev underOuter := Telescope.dimension scope

private abbrev ambient : Ambient (intervalProduct context) :=
  fibrantNat.reindex (((forgetDimension _).thenMap (forgetDimension context)).thenMap (forgetDimension terminal))

private def numeral : Section ambient :=
  ⟨⟨fun site => ⟨site, (6 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

private def innerPosition : WrittenPosition underOuter :=
  WrittenPosition.reflect underOuter (dimComponent context)

private def outerPosition : WrittenPosition scope :=
  WrittenPosition.reflect scope (dimComponent terminal)

private def body : ParameterRaw underOuter :=
  .pathApply (.pathAbstract (.given (.given ambient) numeral)) innerPosition

private def redex : ParameterRaw scope := .pathApply (.pathAbstract body) outerPosition

private def reduct : ParameterRaw scope := ParameterRaw.instantiatePosition outerPosition body

private def noConversions : Conversions := ⟨fun _ _ => none⟩

/-- The exterior telescope has no named dimensions. The outer beta
step specializes the nested written application at its external
parameter and rechecks with exactly the same inferred reading. -/
theorem nested_parameter_beta :
    ∃ before after, redex.infer noConversions = some before ∧ reduct.infer noConversions = some after ∧
      before.inferredMember = after.inferredMember := by
  cases selected : redex.infer noConversions with
  | none =>
    have success : (redex.infer noConversions).isSome = true := rfl
    rw [selected] at success
    cases success
  | some before =>
    obtain ⟨after, rechecked, same⟩ := (ParameterRaw.PathRootStep.inferredBeta body outerPosition).recheck selected
    exact ⟨before, after, rfl, rechecked, same⟩

theorem reduct_keeps_nested_application :
    reduct.ruleTree = .node .pathApply [.node .path [.node .leaf []]] :=
  rfl

end NestedParameterPathExample

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma
