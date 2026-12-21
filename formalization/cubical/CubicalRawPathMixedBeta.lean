import CubicalRawGeometryReduction

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma

open ScheduledRussellProducts (Small)
open FormationCompiler (Comparison Derivation)
open DependentPaths (Interval evaluationSite applyHead pathComparison selectedComparison)
open MixedSubstitution (Code)

variable {context next lineContext : Presheaf.{0}} {scope : Telescope context count} {family : Small lineContext}

namespace Raw.PathAfterSubstitution

variable (form : Derivation lineContext family) (data : PathLine context family.family.projection) (change : Map next context)

private abbrev ambient := form.rebuild (Map.identityMap lineContext)
private abbrev shape := Comparison.pathShape data change
private abbrev localLine := (shape data change).path (ambient form).comparison.map (ambient form).comparison.lift

abbrev comparison (position : Map context Interval) := selectedComparison (shape data change) (ambient form).comparison position

abbrev formation (position : Map context Interval) :=
  Derivation.pull (ambient form).tree (evaluationSite (localLine form data change) (change.thenMap position))

/-- The checked ascription for the beta-first operand uses the inverse of the actual
Cartesian comparison at the selected position, preserving the chosen Kan structure. -/
def iso (position : Map context Interval) := CutFreeJudgement.reverseIso (comparison form data change position).iso

abbrev member (path : Section (data.fibrant family.kan)) (position : Map context Interval) :=
  applyHead (localLine form data change) (path.rebuilt (.path form data) change) (change.thenMap position)

def result (target : Telescope next targetCount) (path : Section (data.fibrant family.kan)) (position : Map context Interval) :
    Typed target := .given (formation form data change position) (member form data change path position)

theorem rebuild_pulled_path (path : Section (data.fibrant family.kan)) :
    (path.pull change).rebuilt (.pull (.path form data) change) (Map.identityMap next) =
      path.rebuilt (.path form data) change := by
  let pathType := data.fibrant family.kan
  let rebuilt := (Derivation.path form data).rebuild change
  let projection := pathType.family.reindexFamilyMap change
  let factored := Comparison.factor change (Map.identityMap next) rebuilt.comparison
  let opened := (path.pull change).rebuilt (.pull (.path form data) change) (Map.identityMap next)
  have projects {d : Nat} (value : rebuilt.value.family.total.At d) :
      projection.value.apply (factored.map.value.apply value) = rebuilt.comparison.map.value.apply value :=
    (pathType.family.reindexLift change).lift_value value.1 (rebuilt.comparison.map.value.apply value)
      (rebuilt.comparison.map.over value)
  apply section_eq_of_member
  apply Section.recover_unique rebuilt.comparison (path.along change) opened
  intro d site
  have openedValue := Section.recover_value factored ((path.pull change).along (Map.identityMap next)) site
  exact (projects (opened.member.apply site)).symm.trans
    ((congrArg projection.value.apply openedValue).trans
      (Section.recover_value (Comparison.canonical pathType change) (path.along change) site))

/-- The actual written application of a pulled Path uses its rebuilt formation and the
transported position. This is the fallback branch of the original source checker. -/
theorem selects (path : Section (data.fibrant family.kan)) (position : WrittenPosition scope)
    (target : Telescope next targetCount) (written : Code next scope change) :
    (Typed.substitute target written (Typed.given (scope := scope) (.path form data) path)).pathApplyWritten
        (position.substitute target written) = some (result form data change target path position.interpret) := by
  change Typed.readPathAt target (position.substitute target written).interpret
    ((Derivation.path form data).rebuild change).tree
    ((path.pull change).rebuilt (.pull (.path form data) change) (Map.identityMap next)) = _
  rw [WrittenPosition.interpret_substitute, rebuild_pulled_path]
  rfl

/-- The canonical ascription of the old application pulled to the new context is the
same complete member selected by the actual substitution-first application. -/
theorem iso_reads (path : Section (data.fibrant family.kan)) (position : Map context Interval) :
    convert (iso form data change position) ((applyHead data path position).pull change) =
      member form data change path position := by
  let selected := comparison form data change position
  let original := applyHead data path position
  let moved := member form data change path position
  have compared : Section.Compares selected original moved :=
    DependentPaths.substitute_application_recovered (shape data change) (ambient form).comparison path position
  apply section_eq_of_member
  exact (Section.recover_unique selected (original.along change) _
    (CutFreeJudgement.localize_compares selected original)).trans
    (Section.recover_unique selected (original.along change) moved compared).symm

end Raw.PathAfterSubstitution

namespace Raw.WrittenPathRoot

/-- A checked introduction giving any of these root computations has the visible Path
head used by the original checker. -/
theorem accepted_head {registry : Conversions} {position : WrittenPosition scope}
    {first reduct : Raw scope} (step : WrittenPathRoot position first reduct) {input : Typed scope}
    (accepted : Elaborates registry first input) :
    ∃ (lineContext : Presheaf.{0}) (family : Small lineContext) (form : Derivation lineContext family)
      (data : PathLine context family.family.projection) (path : Section (data.fibrant family.kan)),
      input = Typed.given (.path form data) path := by
  cases step <;> cases accepted <;> exact ⟨_, _, _, _, _, rfl⟩

private def pullReading (change : Map next context) (original : InferredMember context) : InferredMember next :=
  ⟨_, original.member.pull change, .pull original.formation change⟩

private theorem recheck_ascription {registry : Conversions} {target : Telescope next targetCount} {type : Small next}
    {raw : Raw target} {input : Typed target} (accepted : Elaborates registry raw input) (form : Derivation next type)
    (observed : InferredMember next) (reads : input.inferredMember = observed) (iso : FibrantIso observed.type type)
    (queried : registry.query observed.formation form = some iso) :
    ∃ output, Elaborates registry (.ascribe form raw) output ∧
      output.inferredMember = ⟨type, convert iso observed.member, form⟩ := by
  have projection : (input.coerceTo registry form).map TypedAt.member =
      (registry.query input.inferredMember.formation form).map (fun iso => convert iso input.inferredMember.member) := by
    unfold Typed.coerceTo
    rw [Option.map_map]
    rfl
  rw [reads, queried, Option.map_some] at projection
  obtain ⟨checked, acceptedCast, same⟩ := Option.map_eq_some_iff.mp projection
  have formation : checked.derivation.formation = form := by
    obtain ⟨_, _, rfl⟩ := (input.coerceTo_exact registry form checked).mp acceptedCast
    rfl
  refine ⟨_, .ascribe form accepted acceptedCast, ?_⟩
  exact (congrArg (InferredMember.mk type checked.member) formation).trans
    (congrArg (fun value => InferredMember.mk type value form) same)

def reductAt (form : Derivation lineContext family) (data : PathLine context family.family.projection)
    (position : WrittenPosition scope) (target : Telescope next targetCount) {change : Map next context}
    (written : Code next scope change) (reduct : Raw scope) : Raw target :=
  .ascribe (PathAfterSubstitution.formation form data change position.interpret) (.substitute target written reduct)

/-- Check both orders of a written Path computation and a mixed cut at the exact formation
exposed by the substitution-first application. The typed root can be either β rule or a
declared endpoint computation. -/
theorem recheck_mixed {registry : Conversions} (form : Derivation lineContext family)
    (data : PathLine context family.family.projection) (path : Section (data.fibrant family.kan))
    {position : WrittenPosition scope} {first reduct : Raw scope} (step : WrittenPathRoot position first reduct)
    (accepted : Elaborates registry first (.given (.path form data) path))
    (target : Telescope next targetCount) {change : Map next context} (written : Code next scope change)
    (queried : registry.query (.pull (.pull form (evaluationSite data position.interpret)) change)
        (PathAfterSubstitution.formation form data change position.interpret) =
      some (PathAfterSubstitution.iso form data change position.interpret)) :
    ∃ reduced,
      inferWrittenPath registry (.substitute target written first) (position.substitute target written) =
        some (PathAfterSubstitution.result form data change target path position.interpret) ∧
      (reductAt form data position target written reduct).infer registry = some reduced ∧
      (PathAfterSubstitution.result form data change target path position.interpret).inferredMember = reduced.inferredMember := by
  let original : Typed scope := .given (.pull form (evaluationSite data position.interpret)) (applyHead data path position.interpret)
  have readOriginal : inferWrittenPath registry first position = some original :=
    (inferWrittenPath_exact _ _ _ _).mpr ⟨_, accepted, rfl⟩
  obtain ⟨before, reducedRead, equal⟩ := step.preserve readOriginal
  let observed := pullReading change original.inferredMember
  have compared := congrArg (pullReading change) equal.symm
  obtain ⟨output, built, seen⟩ := recheck_ascription (.substitute target written reducedRead)
    (PathAfterSubstitution.formation form data change position.interpret) observed compared
    (PathAfterSubstitution.iso form data change position.interpret) queried
  refine ⟨output, (inferWrittenPath_exact _ _ _ _).mpr
    ⟨_, .substitute target written accepted, PathAfterSubstitution.selects form data change path position target written⟩,
    (Raw.infer_iff _ _ _).mpr built, ?_⟩
  exact (congrArg (fun value => InferredMember.mk _ value (PathAfterSubstitution.formation form data change position.interpret))
    (PathAfterSubstitution.iso_reads form data change path position.interpret).symm).trans seen.symm

/-- Independently accepted derivations of the two written orders give the same observation. -/
theorem mixed_readings_eq {registry : Conversions} (form : Derivation lineContext family)
    (data : PathLine context family.family.projection) (path : Section (data.fibrant family.kan))
    {position : WrittenPosition scope} {first reduct : Raw scope} (step : WrittenPathRoot position first reduct)
    (accepted : Elaborates registry first (.given (.path form data) path))
    (target : Telescope next targetCount) {change : Map next context} (written : Code next scope change)
    (queried : registry.query (.pull (.pull form (evaluationSite data position.interpret)) change)
        (PathAfterSubstitution.formation form data change position.interpret) =
      some (PathAfterSubstitution.iso form data change position.interpret)) {left right : Typed target}
    (leftRead : inferWrittenPath registry (.substitute target written first) (position.substitute target written) = some left)
    (rightRead : (reductAt form data position target written reduct).infer registry = some right) :
    left.inferredMember = right.inferredMember := by
  obtain ⟨output, leftActual, rightActual, equal⟩ := recheck_mixed form data path step accepted target written queried
  rw [Option.some.inj (leftRead.symm.trans leftActual), Option.some.inj (rightRead.symm.trans rightActual)]
  exact equal

/-- On a signed endpoint, the written declared-β body and original endpoint operand
independently recheck after the same arbitrary mixed cut and have a common exact reading. -/
theorem mixed_endpoint_overlap {registry : Conversions} (form : Derivation lineContext family)
    (data : PathLine context family.family.projection) (path : Section (data.fibrant family.kan))
    (writtenPath : WrittenPathAbstraction context) {lower upper : Raw scope} {body : Raw (.dimension scope)}
    {position : WrittenPosition scope} {side : Bool} (atEnd : Geometry.AtEndpoint position side)
    (accepted : Elaborates registry (.pathAbstractAt writtenPath lower upper body) (.given (.path form data) path))
    (target : Telescope next targetCount) {change : Map next context} (written : Code next scope change)
    (queried : registry.query (.pull (.pull form (evaluationSite data position.interpret)) change)
        (PathAfterSubstitution.formation form data change position.interpret) =
      some (PathAfterSubstitution.iso form data change position.interpret)) :
    ∃ beta endpoint,
      (reductAt form data position target written (instantiateWrittenPosition position (.ascribe writtenPath.formation body))).infer
        registry = some beta ∧
      (reductAt form data position target written (declaredEndpoint writtenPath lower upper side)).infer registry = some endpoint ∧
      beta.inferredMember = endpoint.inferredMember := by
  obtain ⟨beta, _, betaRead, betaEq⟩ := recheck_mixed form data path
    (.declaredBeta writtenPath lower upper body) accepted target written queried
  obtain ⟨endpoint, _, endpointRead, endpointEq⟩ := recheck_mixed form data path
    (.endpoint writtenPath lower upper body side atEnd) accepted target written queried
  exact ⟨beta, endpoint, betaRead, endpointRead, betaEq.symm.trans endpointEq⟩

end Raw.WrittenPathRoot

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma
