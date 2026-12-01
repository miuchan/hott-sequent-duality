import CubicalParameterValueConfluence
import CubicalParameterNeutralPathObstruction
import CubicalParameterCutValueObstruction

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma

open ParameterRaw

namespace NeutralPathObstruction

open PathConfluenceObstruction (registry)

/-- The two old neutral-Path branches reach exactly the beta leaf in
the full value-evaluation relation, where it remains terminal. -/
theorem branches_join_with_value_evaluation :
    ∃ input, source.infer registry = some input ∧
      EvaluationSteps registry source betaLeaf ∧
      EvaluationSteps registry source endpointBranch ∧
      EvaluationSteps registry endpointBranch betaLeaf ∧
      Terminal (valueEvaluationRule registry) betaLeaf ∧
      ∃ output, betaLeaf.infer registry = some output ∧ output.inferredMember = input.inferredMember := by
  obtain ⟨input, accepted, beta, endpoint, joins, _⟩ := branches_join_with_supplied_eliminators
  have trace := beta.toValueEvaluation
  obtain ⟨output, rechecked, same⟩ := trace.recheck (valueEvaluation_preserves registry) accepted
  refine ⟨input, accepted, trace, endpoint.toValueEvaluation, joins.toValueEvaluation, ?_, output, rechecked, same.symm⟩
  change Terminal (valueEvaluationRule registry) (suppliedReading (scope := _) ⟨_, _, _⟩)
  exact valueEvaluation_supplied_terminal registry _

end NeutralPathObstruction

namespace ParameterRaw.CutValueExample

private abbrev emptyScope := Telescope.empty PresheafNat.terminal

/-- The formerly terminal cut around a bare lambda now computes to
the literal supplied reading of the original accepted cut. -/
theorem accepted_cut_reaches_terminal_value :
    ∃ input, blocked.infer registry = some input ∧
      EvaluationSteps registry blocked (suppliedReading input.inferredMember) ∧
      Terminal (valueEvaluationRule registry) (suppliedReading (scope := emptyScope) input.inferredMember) ∧
      ∃ output, (suppliedReading (scope := emptyScope) input.inferredMember).infer registry = some output ∧
        output.inferredMember = input.inferredMember := by
  obtain ⟨⟨input, accepted⟩, _, _⟩ := accepted_cut_has_no_value
  have trace : EvaluationSteps registry blocked (suppliedReading input.inferredMember) :=
    ContextSteps.mapRoot (fun move => Or.inr move) (valueOnly_computes (infer_sound accepted) rfl)
  obtain ⟨output, rechecked, same⟩ := trace.recheck (valueEvaluation_preserves registry) accepted
  exact ⟨input, accepted, trace, valueEvaluation_supplied_terminal registry _, output, rechecked, same.symm⟩

end ParameterRaw.CutValueExample

namespace OpenDependentKanEvaluation

open FormationCompiler (Derivation)
open PresheafNat (terminal naturals fibrantNat discreteMotive)
open Russell.UATransport (intervalProduct)
open ScheduledRussellProducts (Small)
open PathConfluenceObstruction (registry eqIso coerce_eq)

private abbrev context := intervalProduct terminal
private abbrev scope := Telescope.dimension (Telescope.empty terminal)

private def terminalMap (base : Presheaf.{0}) : Map base terminal :=
  ⟨fun _ => (), fun _ _ => rfl⟩

private def indexMap : Map fibrantNat.family.total naturals :=
  ⟨fun site => site.2, fun _ _ => rfl⟩

private def indexed : Small fibrantNat.family.total :=
  (discreteMotive fun n => Fin (n + 1)).reindex indexMap

private abbrev line : DependentPaths.Ambient context :=
  (fibrantNat.sigma indexed).reindex (terminalMap (intervalProduct context))

private def formed : Derivation _ line :=
  .pull (.sigma (.given fibrantNat) (.given indexed)) (terminalMap (intervalProduct context))

private def guards (index : Fin 2) : WrittenFace scope :=
  .ofScoped scope (.literal ⟨0, by decide⟩ (index == 1))

private abbrev faces (index : Fin 2) := (guards index).interpret

private noncomputable def written : CodedComposition scope 2 :=
  ⟨line, formed, guards, by
    classical
    exact ⟨fun cap walls => decide (DependentKan.Valid faces cap walls), fun _ _ => Iff.of_eq decide_eq_true_eq⟩⟩

private def sample : Sigma (fun n : Nat => Fin (n + 1)) := ⟨6, (2 : Fin 7)⟩

private def capMember : Section written.capType :=
  ⟨⟨fun site => ⟨site, sample⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

private def wallMember (index : Fin 2) : Section (written.sideType index) :=
  ⟨⟨fun site => ⟨site, sample⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

set_option maxHeartbeats 1000000 in
private theorem boundary : DependentKan.Valid written.faces capMember wallMember := by
  constructor
  · intro d index site
    apply Sigma.ext
    · exact (line.family.projection.natural _ (BoundSides.CubeSub.close false)).symm.trans
        ((congrArg (fun point => (intervalProduct context).restrict point (BoundSides.CubeSub.close false))
          (DependentKan.sideLine_parameter (written.faces index) (wallMember index) site)).trans
          (DependentKan.capMember_parameter false capMember site.val).symm)
    · rfl
  · intro d left right site onLeft onRight
    apply Sigma.ext
    · exact (DependentKan.sideLine_parameter (written.faces left) (wallMember left) ⟨site, onLeft⟩).trans
        (DependentKan.sideLine_parameter (written.faces right) (wallMember right) ⟨site, onRight⟩).symm
    · rfl

private def row {base : Presheaf.{0}} {localScope : Telescope base count} {type : Small base}
    (form : Derivation base type) (member : Section type) : ParameterRaw localScope :=
  .ascribe form (.given form member)

private def castRow {base : Presheaf.{0}} {localScope : Telescope base count} {type : Small base}
    (form : Derivation base type) (input : Typed localScope) (exact : input.type = type) : TypedAt localScope type :=
  ⟨convert (eqIso exact) input.checked.member, .convert form (eqIso exact) input.checked.derivation⟩

private def rowRead {base : Presheaf.{0}} {localScope : Telescope base count} {type : Small base}
    (form : Derivation base type) (member : Section type) : Typed localScope :=
  ⟨type, castRow form (.given form member) rfl⟩

private theorem rowReads {base : Presheaf.{0}} {localScope : Telescope base count} {type : Small base}
    (form : Derivation base type) (member : Section type) :
    ParameterElaborates registry (row (localScope := localScope) form member) (rowRead form member) :=
  .ascribe form (.given form member) (coerce_eq (.given form member) form rfl)

private noncomputable abbrev cap : ParameterRaw scope := row written.capFormation capMember

private noncomputable abbrev walls (index : Fin 2) : ParameterRaw (written.sideScope index) :=
  row (written.sideFormation index) (wallMember index)

private noncomputable def source : ParameterRaw scope := .compose written cap walls

private theorem accepted : ∃ input, source.infer registry = some input := by
  let input : written.ParameterInputs registry cap walls :=
    { capRead := ⟨rowRead written.capFormation capMember, castRow written.capFormation _ rfl,
        rowReads written.capFormation capMember, coerce_eq _ written.capFormation rfl⟩
      wallReads := fun index => ⟨rowRead (written.sideFormation index) (wallMember index),
        castRow (written.sideFormation index) _ rfl,
        rowReads (written.sideFormation index) (wallMember index), coerce_eq _ (written.sideFormation index) rfl⟩
      checked := (written.boundary.exact _ _).mpr boundary }
  exact ⟨input.result, (infer_iff _ _ _).mpr input.reads⟩

private def rowValue {base : Presheaf.{0}} {localScope : Telescope base count} {type : Small base}
    (form : Derivation base type) (member : Section type) : ParameterRaw localScope :=
  suppliedReading (rowRead (localScope := localScope) form member).inferredMember

private theorem rowComputes {base : Presheaf.{0}} {localScope : Telescope base count} {type : Small base}
    (form : Derivation base type) (member : Section type) :
    EvaluationSteps registry (row (localScope := localScope) form member) (rowValue form member) :=
  .single (.root (.inr (.computed ⟨rfl, fun _ => .inl True.intro⟩ (rowReads form member))))

private noncomputable def ready : ParameterRaw scope :=
  .compose written (rowValue written.capFormation capMember)
    (fun index => rowValue (written.sideFormation index) (wallMember index))

private theorem gathers : EvaluationSteps registry source ready :=
  Operator.buildPointwise (.compose written)
    (Fin.cases cap walls)
    (Fin.cases (rowValue written.capFormation capMember) (fun index => rowValue (written.sideFormation index) (wallMember index)))
    (Fin.cases (rowComputes written.capFormation capMember)
      (fun index => rowComputes (written.sideFormation index) (wallMember index)))

/-- In an open interval telescope, evaluate the ascribed cap and both
entire face-restricted walls for the dependent family `Σ n, Fin (n+1)`.
The rebuilt Kan head then performs exactly one computation to the
literal supplied member of the original inference. -/
theorem cap_and_two_walls_gather_then_compute :
    ∃ input, source.infer registry = some input ∧ ¬ source.EvaluationReady ∧ ready.EvaluationReady ∧
      EvaluationSteps registry source ready ∧
      EvaluationStep registry ready (suppliedReading input.inferredMember) ∧
      Terminal (valueEvaluationRule registry) (suppliedReading (scope := scope) input.inferredMember) ∧
      ∃ output, (suppliedReading (scope := scope) input.inferredMember).infer registry = some output ∧
        output.inferredMember = input.inferredMember := by
  obtain ⟨input, read⟩ := accepted
  have notReady : ¬ source.EvaluationReady := by
    intro precondition
    have capValue := (isValue_iff_computes_false cap).mp (precondition.operands (0 : Fin 3))
    cases capValue
  have readyNow : ready.EvaluationReady := ⟨rfl, Fin.cases (.inl True.intro) (fun _ => .inl True.intro)⟩
  obtain ⟨middle, readsMiddle, same⟩ := gathers.recheck (valueEvaluation_preserves registry) read
  have terminalStep : EvaluationStep registry ready (suppliedReading input.inferredMember) := by
    rw [same]
    exact .root (.inr (.computed readyNow (infer_sound readsMiddle)))
  obtain ⟨output, rechecked, exact⟩ :=
    ContextSteps.recheck (gathers.trans (.single terminalStep)) (valueEvaluation_preserves registry) read
  exact ⟨input, read, notReady, readyNow, gathers, terminalStep, valueEvaluation_supplied_terminal registry _,
    output, rechecked, exact.symm⟩

end OpenDependentKanEvaluation

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma
