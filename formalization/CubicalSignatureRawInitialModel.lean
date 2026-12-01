import CubicalSignatureRawComputedDomains
import CubicalPrincipalMatchingTheoryInterpretation

namespace NatCubical.Glue.Sections.PrincipalMatching.ConstructorCharts.Theory

open LedgerIteration ScheduledTarget

universe m

variable {S : DirectedStages.{m}} {J : SortCategory.{m,m}}
  {C : DiagramChain.{m,m,m,m} S J} {R : SupportBoundRowChain.{m,m,m,m,m,m,m} C}
  (theory : Theory R) (seed : State R)

variable {Y : Diagram.{m,m,m} J} (target : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R Y)
  (full : FullTarget target seed.live.templates) (seedMap : SoundStage seed target)

/-- The internal comparison at the prepared least stage is equivalent
    to literal commutation with the original seed map. -/
theorem original_seed_iff (map : DiagramMap (theory.canonicalChain seed).colimit Y) :
    (∀ i d (point : (((theory.canonicalChain seed).stage (theory.start seed)).carrier i).At d),
      (map.component i).apply ((((theory.canonicalChain seed).inclusion (theory.start seed)).component i).apply point) =
        ((rootMap (theory.index seed) seed theory.charts (theory.start seed) target (theory.least seed)
          full seedMap).map.component i).apply point) ↔
      composeMap (theory.canonicalSeed seed).map map = seedMap.map := by
  let aligned := initial_state (theory.index seed) seed theory.charts (theory.start seed) (theory.least seed)
  let start := theory.canonicalStageSound seed (theory.start seed)
  let atRoot := rootMap (theory.index seed) seed theory.charts (theory.start seed) target (theory.least seed) full seedMap
  constructor
  · intro agrees
    apply DiagramMap.ext_components
    intro i d point
    let value := ((castMap aligned.symm).component i).apply point
    exact (congrArg (map.component i).apply (cast_back_value aligned.symm start point)).trans
      ((agrees i d value).trans (castSound_value aligned.symm (seedMap.prepared full) point))
  · intro agrees i d point
    let original := ((castMap aligned).component i).apply point
    have source : ((theory.canonicalSeed seed).map.component i).apply original = (start.map.component i).apply point :=
      castSound_value aligned start point
    have raw : (map.component i).apply (((theory.canonicalSeed seed).map.component i).apply original) =
        (seedMap.map.component i).apply original :=
      congrArg (fun candidate => (candidate.component i).apply original) agrees
    exact (congrArg (map.component i).apply source).symm.trans
      (raw.trans (cast_back_value aligned (seedMap.prepared full) point).symm)

include full in
/-- The canonical guarded model admits one row-preserving diagram map
    over the original seed. The underlying map is unique even when
    semantic rows have multiple witnesses. -/
theorem initial_over_seed (model : theory.withDefinedPremises.Models target) :
    ∃ map : DiagramMap (theory.canonicalChain seed).colimit Y,
      Nonempty (DemandInterpretation.Map (theory.canonicalRecords seed) target map) ∧
      composeMap (theory.canonicalSeed seed).map map = seedMap.map ∧
      ∀ candidate : DiagramMap (theory.canonicalChain seed).colimit Y,
        DemandInterpretation.Map (theory.canonicalRecords seed) target candidate →
        composeMap (theory.canonicalSeed seed).map candidate = seedMap.map → candidate = map := by
  obtain ⟨map, rows, agrees, unique⟩ := theory.canonical_guarded_relative_property seed target full seedMap model
  exact ⟨map, rows, (theory.original_seed_iff seed target full seedMap map).mp agrees,
    fun candidate sends onSeed => unique candidate sends
      ((theory.original_seed_iff seed target full seedMap candidate).mpr onSeed)⟩

end NatCubical.Glue.Sections.PrincipalMatching.ConstructorCharts.Theory

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.RawComputedDomains.CheckedSource

open LedgerIteration ConstructorCharts

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {sortNames : HeadResolution.Names J.Obj} {table : DeclarationCompiler.Table.{m}}
  {heads : FiniteDeclarations.Module sortNames table} {symbols : ComputedGuards.Symbols heads.signature}
  {source : Source (heads := heads)} (checked : CheckedSource (C := C) symbols source)

section Target

variable {Y : Diagram.{m,m,m} J}
  (records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (heads.signature.lower.profile C) Y)

/-- The target interprets the actual typed source. A tuple is the input
    of a constructor exactly when its declared dependent fibres hold.
    The two types of written laws are tested at the corresponding
    projection or face of every actual row. -/
structure SourceModel : Prop where
  functional : TargetEvaluation.Functional records
  domain : ∀ (op : heads.signature.lower.Operation) (inputs : (heads.signature.lower.head op).inputs.scope.Env Y),
    (checked.lower.domains.context op).Valid records inputs ↔
      ∃ row : records.Row op, ∀ slot, records.input row slot = inputs slot
  indices : ∀ {i d} (law : source.laws.raw.IndexLaw i d),
    let entry := checked.body.equations.indices law
    ∀ row : records.Row entry.operation.val,
      DemandTerm.Eval records (fun slot => records.input row slot) (entry.checked.code.lower C)
        ((entry.lower.lower C).observe (records.output row))
  endpoints : ∀ (cell : source.laws.raw.Cell) (side : Bool),
    let entry := checked.body.equations.cells cell
    ∀ row : records.Row entry.operation.val,
      DemandTerm.Eval records (fun slot => records.input row slot) ((entry.endpoints side).code.lower C)
        (Presheaf.restrict _ (records.output row) (entry.lower.face side))

namespace SourceModel

variable {checked records} (model : SourceModel checked records)

include model in
theorem full : FullTarget records (checked.lower.domains.templates C) where
  functional := model.functional
  eligible {op} env tests :=
    (model.domain op env).mp (((checked.lower.domains.context op).valid_iff_checks records model.functional env).mpr tests)
  reverse {op} row guard :=
    let env : (heads.signature.lower.head op).inputs.scope.Env Y := fun slot => records.input row slot
    let valid := (model.domain op env).mpr ⟨row, fun _ => rfl⟩
    ((checked.lower.domains.context op).valid_iff_checks records model.functional env).mp valid guard

include model in
theorem computations : checked.lower.RowsCompute records := by
  intro i d law
  cases law with
  | index law => exact model.indices law
  | endpoint cell side =>
    dsimp only
    intro row
    let id := (checked.body.equations.cells cell).lower
    exact (id.observe_endpoint C side (records.output row)).symm ▸ model.endpoints cell side row

theorem of_full_and_computations (full : FullTarget records (checked.lower.domains.templates C))
    (rows : checked.lower.RowsCompute records) : SourceModel checked records where
  functional := full.functional
  domain op inputs := checked.lower.domains.argument_fibres_iff_rows C records full op inputs
  indices law := rows (.index law)
  endpoints cell side row := by
    let id := (checked.body.equations.cells cell).lower
    let boundary := Signature.Presentation.Law.endpoint (written := checked.lower) cell side
    have evaluated := rows boundary row
    exact (id.observe_endpoint C side (records.output row)) ▸ evaluated

end SourceModel

/-- A model of the written rules is exactly a full model of the
    simultaneously compiled guarded theory. -/
theorem source_models_iff :
    SourceModel checked records ↔ FullTarget records (checked.lower.domains.templates C) ∧
      ((checked.lower.lower C).compile (checked.lower.domains.templates C)).withDefinedPremises.Models records := by
  constructor
  · intro sourceModel
    exact ⟨sourceModel.full, (checked.lower.rows_compute_iff_model records checked.typed sourceModel.full).mp
      sourceModel.computations⟩
  · rintro ⟨full, laws⟩
    exact SourceModel.of_full_and_computations full
      ((checked.lower.rows_compute_iff_model records checked.typed full).mpr laws)

end Target

section Initial

variable (base : Diagram.{m,m,m} J)

local notation "Seed" => Signature.Domains.seed C checked.lower.domains base
local notation "CompiledTheory" => MultiSortedBoundaries.canonicalTheory (Signature.Presentation.lower C checked.lower) Seed
local notation "Canonical" => CanonicalDisplayed.canonical CompiledTheory Seed

theorem canonical_is_source_model : SourceModel checked (checked.lower.model C base) :=
  (checked.source_models_iff _).mpr ⟨(CompiledTheory).canonical_full Seed, (CompiledTheory).canonical_guarded_model Seed⟩

/-- Strict relative initiality of the checked source over its original
    seed, at the level of row-preserving diagram maps. -/
theorem initial_source_model {Y : Diagram.{m,m,m} J}
    (records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (heads.signature.lower.profile C) Y)
    (model : SourceModel checked records) (seedMap : DiagramMap base Y) :
    ∃ map : DiagramMap Canonical Y,
      Nonempty (DemandInterpretation.Map (checked.lower.model C base) records map) ∧
      ScheduledTarget.composeMap ((CompiledTheory).canonicalSeed Seed).map map = seedMap ∧
      ∀ candidate : DiagramMap Canonical Y,
        DemandInterpretation.Map (checked.lower.model C base) records candidate →
        ScheduledTarget.composeMap ((CompiledTheory).canonicalSeed Seed).map candidate = seedMap → candidate = map :=
  let full := (checked.source_models_iff records).mp model
  (CompiledTheory).initial_over_seed Seed records full.1 (checked.lower.domains.liftSeed records seedMap) full.2

/-- The original law remains an exact computation at the image row,
    even after replacing every argument with a source expression. -/
theorem transport_written_law {Y : Diagram.{m,m,m} J}
    (records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (heads.signature.lower.profile C) Y)
    (map : DiagramMap Canonical Y)
    (rows : DemandInterpretation.Map (checked.lower.model C base) records map)
    {i d} (law : checked.lower.Law i d)
    (row : (checked.lower.model C base).Row (checked.lower.equation law).op)
    {scope : DemandScope.{m,m,m} J} (env : scope.Env Canonical)
    (entries : Signature.Code.Substitution heads.signature.lower
      (heads.signature.lower.head (checked.lower.equation law).op).inputs.scope scope)
    (evaluate : ∀ slot, DemandTerm.Eval (checked.lower.model C base) env ((entries slot).lower C)
      ((checked.lower.model C base).input row slot)) :
    let eq := checked.lower.equation law
    DemandTerm.Eval records (env.map map) ((eq.result.substitute entries).lower C)
      ((eq.lower C).observe (records.output (rows.row row))) := by
  let eq := checked.lower.equation law
  let displayed := (eq.lower C).observe ((checked.lower.model C base).output row)
  have initial := checked.lower.canonical_computation C base checked.typed law row
  have replaced := (Signature.Code.substitution_evaluates_iff (checked.lower.model C base)
    ((CompiledTheory).canonical_full Seed).functional entries eq.result evaluate displayed).mpr initial
  have actual : (eq.lower C).observe (records.output (rows.row row)) = (map.component i).apply displayed :=
    (congrArg (eq.lower C).observe (rows.output row)).trans
      ((eq.lower C).observe_map map ((checked.lower.model C base).output row))
  change DemandTerm.Eval records (env.map map) ((eq.result.substitute entries).lower C)
    ((eq.lower C).observe (records.output (rows.row row)))
  exact actual.symm ▸ replaced.map rows

theorem transport_written_endpoint {Y : Diagram.{m,m,m} J}
    (records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (heads.signature.lower.profile C) Y)
    (map : DiagramMap Canonical Y)
    (rows : DemandInterpretation.Map (checked.lower.model C base) records map)
    (name : source.laws.raw.Cell) (side : Bool)
    (row : (checked.lower.model C base).Row (checked.lower.cell name))
    {scope : DemandScope.{m,m,m} J} (env : scope.Env Canonical)
    (entries : Signature.Code.Substitution heads.signature.lower
      (heads.signature.lower.head (checked.lower.cell name)).inputs.scope scope)
    (evaluate : ∀ slot, DemandTerm.Eval (checked.lower.model C base) env ((entries slot).lower C)
      ((checked.lower.model C base).input row slot)) :
    let cell := checked.body.equations.cells name
    let code := (cell.endpoints side).code
    RawBoundary.Reads (heads.positions cell.operation.val).names ((source.laws.raw.boundary name).endpoint side cell.operation) code ∧
      DemandTerm.Eval records (env.map map) ((code.substitute entries).lower C)
        (Presheaf.restrict _ (records.output (rows.row row)) (cell.lower.face side)) := by
  refine ⟨((checked.body.equations.cells name).endpoints side).source, ?_⟩
  let id := (checked.body.equations.cells name).lower
  let law := Signature.Presentation.Law.endpoint (written := checked.lower) name side
  have moved := checked.transport_written_law base records map rows law row env entries evaluate
  exact (id.observe_endpoint C side (records.output (rows.row row))) ▸ moved

end Initial

section SeedChange

open ScheduledTarget

variable (base : Diagram.{m,m,m} J)

noncomputable abbrev CanonicalAt : Diagram.{m,m,m} J :=
  let seed := checked.lower.domains.seed C base
  let theory := (checked.lower.lower C).canonicalTheory seed
  CanonicalDisplayed.canonical theory seed

noncomputable def seedInclusion : DiagramMap base (checked.CanonicalAt base) :=
  let seed := checked.lower.domains.seed C base
  (((checked.lower.lower C).canonicalTheory seed).canonicalSeed seed).map

variable {base} {next : Diagram.{m,m,m} J} (change : DiagramMap base next)

/-- An induced canonical map and the strict interpretation of its
    actual constructor rows, over the specified seed change. -/
structure SeedExtension where
  map : DiagramMap (checked.CanonicalAt base) (checked.CanonicalAt next)
  rows : DemandInterpretation.Map (checked.lower.model C base) (checked.lower.model C next) map
  onSeed : composeMap (checked.seedInclusion base) map = composeMap change (checked.seedInclusion next)

private theorem seedExtension_exists :
    ∃ map : DiagramMap (checked.CanonicalAt base) (checked.CanonicalAt next),
      Nonempty (DemandInterpretation.Map (checked.lower.model C base) (checked.lower.model C next) map) ∧
      composeMap (checked.seedInclusion base) map = composeMap change (checked.seedInclusion next) ∧
      ∀ candidate : DiagramMap (checked.CanonicalAt base) (checked.CanonicalAt next),
        DemandInterpretation.Map (checked.lower.model C base) (checked.lower.model C next) candidate →
        composeMap (checked.seedInclusion base) candidate = composeMap change (checked.seedInclusion next) → candidate = map :=
  checked.initial_source_model base (checked.lower.model C next) (checked.canonical_is_source_model next)
    (composeMap change (checked.seedInclusion next))

noncomputable def extendSeed : SeedExtension checked change :=
  let existsMap := checked.seedExtension_exists change
  ⟨Classical.choose existsMap, Classical.choice (Classical.choose_spec existsMap).1, (Classical.choose_spec existsMap).2.1⟩

theorem extendSeed_unique (candidate : SeedExtension checked change) : candidate.map = (checked.extendSeed change).map :=
  (Classical.choose_spec (checked.seedExtension_exists change)).2.2 candidate.map candidate.rows candidate.onSeed

/-- The induced canonical maps preserve the identity on the nose. -/
theorem extendSeed_identity (Y : Diagram.{m,m,m} J) :
    (checked.extendSeed (DefinitionalInterpretation.identityDiagram Y)).map =
      DefinitionalInterpretation.identityDiagram (checked.CanonicalAt Y) := by
  let candidate : SeedExtension checked (DefinitionalInterpretation.identityDiagram Y) :=
    ⟨DefinitionalInterpretation.identityDiagram _, ⟨fun row => row, fun _ _ => rfl, fun _ => rfl⟩, rfl⟩
  exact (checked.extendSeed_unique _ candidate).symm

/-- Strict composition of the canonical maps induced by arbitrary
    seed substitutions follows from initiality at the original seed. -/
theorem extendSeed_comp {last : Diagram.{m,m,m} J} (further : DiagramMap next last) :
    (checked.extendSeed (composeMap change further)).map =
      composeMap (checked.extendSeed change).map (checked.extendSeed further).map := by
  let first := checked.extendSeed change
  let second := checked.extendSeed further
  let candidate : SeedExtension checked (composeMap change further) :=
    ⟨composeMap first.map second.map, composeRows first.rows second.rows, by
      calc composeMap (checked.seedInclusion base) (composeMap first.map second.map)
          = composeMap (composeMap (checked.seedInclusion base) first.map) second.map := rfl
        _ = composeMap (composeMap change (checked.seedInclusion next)) second.map := congrArg (composeMap · second.map) first.onSeed
        _ = composeMap change (composeMap (checked.seedInclusion next) second.map) := rfl
        _ = composeMap change (composeMap further (checked.seedInclusion last)) := congrArg (composeMap change) second.onSeed
        _ = composeMap (composeMap change further) (checked.seedInclusion last) := rfl⟩
  exact (checked.extendSeed_unique (composeMap change further) candidate).symm

end SeedChange

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.RawComputedDomains.CheckedSource
