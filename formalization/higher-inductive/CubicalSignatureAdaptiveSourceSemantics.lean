import CubicalSignatureRelativeRowAdjunction

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction.AdaptiveSequential.Compiled

open Signature LedgerIteration ConstructorCharts ScheduledTarget PresentationEquivalence
open DeclarativeRaw.Named (Names)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} {body : Body (J := J) table}
  (accepted : Compiled C sorts sortEq body) {X Y Z : Diagram.{m,m,m} J}

abbrev certified := AdaptiveGuards.Scoped.certify accepted.scope.directShape accepted.guards
abbrev written := accepted.certified.lower
abbrev Rows (X : Diagram.{m,m,m} J) :=
  DemandInterpretation.{m,m,m,m,m,m,m,m,m} (accepted.headers.signature.profile C) X

theorem original_domains (op : accepted.headers.signature.Operation) :
    DeclarativeRaw.Telescope.Reads (accepted.scope.direct.arguments op)
      (accepted.written.domains.context op) :=
  accepted.certified.reads op

/-- Models of the actual adaptive output use exactly its checked
argument fibres and compute every licensed source observation. -/
def Models (records : accepted.Rows Y) : Prop :=
  FullTarget records (accepted.written.domains.templates C) ∧ accepted.written.RowsCompute records

theorem argument_fibres (records : accepted.Rows Y) (model : accepted.Models records)
    (op : accepted.headers.signature.Operation) (inputs : (accepted.headers.signature.head op).inputs.scope.Env Y) :
    (accepted.written.domains.context op).Valid records inputs ↔
      ∃ row : records.Row op, ∀ slot, records.input row slot = inputs slot :=
  accepted.written.domains.argument_fibres_iff_rows C records model.1 op inputs

theorem original_law (records : accepted.Rows Y) (model : accepted.Models records)
    {i d} (law : accepted.written.Law i d)
    (row : records.Row (accepted.written.equation law).op) :
    let equation := accepted.written.equation law
    DeclarativeRaw.Expr.Reads (accepted.certified.original law) equation.result ∧
      DemandTerm.Eval records (fun slot => records.input row slot) (equation.result.lower C)
        ((equation.lower C).observe (records.output row)) :=
  ⟨accepted.certified.reads_original law, model.2 law row⟩

/-- The signed restriction of an actual cell row computes the term
resolved by the named source checker at that same signed endpoint. -/
theorem original_endpoint (records : accepted.Rows Y) (model : accepted.Models records)
    (cell : accepted.scope.direct.Cell) (side : Bool)
    (row : records.Row (accepted.written.cell cell)) :
    let path := accepted.written.identity cell
    DeclarativeRaw.Expr.Reads ((accepted.scope.cells cell).ends side).direct (path.endpoint side) ∧
      DemandTerm.Eval records (fun slot => records.input row slot) ((path.endpoint side).lower C)
        ((Y.carrier (accepted.headers.signature.head (accepted.written.cell cell)).sort).restrict
          (records.output row) (path.face side)) := by
  let law := Signature.Presentation.Law.endpoint (written := accepted.written) cell side
  let path := accepted.written.identity cell
  have evaluated := model.2 law row
  exact ⟨(accepted.certified.face cell side).reads, path.observe_endpoint (C := C) side _ ▸ evaluated⟩

/-- Substituting a typed tuple into an original law and mapping the
row give the computation at that actual target row. -/
theorem map_substituted_law (records : accepted.Rows Y) (model : accepted.Models records)
    {target : accepted.Rows Z} {map : DiagramMap Y Z} (maps : DemandInterpretation.Map records target map)
    {i d} (law : accepted.written.Law i d)
    (row : records.Row (accepted.written.equation law).op)
    {scope : DemandScope.{m,m,m} J} (environment : scope.Env Y)
    (entries : Code.Substitution accepted.headers.signature
      (accepted.headers.signature.head (accepted.written.equation law).op).inputs.scope scope)
    (reads : ∀ slot, DemandTerm.Eval records environment ((entries slot).lower C) (records.input row slot)) :
    let equation := accepted.written.equation law
    DemandTerm.Eval target (environment.map map) ((equation.result.substitute entries).lower C)
      ((equation.lower C).observe (target.output (maps.row row))) := by
  let equation := accepted.written.equation law
  let observed := (equation.lower C).observe (records.output row)
  have replaced := (Code.substitution_evaluates_iff records model.1.functional
    entries equation.result reads observed).mpr (model.2 law row)
  have observation :
      (equation.lower C).observe (target.output (maps.row row)) = (map.component i).apply observed :=
    (congrArg (equation.lower C).observe (maps.output row)).trans
      ((equation.lower C).observe_map map (records.output row))
  change DemandTerm.Eval target (environment.map map) ((equation.result.substitute entries).lower C)
    ((equation.lower C).observe (target.output (maps.row row)))
  exact observation.symm ▸ replaced.map maps

variable (seed : accepted.Rows X)

noncomputable abbrev Free := RelativeModel.Free accepted.written seed
private noncomputable abbrev generated := RelativeModel.rows accepted.written seed

/-- The canonical separated free model retains each realized input
tuple and its output. Its seed keeps its original carrier and row map. -/
noncomputable def freeRows : accepted.Rows (accepted.Free seed) :=
  RowImage.image (accepted.generated seed)

theorem free_separated : RowImage.Separated (accepted.freeRows seed) :=
  RowImage.image_separated (accepted.generated seed)

theorem free_full : FullTarget (accepted.freeRows seed) (accepted.written.domains.templates C) :=
  RowImage.full (accepted.generated seed) (RelativeModel.full accepted.written seed)

theorem free_laws : accepted.written.RowsCompute (accepted.freeRows seed) :=
  RowImage.laws accepted.written (RelativeModel.full accepted.written seed).functional
    (RelativeModel.computes accepted.written seed accepted.certified.typed)

theorem free_is_source_model : accepted.Models (accepted.freeRows seed) :=
  ⟨accepted.free_full seed, accepted.free_laws seed⟩

noncomputable def unit : DiagramMap X (accepted.Free seed) :=
  RelativeModel.unit accepted.written seed

noncomputable def unitRows : DemandInterpretation.Map seed (accepted.freeRows seed) (accepted.unit seed) :=
  composeRows (RelativeModel.unitRows accepted.written seed)
    (RowImage.project (accepted.generated seed) (RelativeModel.full accepted.written seed).functional).2

theorem free_original_law {i d} (law : accepted.written.Law i d)
    (row : (accepted.freeRows seed).Row (accepted.written.equation law).op) :
    let equation := accepted.written.equation law
    DeclarativeRaw.Expr.Reads (accepted.certified.original law) equation.result ∧
      DemandTerm.Eval (accepted.freeRows seed) (fun slot => (accepted.freeRows seed).input row slot)
        (equation.result.lower C) ((equation.lower C).observe ((accepted.freeRows seed).output row)) :=
  accepted.original_law _ (accepted.free_is_source_model seed) law row

/-- For separated targets the unique extension is an actual strict
map, including its function on all row witnesses. -/
theorem free_strict_initial (target : accepted.Rows Y) (model : accepted.Models target)
    (separated : RowImage.Separated target) (base : RowImage.Strict seed target) :
    let unit : RowImage.Strict seed (accepted.freeRows seed) := ⟨accepted.unit seed, accepted.unitRows seed⟩
    ∃ extension : RowImage.Strict (accepted.freeRows seed) target,
      unit.thenMap extension = base ∧
        ∀ other : RowImage.Strict (accepted.freeRows seed) target, unit.thenMap other = base → other = extension := by
  obtain ⟨map, ⟨rows⟩, factors, unique⟩ := RelativeModel.initial accepted.written seed accepted.certified.typed
    target model.1 model.2 base.1 base.2
  let extension : RowImage.Strict (accepted.freeRows seed) target := RowImage.descend (accepted.generated seed) ⟨map, rows⟩
  refine ⟨extension, RowImage.Strict.ext separated factors, ?_⟩
  intro other agrees
  apply RowImage.Strict.ext separated
  exact unique other.1
    (composeRows (RowImage.project (accepted.generated seed) (RelativeModel.full accepted.written seed).functional).2 other.2)
    (congrArg Sigma.fst agrees)

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction.AdaptiveSequential.Compiled

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction.AdaptiveSequential.Chain

open LedgerIteration ConstructorCharts ScheduledTarget
open DeclarativeRaw.Named (Names)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {original terminal : Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq}
  (chain : Chain original terminal) {X Y : Diagram.{m,m,m} J}

theorem reduct_separated (target : terminal.Rows Y) (separated : RowImage.Separated target) :
    RowImage.Separated (chain.reduct target) := by
  induction chain with
  | nil => exact separated
  | snoc previous step ih =>
    apply ih
    exact fun one next same => separated one next same

variable (seed : original.Rows X)

/-- The free model of the terminal source uses the original
assigned rows; later rows arise only from its checked laws. -/
noncomputable abbrev freeStrictRows :
    terminal.Rows (terminal.compiled.Free (chain.seedRows seed)) :=
  terminal.compiled.freeRows (chain.seedRows seed)

noncomputable def restrictStrict {first : terminal.Rows X} {next : terminal.Rows Y}
    (maps : RowImage.Strict first next) : RowImage.Strict (chain.reduct first) (chain.reduct next) :=
  ⟨maps.1, chain.restrictMap maps.2⟩

noncomputable def strictSeed : RowImage.Strict seed (chain.reduct (chain.freeStrictRows seed)) :=
  ⟨terminal.compiled.unit (chain.seedRows seed),
    Eq.mp (congrArg (fun rows => DemandInterpretation.Map rows (chain.reduct (chain.freeStrictRows seed))
      (terminal.compiled.unit (chain.seedRows seed))) (chain.reduct_seedRows seed))
      (chain.restrictMap (terminal.compiled.unitRows (chain.seedRows seed)))⟩

/-- Extending an original seed map yields a unique strict map from
the checked chain's free model into every separated full target. -/
theorem free_strict_initial (target : terminal.Rows Y) (model : terminal.Full target)
    (separated : RowImage.Separated target) (base : RowImage.Strict seed (chain.reduct target)) :
    ∃ extension : RowImage.Strict (chain.freeStrictRows seed) target,
      (chain.strictSeed seed).thenMap (chain.restrictStrict extension) = base ∧
      ∀ other : RowImage.Strict (chain.freeStrictRows seed) target,
        (chain.strictSeed seed).thenMap (chain.restrictStrict other) = base → other = extension := by
  let sparseBase : RowImage.Strict (chain.seedRows seed) target := ⟨base.1, chain.extendSeedMap base.2⟩
  obtain ⟨extension, factors, unique⟩ :=
    terminal.compiled.free_strict_initial (chain.seedRows seed) target model separated sparseBase
  have factorMap : composeMap (terminal.compiled.unit (chain.seedRows seed)) extension.1 = base.1 :=
    congrArg Sigma.fst factors
  refine ⟨extension, RowImage.Strict.ext (chain.reduct_separated target separated) factorMap, ?_⟩
  intro other agrees
  have agreesMap : composeMap (terminal.compiled.unit (chain.seedRows seed)) other.1 = base.1 :=
    congrArg Sigma.fst agrees
  exact unique other (RowImage.Strict.ext separated agreesMap)

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction.AdaptiveSequential.Chain
