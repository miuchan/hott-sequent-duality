import CubicalSignatureAdaptiveCoverModels
import CubicalSignatureSplitModelFibrations

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.AdaptiveCoverRelativeElimination

open Signature LedgerIteration ConstructorCharts ScheduledTarget PresentationEquivalence
open DeclarativeRaw.Named (Names)
open RawPrefixRecovery.Models (Rows Full)
open BoundSides (CubeSub)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} {header : Table.Checked sorts table} {body : Body (J := J) table}
  {I : Type m} {parts : I → Prefix (C := C) header body} (covers : Cover header body parts)
  {X : Diagram.{m,m,m} J} (seed : MatchingRows (parts := parts) X)

set_option hygiene false in
local notation "Base" => free (sortEq := sortEq) covers seed
set_option hygiene false in
local notation "Records" => freeRows (sortEq := sortEq) covers seed
set_option hygiene false in
local notation "UnitMap" => unit (sortEq := sortEq) covers seed
set_option hygiene false in
local notation "Part(" i ")" => ((parts i).stage sortEq).written
set_option hygiene false in
local notation "At(" i ")" => restrictRows (parts := parts) i (Records)
set_option hygiene false in
local notation "Whole" => (stage (sortEq := sortEq) covers).written

private def identityDiagram (model : Diagram.{m,m,m} J) : DiagramMap model model where
  component i := Map.identityMap (model.carrier i)
  commutes _ _ := rfl

/-- A displayed model of the actual accepted prefix cover. The total
rows are specified independently on the pieces, with exact overlapping
row data, and each local projection preserves the actual rows. -/
structure Displayed where
  carrier : Diagram.{m,m,m} J
  rows : MatchingRows (parts := parts) carrier
  full : ∀ level, Full (Part(level)) (rows.atPiece level)
  projection : DiagramMap carrier (Base)
  projectionRows : ∀ level, DemandInterpretation.Map (rows.atPiece level) (At(level)) projection
  originalLift : DiagramMap X carrier
  originalLiftRows : ∀ level, DemandInterpretation.Map (seed.atPiece level) (rows.atPiece level) originalLift
  overOriginal : composeMap originalLift projection = UnitMap

namespace Displayed

variable {covers seed} (display : Displayed covers (sortEq := sortEq) seed)

private theorem universal :
    ∃ comparison : DiagramMap (Base) display.carrier,
      (∀ level, Nonempty (DemandInterpretation.Map (At(level)) (display.rows.atPiece level) comparison)) ∧
      composeMap UnitMap comparison = display.originalLift ∧
      ∀ other, (∀ level, Nonempty (DemandInterpretation.Map (At(level)) (display.rows.atPiece level) other)) →
        composeMap UnitMap other = display.originalLift → other = comparison :=
  initial_over_cover covers seed display.rows display.full display.originalLift (fun level => ⟨display.originalLiftRows level⟩)

noncomputable def sectionMap : DiagramMap (Base) display.carrier :=
  Classical.choose display.universal

noncomputable def sectionAt (level : I) :
    DemandInterpretation.Map (At(level)) (display.rows.atPiece level) display.sectionMap :=
  Classical.choice ((Classical.choose_spec display.universal).1 level)

theorem section_seed : composeMap UnitMap display.sectionMap = display.originalLift :=
  (Classical.choose_spec display.universal).2.1

/-- Local row preservation and agreement on the old assignment
characterize the glued section. All levels may be needed. -/
theorem section_unique (other : DiagramMap (Base) display.carrier)
    (localRows : ∀ level, Nonempty (DemandInterpretation.Map (At(level)) (display.rows.atPiece level) other))
    (original : composeMap UnitMap other = display.originalLift) :
    other = display.sectionMap :=
  (Classical.choose_spec display.universal).2.2 other localRows original

private theorem base_full (level : I) : Full (Part(level)) (At(level)) :=
  (full_iff covers (Records)).mp (free_full covers seed) level

theorem section_projects :
    composeMap display.sectionMap display.projection = identityDiagram (Base) := by
  let baseRows := MatchingRows.restrict (parts := parts) (Records)
  have old := RelativeModel.unitRows (Whole) (seed.glue covers)
  have seedAt (level : I) : Nonempty (DemandInterpretation.Map (seed.atPiece level) (baseRows.atPiece level) UnitMap) :=
    ⟨(seed.restrict_glue covers level) ▸ restrictMap (parts := parts) level old⟩
  obtain ⟨_, _, _, unique⟩ := initial_over_cover covers seed baseRows (base_full (covers := covers) (seed := seed)) UnitMap seedAt
  have composite := unique (composeMap display.sectionMap display.projection)
    (fun level => ⟨composeRows (display.sectionAt level) (display.projectionRows level)⟩)
    ((congrArg (fun map => composeMap map display.projection) display.section_seed).trans display.overOriginal)
  have identity := unique (identityDiagram (Base))
    (fun _ => ⟨⟨fun row => row,fun _ _ => rfl,fun _ => rfl⟩⟩) rfl
  exact composite.trans identity.symm

private theorem section_projects_cube {i d} (point : ((Base).carrier i).At d) :
    (display.projection.component i).apply ((display.sectionMap.component i).apply point) = point :=
  congrArg (fun map => (map.component i).apply point) display.section_projects

/-- This section takes values in literal fibres of the given cubical
projection and commutes with signed restrictions and structural maps. -/
noncomputable def eliminate : SplitSection (SplitMotive.ofMap display.projection) where
  value point := ⟨(display.sectionMap.component _).apply point,display.section_projects_cube point⟩
  restriction point sub := by
    apply heq_of_eq
    apply Subtype.ext
    exact (display.sectionMap.component _).natural point sub
  projection arrow point := by
    apply heq_of_eq
    apply Subtype.ext
    exact display.sectionMap.commutes arrow point

theorem eliminate_unpacks :
    composeMap display.eliminate.graph (SplitMotive.unpack display.projection) = display.sectionMap :=
  DiagramMap.ext_components fun _ _ _ => rfl

theorem eliminate_graph :
    display.eliminate.graph = composeMap display.sectionMap (SplitMotive.pack display.projection) := by
  apply DiagramMap.ext_components
  intro i d point
  exact SplitMotive.unpack_injective display.projection rfl

theorem eliminate_original {i d} (point : (X.carrier i).At d) :
    (display.eliminate.value ((UnitMap).component i |>.apply point)).val =
      (display.originalLift.component i).apply point :=
  congrArg (fun map => (map.component i).apply point) display.section_seed

theorem eliminate_natural {next : Displayed covers (sortEq := sortEq) seed}
    (map : DiagramMap display.carrier next.carrier)
    (preserves : ∀ level, DemandInterpretation.Map (display.rows.atPiece level) (next.rows.atPiece level) map)
    (original : composeMap display.originalLift map = next.originalLift) :
    composeMap display.sectionMap map = next.sectionMap :=
  next.section_unique _ (fun level => ⟨composeRows (display.sectionAt level) (preserves level)⟩)
    ((congrArg (fun factor => composeMap factor map) display.section_seed).trans original)

/-- The genuine local methods have precisely the fibres of each
original projected row, no compatibility across unrelated operations
is required to read them. -/
noncomputable def localMethods (level : I) : DisplayedMethods (SplitMotive.ofMap display.projection) (At(level)) :=
  DisplayedMethods.OfMap.methods (display.projectionRows level) (base_full (covers := covers) (seed := seed) level).1.functional

theorem localMethod_full (level : I) :
    FullTarget (display.localMethods level).totalRows ((Part(level)).domains.templates C) :=
  DisplayedMethods.OfMap.full (display.projectionRows level) (base_full (covers := covers) (seed := seed) level).1.functional (display.full level).1

theorem localMethod_domains (level : I) : (Part(level)).domains.MethodDomains (display.localMethods level) :=
  (Part(level)).domains.method_domains_of_full (display.localMethods level)
    (DisplayedMethods.OfMap.admission_extensional (display.projectionRows level) (base_full (covers := covers) (seed := seed) level).1.functional)
    (display.localMethod_full level)

noncomputable def eliminateRows (level : I) :
    DemandInterpretation.Map (At(level)) (display.localMethods level).totalRows display.eliminate.graph :=
  display.eliminate_graph.symm ▸ composeRows (display.sectionAt level)
    (DisplayedMethods.OfMap.packRows (display.projectionRows level) (base_full (covers := covers) (seed := seed) level).1.functional (display.full level).1.functional)

theorem eliminate_computes (level : I) : (display.localMethods level).Computes display.eliminate :=
  ((Part(level)).domains.section_computes_iff (display.localMethods level)
    (display.localMethod_domains level) (display.localMethod_full level) display.eliminate).mpr ⟨display.eliminateRows level⟩

/-- A competing dependent section is forced by the local method
computations and its value on the actual original assignment. -/
theorem eliminate_unique (other : SplitSection (SplitMotive.ofMap display.projection))
    (computes : ∀ level, (display.localMethods level).Computes other)
    (seedAgreement : composeMap UnitMap (composeMap other.graph (SplitMotive.unpack display.projection)) =
      display.originalLift) :
    other = display.eliminate := by
  let unpack := SplitMotive.unpack display.projection
  have same := display.section_unique (composeMap other.graph unpack)
    (fun level => ⟨composeRows ((display.localMethods level).graphRows (computes level))
      (DisplayedMethods.OfMap.unpackRows (display.projectionRows level)
        (base_full (covers := covers) (seed := seed) level).1.functional)⟩) seedAgreement
  apply SplitSection.graph_injective
  apply DiagramMap.ext_components
  intro i d point
  apply SplitMotive.unpack_injective display.projection
  exact congrArg (fun map => (map.component i).apply point) same

theorem eliminate_local_test (level : I) {scope : DemandScope.{m,m,m} J} (env : scope.Env (Base))
    (test : DemandTest ((localSignature (parts := parts) level).profile C) scope) :
    test.Holds (At(level)) env ↔
      test.Holds (display.localMethods level).totalRows (env.map display.eliminate.graph) := by
  constructor
  · exact DemandTest.holds_map (display.eliminateRows level)
  · exact DemandTest.holds_map (display.localMethods level).projectRows


private theorem law_from_rows {sig : Signature J} (written : Signature.Presentation sig)
    {first next : Diagram.{m,m,m} J} {source : Rows (C := C) sig first} {target : Rows (C := C) sig next}
    {map : DiagramMap first next} (strict : DemandInterpretation.Map source target map)
    (full : Full written source) {i d} (law : written.Law i d)
    (row : source.Row (written.equation law).op)
    {scope : DemandScope.{m,m,m} J} (env : scope.Env first)
    (entries : Code.Substitution sig (sig.head (written.equation law).op).inputs.scope scope)
    (argumentsEvaluate : ∀ slot, DemandTerm.Eval source env ((entries slot).lower C) (source.input row slot)) :
    let eq := written.equation law
    DemandTerm.Eval target (env.map map) ((eq.result.substitute entries).lower C)
      ((eq.lower C).observe (target.output (strict.row row))) := by
  let eq := written.equation law
  let observed := (eq.lower C).observe (source.output row)
  have replaced := (Code.substitution_evaluates_iff source full.1.functional entries eq.result
    argumentsEvaluate observed).mpr (full.2 law row)
  have moved := replaced.map strict
  have same : (eq.lower C).observe (target.output (strict.row row)) = (map.component i).apply observed :=
    (congrArg (eq.lower C).observe (strict.output row)).trans ((eq.lower C).observe_map map (source.output row))
  change DemandTerm.Eval target (env.map map) ((eq.result.substitute entries).lower C)
    ((eq.lower C).observe (target.output (strict.row row)))
  exact same.symm ▸ moved

/-- At a covered operation the actual indexed or higher endpoint
equation computes in the same local fibre after simultaneous typed
replacement of the entire tuple. -/
theorem eliminate_local_law (level : I) {i d} (law : (Part(level)).Law i d)
    (row : (At(level)).Row ((Part(level)).equation law).op)
    {scope : DemandScope.{m,m,m} J} (env : scope.Env (Base))
    (entries : Code.Substitution (localSignature (parts := parts) level)
      ((localSignature (parts := parts) level).head ((Part(level)).equation law).op).inputs.scope scope)
    (argumentsEvaluate : ∀ slot, DemandTerm.Eval (At(level)) env ((entries slot).lower C) ((At(level)).input row slot)) :
    let eq := (Part(level)).equation law
    let methods := display.localMethods level
    let graphRows := methods.graphRows (display.eliminate_computes level)
    DemandTerm.Eval methods.totalRows (env.map display.eliminate.graph)
      ((eq.result.substitute entries).lower C) ((eq.lower C).observe (methods.totalRows.output (graphRows.row row))) := by

  exact law_from_rows (Part(level)) ((display.localMethods level).graphRows (display.eliminate_computes level))
    (base_full (covers := covers) (seed := seed) (sortEq := sortEq) level) law row env entries argumentsEvaluate

/-- The coherent local total tables form a full model of the exact
accepted limit presentation, including every global law. -/
theorem glued_full : Full (Whole) (display.rows.glue covers) :=
  display.rows.glue_full covers display.full

noncomputable def gluedProjection :

    DemandInterpretation.Map (display.rows.glue covers) (Records) display.projection := by
  apply Classical.choice
  apply (strict_iff covers).mpr
  intro level
  simp only [LocalMap, display.rows.restrict_glue covers level]
  exact ⟨display.projectionRows level⟩

noncomputable def gluedSection :

    DemandInterpretation.Map (Records) (display.rows.glue covers) display.sectionMap := by
  apply Classical.choice
  apply (strict_iff covers).mpr
  intro level
  simp only [LocalMap, display.rows.restrict_glue covers level]
  exact ⟨display.sectionAt level⟩

/-- The split motive from each piece also has full displayed methods
for the compiled union, on the literal glued total row table. -/
noncomputable def limitMethods : DisplayedMethods (SplitMotive.ofMap display.projection) (Records) :=
  DisplayedMethods.OfMap.methods display.gluedProjection (free_full covers seed).1.functional

theorem limitMethod_full : Full (Whole) display.limitMethods.totalRows :=
  ⟨DisplayedMethods.OfMap.full display.gluedProjection (free_full covers seed).1.functional display.glued_full.1,
    (Whole).rows_compute_in_fibres display.gluedProjection (free_full covers seed).1.functional
      display.glued_full.1.functional display.glued_full.2⟩

noncomputable def limitEliminateRows :
    DemandInterpretation.Map (Records) display.limitMethods.totalRows display.eliminate.graph :=
  display.eliminate_graph.symm ▸ composeRows display.gluedSection
    (DisplayedMethods.OfMap.packRows display.gluedProjection (free_full covers seed).1.functional display.glued_full.1.functional)

theorem limit_eliminate_computes : display.limitMethods.Computes display.eliminate := by
  have domain : (Whole).domains.MethodDomains display.limitMethods :=
    (Whole).domains.method_domains_of_full display.limitMethods
      (DisplayedMethods.OfMap.admission_extensional display.gluedProjection (free_full covers seed).1.functional)
      display.limitMethod_full.1

  intro op row
  exact ((Whole).domains.section_computes_iff display.limitMethods domain display.limitMethod_full.1
    display.eliminate).mpr ⟨display.limitEliminateRows⟩ row


/-- In the full accepted limit syntax every global indexed equation and
both signed faces of every higher constructor compute after typed
simultaneous substitution. This uses the same glued section as the
local computation theorem. -/
theorem eliminate_limit_law {i d} (law : (Whole).Law i d)
    (row : (Records).Row ((Whole).equation law).op)
    {scope : DemandScope.{m,m,m} J} (env : scope.Env (Base))
    (entries : Code.Substitution header.signature (header.signature.head ((Whole).equation law).op).inputs.scope scope)
    (argumentsEvaluate : ∀ slot, DemandTerm.Eval (Records) env ((entries slot).lower C) ((Records).input row slot)) :
    let eq := (Whole).equation law
    let methods := display.limitMethods
    let graphRows := methods.graphRows display.limit_eliminate_computes
    DemandTerm.Eval methods.totalRows (env.map display.eliminate.graph)
      ((eq.result.substitute entries).lower C) ((eq.lower C).observe (methods.totalRows.output (graphRows.row row))) := by
  exact law_from_rows (Whole) (display.limitMethods.graphRows display.limit_eliminate_computes)
    (free_full covers seed) law row env entries argumentsEvaluate


/-- Domain admission computed locally agrees with the limit method
at the same actual operation and dependent input tuple. -/
theorem local_limit_admission (level : I) {op : (localSignature (parts := parts) level).Operation}
    (row : (At(level)).Row op)
    (arguments : ∀ slot, (SplitMotive.ofMap display.projection).family
      (((localSignature (parts := parts) level).profile C).inputSort op slot) |>.fibre ((At(level)).input row slot)) :
    (display.localMethods level).admissible row arguments ↔
      display.limitMethods.admissible (op := OperationReindex.operation header.signature (included (parts := parts) level) op) row arguments := by
  let slotFits (source : Rows (C := C) (localSignature (parts := parts) level) display.carrier) : Prop :=
    ∃ candidate : source.Row op, ∀ slot, source.input candidate slot = (arguments slot).val
  change slotFits (display.rows.atPiece level) ↔ slotFits (restrictRows (parts := parts) level (display.rows.glue covers))
  exact iff_of_eq (congrArg slotFits (display.rows.restrict_glue covers level).symm)

/-- At admissible inputs the local and limit split methods have the
same actual fibre value, even if their row choice differs. -/
theorem local_limit_fibre_value (level : I) {op : (localSignature (parts := parts) level).Operation}
    (row : (At(level)).Row op)
    (arguments : ∀ slot, (SplitMotive.ofMap display.projection).family
      (((localSignature (parts := parts) level).profile C).inputSort op slot) |>.fibre ((At(level)).input row slot))
    (localAdmitted : (display.localMethods level).admissible row arguments)
    (limitAdmitted : display.limitMethods.admissible
      (op := OperationReindex.operation header.signature (included (parts := parts) level) op) row arguments) :
    (display.localMethods level).method row arguments localAdmitted =
      display.limitMethods.method (op := OperationReindex.operation header.signature (included (parts := parts) level) op)
        row arguments limitAdmitted := by
  let localMethods := display.localMethods level
  let globalMethods := display.limitMethods
  let localUnpack := DisplayedMethods.OfMap.unpackRows (display.projectionRows level)
    (base_full (covers := covers) (seed := seed) (sortEq := sortEq) level).1.functional
  let globalUnpack := DisplayedMethods.OfMap.unpackRows display.gluedProjection (free_full covers seed).1.functional
  let localRow : localMethods.totalRows.Row op := ⟨row,arguments,localAdmitted⟩
  let globalOp := OperationReindex.operation header.signature (included (parts := parts) level) op
  let globalRow : globalMethods.totalRows.Row globalOp := ⟨row,arguments,limitAdmitted⟩
  let localTable := display.rows.atPiece level
  let globalTable := restrictRows (parts := parts) level (display.rows.glue covers)
  let first : localTable.Row op := localUnpack.row localRow
  let next : globalTable.Row op := globalUnpack.row globalRow
  have compare {a b : Rows (C := C) (localSignature (parts := parts) level) display.carrier}
      (aligned : a = b) (functional : TargetEvaluation.Functional a) (r : a.Row op) (s : b.Row op)
      (inputs : ∀ slot, a.input r slot = b.input s slot) : a.output r = b.output s := by
    cases aligned
    exact functional r s inputs
  apply Subtype.ext
  exact (localUnpack.output localRow).symm.trans
    ((compare (display.rows.restrict_glue covers level).symm (display.full level).1.functional first next
      (fun slot => (localUnpack.input localRow slot).trans (globalUnpack.input globalRow slot).symm)).trans
      (globalUnpack.output globalRow))


end Displayed

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.AdaptiveCoverRelativeElimination
