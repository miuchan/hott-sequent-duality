import CubicalSignatureChosenAdmittedPaths

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalInitiality

open BoundSides (CubeSub)
open Signature LedgerIteration ConstructorCharts ScheduledTarget
open RawPrefixRecovery.Models (Rows Full)
open OperationalPathModels (Program Derives OutputComplete records)
open RecursivePathModels (Claim)
open RankedOperationalTotality (CallsEarlier)
open RoofNerves (RowSeparated)

universe m

section Recipes

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {sig : Signature J} (written : Presentation sig) (program : Program sig C)

set_option hygiene false in
local notation "P" => sig.profile C
set_option hygiene false in
local notation "Tests" => written.domains.templates C

variable {X Y : Diagram.{m,m,m} J} (target : Rows (C := C) sig Y)

/-- The actual model interprets a program when the written body
    evaluates to the recorded output on each of its original rows. -/
def Agrees : Prop :=
  ∀ {op : sig.Operation} (row : target.Row op),
    DemandTerm.Eval target (fun slot => target.input row slot) (program.body op) (target.output row)

private def Reads : Claim sig C Y → Prop
  | .admitted op input => ∀ guard, ((Tests).test op guard).Holds target input
  | .evaluation input term value => DemandTerm.Eval target input term value
  | .guard input guard => guard.Holds target input

variable (full : FullTarget target (Tests)) (laws : Agrees program target)

include full laws

/-- Every completed operational derivation holds in every full
    model that realizes the body equations. A recursive call uses
    actual eligibility and the independently recorded body equation. -/
theorem interpreted {claim : Claim sig C Y} (proof : Derives written program Y claim) :
    Reads written target claim := by
  induction proof with
  | admit _ checks => exact checks
  | var input name => exact .var name
  | restrict move _ read => exact .restrict move read
  | project arrow _ read => exact .project arrow read
  | @call scope input op arguments operands result _ _ _ each guards computed =>
    obtain ⟨row,inputsExact⟩ := full.eligible operands guards
    have body : DemandTerm.Eval target operands (program.body op) (target.output row) :=
      (funext inputsExact) ▸ laws row
    have same : target.output row = result :=
      TargetEvaluation.unique target operands full.functional (program.body op) body computed
    exact same ▸ (DemandTerm.Eval.call (records := target) (env := input) arguments row
      (fun slot => (inputsExact slot).symm ▸ each slot))
  | defined _ reading => exact ⟨_,reading⟩
  | equal _ _ first next => exact ⟨_,first,next⟩

variable (map : DiagramMap X Y)

private theorem exists_row {op : sig.Operation} (row : (records written program X).Row op) :
    ∃ actual : target.Row op, ∀ slot, target.input actual slot = (row.input.map map) slot :=
  full.eligible (row.input.map map)
    (interpreted written program target full laws
      (OperationalPathModels.derives_natural written program map row.admitted))

/-- The canonical interpretation is a genuine strict map: it uses
    the requested geometric map and records a full actual row at
    every computed tuple. -/
noncomputable def interpretRows :
    DemandInterpretation.Map (records written program X) target map where
  row row := Classical.choose (exists_row written program target full laws map row)
  input row slot := Classical.choose_spec (exists_row written program target full laws map row) slot
  output {op} row := by
    let actual := Classical.choose (exists_row written program target full laws map row)
    let inputs := Classical.choose_spec (exists_row written program target full laws map row)
    have atTuple : DemandTerm.Eval target (row.input.map map) (program.body op) (target.output actual) :=
      (funext inputs) ▸ laws actual
    have calculated : DemandTerm.Eval target (row.input.map map) (program.body op) ((map.component _).apply row.output) :=
      interpreted written program target full laws
        (OperationalPathModels.derives_natural written program map row.calculated)
    exact TargetEvaluation.unique target _ full.functional (program.body op) atTuple calculated

omit full laws in
private theorem rowMap_ext {first next : DemandInterpretation.Map (records written program X) target map}
    (same : ∀ {op : sig.Operation} (row : (records written program X).Row op), first.row row = next.row row) :
    first = next := by
  cases first with
  | mk pick _ _ =>
    cases next with
    | mk chosen _ _ =>
      have functions : @pick = @chosen := funext fun op => funext fun row => same row
      cases functions
      rfl

theorem interpretRows_unique (separated : RowSeparated target)
    (other : DemandInterpretation.Map (records written program X) target map) :
    other = interpretRows written program target full laws map := by
  apply rowMap_ext
  intro op row
  apply separated
  intro slot
  exact (other.input row slot).trans
    ((interpretRows written program target full laws map).input row slot).symm

end Recipes

section Stratified

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {sig : Signature J} (written : Presentation sig) (program : Program sig C)

set_option hygiene false in
local notation "P" => sig.profile C
set_option hygiene false in
local notation "Tests" => written.domains.templates C

variable {X : Diagram.{m,m,m} J} (original : Rows (C := C) sig X)

/-- A replay retains the actual row's input and its computed output,
    together with separate recursive admission and body evidence. -/
def RowReplay (op : sig.Operation) (row : original.Row op) : Prop :=
  Derives written program X (.admitted op (fun slot => original.input row slot)) ∧
    Derives written program X (.evaluation (fun slot => original.input row slot) (program.body op) (original.output row))

variable {scope : DemandScope.{m,m,m} J} (earlier : sig.Operation → Prop)

def GuardCalls (test : DemandTest (P) scope) : Prop :=
  match test with
  | .defined term => CallsEarlier earlier term
  | .equal first next => CallsEarlier earlier first ∧ CallsEarlier earlier next

variable (known : ∀ op, earlier op → ∀ row : original.Row op, RowReplay written program original op row)

include known in
/-- Reflect an actual reading in the original model. Replay of
    earlier rows suffices at the calls in the given typed term. -/
theorem replay_evaluation {input : scope.Env X} {i d} {term : DemandTerm (P) scope i d}
    {observed : (X.carrier i).At d}
    (reading : DemandTerm.Eval original input term observed) :
    CallsEarlier earlier term → Derives written program X (.evaluation input term observed) := by
  induction reading with
  | var name => intro _; exact .var input name
  | restrict sub _ lower => exact fun prior => .restrict sub (lower prior)
  | project arrow _ lower => exact fun prior => .project arrow (lower prior)
  | @call op args row _ each =>
    intro prior
    have ready := known op prior.1 row
    exact .call args (fun slot => original.input row slot) (fun slot => each slot (prior.2 slot))
      ready.1 ready.2

include known in
theorem replay_guard {input : scope.Env X} (test : DemandTest (P) scope)
    (supports : GuardCalls earlier test) (holds : test.Holds original input) :
    Derives written program X (.guard input test) := by
  cases test with
  | defined term =>
    obtain ⟨_,reading⟩ := holds
    exact .defined (replay_evaluation written program original earlier known reading supports)
  | equal first next =>
    obtain ⟨_,lower,upper⟩ := holds
    exact .equal (replay_evaluation written program original earlier known lower supports.1)
      (replay_evaluation written program original earlier known upper supports.2)

/-- Both the written guard calls and the program body calls go to
    strictly earlier operations. This condition excludes additional
    guarded rows supported solely by a cyclic evaluation. -/
structure Stratification where
  before : sig.Operation → sig.Operation → Prop
  wellFounded : WellFounded before
  guards : ∀ (op : sig.Operation) check,
    GuardCalls (fun called => before called op) ((Tests).test op check)
  bodies : ∀ op : sig.Operation, CallsEarlier (fun called => before called op) (program.body op)

variable (full : FullTarget original (Tests)) (laws : Agrees program original)
  (order : Stratification written program)

include full laws order in
/-- Each actual original row has a new admissibility and output
    proof tree with exactly the original geometric data. -/
theorem replay_original (op : sig.Operation) : ∀ row : original.Row op, RowReplay written program original op row := by
  induction op using order.wellFounded.induction with
  | h op previous =>
    intro row
    let earlier := fun called => order.before called op
    refine ⟨.admit (fun check => ?_),?_⟩
    · exact replay_guard written program original earlier previous ((Tests).test op check)
        (order.guards op check) (full.reverse row check)
    · exact replay_evaluation written program original earlier previous (laws row) (order.bodies op)

/-- The readback is a strict map preserving each old row's input
    and output literally. Distinct original witnesses may read to
    the same new row when they use the same input tuple. -/
def replayRows : DemandInterpretation.Map original (records written program X) (CoverModels.identity X) where
  row {op} row :=
    let known := replay_original written program original full laws order op row
    ⟨fun slot => original.input row slot,original.output row,known.1,known.2⟩
  input _ _ := rfl
  output _ := rfl

include full laws order in
theorem outputComplete_of_model : OutputComplete written program X := by
  intro op input admission
  have facts : ∀ check, ((Tests).test op check).Holds original input :=
    interpreted written program original full laws admission
  obtain ⟨originalRow,inputsExact⟩ := full.eligible input facts
  have read := replay_original written program original full laws order op originalRow
  exact ⟨original.output originalRow,(funext inputsExact) ▸ read.2⟩

/-- Generated rows are always input-separated, since their output
    is unique and both their proof fields are propositions. -/
theorem generated_rowSeparated : RowSeparated (records written program X) := by
  intro op first next each
  have same : first.input = next.input := funext each
  exact OperationalPathModels.Row.ext written program same
    (OperationalPathModels.evaluation_unique written program first.calculated (same.symm ▸ next.calculated))

include full laws order in
theorem replay_interpreted {op : sig.Operation} (row : (records written program X).Row op) :
    (replayRows written program original full laws order).row
      ((interpretRows written program original full laws (CoverModels.identity X)).row row) = row := by
  apply generated_rowSeparated written program
  intro slot
  exact (interpretRows written program original full laws (CoverModels.identity X)).input row slot

include full laws order in
theorem interpreted_replay (separation : RowSeparated original) {op : sig.Operation} (row : original.Row op) :
    (interpretRows written program original full laws (CoverModels.identity X)).row
      ((replayRows written program original full laws order).row row) = row := by
  apply separation
  intro slot
  exact (interpretRows written program original full laws (CoverModels.identity X)).input
    ((replayRows written program original full laws order).row row) slot

include laws order in
/-- The original model supplies the written laws of its generated
    counterpart. No independent law certificate is needed on that
    carrier. -/
theorem full_from_model (originalFull : Full written original) :
    Full written (records written program X) := by
  refine ⟨(OperationalPathModels.full_domains_iff written program).mpr
    (outputComplete_of_model written program original originalFull.1 laws order),?_⟩
  intro i d law
  dsimp only
  intro row
  let forward := interpretRows written program original originalFull.1 laws (CoverModels.identity X)
  let back := replayRows written program original originalFull.1 laws order
  let actual := forward.row row
  have known := (originalFull.2 law actual).map back
  have sameInput : (DemandScope.Env.map (CoverModels.identity X)
      (fun slot => original.input actual slot)) = fun slot => (records written program X).input row slot :=
    funext fun slot => forward.input row slot
  have sameOutput := congrArg ((written.equation law).lower C).observe (forward.output row)
  exact sameOutput ▸ (sameInput ▸ known)

end Stratified

section WrittenBodies

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {sig : Signature J} (written : Presentation sig) (program : Program sig C)
  {X : Diagram.{m,m,m} J} (target : Rows (C := C) sig X)

set_option hygiene false in
local notation "P" => sig.profile C

/-- An actual written law can supply each body equation by
    observing the whole output at the identity map. -/
structure BodyLaws where
  address : ∀ op : sig.Operation, written.Law ((P).outputSort op) ((P).outputCube op)
  code : ∀ op : sig.Operation, Code sig ((P).scopeOf op) ((P).outputSort op) ((P).outputCube op)
  reads : ∀ op, written.equation (address op) = ⟨op,CubeSub.identity,J.id _,code op⟩
  body : ∀ op, (code op).lower C = program.body op

theorem agrees_of_body_laws (bodies : BodyLaws written program) (full : Full written target) :
    Agrees program target := by
  intro op row
  have atAddress := full.2 (bodies.address op)
  change ∀ old : target.Row (written.equation (bodies.address op)).op,
    DemandTerm.Eval target (fun slot => target.input old slot) ((written.equation (bodies.address op)).result.lower C)
      (((written.equation (bodies.address op)).lower C).observe (target.output old)) at atAddress
  rw [bodies.reads op] at atAddress
  have recorded := atAddress row
  change DemandTerm.Eval target (fun slot => target.input row slot) ((bodies.code op).lower C)
    ((X.arrow (J.id ((P).outputSort op))).apply ((X.carrier ((P).outputSort op)).restrict (target.output row) CubeSub.identity))
      at recorded
  rw [(X.carrier ((P).outputSort op)).identity,X.identity,bodies.body op] at recorded
  exact recorded

end WrittenBodies

section PrintedModels

open DeclarativeRaw.Named (Names)
open RoofLocalization (Model Strict Inverse)
open GuardedRoofComposition (Denominator)

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} {header : Table.Checked sorts table}
  {body : Body (J := J) table} {I : Type m} {parts : I → Prefix (C := C) header body}
  (covers : Cover header body parts)

set_option hygiene false in
local notation "Models" => Model covers sortEq
set_option hygiene false in
local notation "Written" => (stage (sortEq := sortEq) covers).written
set_option hygiene false in
local notation "Cat" => RoofLocalization.strictCategory covers sortEq
set_option hygiene false in
local infixl:70 " ≫ₘ " => (Cat).thenDo

variable (program : Program header.signature C)
  (order : Stratification (Written) program)

variable (original : Models) (agreement : Agrees program original.rows)

/-- Confirm the full generated model on the original carrier,
    using the existing row model's totality and actual written laws. -/
noncomputable def generatedFrom : Models :=
  ⟨original.carrier,records (Written) program original.carrier,
    full_from_model (Written) program original.rows agreement order original.full⟩

noncomputable def readback : (Cat).Hom original (generatedFrom covers program order original agreement) :=
  ⟨CoverModels.identity original.carrier,replayRows (Written) program original.rows original.full.1 agreement order⟩

noncomputable def interpret : (Cat).Hom (generatedFrom covers program order original agreement) original :=
  ⟨CoverModels.identity original.carrier,
    interpretRows (Written) program original.rows original.full.1 agreement (CoverModels.identity original.carrier)⟩

theorem interpret_readback :
    interpret covers program order original agreement ≫ₘ readback covers program order original agreement =
      (Cat).id (generatedFrom covers program order original agreement) :=
  Strict.ext covers rfl (fun _ row => replay_interpreted (Written) program original.rows original.full.1 agreement order row)

/-- Row separation removes exactly the duplicate-witness ambiguity
    from replay, giving a strict inverse over the identical carrier. -/
noncomputable def strict_inverse (separated : RowSeparated original.rows) :
    Inverse (readback covers program order original agreement) where
  inv := interpret covers program order original agreement
  forward_inv := Strict.ext covers rfl (fun _ row =>
    interpreted_replay (Written) program original.rows original.full.1 agreement order separated row)
  inv_forward := interpret_readback covers program order original agreement

/-- Duplicate witness rows can still be read back through a
    uniform row-covering arrow. The original row interpretation
    is a strict section, and the carrier is exactly the identity. -/
theorem readback_denominator : Denominator covers (readback covers program order original agreement) :=
  ⟨⟨BrownDenominators.UniformLeg.identity original.carrier Cofibrations.original⟩,
    Denominator.rows_of_split covers (interpret covers program order original agreement)
      (interpret_readback covers program order original agreement)⟩

variable {target : Models} (targetAgreement : Agrees program target.rows)
  (carrierMap : DiagramMap original.carrier target.carrier)

/-- A map between the actual carriers lifts to a strict map under
    the source's ranked replay and the target's body equations. -/
noncomputable def liftCarrier : (Cat).Hom original target :=
  readback covers program order original agreement ≫ₘ
    (⟨carrierMap,interpretRows (Written) program target.rows target.full.1 targetAgreement carrierMap⟩ :
      (Cat).Hom (generatedFrom covers program order original agreement) target)

theorem liftCarrier_exact : (liftCarrier covers program order original agreement targetAgreement carrierMap).carrier = carrierMap := rfl

/-- Every geometric map has a unique strict lift to a separated
    target satisfying the same program, with its literal row map. -/
theorem liftCarrier_unique (separated : RowSeparated target.rows) (other : (Cat).Hom original target)
    (exactCarrier : other.carrier = carrierMap) :
    other = liftCarrier covers program order original agreement targetAgreement carrierMap :=
  ComponentRoofNerves.strict_eq_of_carrier covers separated exactCarrier


section Paths

open BrownMappingPaths (CheckedPathRows pathDiagram endpointDiagram constantDiagram)
open GuardedSaturatedEquivalences (AdmittedPathConnected rowTuple)
open ChosenAdmittedPaths (Connection)

variable (separated : RowSeparated original.rows)
  (pathFull : Full (Written) (records (Written) program (pathDiagram original.carrier)))

/-- Transfer the literal path model back to the original separated
    algebra. Its endpoint maps deliver actual original row
    witnesses, and constant paths preserve each of those witnesses. -/
noncomputable def checkedPathsForModel : CheckedPathRows covers original where
  rows := records (Written) program (pathDiagram original.carrier)
  full := pathFull
  atEnd side := composeRows (OperationalPathModels.rowMap (Written) program (endpointDiagram original.carrier side))
    (interpret covers program order original agreement).rows
  reflexive := composeRows (readback covers program order original agreement).rows
    (OperationalPathModels.rowMap (Written) program (constantDiagram original.carrier))
  constantEnds side op row := by
    apply separated
    intro slot
    let back := (readback covers program order original agreement).rows
    let forward := (interpret covers program order original agreement).rows
    let withPath := OperationalPathModels.rowMap (Written) program (constantDiagram original.carrier)
    let atEnd := OperationalPathModels.rowMap (Written) program (endpointDiagram original.carrier side)
    have reads := forward.input (atEnd.row (withPath.row (back.row row))) slot
    exact reads.trans (restrict_weaken_close _ (original.rows.input row slot) side)

variable {base : Diagram.{m,m,m} J} (projection : DiagramMap original.carrier base)
  (connection : Connection projection)

include connection in
/-- Selected compatible paths yield admitted paths between original
    rows of any stratified separated model of the typed program. -/
theorem admittedPathsForModel :
    AdmittedPathConnected covers (checkedPathsForModel covers program order original agreement separated pathFull) := by
  intro op first next same
  let back := (readback covers program order original agreement).rows
  let forward := (interpret covers program order original agreement).rows
  obtain ⟨joined,left,right⟩ := ChosenAdmittedPaths.row_path (Written) program projection connection
    (back.row first) (back.row next)
    (fun slot => (connection.projection_of_component projection (congrFun same slot)).symm)
  refine ⟨joined,?_,?_⟩
  · have agreesFirst :
      ((checkedPathsForModel covers program order original agreement separated pathFull).atEnd false).row joined = first :=
        (congrArg forward.row left).trans
          (interpreted_replay (Written) program original.rows original.full.1 agreement order separated first)
    exact fun slot => congrArg (fun actual => original.rows.input actual slot) agreesFirst
  · have agreesNext :
      ((checkedPathsForModel covers program order original agreement separated pathFull).atEnd true).row joined = next :=
        (congrArg forward.row right).trans
          (interpreted_replay (Written) program original.rows original.full.1 agreement order separated next)
    exact fun slot => congrArg (fun actual => original.rows.input actual slot) agreesNext

end Paths

end PrintedModels

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalInitiality
