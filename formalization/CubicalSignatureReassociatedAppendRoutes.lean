import CubicalSignatureReassociatedModels
import CubicalSignatureAcceptedMergeCocones

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction

open Signature LedgerIteration ConstructorCharts ScheduledTarget PresentationEquivalence
open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)
open FiniteAppendTower (Stage Step Chain)

universe m

namespace ReassociatedAppendRoutes

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj}
  {sortEq : DecidableEq J.Obj} {solver : Assembly.{m}}

set_option hygiene false in
local notation "StageType" => Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq solver

variable {original : StageType} (first : Step original) (next : Step first.next)

abbrev route : Chain original next.next := .snoc (.snoc .nil first) next

set_option hygiene false in
local notation "OldTable" => original.table
set_option hygiene false in
local notation "FirstTable" => first.table
set_option hygiene false in
local notation "NextTable" => next.table
set_option hygiene false in
local notation "OldHeader" => original.compiled.headers
set_option hygiene false in
local notation "FirstHeader" => first.headers
set_option hygiene false in
local notation "NextHeader" => next.headers
set_option hygiene false in
local notation "BatchTable" => Table.append FirstTable NextTable
set_option hygiene false in
local notation "BatchHeader" => Table.appendChecked FirstTable NextTable sorts FirstHeader NextHeader
set_option hygiene false in
local notation "RightHeader" => Table.appendChecked OldTable BatchTable sorts OldHeader BatchHeader
set_option hygiene false in
local notation "MoveRight" => ReassociatedModels.rightRows OldTable FirstTable NextTable OldHeader FirstHeader NextHeader
set_option hygiene false in
local notation "MoveLeft" => ReassociatedModels.leftRows OldTable FirstTable NextTable OldHeader FirstHeader NextHeader
set_option hygiene false in
local notation "MoveRightMap" => ReassociatedModels.rightMap OldTable FirstTable NextTable OldHeader FirstHeader NextHeader
set_option hygiene false in
local notation "MoveLeftMap" => ReassociatedModels.leftMap OldTable FirstTable NextTable OldHeader FirstHeader NextHeader
set_option hygiene false in
local notation "RightBody" => BodyReassociation.rightBody OldTable FirstTable NextTable next.next.body
set_option hygiene false in
local notation "LeftPolicy" => next.next.policy next.next.compiled.headers
set_option hygiene false in
local notation "RightPolicy" => ReassociationPolicy.compilerPolicy OldTable FirstTable NextTable
  OldHeader FirstHeader NextHeader LeftPolicy solver next.complete

/-- A genuinely accepted right-bracketed presentation is obtained by
    running the independent compiler with the transported policy. -/
noncomputable def replayed : StageType where
  Root := original.Root ⊕ (first.Root ⊕ next.Root)
  Label := original.Label ⊕ (first.Label ⊕ next.Label)
  table := Table.append OldTable BatchTable
  body := RightBody
  policy := RightPolicy
  compiled := ReassociationPolicy.compiled OldTable FirstTable NextTable OldHeader FirstHeader NextHeader
    LeftPolicy sortEq solver next.complete next.next.body next.next.compiled.result next.next.compiled.bodyRead

theorem compiler_replays :
    ProfileCompiler.Independent.check (replayed first next).body sortEq solver (replayed first next).policy =
      some (replayed first next).compiled :=
  (replayed first next).replays next.complete

variable {X : Diagram.{m,m,m} J}

/-- The old rows read on the two accepted namespaces agree literally,
    with the same selected operation, row, slots and output. -/
theorem original_reduct (records : next.next.Rows X) :
    Relative.reduct OldHeader BatchHeader (MoveRight records) = (route first next).reduct records := rfl

theorem original_reduct_back (records : (replayed first next).Rows X) :
    (route first next).reduct (MoveLeft records) = Relative.reduct OldHeader BatchHeader records := rfl

/-- Reassociation takes the actual two-step seed to the direct batch seed:
    it retains every original assigned row and leaves both new summands empty. -/
theorem reassociated_seed (seed : original.Rows X) :
    MoveRight ((route first next).seedRows seed) = Relative.seedRows OldHeader BatchHeader seed := by
  apply OrderedUnion.CoherentRows.data_ext
  intro op
  rcases op with ⟨root | root | root, tag⟩ <;> rfl

section Models

variable {Y : Diagram.{m,m,m} J}

theorem full_right (records : next.next.Rows X) (full : next.next.Full records) :
    (replayed first next).Full (MoveRight records) :=
  (ReassociatedModels.models_iff OldTable FirstTable NextTable OldHeader FirstHeader NextHeader
    records next.next.compiled.result).mpr full

theorem full_left (records : (replayed first next).Rows X) (full : (replayed first next).Full records) :
    next.next.Full (MoveLeft records) :=
  (ReassociatedModels.models_iff OldTable FirstTable NextTable OldHeader FirstHeader NextHeader
    (MoveLeft records) next.next.compiled.result).mp
    ((ReassociatedModels.right_left_rows OldTable FirstTable NextTable OldHeader FirstHeader NextHeader records).symm ▸ full)

def original_right_map {records : (replayed first next).Rows X} {target : (replayed first next).Rows Y}
    {base : DiagramMap X Y} (strict : DemandInterpretation.Map records target base) :
    DemandInterpretation.Map (Relative.reduct OldHeader BatchHeader records) (Relative.reduct OldHeader BatchHeader target) base :=
  (route first next).restrictMap (MoveLeftMap strict)

variable (seed : original.Rows X)

abbrev rightSeed : (replayed first next).Rows X := MoveRight ((route first next).seedRows seed)

noncomputable abbrev rightFree := RelativeModel.Free (replayed first next).written (rightSeed first next seed)
noncomputable abbrev rightRows := RelativeModel.rows (replayed first next).written (rightSeed first next seed)
noncomputable abbrev rightUnit := RelativeModel.unit (replayed first next).written (rightSeed first next seed)

theorem right_full : (replayed first next).Full (rightRows first next seed) :=
  ⟨RelativeModel.full (replayed first next).written (rightSeed first next seed),
    RelativeModel.computes (replayed first next).written (rightSeed first next seed)
      (replayed first next).compiled.result.certificate.typed⟩

private def liftRightSeed (target : (replayed first next).Rows Y) (base : DiagramMap X Y)
    (carries : DemandInterpretation.Map seed (Relative.reduct OldHeader BatchHeader target) base) :
    DemandInterpretation.Map (rightSeed first next seed) target base := by
  have leftMap : DemandInterpretation.Map seed ((route first next).reduct (MoveLeft target)) base := carries
  let into := MoveRightMap ((route first next).extendSeedMap leftMap)
  exact (ReassociatedModels.right_left_rows OldTable FirstTable NextTable OldHeader FirstHeader NextHeader target) ▸ into

private def restrictRightSeed {target : (replayed first next).Rows Y} {base : DiagramMap X Y}
    (carries : DemandInterpretation.Map (rightSeed first next seed) target base) :
    DemandInterpretation.Map seed (Relative.reduct OldHeader BatchHeader target) base := by
  have exactSeed : Relative.reduct OldHeader BatchHeader (rightSeed first next seed) = seed :=
    (original_reduct first next ((route first next).seedRows seed)).trans ((route first next).reduct_seedRows seed)
  exact exactSeed ▸ original_right_map first next carries

noncomputable def rightUnitRows :
    DemandInterpretation.Map seed (Relative.reduct OldHeader BatchHeader (rightRows first next seed)) (rightUnit first next seed) :=
  restrictRightSeed first next seed (RelativeModel.unitRows (replayed first next).written (rightSeed first next seed))

/-- The one-shot right presentation is free over the actual old
    assignments, compared using precisely the old-operation reduct. -/
theorem right_initial (target : (replayed first next).Rows Y) (full : (replayed first next).Full target)
    (base : DiagramMap X Y) (carries : DemandInterpretation.Map seed (Relative.reduct OldHeader BatchHeader target) base) :
    ∃ map : DiagramMap (rightFree first next seed) Y,
      Nonempty (DemandInterpretation.Map (rightRows first next seed) target map) ∧
      composeMap (rightUnit first next seed) map = base ∧
      ∀ other, DemandInterpretation.Map (rightRows first next seed) target other →
        composeMap (rightUnit first next seed) other = base → other = map :=
  RelativeModel.initial (replayed first next).written (rightSeed first next seed)
    (replayed first next).compiled.result.certificate.typed target full.1 full.2 base
    (liftRightSeed first next seed target base carries)

set_option hygiene false in
local notation "Successive" => (route first next).successive seed
set_option hygiene false in
local notation "OldUnit" => (route first next).successiveUnit seed

private def identity {Y : Diagram.{m,m,m} J} : DiagramMap Y Y where
  component sort := Map.identityMap (Y.carrier sort)
  commutes _ _ := rfl

private def rowIdentity {sig : Signature J} {Y : Diagram.{m,m,m} J}
    (rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (sig.profile C) Y) :
    DemandInterpretation.Map rows rows identity where
  row row := row
  input _ _ := rfl
  output _ := rfl

/-- The strict comparison between the actual successive completion and
    the one-shot, independently recompiled right-bracketed presentation. -/
structure TerminalComparison (presentation : Presentation (RightHeader).signature) where
  forward : DiagramMap (Successive).carrier (RelativeModel.Free presentation (rightSeed first next seed))
  backward : DiagramMap (RelativeModel.Free presentation (rightSeed first next seed)) (Successive).carrier
  forwardRows : DemandInterpretation.Map (Successive).rows
    (MoveLeft (RelativeModel.rows presentation (rightSeed first next seed))) forward
  backwardRows : DemandInterpretation.Map (RelativeModel.rows presentation (rightSeed first next seed))
    (MoveRight (Successive).rows) backward
  forwardUnit : composeMap OldUnit forward = RelativeModel.unit presentation (rightSeed first next seed)
  backwardUnit : composeMap (RelativeModel.unit presentation (rightSeed first next seed)) backward = OldUnit
  leftInverse : composeMap forward backward = identity
  rightInverse : composeMap backward forward = identity

abbrev Comparison := TerminalComparison first next seed (replayed first next).written

noncomputable def TerminalComparison.then {presentation alternate : Presentation (RightHeader).signature}
    (before : TerminalComparison first next seed presentation)
    (after : RelativeModel.Comparison (rightSeed first next seed) presentation alternate) :
    TerminalComparison first next seed alternate where
  forward := composeMap before.forward after.forward
  backward := composeMap after.backward before.backward
  forwardRows := composeRows before.forwardRows (MoveLeftMap after.forwardRows)
  backwardRows := composeRows after.backwardRows before.backwardRows
  forwardUnit := (congrArg (fun factor => composeMap factor after.forward) before.forwardUnit).trans after.forwardUnit
  backwardUnit := (congrArg (fun factor => composeMap factor before.backward) after.backwardUnit).trans before.backwardUnit
  leftInverse := (congrArg (fun middle => composeMap (composeMap before.forward middle) before.backward)
    after.leftInverse).trans before.leftInverse
  rightInverse := (congrArg (fun middle => composeMap (composeMap after.backward middle) after.forward)
    before.rightInverse).trans after.rightInverse

private theorem successiveFull : next.next.Full (Successive).rows :=
  (route first next).successive_full seed (fun impossible => by cases impossible)

theorem compare_routes : Nonempty (Comparison first next seed) := by
  let oldRight := rightUnitRows first next seed
  let oldLeft := (route first next).successiveUnitRows seed
  have rightFull := right_full first next seed
  have leftFull := successiveFull first next seed
  obtain ⟨go, ⟨goRows⟩, goUnit, _⟩ := (route first next).successive_initial seed (MoveLeft (rightRows first next seed))
    (full_left first next _ rightFull) (rightUnit first next seed) oldRight
  obtain ⟨back, ⟨backRows⟩, backUnit, _⟩ := right_initial first next seed (MoveRight (Successive).rows)
    (full_right first next _ leftFull) OldUnit oldLeft
  refine ⟨⟨go, back, goRows, backRows, goUnit, backUnit, ?_, ?_⟩⟩
  · obtain ⟨_, _, _, unique⟩ := (route first next).successive_initial seed (Successive).rows leftFull OldUnit oldLeft
    have strict : DemandInterpretation.Map (Successive).rows (Successive).rows (composeMap go back) :=
      Eq.mp (congrArg (fun target => DemandInterpretation.Map (Successive).rows target (composeMap go back))
        (ReassociatedModels.left_right_rows OldTable FirstTable NextTable OldHeader FirstHeader NextHeader (Successive).rows))
        (composeRows goRows (MoveLeftMap backRows))
    have triangle : composeMap OldUnit (composeMap go back) = OldUnit :=
      (congrArg (fun factor => composeMap factor back) goUnit).trans backUnit
    exact (unique _ strict triangle).trans (unique _ (rowIdentity (Successive).rows) rfl).symm
  · obtain ⟨_, _, _, unique⟩ := right_initial first next seed (rightRows first next seed) rightFull
      (rightUnit first next seed) oldRight
    have strict : DemandInterpretation.Map (rightRows first next seed) (rightRows first next seed) (composeMap back go) :=
      Eq.mp (congrArg (fun target => DemandInterpretation.Map (rightRows first next seed) target (composeMap back go))
        (ReassociatedModels.right_left_rows OldTable FirstTable NextTable OldHeader FirstHeader NextHeader (rightRows first next seed)))
        (composeRows backRows (MoveRightMap goRows))
    have triangle : composeMap (rightUnit first next seed) (composeMap back go) = rightUnit first next seed :=
      (congrArg (fun factor => composeMap factor go) backUnit).trans goUnit
    exact (unique _ strict triangle).trans (unique _ (rowIdentity (rightRows first next seed)) rfl).symm

theorem Comparison.unique_maps (one other : Comparison first next seed) :
    one.forward = other.forward ∧ one.backward = other.backward := by
  obtain ⟨_, _, _, forwardUnique⟩ := (route first next).successive_initial seed (MoveLeft (rightRows first next seed))
    (full_left first next _ (right_full first next seed)) (rightUnit first next seed) (rightUnitRows first next seed)
  obtain ⟨_, _, _, backwardUnique⟩ := right_initial first next seed (MoveRight (Successive).rows)
    (full_right first next _ (successiveFull first next seed)) OldUnit ((route first next).successiveUnitRows seed)
  exact ⟨(forwardUnique _ one.forwardRows one.forwardUnit).trans (forwardUnique _ other.forwardRows other.forwardUnit).symm,
    (backwardUnique _ one.backwardRows one.backwardUnit).trans (backwardUnique _ other.backwardRows other.backwardUnit).symm⟩


/-- The two models on the same actual route, with the right model
    read in the left namespace and with its exact original rows. -/
noncomputable def successiveTerminal : AcceptedBranchFamilies.Model seed (route first next) where
  carrier := (Successive).carrier
  rows := (Successive).rows
  full := successiveFull first next seed
  unit := OldUnit
  carries := (route first next).successiveUnitRows seed

noncomputable def rightTerminal : AcceptedBranchFamilies.Model seed (route first next) where
  carrier := rightFree first next seed
  rows := MoveLeft (rightRows first next seed)
  full := full_left first next _ (right_full first next seed)
  unit := rightUnit first next seed
  carries := rightUnitRows first next seed

/-- At every actual prefix of the sequential route, the canonical
    strict cocone leg commutes with the terminal reassociation. -/
theorem Comparison.commutes_at_prefix (comparison : Comparison first next seed)
    {stage : StageType} (earlier : Chain original stage) (suffix : Chain stage next.next)
    (occurs : earlier.concat suffix = route first next) :
    composeMap (AcceptedMergeCocones.Path.leg (successiveTerminal first next seed) earlier suffix occurs).map
      comparison.forward =
      (AcceptedMergeCocones.Path.leg (rightTerminal first next seed) earlier suffix occurs).map := by
  let before := AcceptedMergeCocones.Path.leg (successiveTerminal first next seed) earlier suffix occurs
  let target := AcceptedMergeCocones.Path.atCut (rightTerminal first next seed) earlier suffix occurs
  let composed : AcceptedBranchFamilies.Model.Arrow (AcceptedBranchFamilies.complete seed earlier) target suffix :=
    ⟨composeMap before.map comparison.forward, composeRows before.strict (suffix.restrictMap comparison.forwardRows),
      (congrArg (fun factor => composeMap factor comparison.forward) before.agrees).trans comparison.forwardUnit⟩
  exact AcceptedMergeCocones.Path.leg_unique (rightTerminal first next seed) earlier suffix occurs composed

/-- A separately checked right-bracketed presentation can be used as
    the terminal model once its actual dependent domains and laws align
    with the reassociated compiler output. -/
theorem compare_aligned {alternate : Presentation (RightHeader).signature}
    (alignment : PresentationEquivalence.Alignment C (replayed first next).written alternate)
    (typed : ConsequentLaws.Typed (C := C) alternate) : Nonempty (TerminalComparison first next seed alternate) := by
  obtain ⟨before⟩ := compare_routes first next seed
  obtain ⟨after⟩ := RelativeModel.comparison (rightSeed first next seed) alignment
    (replayed first next).compiled.result.certificate.typed typed
  exact ⟨TerminalComparison.then first next seed before after⟩

theorem TerminalComparison.unique_aligned {alternate : Presentation (RightHeader).signature}
    (alignment : PresentationEquivalence.Alignment C (replayed first next).written alternate)
    (typed : ConsequentLaws.Typed (C := C) alternate)
    (one other : TerminalComparison first next seed alternate) :
    one.forward = other.forward ∧ one.backward = other.backward := by
  let outputRows := RelativeModel.rows alternate (rightSeed first next seed)
  let outputUnit := RelativeModel.unit alternate (rightSeed first next seed)
  let carries := RelativeModel.unitRows alternate (rightSeed first next seed)
  let forwardRows := MoveLeft outputRows
  let backwardRows := MoveRight (Successive).rows
  have alternateFull := RelativeModel.full alternate (rightSeed first next seed)
  have alternateLaws : alternate.RowsCompute outputRows := RelativeModel.computes alternate (rightSeed first next seed) typed
  have viewed : (replayed first next).Full outputRows :=
    (alignment.full_models_iff outputRows).mpr ⟨alternateFull, alternateLaws⟩
  obtain ⟨_, _, _, forwardUnique⟩ := (route first next).successive_initial seed forwardRows
    (full_left first next _ viewed) outputUnit (restrictRightSeed first next seed carries)
  have rightward := full_right first next _ (successiveFull first next seed)
  have alternateModel := (alignment.full_models_iff backwardRows).mp rightward
  obtain ⟨_, _, _, backwardUnique⟩ := RelativeModel.initial alternate (rightSeed first next seed) typed backwardRows
    alternateModel.1 alternateModel.2 OldUnit
      (liftRightSeed first next seed backwardRows OldUnit ((route first next).successiveUnitRows seed))
  exact ⟨(forwardUnique _ one.forwardRows one.forwardUnit).trans (forwardUnique _ other.forwardRows other.forwardUnit).symm,
    (backwardUnique _ one.backwardRows one.backwardUnit).trans (backwardUnique _ other.backwardRows other.backwardUnit).symm⟩

end Models

section CheckedEquality

variable {Root Label : Type m} {table : Table SortLabel VarLabel Token Root Label}

private theorem presentation_same_scope {sig : Signature J} {HeadLabel : Type m}
    {heads : Names HeadLabel sig.Operation} {named : DeclarativeRaw.Named.Source VarLabel heads}
    {leftPolicy rightPolicy : DeclarativeRaw.Named.Source.GuardPolicy (sig := sig) C}
    (left : named.Accepted leftPolicy) (right : named.Accepted rightPolicy) (same : left.named = right.named) :
    left.certificate.lower = right.certificate.lower := by
  cases left
  cases right
  cases same
  rfl

private theorem presentation_same_raw {body : Body (J := J) table}
    {leftPolicy rightPolicy : ∀ header : Table.Checked sorts table,
      DeclarativeRaw.Named.Source.GuardPolicy (sig := header.signature) C}
    (complete : solver.Complete)
    (left : Compiled body sortEq solver leftPolicy) (right : Compiled body sortEq solver rightPolicy)
    (sameHeader : left.headers = right.headers) :
    (sameHeader ▸ left.result.certificate.lower : Presentation right.headers.signature) =
      right.result.certificate.lower := by
  cases left with
  | mk leftHeader leftNamed leftRead leftScope =>
    cases right with
    | mk rightHeader rightNamed rightRead rightScope =>
      dsimp at sameHeader
      cases sameHeader
      have sameSource := Option.some.inj (leftRead.symm.trans rightRead)
      cases sameSource
      exact presentation_same_scope leftScope rightScope
        (Option.some.inj ((leftNamed.scope_replay sortEq solver complete leftScope.named).symm.trans
          (leftNamed.scope_replay sortEq solver complete rightScope.named)))

end CheckedEquality

section ActualBatch

variable {batchBody : Body (J := J) (Table.append OldTable BatchTable)}
  {batchPolicy : ∀ header : Table.Checked sorts (Table.append OldTable BatchTable),
    DeclarativeRaw.Named.Source.GuardPolicy (sig := header.signature) C}
  (batch : Compiled batchBody sortEq solver batchPolicy)

theorem actual_header : batch.headers = RightHeader :=
  Option.some.inj ((Table.check_replay sorts (Table.append OldTable BatchTable) solver next.complete batch.headers).symm.trans
    (Table.check_replay sorts (Table.append OldTable BatchTable) solver next.complete RightHeader))

/-- Read a separately accepted batch at the unique actual checked
    header. The address comparison uses its genuine certificate. -/
def actualPresentation : Presentation (RightHeader).signature :=
  (actual_header first next batch) ▸ batch.result.certificate.lower

private theorem typed_at_header {headers target : Table.Checked sorts (Table.append OldTable BatchTable)}
    (exactHeader : headers = target) (p : Presentation headers.signature) (typed : ConsequentLaws.Typed (C := C) p) :
    ConsequentLaws.Typed (C := C) (exactHeader ▸ p : Presentation target.signature) := by
  cases exactHeader
  exact typed

theorem actual_typed : ConsequentLaws.Typed (C := C) (actualPresentation first next batch) :=
  typed_at_header first next (actual_header first next batch) batch.result.certificate.lower batch.result.certificate.typed

/-- Actual raw-body equality determines all typed domains and
    observations even when the two accepted guard policies differ. -/
theorem actual_presentation_exact (sameBody : batchBody = RightBody) :
    actualPresentation first next batch = (replayed first next).written := by
  cases sameBody
  exact presentation_same_raw next.complete batch (replayed first next).compiled (actual_header first next batch)

variable (seed : original.Rows X)

/-- Compare the original successive completion to a separately accepted
    batch after the asserted semantic alignment has been supplied. -/
theorem compare_actual_batch
    (alignment : PresentationEquivalence.Alignment C (replayed first next).written (actualPresentation first next batch)) :
    ProfileCompiler.Independent.check batchBody sortEq solver batchPolicy = some batch ∧
      Nonempty (TerminalComparison first next seed (actualPresentation first next batch)) :=
  ⟨ProfileCompiler.Independent.check_replay batchBody sortEq solver batchPolicy next.complete batch,
    compare_aligned first next seed alignment (actual_typed first next batch)⟩

theorem compare_actual_batch_of_body (sameBody : batchBody = RightBody) :
    ProfileCompiler.Independent.check batchBody sortEq solver batchPolicy = some batch ∧
      Nonempty (TerminalComparison first next seed (actualPresentation first next batch)) := by
  have align : PresentationEquivalence.Alignment C (replayed first next).written (actualPresentation first next batch) :=
    (actual_presentation_exact first next batch sameBody).symm ▸
      PresentationEquivalence.Alignment.refl C (replayed first next).written
  exact compare_actual_batch first next batch seed align

end ActualBatch

end ReassociatedAppendRoutes

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction
