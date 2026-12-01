import CubicalSignatureIndependentRawMergeCoverage

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction.BinaryRawMerge

open Signature LedgerIteration ConstructorCharts ScheduledTarget
open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)
open FiniteAppendTower (Stage Step)
open PointwiseCompiler (headers)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}

set_option hygiene false in
local notation "StageType" => Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq Assembly.classical

variable {earlier : StageType} (left right : Step earlier)

set_option hygiene false in
local notation "Fresh" => headers (jointHeaderReads left right)
set_option hygiene false in
local notation "Joint" => (Table.appendChecked earlier.table (Table.append left.table right.table) sorts earlier.compiled.headers Fresh).signature

variable {policy : DeclarativeRaw.Named.Source.GuardPolicy (sig := Joint) C}
  {overlaps : SharedPolicy.SharedSupport earlier.compiled.headers Fresh Assembly.classical Assembly.classical_complete
    (earlier.policy earlier.compiled.headers)} {coverage : SharedPolicy.Coverage}
  (reads : (request left right policy overlaps coverage).NewReadings)
  (guards : (request left right policy overlaps coverage).Demands reads)

set_option hygiene false in
local notation "Merged" => accepted left right reads guards
set_option hygiene false in
local notation "LiftLeft" => leftRoot left right reads guards
set_option hygiene false in
local notation "LiftRight" => rightRoot left right reads guards

variable {X Y : Diagram.{m,m,m} J} {source : (Merged).next.Rows X} {target : (Merged).next.Rows Y} {f : DiagramMap X Y}

private abbrev Rows (sig : Signature J) (X : Diagram.{m,m,m} J) :=
  DemandInterpretation.{m,m,m,m,m,m,m,m,m} (sig.profile C) X

abbrev LeftStrict (source : (Merged).next.Rows X) (target : (Merged).next.Rows Y) (map : DiagramMap X Y) :=
  DemandInterpretation.Map
    (OperationReindex.records (Merged).next.signature LiftLeft source)
    (OperationReindex.records (Merged).next.signature LiftLeft target) map

abbrev RightStrict (source : (Merged).next.Rows X) (target : (Merged).next.Rows Y) (map : DiagramMap X Y) :=
  DemandInterpretation.Map
    (OperationReindex.records (Merged).next.signature LiftRight source)
    (OperationReindex.records (Merged).next.signature LiftRight target) map

private theorem map_eq {signature : Signature J} {one : Rows (C := C) signature X} {two : Rows (C := C) signature Y}
    {first next : DemandInterpretation.Map one two f}
    (agrees : ∀ (op : signature.Operation) record, first.row (op := op) record = next.row (op := op) record) :
    first = next := by
  cases first with
  | mk first i o =>
    cases next with
    | mk next i' o' =>
      have same : @first = @next := funext (fun op => funext (agrees op))
      cases same
      rfl

/-- Glue the maps of actual rows on the two branch views, using the
    left assignment on the shared original operations. -/
def glueStrict (one : LeftStrict left right reads guards source target f)
    (two : RightStrict left right reads guards source target f) : DemandInterpretation.Map source target f where
  row {op} record := by
    rcases op with ⟨root | (root | root), slot⟩
    · exact one.row (op := ⟨Sum.inl root, slot⟩) record
    · exact one.row (op := ⟨Sum.inr root, slot⟩) record
    · exact two.row (op := ⟨Sum.inr root, slot⟩) record
  input {op} record place := by
    rcases op with ⟨root | (root | root), slot⟩
    · exact one.input (op := ⟨Sum.inl root, slot⟩) record place
    · exact one.input (op := ⟨Sum.inr root, slot⟩) record place
    · exact two.input (op := ⟨Sum.inr root, slot⟩) record place
  output {op} record := by
    rcases op with ⟨root | (root | root), slot⟩
    · exact one.output (op := ⟨Sum.inl root, slot⟩) record
    · exact one.output (op := ⟨Sum.inr root, slot⟩) record
    · exact two.output (op := ⟨Sum.inr root, slot⟩) record

noncomputable def restrictLeftStrict (map : DemandInterpretation.Map source target f) : LeftStrict left right reads guards source target f :=
  OperationReindex.rowMap (Merged).next.signature LiftLeft source map

noncomputable def restrictRightStrict (map : DemandInterpretation.Map source target f) : RightStrict left right reads guards source target f :=
  OperationReindex.rowMap (Merged).next.signature LiftRight source map

/-- Agreement concerns the row functions themselves on each old
    operation. Their input/output proof fields are propositions. -/
def AgreeOnOld (one : LeftStrict left right reads guards source target f)
    (two : RightStrict left right reads guards source target f) : Prop :=
  ∀ (root : earlier.Root) (slot : (earlier.signature.declare root).Instance)
    (row : source.Row ⟨Sum.inl root, slot⟩),
    one.row (op := ⟨Sum.inl root, slot⟩) row = two.row (op := ⟨Sum.inl root, slot⟩) row

theorem left_strict_glue (one : LeftStrict left right reads guards source target f)
    (two : RightStrict left right reads guards source target f) :
    restrictLeftStrict left right reads guards (glueStrict left right reads guards one two) = one := by
  apply map_eq
  rintro ⟨root | root, slot⟩ record <;> rfl

theorem right_strict_glue (one : LeftStrict left right reads guards source target f)
    (two : RightStrict left right reads guards source target f)
    (same : AgreeOnOld left right reads guards one two) :
    restrictRightStrict left right reads guards (glueStrict left right reads guards one two) = two := by
  apply map_eq
  rintro ⟨root | root, slot⟩ record
  · exact same root slot record
  · rfl

theorem strict_glue_restrict (map : DemandInterpretation.Map source target f) :
    glueStrict left right reads guards (restrictLeftStrict left right reads guards map)
      (restrictRightStrict left right reads guards map) = map := by
  apply map_eq
  rintro ⟨root | (root | root), slot⟩ record <;> rfl

/-- Strict row assignments along a fixed diagram map glue uniquely
    precisely when their assignments on the original rows agree. -/
theorem strict_glue_iff (one : LeftStrict left right reads guards source target f)
    (two : RightStrict left right reads guards source target f) :
    AgreeOnOld left right reads guards one two ↔
      ∃ map : DemandInterpretation.Map source target f,
        restrictLeftStrict left right reads guards map = one ∧
        restrictRightStrict left right reads guards map = two ∧
        ∀ other : DemandInterpretation.Map source target f,
          restrictLeftStrict left right reads guards other = one →
          restrictRightStrict left right reads guards other = two → other = map := by
  constructor
  · intro same
    refine ⟨glueStrict left right reads guards one two,
      left_strict_glue left right reads guards one two, right_strict_glue left right reads guards one two same, ?_⟩
    intro other leftEq rightEq
    have exactMap := strict_glue_restrict left right reads guards other
    rw [leftEq, rightEq] at exactMap
    exact exactMap.symm
  · rintro ⟨map, rfl, rfl, _⟩
    intro _ _ _
    rfl

theorem strict_exists_iff :
    Nonempty (DemandInterpretation.Map source target f) ↔
      Nonempty (LeftStrict left right reads guards source target f) ∧
      Nonempty (RightStrict left right reads guards source target f) := by
  constructor
  · rintro ⟨map⟩
    exact ⟨⟨restrictLeftStrict left right reads guards map⟩, ⟨restrictRightStrict left right reads guards map⟩⟩
  · rintro ⟨⟨one⟩, ⟨two⟩⟩
    exact ⟨glueStrict left right reads guards one two⟩

private theorem strict_cast_iff {before after : Signature J} (same : before = after)
    (one : Rows (C := C) before X) (two : Rows (C := C) before Y) (map : DiagramMap X Y) :
    Nonempty (DemandInterpretation.Map one two map) ↔
      Nonempty (DemandInterpretation.Map
        (cast (congrArg (fun sig => Rows (C := C) sig X) same) one)
        (cast (congrArg (fun sig => Rows (C := C) sig Y) same) two) map) := by
  cases same
  exact Iff.rfl

theorem strict_on_branches_iff :
    Nonempty (DemandInterpretation.Map source target f) ↔
      Nonempty (DemandInterpretation.Map (leftRows left right reads guards source)
        (leftRows left right reads guards target) f) ∧
      Nonempty (DemandInterpretation.Map (rightRows left right reads guards source)
        (rightRows left right reads guards target) f) :=
  (strict_exists_iff left right reads guards).trans (and_congr
    (strict_cast_iff (left_signature left right reads guards) _ _ f)
    (strict_cast_iff (right_signature left right reads guards) _ _ f))

/-- The relative free batch is initial against compatible full branch
    pairs, with strict preservation checked using the two exact
    restrictions of one and the same diagram map. -/
theorem initial_over_full_pairs (seed : earlier.Rows X) (one : left.next.Rows Y) (two : right.next.Rows Y)
    (oneFull : left.next.Full one) (twoFull : right.next.Full two) (same : left.reduct one = right.reduct two)
    (base : DiagramMap X Y) (keepsSeed : DemandInterpretation.Map seed (left.reduct one) base) :
    let completed := AcceptedModel.rows (Merged).accepted seed
    let completedLeft := leftRows left right reads guards completed
    let completedRight := rightRows left right reads guards completed
    ∃ map : DiagramMap (AcceptedModel.Free (Merged).accepted seed) Y,
      Nonempty (DemandInterpretation.Map completedLeft one map) ∧
      Nonempty (DemandInterpretation.Map completedRight two map) ∧
      composeMap (AcceptedModel.unit (Merged).accepted seed) map = base ∧
      ∀ other, Nonempty (DemandInterpretation.Map completedLeft one other) →
        Nonempty (DemandInterpretation.Map completedRight two other) →
        composeMap (AcceptedModel.unit (Merged).accepted seed) other = base → other = map := by
  let joint := glueRows left right reads guards one two
  let atLeft := left_glue left right reads guards one two
  let atRight := right_glue left right reads guards one two same
  have full : (Merged).next.Full joint := (actual_full_iff left right reads guards joint).mpr
    ⟨atLeft.symm ▸ oneFull, atRight.symm ▸ twoFull⟩
  have reduct : (Merged).reduct joint = left.reduct one :=
    (left_reduct left right reads guards joint).symm.trans (congrArg left.reduct atLeft)
  obtain ⟨map, strict, agrees, unique⟩ := Relative.initial
    (whole := (Merged).accepted.scope) (guards := (Merged).accepted.guards)
    joint full.1 full.2 base (reduct.symm ▸ keepsSeed)
  obtain ⟨onLeft, onRight⟩ := (strict_on_branches_iff left right reads guards).mp strict
  refine ⟨map, atLeft ▸ onLeft, atRight ▸ onRight, agrees, ?_⟩
  intro other leftStrict rightStrict agrees
  obtain ⟨combined⟩ := (strict_on_branches_iff left right reads guards).mpr
    ⟨atLeft.symm ▸ leftStrict, atRight.symm ▸ rightStrict⟩
  exact unique other combined agrees

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction.BinaryRawMerge
