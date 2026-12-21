import CubicalSignatureIndexedRawMergeModels

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction.IndexedRawMerge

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

variable {earlier : StageType} {I : Type m} (branches : I → Step earlier)

set_option hygiene false in
local notation "Fresh" => headers (PointwiseAppend.IndexedBatch.headers_read (blocks branches) (declarations branches))
set_option hygiene false in
local notation "Joined" => Table.appendChecked earlier.table (table branches) sorts earlier.compiled.headers Fresh

variable {policy : DeclarativeRaw.Named.Source.GuardPolicy (sig := (Joined).signature) C}
  {overlaps : SharedPolicy.SharedSupport earlier.compiled.headers Fresh Assembly.classical Assembly.classical_complete
    (earlier.policy earlier.compiled.headers)} {coverage : SharedPolicy.Coverage}
  (reads : (request branches policy overlaps coverage).NewReadings)
  (guards : (request branches policy overlaps coverage).Demands reads)

set_option hygiene false in
local notation "Merged" => accepted branches reads guards
set_option hygiene false in
local notation "Lift" => branchRoot branches reads guards

variable {X Y : Diagram.{m,m,m} J} {source : (Merged).next.Rows X}
  {target : (Merged).next.Rows Y} {map : DiagramMap X Y}

private abbrev Rows (signature : Signature J) (Z : Diagram.{m,m,m} J) :=
  DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.profile C) Z

abbrev OldStrict (source : (Merged).next.Rows X) (target : (Merged).next.Rows Y) (map : DiagramMap X Y) :=
  DemandInterpretation.Map ((Merged).reduct source) ((Merged).reduct target) map

abbrev BranchStrict (i : I) (source : (Merged).next.Rows X) (target : (Merged).next.Rows Y) (map : DiagramMap X Y) :=
  DemandInterpretation.Map
    (OperationReindex.records (Merged).next.signature (Lift i) source)
    (OperationReindex.records (Merged).next.signature (Lift i) target) map

private theorem map_eq {signature : Signature J} {one : Rows (C := C) signature X} {two : Rows (C := C) signature Y}
    {first next : DemandInterpretation.Map one two map}
    (agrees : ∀ (op : signature.Operation) record, first.row (op := op) record = next.row (op := op) record) :
    first = next := by
  cases first with
  | mk first inputs outputs =>
    cases next with
    | mk next otherInputs otherOutputs =>
      have same : @first = @next := funext (fun op => funext (agrees op))
      cases same
      rfl

/-- Each new operation draws its row function from its own branch.
    Original operations use the given original map, including when
    the index type has no branches. -/
def glueStrict (old : OldStrict branches reads guards source target map)
    (all : ∀ i, BranchStrict branches reads guards i source target map) : DemandInterpretation.Map source target map where
  row {op} record := by
    rcases op with ⟨root | ⟨branch, root⟩, choice⟩
    · exact old.row (op := ⟨root, choice⟩) record
    · exact (all branch).row (op := ⟨Sum.inr root, choice⟩) record
  input {op} record slot := by
    rcases op with ⟨root | ⟨branch, root⟩, choice⟩
    · exact old.input (op := ⟨root, choice⟩) record slot
    · exact (all branch).input (op := ⟨Sum.inr root, choice⟩) record slot
  output {op} record := by
    rcases op with ⟨root | ⟨branch, root⟩, choice⟩
    · exact old.output (op := ⟨root, choice⟩) record
    · exact (all branch).output (op := ⟨Sum.inr root, choice⟩) record

noncomputable def restrictOldStrict (strict : DemandInterpretation.Map source target map) :
    OldStrict branches reads guards source target map :=
  (Merged).restrictMap strict

noncomputable def restrictBranchStrict (i : I) (strict : DemandInterpretation.Map source target map) :
    BranchStrict branches reads guards i source target map :=
  OperationReindex.rowMap (Merged).next.signature (Lift i) source strict

def AgreeOnOld (old : OldStrict branches reads guards source target map)
    (all : ∀ i, BranchStrict branches reads guards i source target map) : Prop :=
  ∀ (i : I) (op : earlier.signature.Operation) (row : ((Merged).reduct source).Row op),
    old.row (op := op) row = (all i).row (op := ⟨Sum.inl op.1, op.2⟩) row

theorem old_glue (old : OldStrict branches reads guards source target map)
    (all : ∀ i, BranchStrict branches reads guards i source target map) :
    restrictOldStrict branches reads guards (glueStrict branches reads guards old all) = old := by
  apply map_eq
  rintro ⟨root, choice⟩ record
  rfl

theorem branch_glue (old : OldStrict branches reads guards source target map)
    (all : ∀ i, BranchStrict branches reads guards i source target map)
    (agrees : AgreeOnOld branches reads guards old all) (i : I) :
    restrictBranchStrict branches reads guards i (glueStrict branches reads guards old all) = all i := by
  apply map_eq
  rintro ⟨root | root, choice⟩ record
  · exact agrees i ⟨root, choice⟩ record
  · rfl

theorem glue_restricted_strict (strict : DemandInterpretation.Map source target map) :
    glueStrict branches reads guards (restrictOldStrict branches reads guards strict)
      (fun i => restrictBranchStrict branches reads guards i strict) = strict := by
  apply map_eq
  rintro ⟨root | ⟨branch, root⟩, choice⟩ record <;> rfl

/-- Each specified row map is retained precisely when the branch maps
    agree with the specified old map. Uniqueness is of strict witnesses
    along the fixed underlying diagram map. -/
theorem strict_glue_iff (old : OldStrict branches reads guards source target map)
    (all : ∀ i, BranchStrict branches reads guards i source target map) :
    AgreeOnOld branches reads guards old all ↔
      ∃ glued : DemandInterpretation.Map source target map,
        restrictOldStrict branches reads guards glued = old ∧
        (∀ i, restrictBranchStrict branches reads guards i glued = all i) ∧
        ∀ other : DemandInterpretation.Map source target map,
          restrictOldStrict branches reads guards other = old →
          (∀ i, restrictBranchStrict branches reads guards i other = all i) → other = glued := by
  constructor
  · intro agrees
    refine ⟨glueStrict branches reads guards old all, old_glue branches reads guards old all,
      branch_glue branches reads guards old all agrees, ?_⟩
    intro other exactOld exactBranches
    have dataEq : (fun i => restrictBranchStrict branches reads guards i other) = all := funext exactBranches
    have recovers := glue_restricted_strict branches reads guards other
    rw [exactOld, dataEq] at recovers
    exact recovers.symm
  · rintro ⟨glued, rfl, exactBranches, _⟩ i op record
    rw [← exactBranches i]
    cases op
    rfl

/-- For existence of strict maps, branchwise witnesses and an original
    witness suffice, all along one and the same diagram map. -/
theorem strict_exists_iff :
    Nonempty (DemandInterpretation.Map source target map) ↔
      Nonempty (OldStrict branches reads guards source target map) ∧
      ∀ i, Nonempty (BranchStrict branches reads guards i source target map) := by
  constructor
  · rintro ⟨strict⟩
    exact ⟨⟨restrictOldStrict branches reads guards strict⟩,
      fun i => ⟨restrictBranchStrict branches reads guards i strict⟩⟩
  · rintro ⟨⟨old⟩, all⟩
    exact ⟨glueStrict branches reads guards old (fun i => Classical.choice (all i))⟩

private def oldFromBranch (i : I) (strict : BranchStrict branches reads guards i source target map) :
    OldStrict branches reads guards source target map where
  row {op} record := strict.row (op := ⟨Sum.inl op.1, op.2⟩) record
  input {op} record slot := strict.input (op := ⟨Sum.inl op.1, op.2⟩) record slot
  output {op} record := strict.output (op := ⟨Sum.inl op.1, op.2⟩) record

/-- When there is a branch, its old table already supplies the
    original strict witness for mere existence. -/
theorem strict_exists_inhabited_iff (present : Nonempty I) :
    Nonempty (DemandInterpretation.Map source target map) ↔
      ∀ i, Nonempty (BranchStrict branches reads guards i source target map) := by
  refine (strict_exists_iff branches reads guards).trans ⟨And.right, ?_⟩
  intro all
  obtain ⟨i⟩ := present
  obtain ⟨strict⟩ := all i
  exact ⟨⟨oldFromBranch branches reads guards i strict⟩, all⟩

/-- Gluing strict row functions commutes with composing along two
    diagram maps. At each operation the same branch supplies both maps. -/
theorem glueStrict_comp {Z : Diagram.{m,m,m} J} {destination : (Merged).next.Rows Z}
    {after : DiagramMap Y Z}
    (oldFirst : OldStrict branches reads guards source target map)
    (oldNext : OldStrict branches reads guards target destination after)
    (first : ∀ i, BranchStrict branches reads guards i source target map)
    (next : ∀ i, BranchStrict branches reads guards i target destination after) :
    glueStrict branches reads guards (composeRows oldFirst oldNext) (fun i => composeRows (first i) (next i)) =
      composeRows (glueStrict branches reads guards oldFirst first) (glueStrict branches reads guards oldNext next) := by
  apply map_eq
  rintro ⟨root | ⟨branch, root⟩, choice⟩ record <;> rfl

private theorem strict_cast_iff {before after : Signature J} (same : before = after)
    (one : Rows (C := C) before X) (two : Rows (C := C) before Y) (map : DiagramMap X Y) :
    Nonempty (DemandInterpretation.Map one two map) ↔
      Nonempty (DemandInterpretation.Map
        (cast (congrArg (fun sig => Rows (C := C) sig X) same) one)
        (cast (congrArg (fun sig => Rows (C := C) sig Y) same) two) map) := by
  cases same
  rfl

theorem strict_on_accepted_branches_iff :
    Nonempty (DemandInterpretation.Map source target map) ↔
      Nonempty (DemandInterpretation.Map ((Merged).reduct source) ((Merged).reduct target) map) ∧
      ∀ i, Nonempty (DemandInterpretation.Map (branchRows branches reads guards i source)
        (branchRows branches reads guards i target) map) :=
  (strict_exists_iff branches reads guards).trans
    (and_congr Iff.rfl (forall_congr' fun i => strict_cast_iff (branch_signature branches reads guards i) _ _ map))

/-- Relative initiality of the actual accepted batch holds with the
    strict map checked solely on the original and every actual branch.
    The original rows remain a full part of this test when I is empty. -/
theorem initial_on_full_restrictions (seed : earlier.Rows X) (joint : (Merged).next.Rows Y)
    (full : (Merged).next.Full joint) (base : DiagramMap X Y)
    (keepsSeed : DemandInterpretation.Map seed ((Merged).reduct joint) base) :
    let completed := AcceptedModel.rows (Merged).accepted seed
    ∃ chosen : DiagramMap (AcceptedModel.Free (Merged).accepted seed) Y,
      Nonempty (DemandInterpretation.Map ((Merged).reduct completed) ((Merged).reduct joint) chosen) ∧
      (∀ i, Nonempty (DemandInterpretation.Map (branchRows branches reads guards i completed)
        (branchRows branches reads guards i joint) chosen)) ∧
      composeMap (AcceptedModel.unit (Merged).accepted seed) chosen = base ∧
      ∀ other,
        Nonempty (DemandInterpretation.Map ((Merged).reduct completed) ((Merged).reduct joint) other) →
        (∀ i, Nonempty (DemandInterpretation.Map (branchRows branches reads guards i completed)
          (branchRows branches reads guards i joint) other)) →
        composeMap (AcceptedModel.unit (Merged).accepted seed) other = base → other = chosen := by
  obtain ⟨chosen, strict, agrees, unique⟩ := Relative.initial
    (whole := (Merged).accepted.scope) (guards := (Merged).accepted.guards) joint full.1 full.2 base keepsSeed
  obtain ⟨old, branch⟩ := (strict_on_accepted_branches_iff branches reads guards).mp strict
  refine ⟨chosen, old, branch, agrees, ?_⟩
  intro other originalMaps branchMaps agrees
  obtain ⟨combined⟩ := (strict_on_accepted_branches_iff branches reads guards).mpr ⟨originalMaps, branchMaps⟩
  exact unique other combined agrees

theorem strict_exists_empty_iff (empty : I → False) :
    Nonempty (DemandInterpretation.Map source target map) ↔
      Nonempty (DemandInterpretation.Map ((Merged).reduct source) ((Merged).reduct target) map) := by
  refine (strict_exists_iff branches reads guards).trans ⟨And.left, ?_⟩
  exact fun old => ⟨old, fun i => (empty i).elim⟩

/-- The relative comparison with a compatible family reads exactly the
    supplied original rows and all the supplied branch rows. -/
theorem initial_after_gluing (seed : earlier.Rows X) (old : earlier.Rows Y)
    (family : ∀ i : I, (branches i).next.Rows Y)
    (base : DiagramMap X Y) (keepsSeed : DemandInterpretation.Map seed old base)
    (glued : ∃ joint : (Merged).next.Rows Y, (Merged).next.Full joint ∧
      (Merged).reduct joint = old ∧
      ∀ i, branchRows branches reads guards i joint = family i) :
    let completed := AcceptedModel.rows (Merged).accepted seed
    ∃ chosen : DiagramMap (AcceptedModel.Free (Merged).accepted seed) Y,
      Nonempty (DemandInterpretation.Map ((Merged).reduct completed) old chosen) ∧
      (∀ i, Nonempty (DemandInterpretation.Map (branchRows branches reads guards i completed) (family i) chosen)) ∧
      composeMap (AcceptedModel.unit (Merged).accepted seed) chosen = base ∧
      ∀ other, Nonempty (DemandInterpretation.Map ((Merged).reduct completed) old other) →
        (∀ i, Nonempty (DemandInterpretation.Map (branchRows branches reads guards i completed) (family i) other)) →
        composeMap (AcceptedModel.unit (Merged).accepted seed) other = base → other = chosen := by
  obtain ⟨joint, full, oldEq, branchEq⟩ := glued
  obtain ⟨chosen, oldStrict, eachStrict, agrees, unique⟩ :=
    initial_on_full_restrictions branches reads guards seed joint full base (oldEq.symm ▸ keepsSeed)
  refine ⟨chosen, oldEq ▸ oldStrict, fun i => branchEq i ▸ eachStrict i, agrees, ?_⟩
  intro other keepOld keepBranches agrees
  exact unique other (oldEq.symm ▸ keepOld) (fun i => (branchEq i).symm ▸ keepBranches i) agrees

/-- Actual compatible full branch models admit the one strict
    relative factor of the common original assignment. -/
theorem initial_over_full_family (seed : earlier.Rows X) (old : earlier.Rows Y)
    (family : ∀ i : I, (branches i).next.Rows Y)
    (oldFull : earlier.Full old) (eachFull : ∀ i, (branches i).next.Full (family i))
    (compatible : ∀ i, (branches i).reduct (family i) = old)
    (base : DiagramMap X Y) (keepsSeed : DemandInterpretation.Map seed old base) :
    let completed := AcceptedModel.rows (Merged).accepted seed
    ∃ chosen : DiagramMap (AcceptedModel.Free (Merged).accepted seed) Y,
      Nonempty (DemandInterpretation.Map ((Merged).reduct completed) old chosen) ∧
      (∀ i, Nonempty (DemandInterpretation.Map (branchRows branches reads guards i completed) (family i) chosen)) ∧
      composeMap (AcceptedModel.unit (Merged).accepted seed) chosen = base ∧
      ∀ other, Nonempty (DemandInterpretation.Map ((Merged).reduct completed) old other) →
        (∀ i, Nonempty (DemandInterpretation.Map (branchRows branches reads guards i completed) (family i) other)) →
        composeMap (AcceptedModel.unit (Merged).accepted seed) other = base → other = chosen := by
  obtain ⟨joint, full, oldEq, branchEq, _⟩ :=
    actual_full_glue branches reads guards old family oldFull eachFull compatible
  exact initial_after_gluing branches reads guards seed old family base keepsSeed ⟨joint, full, oldEq, branchEq⟩

/-- With an empty index the only target model data and strictness
    conditions are those of the actual original certificate. -/
theorem initial_over_empty_family (empty : I → False) (seed : earlier.Rows X)
    (old : earlier.Rows Y) (oldFull : earlier.Full old)
    (base : DiagramMap X Y) (keepsSeed : DemandInterpretation.Map seed old base) :
    let completed := AcceptedModel.rows (Merged).accepted seed
    ∃ chosen : DiagramMap (AcceptedModel.Free (Merged).accepted seed) Y,
      Nonempty (DemandInterpretation.Map ((Merged).reduct completed) old chosen) ∧
      composeMap (AcceptedModel.unit (Merged).accepted seed) chosen = base ∧
      ∀ other, Nonempty (DemandInterpretation.Map ((Merged).reduct completed) old other) →
        composeMap (AcceptedModel.unit (Merged).accepted seed) other = base → other = chosen := by
  let family (i : I) : (branches i).next.Rows Y := (empty i).elim
  obtain ⟨chosen, chosenOld, _, agrees, unique⟩ := initial_over_full_family branches reads guards seed old family oldFull
    (fun i => (empty i).elim) (fun i => (empty i).elim) base keepsSeed
  exact ⟨chosen, chosenOld, agrees, fun other strict same => unique other strict (fun i => (empty i).elim) same⟩

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction.IndexedRawMerge
