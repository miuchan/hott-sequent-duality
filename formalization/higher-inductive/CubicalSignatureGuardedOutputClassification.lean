import CubicalSignatureReplayDependencySynthesis

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedOutputClassification

open Signature LedgerIteration ConstructorCharts ScheduledTarget
open RawPrefixRecovery.Models (Rows)
open OperationalPathModels (Program Derives OutputComplete)
open OperationalInitiality (Agrees RowReplay interpreted replay_guard)
open ReplayDependencySynthesis (Depends GuardMentions guard_earlier_of_mentions
  accessible_of_completed accessible_of_guard_call replay_of_accessible)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {sig : Signature J} (written : Presentation sig) (program : Program sig C)
  {X : Diagram.{m,m,m} J}

set_option hygiene false in
local notation "P" => sig.profile C
set_option hygiene false in
local notation "Tests" => written.domains.templates C

/-- The part of the typed call graph used to build an admission. -/
def GuardDepends (called caller : sig.Operation) : Prop :=
  ∃ guard, GuardMentions called ((Tests).test caller guard)

variable (original : Rows (C := C) sig X) (full : FullTarget original (Tests)) (laws : Agrees program original)

include full laws in
/-- On an original row, a guard can be proved operationally exactly
when every operation mentioned by its guards has an accessible
whole call graph. There is no hypothesis on evaluation of its body. -/
theorem admitted_iff_accessible_dependencies {op : sig.Operation} (row : original.Row op) :
    Derives written program X (.admitted op (fun slot => original.input row slot)) ↔
      ∀ called, GuardDepends (C := C) written called op → Acc (Depends written program) called := by
  constructor
  · rintro admitted called ⟨guard, present⟩
    exact accessible_of_guard_call written program admitted (guard := guard) present
  · intro accessible
    exact .admit fun guard =>
      replay_guard written program original (Acc (Depends written program))
        (replay_of_accessible written program original full laws)
        ((Tests).test op guard)
        (guard_earlier_of_mentions _ _ (fun called present => accessible called ⟨guard, present⟩))
        (full.reverse row guard)

include full laws in
/-- Output completeness has an exact test relative to the full old
model. A dormant body cycle is harmless. An occupied operation whose
guards are operationally admissible must have an accessible body too. -/
theorem outputComplete_iff_accessible_when_admitted :
    OutputComplete written program X ↔
      ∀ op, Nonempty (original.Row op) →
        (∀ called, GuardDepends (C := C) written called op → Acc (Depends written program) called) →
        Acc (Depends written program) op := by
  constructor
  · rintro complete op ⟨row⟩ ready
    have admitted := (admitted_iff_accessible_dependencies written program original full laws row).mpr ready
    obtain ⟨_, calculated⟩ := complete op _ admitted
    exact accessible_of_completed written program admitted calculated
  · intro accessible op input admitted
    have checks : ∀ guard, ((Tests).test op guard).Holds original input :=
      interpreted written program original full laws admitted
    obtain ⟨row, inputs⟩ := full.eligible input checks
    have actual : (fun slot => original.input row slot) = input := funext inputs
    have originalAdmission : Derives written program X (.admitted op (fun slot => original.input row slot)) :=
      actual.symm ▸ admitted
    have ready := (admitted_iff_accessible_dependencies written program original full laws row).mp originalAdmission
    have replay := replay_of_accessible written program original full laws op
      (accessible op ⟨row⟩ ready) row
    exact ⟨original.output row, actual ▸ replay.2⟩

variable (complete : OutputComplete written program X)

include full laws complete in
/-- Actual output completeness allows recursion on guard edges
alone. The operational evaluator supplies the whole body, preserving
its original value by interpretation and uniqueness. -/
theorem replay_of_guardAccessible {op : sig.Operation} (accessible : Acc (GuardDepends (C := C) written) op) :
    ∀ row : original.Row op, RowReplay written program original op row := by
  induction accessible with
  | intro caller _ previous =>
    intro row
    let input := fun slot => original.input row slot
    have admitted : Derives written program X (.admitted caller input) :=
      .admit (fun guard => replay_guard written program original
        (fun called => GuardDepends (C := C) written called caller) previous
        ((Tests).test caller guard)
        (guard_earlier_of_mentions _ _ (fun _ present => ⟨guard, present⟩))
        (full.reverse row guard))
    obtain ⟨actual, evaluated⟩ := complete caller input admitted
    have checked : DemandTerm.Eval original input (program.body caller) actual :=
      interpreted written program original full laws evaluated
    have same := TargetEvaluation.unique original input full.functional (program.body caller) checked (laws row)
    exact ⟨admitted, same ▸ evaluated⟩

private theorem guardAccessible_of_accessible {op : sig.Operation} (accessible : Acc (Depends written program) op) :
    Acc (GuardDepends (C := C) written) op := by
  induction accessible with
  | intro caller _ previous =>
    exact Acc.intro caller fun called edge => previous called (.inr edge)

include full laws complete in
/-- In an inhabited operation of an output-complete model, the body
graph may be omitted from the accessibility test. At an uninhabited
operation the guard graph can be accessible even when the body loops. -/
theorem accessible_iff_guardAccessible_of_inhabited {op : sig.Operation} (inhabited : Nonempty (original.Row op)) :
    Acc (Depends written program) op ↔ Acc (GuardDepends (C := C) written) op := by
  refine ⟨guardAccessible_of_accessible written program, fun access => ?_⟩
  obtain ⟨row⟩ := inhabited
  have replay := replay_of_guardAccessible written program original full laws complete access row
  exact accessible_of_completed written program replay.1 replay.2

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedOutputClassification
