import CubicalSignatureAppendedComputationSemantics

namespace NatCubical.Glue.Sections.SignatureSequentialComputationSemantics

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction
open SignatureComputedBatches (Batch)
open LedgerIteration ScheduledTarget
open DeclarativeRaw.Named (Names)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}

set_option hygiene false in
local notation "StageType" => AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq

/-- Every step retains the actual accepted append and the assignments
made at its fresh generated operations on the original seed carrier. -/
inductive Chain (X : Diagram.{m,m,m} J) (original : StageType) : StageType → Type (m+1) where
  | nil : Chain X original original
  | snoc {middle : StageType} (before : Chain X original middle)
      (step : AdaptiveSequential.Step middle) (batch : Batch step.next.compiled X)
      (fresh : SignatureAppendedComputationSemantics.FreshOnly step batch) : Chain X original step.next

namespace Chain

variable {X Y : Diagram.{m,m,m} J} {original final : StageType}

def raw : ∀ {last : StageType}, Chain X original last → AdaptiveSequential.Chain original last
  | _, .nil => .nil
  | _, .snoc before step _ _ => .snoc (raw before) step

variable (seed : original.Rows X)

/-- Widen the preceding rows and retain each step's actual computation
cubes and exact assigned input tuples at its fresh operations. -/
noncomputable def assignedRows : ∀ {last : StageType}, Chain X original last → last.Rows X
  | _, .nil => seed
  | _, .snoc before step batch _ =>
    SignatureAppendedComputationSemantics.seed step (assignedRows before) batch

/-- The assignments of each step are read in the reduct to that step,
with the actual namespace and operation witnesses. -/
noncomputable def Realizes : ∀ {last : StageType}, Chain X original last → last.Rows Y → DiagramMap X Y → Prop
  | _, .nil, _, _ => True
  | _, .snoc before step batch _, target, map =>
    Realizes before (step.reduct target) map ∧ ∀ site point, ∃ row, batch.Realizes target map site point row

private theorem inherited_seed_iff {middle : StageType} (step : AdaptiveSequential.Step middle)
    (prior : middle.Rows X) (target : step.next.Rows Y) (map : DiagramMap X Y) :
    Nonempty (DemandInterpretation.Map (step.seedRows prior) target map) ↔
      Nonempty (DemandInterpretation.Map prior (step.reduct target) map) :=
  ⟨fun ⟨rows⟩ => ⟨(step.reduct_seedRows prior) ▸ step.restrictMap rows⟩,
    fun ⟨rows⟩ => ⟨step.extendSeedMap rows⟩⟩

/-- A strict reading of the accumulated seed is exactly a reading of
the original rows and of all the assigned cubes in the chain. -/
theorem assigned_iff (chain : Chain X original final) (target : final.Rows Y) (map : DiagramMap X Y) :
    Nonempty (DemandInterpretation.Map (chain.assignedRows seed) target map) ↔
      Nonempty (DemandInterpretation.Map seed (chain.raw.reduct target) map) ∧ chain.Realizes target map := by
  induction chain with
  | nil => simp [assignedRows, raw, AdaptiveSequential.Chain.reduct, Realizes]
  | snoc before step batch _ ih =>
    change Nonempty (DemandInterpretation.Map (batch.adjoin (step.seedRows (before.assignedRows seed))) target map) ↔
      Nonempty (DemandInterpretation.Map seed (before.raw.reduct (step.reduct target)) map) ∧
        before.Realizes (step.reduct target) map ∧ ∀ site point, ∃ row, batch.Realizes target map site point row
    exact (batch.interpretation_iff (step.seedRows (before.assignedRows seed)) target map).trans
      ((and_congr ((inherited_seed_iff step (before.assignedRows seed) target map).trans (ih (step.reduct target))) Iff.rfl).trans
        and_assoc)

variable (chain : Chain X original final)

noncomputable abbrev Free := final.compiled.Free (chain.assignedRows seed)
noncomputable abbrev rows := final.compiled.freeRows (chain.assignedRows seed)
noncomputable abbrev unit := final.compiled.unit (chain.assignedRows seed)

theorem free_full : final.Full (chain.rows seed) :=
  final.compiled.free_is_source_model (chain.assignedRows seed)

theorem free_separated : RowImage.Separated (chain.rows seed) :=
  final.compiled.free_separated (chain.assignedRows seed)

/-- For the specified carrier map, the terminal free model exists
strictly over exactly the original rows and all computed assignments. -/
theorem factor_iff (target : final.Rows Y) (full : final.Full target)
    (separated : RowImage.Separated target) (map : DiagramMap X Y) :
    (∃ extension : RowImage.Strict (chain.rows seed) target, composeMap (chain.unit seed) extension.1 = map) ↔
      Nonempty (DemandInterpretation.Map seed (chain.raw.reduct target) map) ∧ chain.Realizes target map := by
  rw [← chain.assigned_iff seed target map]
  constructor
  · rintro ⟨extension, factors⟩
    exact ⟨factors ▸ composeRows (final.compiled.unitRows (chain.assignedRows seed)) extension.2⟩
  · rintro ⟨seedMap⟩
    obtain ⟨extension, factors, _⟩ :=
      final.compiled.free_strict_initial (chain.assignedRows seed) target full separated ⟨map, seedMap⟩
    exact ⟨extension, congrArg Sigma.fst factors⟩

theorem factor_unique (target : final.Rows Y) (full : final.Full target)
    (separated : RowImage.Separated target)
    {first next : RowImage.Strict (chain.rows seed) target}
    (same : composeMap (chain.unit seed) first.1 = composeMap (chain.unit seed) next.1) : first = next := by
  let included : RowImage.Strict (chain.assignedRows seed) (chain.rows seed) :=
    ⟨chain.unit seed, final.compiled.unitRows (chain.assignedRows seed)⟩
  obtain ⟨canonical, _, unique⟩ :=
    final.compiled.free_strict_initial (chain.assignedRows seed) target full separated (included.thenMap next)
  exact (unique first (RowImage.Strict.ext separated same)).trans (unique next rfl).symm

section Concatenation

variable {middle : StageType}

def concat (before : Chain X original middle) : ∀ {last : StageType}, Chain X middle last → Chain X original last
  | _, .nil => before
  | _, .snoc additional step batch fresh => .snoc (concat before additional) step batch fresh

theorem raw_concat (before : Chain X original middle) (after : Chain X middle final) :
    (before.concat after).raw = before.raw.concat after.raw := by
  induction after with
  | nil => rfl
  | snoc after step _ _ ih => exact congrArg (fun chain => AdaptiveSequential.Chain.snoc chain step) ih

/-- Concatenation transports each accumulated batch at the same
operation and leaves its chosen inputs and output cubes intact. -/
theorem assignedRows_concat (before : Chain X original middle) (after : Chain X middle final) :
    (before.concat after).assignedRows seed = after.assignedRows (before.assignedRows seed) := by
  induction after with
  | nil => rfl
  | snoc after step batch _ ih =>
    exact congrArg (fun rows => SignatureAppendedComputationSemantics.seed step rows batch) ih

end Concatenation

end Chain

section EarlierStages

variable {X : Diagram.{m,m,m} J} {original : StageType}

/-- A stage position is a path back through the actual accepted
history, with both its prefix and its remaining append chain. -/
inductive Earlier : ∀ {last : StageType}, Chain X original last → StageType → Type (m+1) where
  | here {last : StageType} (history : Chain X original last) : Earlier history last
  | retained {middle : StageType} {before : Chain X original middle}
      {step : AdaptiveSequential.Step middle} {batch : Batch step.next.compiled X}
      {fresh : SignatureAppendedComputationSemantics.FreshOnly step batch} {chosen : StageType}
      (position : Earlier before chosen) : Earlier (.snoc before step batch fresh) chosen

namespace Earlier

def beforeConcat {middle : StageType} (before : Chain X original middle) :
    ∀ {last : StageType} (after : Chain X middle last), Earlier (before.concat after) middle
  | _, .nil => .here before
  | _, .snoc additional _ _ _ => .retained (beforeConcat before additional)

def prefixChain : ∀ {last chosen : StageType} {history : Chain X original last},
    Earlier history chosen → Chain X original chosen
  | _, _, _, .here whole => whole
  | _, _, _, .retained before => prefixChain before

def suffix : ∀ {last chosen : StageType} {history : Chain X original last},
    Earlier history chosen → AdaptiveSequential.Chain chosen last
  | _, _, _, .here _ => .nil
  | _, _, _, .retained (step := step) before => .snoc (suffix before) step

theorem beforeConcat_prefix {middle last : StageType} (before : Chain X original middle) (after : Chain X middle last) :
    (beforeConcat before after).prefixChain = before := by
  induction after with
  | nil => rfl
  | snoc _ _ _ _ ih => exact ih

theorem beforeConcat_suffix {middle last : StageType} (before : Chain X original middle) (after : Chain X middle last) :
    (beforeConcat before after).suffix = after.raw := by
  induction after with
  | nil => rfl
  | snoc _ step _ _ ih => exact congrArg (fun chain => AdaptiveSequential.Chain.snoc chain step) ih

theorem decomposes {last chosen : StageType} {history : Chain X original last} (position : Earlier history chosen) :
    position.prefixChain.raw.concat position.suffix = history.raw := by
  induction position with
  | here => rfl
  | retained before earlier =>
    exact congrArg (fun list => AdaptiveSequential.Chain.snoc list _) earlier

variable (seed : original.Rows X)

/-- Old assigned rows at any chosen stage retain their full input and
output data, along the actual suffix into the accumulated seed. -/
noncomputable def assignedMap : ∀ {last chosen : StageType} {history : Chain X original last}
    (position : Earlier history chosen),
    DemandInterpretation.Map (position.prefixChain.assignedRows seed)
      (position.suffix.reduct (history.assignedRows seed)) (RowImage.identity X)
  | _, _, _, .here _ => ⟨fun row => row, fun _ _ => rfl, fun _ => rfl⟩
  | _, _, _, .retained (before := previous) (step := step) (batch := batch) before =>
    composeRows (assignedMap before)
      (before.suffix.restrictMap (SignatureAppendedComputationSemantics.priorOnSeed step (previous.assignedRows seed) batch))

variable {final chosen : StageType} {history : Chain X original final} (position : Earlier history chosen)

noncomputable def assignedOnFree :
    DemandInterpretation.Map (position.prefixChain.assignedRows seed) (position.suffix.reduct (history.rows seed))
      (history.unit seed) :=
  composeRows (position.assignedMap seed)
    (position.suffix.restrictMap (final.compiled.unitRows (history.assignedRows seed)))

/-- The free model at the earlier stage maps into the terminal reduct
over its exact assigned rows. The strict map, including all row
witnesses, is unique over those assignments. -/
theorem free_extension :
    let before := position.prefixChain
    let target := position.suffix.reduct (history.rows seed)
    ∃ into : RowImage.Strict (before.rows seed) target,
      RowImage.Strict.thenMap (⟨before.unit seed, chosen.compiled.unitRows (before.assignedRows seed)⟩ :
        RowImage.Strict (before.assignedRows seed) (before.rows seed)) into =
        ⟨history.unit seed, position.assignedOnFree seed⟩ ∧
      ∀ other : RowImage.Strict (before.rows seed) target,
        RowImage.Strict.thenMap (⟨before.unit seed, chosen.compiled.unitRows (before.assignedRows seed)⟩ :
          RowImage.Strict (before.assignedRows seed) (before.rows seed)) other =
          ⟨history.unit seed, position.assignedOnFree seed⟩ → other = into :=
  chosen.compiled.free_strict_initial (position.prefixChain.assignedRows seed) _
    (position.suffix.reduct_full _ (history.free_full seed))
    (position.suffix.reduct_separated _ (history.free_separated seed))
    ⟨history.unit seed, position.assignedOnFree seed⟩

noncomputable def freeMap : RowImage.Strict (position.prefixChain.rows seed) (position.suffix.reduct (history.rows seed)) :=
  Classical.choose (position.free_extension seed)

theorem freeMap_on_seed :
    RowImage.Strict.thenMap (⟨position.prefixChain.unit seed, chosen.compiled.unitRows (position.prefixChain.assignedRows seed)⟩ :
      RowImage.Strict (position.prefixChain.assignedRows seed) (position.prefixChain.rows seed))
        (position.freeMap seed) = ⟨history.unit seed, position.assignedOnFree seed⟩ :=
  (Classical.choose_spec (position.free_extension seed)).1

theorem earlier_term_preserved {scope : DemandScope.{m,m,m} J} {i d}
    (env : scope.Env (position.prefixChain.Free seed)) (code : Signature.Code chosen.signature scope i d)
    (value : ((position.prefixChain.Free seed).carrier i).At d)
    (read : DemandTerm.Eval (position.prefixChain.rows seed) env (code.lower C) value) :
    DemandTerm.Eval (position.suffix.reduct (history.rows seed)) (env.map (position.freeMap seed).1)
      (code.lower C) (((position.freeMap seed).1.component i).apply value) :=
  read.map (position.freeMap seed).2

end Earlier

end EarlierStages

end NatCubical.Glue.Sections.SignatureSequentialComputationSemantics
