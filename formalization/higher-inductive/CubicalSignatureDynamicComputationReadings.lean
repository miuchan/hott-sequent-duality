import CubicalSignatureAppendedComputationSemantics
import CubicalSignatureSequentialMethodAlignment

namespace NatCubical.Glue.Sections.SignatureDynamicComputationReadings

open PrincipalMatching PrincipalMatching.DecodedConstructors
open PrincipalMatching.DecodedConstructors.ProfileCompiler
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction
open SignatureIntrinsicBoundaries (Symbolic)
open SignatureComputedBatches (Batch)
open LedgerIteration ScheduledTarget
open DeclarativeRaw.Named (Names)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}

set_option hygiene false in
local notation "Stage" => AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq

variable {earlier : Stage} (step : AdaptiveSequential.Step earlier)

/-- A fresh assignment is specified by checked terms of the preceding
stage. All input expressions and the output expression can use the
same actual typed local context, including inherited generated rows. -/
structure TermFamily where
  Site : Type m
  Parameter : Site → Type m
  operation : Site → step.next.signature.Operation
  fresh : ∀ site, ∃ root : step.request.Root, (operation site).1 = Sum.inr root
  scope : ∀ site, Parameter site → DemandScope.{m,m,m} J
  names : ∀ site point, Names VarLabel (scope site point).Variable
  argument : ∀ site point (slot : (step.next.signature.head (operation site)).inputs.scope.Variable),
    Symbolic earlier.compiled.headers (names site point)
      ((step.next.signature.head (operation site)).inputs.scope.sort slot)
      ((step.next.signature.head (operation site)).inputs.scope.cube slot)
  output : ∀ site point, Symbolic earlier.compiled.headers (names site point)
    (step.next.signature.head (operation site)).sort (step.next.signature.head (operation site)).cube

namespace TermFamily

variable {step} (terms : TermFamily step) {X Y : Diagram.{m,m,m} J}

abbrev Valuation (X : Diagram.{m,m,m} J) := ∀ site point, (terms.scope site point).Env X

def Valuation.map (valuation : terms.Valuation X) (map : DiagramMap X Y) : terms.Valuation Y :=
  fun site point => (valuation site point).map map

variable (rows : earlier.Rows X) (valuation : terms.Valuation X)

/-- All the cells in an assignment are produced by genuine evaluations
in the supplied intermediate model. -/
structure Readings where
  inputs : ∀ site, terms.Parameter site → (step.next.signature.head (terms.operation site)).inputs.scope.Env X
  value : ∀ site, terms.Parameter site →
    (X.carrier (step.next.signature.head (terms.operation site)).sort).At
      (step.next.signature.head (terms.operation site)).cube
  argumentRead : ∀ site point slot, DemandTerm.Eval rows (valuation site point)
    ((terms.argument site point slot).code.lower C) (inputs site point slot)
  outputRead : ∀ site point, DemandTerm.Eval rows (valuation site point)
    ((terms.output site point).code.lower C) (value site point)

/-- The exact semantic condition at the intermediate model for a
term-defined batch to be available. -/
def Available : Prop :=
  (∀ site point slot, ∃ cube, DemandTerm.Eval rows (valuation site point)
    ((terms.argument site point slot).code.lower C) cube) ∧
  (∀ site point, ∃ cube, DemandTerm.Eval rows (valuation site point)
    ((terms.output site point).code.lower C) cube)

/-- Typed guard proofs at the actual intermediate valuation suffice
to run every source expression of the new assignment. -/
def LicensedAt : Prop :=
  (∀ site point slot, (terms.argument site point slot).code.Licensed earlier.written.domains C
    (fun test => test.Holds rows (valuation site point))) ∧
  (∀ site point, (terms.output site point).code.Licensed earlier.written.domains C
    (fun test => test.Holds rows (valuation site point)))

theorem available_of_licensed (full : FullTarget rows (earlier.written.domains.templates C))
    (licensed : terms.LicensedAt rows valuation) :
    terms.Available rows valuation := by
  refine ⟨fun site point slot => ?_, fun site point => ?_⟩
  · exact ((licensed.1 site point slot).lower earlier.written.domains (fun _ known => known)).evaluate
      full (valuation site point) (fun _ known => known)
  · exact ((licensed.2 site point).lower earlier.written.domains (fun _ known => known)).evaluate
      full (valuation site point) (fun _ known => known)

namespace Readings

variable {terms rows valuation}

theorem available (selected : terms.Readings rows valuation) : terms.Available rows valuation :=
  ⟨fun site point slot => ⟨_, selected.argumentRead site point slot⟩,
    fun site point => ⟨_, selected.outputRead site point⟩⟩

noncomputable def ofAvailable (available : terms.Available rows valuation) : terms.Readings rows valuation where
  inputs site point slot := Classical.choose (available.1 site point slot)
  value site point := Classical.choose (available.2 site point)
  argumentRead site point slot := Classical.choose_spec (available.1 site point slot)
  outputRead site point := Classical.choose_spec (available.2 site point)

theorem unique (functional : TargetEvaluation.Functional rows)
    (first next : terms.Readings rows valuation) : first = next := by
  have identicalInputs : first.inputs = next.inputs := by
    funext site point slot
    exact TargetEvaluation.unique rows (valuation site point) functional _
      (first.argumentRead site point slot) (next.argumentRead site point slot)
  have identicalValues : first.value = next.value := by
    funext site point
    exact TargetEvaluation.unique rows (valuation site point) functional _
      (first.outputRead site point) (next.outputRead site point)
  rcases first with ⟨firstInputs, firstValues, _, _⟩
  rcases next with ⟨nextInputs, nextValues, _, _⟩
  cases identicalInputs
  cases identicalValues
  rfl

def batch (selected : terms.Readings rows valuation) : Batch step.next.compiled X where
  Site := terms.Site
  Parameter := terms.Parameter
  operation := terms.operation
  inputs := selected.inputs
  value := selected.value

theorem batch_fresh (selected : terms.Readings rows valuation) :
    SignatureAppendedComputationSemantics.FreshOnly step selected.batch :=
  terms.fresh

end Readings

/-- Collect every evaluation from the actual preceding model without
an enumeration of the site's dependent parameter or argument families. -/
noncomputable def read : Option (terms.Readings rows valuation) := by
  classical
  exact if proved : terms.Available rows valuation then some (Readings.ofAvailable proved) else none

theorem read_iff : (terms.read rows valuation).isSome ↔ terms.Available rows valuation := by
  classical
  unfold read
  split <;> simp_all

theorem read_replay (functional : TargetEvaluation.Functional rows) (selected : terms.Readings rows valuation) :
    terms.read rows valuation = some selected := by
  classical
  unfold read
  rw [dite_eq_left selected.available]
  exact congrArg some (Readings.unique functional _ _)

theorem read_licensed (full : FullTarget rows (earlier.written.domains.templates C))
    (licensed : terms.LicensedAt rows valuation) :
    (terms.read rows valuation).isSome :=
  (terms.read_iff rows valuation).mpr (terms.available_of_licensed rows valuation full licensed)

noncomputable def readFree (seed : earlier.Rows X)
    (valuation : terms.Valuation (earlier.compiled.Free seed)) :
    Option (terms.Readings (earlier.compiled.freeRows seed) valuation) :=
  terms.read (earlier.compiled.freeRows seed) valuation

theorem readFree_replay (seed : earlier.Rows X) {valuation : terms.Valuation (earlier.compiled.Free seed)}
    (selected : terms.Readings (earlier.compiled.freeRows seed) valuation) :
    terms.readFree seed valuation = some selected :=
  terms.read_replay _ _ (earlier.compiled.free_is_source_model seed).1.functional selected

/-- A row at the new operation realizes the dynamic terms when its
actual inputs and output equal their evaluations in the inherited
reduct at the given lexical valuation. -/
def RowComputes (target : step.next.Rows Y) (val : terms.Valuation Y)
    (site : terms.Site) (point : terms.Parameter site) (row : target.Row (terms.operation site)) : Prop :=
  (∀ slot, DemandTerm.Eval (step.reduct target) (val site point)
    ((terms.argument site point slot).code.lower C) (target.input row slot)) ∧
  DemandTerm.Eval (step.reduct target) (val site point)
    ((terms.output site point).code.lower C) (target.output row)

/-- The same exact test can use the checked widened syntax in the new
model. The original variable scope and valuation are retained. -/
def WidenedRowComputes (target : step.next.Rows Y) (val : terms.Valuation Y)
    (site : terms.Site) (point : terms.Parameter site) (row : target.Row (terms.operation site)) : Prop :=
  (∀ slot, DemandTerm.Eval target (val site point)
    ((SignatureAppendedMethodAlignment.inheritedSymbolic step (terms.argument site point slot)).code.lower C)
    (target.input row slot)) ∧
  DemandTerm.Eval target (val site point)
    ((SignatureAppendedMethodAlignment.inheritedSymbolic step (terms.output site point)).code.lower C)
    (target.output row)

theorem rowComputes_iff_widened (target : step.next.Rows Y) (val : terms.Valuation Y)
    (site : terms.Site) (point : terms.Parameter site) (row : target.Row (terms.operation site)) :
    terms.RowComputes target val site point row ↔ terms.WidenedRowComputes target val site point row :=
  and_congr
    (forall_congr' fun slot => SignatureAppendedMethodAlignment.inheritedSymbolic_evaluates step target
      (terms.argument site point slot) (val site point) (target.input row slot))
    (SignatureAppendedMethodAlignment.inheritedSymbolic_evaluates step target
      (terms.output site point) (val site point) (target.output row))

/-- Every newly assigned row is tested by the same written evaluations.
This depends only on the valuation and carrier map. -/
def Constraints (valuation : terms.Valuation X) (target : step.next.Rows Y) (map : DiagramMap X Y) : Prop :=
  ∀ site point, ∃ row, terms.RowComputes target (Valuation.map terms valuation map) site point row

section Transport

variable {Z : Diagram.{m,m,m} J}

/-- The tested row carries its exact inputs and output along an actual
model map. The old syntax remains in the restricted model. -/
theorem rowComputes_map {first : step.next.Rows Y} {last : step.next.Rows Z} {map : DiagramMap Y Z}
    (carries : DemandInterpretation.Map first last map) (val : terms.Valuation Y)
    (site : terms.Site) (point : terms.Parameter site) {row : first.Row (terms.operation site)}
    (computes : terms.RowComputes first val site point row) :
    terms.RowComputes last (Valuation.map terms val map) site point (carries.row row) := by
  have prior := step.restrictMap carries
  exact ⟨fun slot => (carries.input row slot).symm ▸ (computes.1 slot).map prior,
    (carries.output row).symm ▸ computes.2.map prior⟩

theorem constraints_map (valuation : terms.Valuation X)
    {first : step.next.Rows Y} {last : step.next.Rows Z} {map : DiagramMap Y Z}
    (carries : DemandInterpretation.Map first last map) (parameters : DiagramMap X Y)
    (initial : terms.Constraints valuation first parameters) :
    terms.Constraints valuation last (composeMap parameters map) := by
  intro site point
  obtain ⟨row, computes⟩ := initial site point
  exact ⟨carries.row row, terms.rowComputes_map carries (Valuation.map terms valuation parameters) site point computes⟩

end Transport

section LaterStages

open SignatureSequentialMethodAlignment (restrictRow widenRow restrict_widen_row widenSymbolic widenSymbolic_evaluates)

variable {terminal : Stage} (suffix : AdaptiveSequential.Chain step.next terminal)
  (target : terminal.Rows Y) (val : terms.Valuation Y)

noncomputable abbrev through : AdaptiveSequential.Chain earlier terminal :=
  (AdaptiveSequential.Chain.snoc .nil step).concat suffix

/-- In the terminal model the same actual row is viewed at its original
slot profile while the named terms have been widened through all
the intervening accepted headers. -/
def TerminalRowComputes (site : terms.Site) (point : terms.Parameter site)
    (row : target.Row (suffix.embedOperation (terms.operation site))) : Prop :=
  let observed := restrictRow suffix target (terms.operation site) row
  (∀ slot, DemandTerm.Eval target (val site point)
    ((widenSymbolic (through (step := step) suffix) (terms.argument site point slot)).code.lower C)
    ((suffix.reduct target).input observed slot)) ∧
  DemandTerm.Eval target (val site point)
    ((widenSymbolic (through (step := step) suffix) (terms.output site point)).code.lower C)
    ((suffix.reduct target).output observed)

theorem rowComputes_iff_terminal (site : terms.Site) (point : terms.Parameter site)
    (row : target.Row (suffix.embedOperation (terms.operation site))) :
    terms.RowComputes (suffix.reduct target) val site point (restrictRow suffix target (terms.operation site) row) ↔
      terms.TerminalRowComputes suffix target val site point row := by
  have reduct : (through (step := step) suffix).reduct target = step.reduct (suffix.reduct target) :=
    (AdaptiveSequential.Chain.snoc .nil step).concat_reduct suffix target
  have preserves {i : J.Obj} {d : Nat} (body : Symbolic earlier.compiled.headers (terms.names site point) i d)
      (value : (Y.carrier i).At d) :
      DemandTerm.Eval (step.reduct (suffix.reduct target)) (val site point) (body.code.lower C) value ↔
        DemandTerm.Eval target (val site point) ((widenSymbolic (through (step := step) suffix) body).code.lower C) value :=
    reduct ▸ widenSymbolic_evaluates (through (step := step) suffix) body target (val site point) value
  exact and_congr (forall_congr' fun slot => preserves (terms.argument site point slot) _)
    (preserves (terms.output site point) _)

/-- The dynamic constraints are equivalent to reads of the actual
terminal rows, at the recursively retained new operation. -/
theorem constraints_iff_terminal (valuation : terms.Valuation X) (map : DiagramMap X Y) :
    terms.Constraints valuation (suffix.reduct target) map ↔
      ∀ site point, ∃ row, terms.TerminalRowComputes suffix target (Valuation.map terms valuation map) site point row := by
  constructor
  · intro computed site point
    obtain ⟨row, reads⟩ := computed site point
    let terminalRow := widenRow suffix target (terms.operation site) row
    refine ⟨terminalRow, (terms.rowComputes_iff_terminal suffix target
      (Valuation.map terms valuation map) site point terminalRow).mp ?_⟩
    exact (restrict_widen_row suffix target (terms.operation site) row).symm ▸ reads
  · intro computed site point
    obtain ⟨row, reads⟩ := computed site point
    exact ⟨restrictRow suffix target (terms.operation site) row,
      (terms.rowComputes_iff_terminal suffix target
        (Valuation.map terms valuation map) site point row).mpr reads⟩

end LaterStages

namespace Readings

variable {terms rows valuation} (selected : terms.Readings rows valuation)

noncomputable abbrev nextSeed : step.next.Rows X :=
  SignatureAppendedComputationSemantics.seed step rows selected.batch

noncomputable abbrev freeRows : step.next.Rows (step.next.compiled.Free selected.nextSeed) :=
  step.next.compiled.freeRows selected.nextSeed

/-- The actual previous model embeds into the reduct of the new free
model over these freshly evaluated assignments. -/
noncomputable def priorUnit : RowImage.Strict rows (step.reduct selected.freeRows) :=
  ⟨step.next.compiled.unit selected.nextSeed, SignatureAppendedComputationSemantics.priorOnFree step rows selected.batch⟩

variable (target : step.next.Rows Y) (prior : RowImage.Strict rows (step.reduct target))

theorem mapped_argument (site : terms.Site) (point : terms.Parameter site)
    (slot : (step.next.signature.head (terms.operation site)).inputs.scope.Variable) :
    DemandTerm.Eval (step.reduct target) ((Valuation.map terms valuation prior.1) site point)
      ((terms.argument site point slot).code.lower C)
      ((prior.1.component _).apply (selected.inputs site point slot)) :=
  (selected.argumentRead site point slot).map prior.2

theorem mapped_output (site : terms.Site) (point : terms.Parameter site) :
    DemandTerm.Eval (step.reduct target) ((Valuation.map terms valuation prior.1) site point)
      ((terms.output site point).code.lower C)
      ((prior.1.component _).apply (selected.value site point)) :=
  (selected.outputRead site point).map prior.2

/-- A target row preserves the selected cubes exactly when it evaluates
the original terms at their transported local valuation. -/
theorem realizes_iff (full : step.next.Full target) (site : terms.Site) (point : terms.Parameter site)
    (row : target.Row (terms.operation site)) :
    selected.batch.Realizes target prior.1 site point row ↔
      terms.RowComputes target (Valuation.map terms valuation prior.1) site point row := by
  have functional : TargetEvaluation.Functional (step.reduct target) :=
    (step.reduct_full_target target full.1).functional
  constructor
  · rintro ⟨arguments, output⟩
    exact ⟨fun slot => (arguments slot).symm ▸ selected.mapped_argument target prior site point slot,
      output.symm ▸ selected.mapped_output target prior site point⟩
  · rintro ⟨arguments, output⟩
    exact ⟨fun slot => TargetEvaluation.unique _ _ functional _ (arguments slot)
      (selected.mapped_argument target prior site point slot),
      TargetEvaluation.unique _ _ functional _ output (selected.mapped_output target prior site point)⟩

theorem realizes_iff_widened (full : step.next.Full target) (site : terms.Site) (point : terms.Parameter site)
    (row : target.Row (terms.operation site)) :
    selected.batch.Realizes target prior.1 site point row ↔
      terms.WidenedRowComputes target (Valuation.map terms valuation prior.1) site point row :=
  (selected.realizes_iff target prior full site point row).trans
    (terms.rowComputes_iff_widened target (Valuation.map terms valuation prior.1) site point row)

theorem constraints_iff (full : step.next.Full target) :
    (∀ site point, ∃ row, selected.batch.Realizes target prior.1 site point row) ↔
      terms.Constraints valuation target prior.1 :=
  forall_congr' fun site => forall_congr' fun point =>
    exists_congr fun row => selected.realizes_iff target prior full site point row

/-- A chosen assignment has an actual row of the free successor and
its source expressions compute there in the exact widened scope. -/
theorem generated_computes (site : terms.Site) (point : terms.Parameter site) :
    terms.WidenedRowComputes selected.freeRows (Valuation.map terms valuation selected.priorUnit.1) site point
      (selected.batch.generatedRow (step.seedRows rows) site point) :=
  (selected.realizes_iff_widened selected.freeRows selected.priorUnit
    (step.next.compiled.free_is_source_model selected.nextSeed) site point _).mp
    (selected.batch.generated_exact (step.seedRows rows) site point)

noncomputable def restrictStrict (extension : RowImage.Strict selected.freeRows target) :
    RowImage.Strict (step.reduct selected.freeRows) (step.reduct target) :=
  ⟨extension.1, step.restrictMap extension.2⟩

/-- The exact strict extension over the previous model exists precisely
when the new rows satisfy their term-defined constraints. The previous
map is a map from the actual intermediate model. -/
theorem factor_iff (full : step.next.Full target) (separated : RowImage.Separated target) :
    (∃ extension : RowImage.Strict selected.freeRows target,
      selected.priorUnit.thenMap (selected.restrictStrict target extension) = prior) ↔
      terms.Constraints valuation target prior.1 := by
  have priorSeparated : RowImage.Separated (step.reduct target) :=
    (AdaptiveSequential.Chain.snoc .nil step).reduct_separated target separated
  constructor
  · rintro ⟨extension, factors⟩
    have carrier : composeMap (step.next.compiled.unit selected.nextSeed) extension.1 = prior.1 :=
      congrArg Sigma.fst factors
    have physical := (SignatureAppendedComputationSemantics.factor_iff step rows selected.batch
      target prior.1 full separated).mp ⟨extension, carrier⟩
    exact (selected.constraints_iff target prior full).mp physical.2
  · intro constraints
    have physical := (selected.constraints_iff target prior full).mpr constraints
    obtain ⟨extension, factors⟩ := (SignatureAppendedComputationSemantics.factor_iff step rows selected.batch
      target prior.1 full separated).mpr ⟨⟨prior.2⟩, physical⟩
    exact ⟨extension, RowImage.Strict.ext priorSeparated factors⟩

/-- The typed constraints give the universal strict extension and
identify every other strict map over exactly the same predecessor. -/
theorem strict_initial (full : step.next.Full target) (separated : RowImage.Separated target)
    (constraints : terms.Constraints valuation target prior.1) :
    ∃ extension : RowImage.Strict selected.freeRows target,
      selected.priorUnit.thenMap (selected.restrictStrict target extension) = prior ∧
      ∀ other : RowImage.Strict selected.freeRows target,
        selected.priorUnit.thenMap (selected.restrictStrict target other) = prior → other = extension := by
  obtain ⟨extension, factors⟩ := (selected.factor_iff target prior full separated).mpr constraints
  let inclusion : RowImage.Strict selected.nextSeed selected.freeRows :=
    ⟨step.next.compiled.unit selected.nextSeed, step.next.compiled.unitRows selected.nextSeed⟩
  obtain ⟨canonical, _, unique⟩ := step.next.compiled.free_strict_initial selected.nextSeed target full separated
    (inclusion.thenMap extension)
  refine ⟨extension, factors, fun other agrees => ?_⟩
  have sameCarrier : (inclusion.thenMap other).1 = (inclusion.thenMap extension).1 :=
    congrArg (fun arrow : RowImage.Strict rows (step.reduct target) => arrow.1) (agrees.trans factors.symm)
  exact (unique other (RowImage.Strict.ext separated sameCarrier)).trans (unique extension rfl).symm

/-- The same factorization test can inspect the genuinely retained
rows in any later accepted terminal model, using its widened methods. -/
theorem factor_iff_terminal {terminal : Stage} (suffix : AdaptiveSequential.Chain step.next terminal)
    (finalRows : terminal.Rows Y) (previous : RowImage.Strict rows (step.reduct (suffix.reduct finalRows)))
    (full : terminal.Full finalRows) (separated : RowImage.Separated finalRows) :
    (∃ extension : RowImage.Strict selected.freeRows (suffix.reduct finalRows),
      selected.priorUnit.thenMap (selected.restrictStrict (suffix.reduct finalRows) extension) = previous) ↔
      ∀ site point, ∃ row, terms.TerminalRowComputes suffix finalRows
        (Valuation.map terms valuation previous.1) site point row :=
  (selected.factor_iff (suffix.reduct finalRows) previous
    (suffix.reduct_full finalRows full) (suffix.reduct_separated finalRows separated)).trans
    (terms.constraints_iff_terminal suffix finalRows valuation previous.1)

end Readings

end TermFamily

end NatCubical.Glue.Sections.SignatureDynamicComputationReadings
