import CubicalSignatureComponentRoofNerves

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedRowCoverage

open Signature LedgerIteration ConstructorCharts ScheduledTarget
open DeclarativeRaw.Named (Names)
open RoofLocalization (Model Strict)
open BrownDenominators (UniformLeg)
open ComponentRoofFactorization (ComponentProjection)
open ComponentRoofNerves (ComponentChart CoversRows)
open RoofNerves (RowSeparated)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} {header : Table.Checked sorts table}
  {body : Body (J := J) table} {I : Type m} {parts : I → Prefix (C := C) header body}
  (covers : Cover header body parts)

set_option hygiene false in
local notation "Models" => Model covers sortEq
set_option hygiene false in
local notation "ModelCat" => RoofLocalization.strictCategory covers sortEq
set_option hygiene false in
local notation "Operations" => header.signature.Operation
set_option hygiene false in
local notation "Profile" => header.signature.profile C
set_option hygiene false in
local notation "Tests" => ((stage (sortEq := sortEq) covers).written.domains.templates C)
set_option hygiene false in
local notation "Faces" => Cofibrations.original

variable {A B : Models} (arrow : (ModelCat).Hom A B)

/-- A particular input tuple in the source supports a row whenever
    its image agrees with a given row in the target. -/
def RowLiftsAt (op : Operations) : Prop :=
  ∀ (input : ((Profile).scopeOf op).Env A.carrier) (row : B.rows.Row op),
    (∀ slot, (input.map arrow.carrier) slot = B.rows.input row slot) →
    ∃ sourceRow : A.rows.Row op, ∀ slot, A.rows.input sourceRow slot = input slot

section Readback

variable {scope : DemandScope.{m,m,m} J} (allowed : Operations → Prop)

/-- Keep all called operations, including nested calls in the
    actual infinitary argument table, inside the permitted set. -/
def UsesOnly : ∀ {i d}, DemandTerm (Profile) scope i d → Prop
  | _, _, .var _ => True
  | _, _, .restrict _ term => UsesOnly term
  | _, _, .project _ term => UsesOnly term
  | _, _, .call op arguments => allowed op ∧ ∀ slot, UsesOnly (arguments slot)

def GuardUsesOnly (test : DemandTest (Profile) scope) : Prop :=
  match test with
  | .defined term => UsesOnly allowed term
  | .equal left right => UsesOnly allowed left ∧ UsesOnly allowed right

/-- An equality test is read by an injective observation in the
    specified sort and cube degree. Definedness needs no injectivity. -/
def InjectiveObservation (test : DemandTest (Profile) scope) : Prop := by
  cases test with
  | defined _ => exact True
  | @equal sort degree _ _ =>
    exact ∀ {first next : (A.carrier.carrier sort).At degree},
      (arrow.carrier.component sort).apply first = (arrow.carrier.component sort).apply next → first = next

/-- Lift a complete evaluation, not just the output cube. All
    constructor witnesses are rebuilt on the recursively lifted
    argument tuple. -/
theorem evaluate_reflect
    (known : ∀ op, allowed op → RowLiftsAt covers arrow op)
    (input : scope.Env A.carrier) {i d} {term : DemandTerm (Profile) scope i d}
    {value : (B.carrier.carrier i).At d}
    (evaluation : DemandTerm.Eval B.rows (input.map arrow.carrier) term value) :
    UsesOnly allowed term →
      ∃ sourceValue : (A.carrier.carrier i).At d,
        DemandTerm.Eval A.rows input term sourceValue ∧ (arrow.carrier.component i).apply sourceValue = value := by
  induction evaluation with
  | var name =>
    intro _
    exact ⟨input name,.var name,rfl⟩
  | restrict change evaluation ih =>
    intro support
    obtain ⟨lifted,reads,over⟩ := ih support
    exact ⟨_, .restrict change reads,
      ((arrow.carrier.component _).natural lifted change).symm.trans
        (congrArg (fun point => (B.carrier.carrier _).restrict point change) over)⟩
  | project move evaluation ih =>
    intro support
    obtain ⟨lifted,reads,over⟩ := ih support
    exact ⟨_, .project move reads,
      (arrow.carrier.commutes move lifted).symm.trans (congrArg (B.carrier.arrow move).apply over)⟩
  | @call op arguments row evaluations ih =>
    intro support
    let lifts := fun slot => ih slot (support.2 slot)
    let lifted := fun slot => Classical.choose (lifts slot)
    have original := fun slot => Classical.choose_spec (lifts slot)
    obtain ⟨constructed,admitted⟩ := known op support.1 lifted row (fun slot => (original slot).2)
    refine ⟨A.rows.output constructed, .call arguments constructed ?_, ?_⟩
    · intro slot
      rw [admitted slot]
      exact (original slot).1
    · have same : ∀ slot, B.rows.input (arrow.rows.row constructed) slot = B.rows.input row slot :=
        fun slot => (arrow.rows.input constructed slot).trans
          ((congrArg (arrow.carrier.component _).apply (admitted slot)).trans (original slot).2)
      exact (arrow.rows.output constructed).symm.trans (B.full.1.functional _ _ same)

theorem test_reflect (known : ∀ op, allowed op → RowLiftsAt covers arrow op)
    (input : scope.Env A.carrier) (test : DemandTest (Profile) scope)
    (support : GuardUsesOnly allowed test) (injective : InjectiveObservation covers arrow test)
    (holds : test.Holds B.rows (input.map arrow.carrier)) : test.Holds A.rows input := by
  cases test with
  | defined term =>
    obtain ⟨_,evaluation⟩ := holds
    obtain ⟨_,lifted,_⟩ := evaluate_reflect covers arrow allowed known input evaluation support
    exact ⟨_,lifted⟩
  | equal first next =>
    obtain ⟨_,left,right⟩ := holds
    obtain ⟨leftValue,leftEval,leftOver⟩ := evaluate_reflect covers arrow allowed known input left support.1
    obtain ⟨rightValue,rightEval,rightOver⟩ := evaluate_reflect covers arrow allowed known input right support.2
    have agrees : leftValue = rightValue := injective (leftOver.trans rightOver.symm)
    exact ⟨leftValue,leftEval,agrees.symm ▸ rightEval⟩

end Readback

/-- A schedule only orders calls mentioned in guards. Equality
    observations may be rigid at certain degrees while the rest of
    the model still has nontrivial fibres. -/
structure Schedule where
  before : Operations → Operations → Prop
  terminates : WellFounded before
  earlier : ∀ op check, GuardUsesOnly (fun called => before called op) ((Tests).test op check)
  injective : ∀ op check, InjectiveObservation covers arrow ((Tests).test op check)

namespace Schedule

variable (schedule : Schedule covers arrow)

include schedule

/-- Every lift of an admitted tuple is admitted. The actual guarded
    constructor evaluation proceeds by the given well-founded order. -/
theorem lifts_all (operation : Operations) : RowLiftsAt covers arrow operation := by
  induction operation using schedule.terminates.induction with
  | h op previous =>
    intro input row actual
    have same : input.map arrow.carrier = (fun slot => B.rows.input row slot) := funext actual
    apply A.full.1.eligible input
    intro guard
    have target :=
      (congrArg (((Tests).test op guard).Holds B.rows) same.symm).mp (B.full.1.reverse row guard)
    exact test_reflect covers arrow (fun called => schedule.before called op) previous input ((Tests).test op guard)
      (schedule.earlier op guard) (schedule.injective op guard) target

/-- The uniform certificate selects an actual preimage for each
    member of the input tuple. Guard reflection proves its admission. -/
theorem rowCoverage (uniform : UniformLeg arrow.carrier Faces) : CoversRows covers arrow := by
  intro op row
  let input : ((Profile).scopeOf op).Env A.carrier :=
    fun slot => (uniform _).contractedFibres.centre.apply (B.rows.input row slot)
  have over : ∀ slot, (input.map arrow.carrier) slot = B.rows.input row slot :=
    fun slot => (uniform _).contractedFibres.sectionAt (B.rows.input row slot)
  obtain ⟨constructed,valid⟩ := schedule.lifts_all covers arrow op input row over
  exact ⟨constructed,fun slot => (arrow.rows.input constructed slot).trans
    ((congrArg (arrow.carrier.component _).apply (valid slot)).trans (over slot))⟩

end Schedule

/-- Apply the actual all-degree roof comparison with guard lifting
    as the certificate for the component projection's row coverage. -/
def chartOfSchedule (reflection : ComponentProjection covers A)
    (separation : RowSeparated reflection.quotient.rows)
    (schedule : Schedule covers reflection.projection) : ComponentChart covers A :=
  ⟨reflection,schedule.rowCoverage covers reflection.projection (reflection.uniform covers),separation⟩

section SectionLifts

/-- The selected cube-natural sections need only commute with the
    structural projections actually mentioned in the guards. -/
structure InputSections where
  component : ∀ sort, Map (B.carrier.carrier sort) (A.carrier.carrier sort)
  split : ∀ sort {degree} (value : (B.carrier.carrier sort).At degree),
    (arrow.carrier.component sort).apply ((component sort).apply value) = value

namespace InputSections

noncomputable def ofUniform (fill : UniformLeg arrow.carrier Faces) : InputSections covers arrow where
  component sort := (fill sort).contractedFibres.centre
  split sort := (fill sort).contractedFibres.sectionAt

def ofDiagram (sectionMap : DiagramMap B.carrier A.carrier)
    (split : composeMap sectionMap arrow.carrier = CoverModels.identity B.carrier) :
    InputSections covers arrow where
  component := sectionMap.component
  split := by
    intro sort degree value
    exact congrArg (fun map : DiagramMap B.carrier B.carrier => (map.component sort).apply value) split

variable (sections : InputSections covers arrow)

/-- A supplied section rule preserves both the input tuple and the
    output cube of the original row. -/
def PreservesRow (op : Operations) : Prop :=
  ∀ row : B.rows.Row op, ∃ sourceRow : A.rows.Row op,
    (∀ slot, A.rows.input sourceRow slot =
      (sections.component _).apply (B.rows.input row slot)) ∧
    A.rows.output sourceRow = (sections.component _).apply (B.rows.output row)

variable {scope : DemandScope.{m,m,m} J}

def Supports : ∀ {i d}, DemandTerm (Profile) scope i d → Prop
  | _, _, .var _ => True
  | _, _, .restrict _ term => Supports term
  | _, degree, .project move term =>
    (∀ point : (B.carrier.carrier _).At degree,
      (A.carrier.arrow move).apply ((sections.component _).apply point) =
        (sections.component _).apply ((B.carrier.arrow move).apply point)) ∧ Supports term
  | _, _, .call op arguments => PreservesRow covers arrow sections op ∧ ∀ slot, Supports (arguments slot)

def SupportsGuard (test : DemandTest (Profile) scope) : Prop :=
  match test with
  | .defined term => Supports covers arrow sections term
  | .equal first next => Supports covers arrow sections first ∧ Supports covers arrow sections next

def liftInputs (input : scope.Env B.carrier) : scope.Env A.carrier :=
  fun slot => (sections.component _).apply (input slot)

/-- Reflection along a common section sends both readings of an
    equality test to literally the same lifted cube. No injectivity is
    needed for this route. -/
theorem evaluate (input : scope.Env B.carrier) {i d} {term : DemandTerm (Profile) scope i d}
    {value : (B.carrier.carrier i).At d}
    (evaluation : DemandTerm.Eval B.rows input term value) :
    Supports covers arrow sections term →
      DemandTerm.Eval A.rows (liftInputs covers arrow sections input) term ((sections.component i).apply value) := by
  induction evaluation with
  | var name =>
    intro _
    exact .var name
  | restrict change _ ih =>
    intro ready
    rw [← (sections.component _).natural]
    exact .restrict change (ih ready)
  | project move _ ih =>
    intro ready
    rw [← ready.1]
    exact .project move (ih ready.2)
  | @call op arguments row evaluations ih =>
    intro ready
    obtain ⟨own,inputs,output⟩ := ready.1 row
    rw [← output]
    apply DemandTerm.Eval.call arguments own
    intro slot
    rw [inputs slot]
    exact ih slot (ready.2 slot)

theorem test (input : scope.Env B.carrier) (test : DemandTest (Profile) scope)
    (support : SupportsGuard covers arrow sections test) (holds : test.Holds B.rows input) :
    test.Holds A.rows (liftInputs covers arrow sections input) := by
  cases test with
  | defined term =>
    obtain ⟨_,evaluation⟩ := holds
    exact ⟨_,evaluate covers arrow sections input evaluation support⟩
  | equal first next =>
    obtain ⟨_,left,right⟩ := holds
    exact ⟨_,evaluate covers arrow sections input left support.1,
      evaluate covers arrow sections input right support.2⟩

/-- Every guard lifts on the same joint input tuple. In particular
    independent argument preimages have not been chosen for the two
    sides of any equality. -/
theorem rowCoverage
    (support : ∀ op check, SupportsGuard covers arrow sections ((Tests).test op check)) :
    CoversRows covers arrow := by
  intro op row
  let input := fun slot => B.rows.input row slot
  let lifted := liftInputs covers arrow sections input
  obtain ⟨found,exactInput⟩ := A.full.1.eligible lifted (fun check =>
    test covers arrow sections input _ (support op check) (B.full.1.reverse row check))
  refine ⟨found,fun slot => ?_⟩
  exact (arrow.rows.input found slot).trans
    ((congrArg (arrow.carrier.component _).apply (exactInput slot)).trans
      (sections.split _ (B.rows.input row slot)))

/-- The call-free fragment automatically passes the section checks
    when the carrier section is a natural diagram map. -/
theorem structural_supported (sectionMap : DiagramMap B.carrier A.carrier)
    (split : composeMap sectionMap arrow.carrier = CoverModels.identity B.carrier)
    {i d} (term : DemandTerm (Profile) scope i d) :
    UsesOnly (fun _ => False) term →
      Supports covers arrow (ofDiagram covers arrow sectionMap split) term := by
  induction term with
  | var _ => intro _; trivial
  | restrict _ _ ih => exact ih
  | project move _ ih =>
    intro ready
    exact ⟨sectionMap.commutes move,ih ready⟩
  | call _ _ _ =>
    intro impossible
    exact impossible.1.elim

theorem structural_guard_supported (sectionMap : DiagramMap B.carrier A.carrier)
    (split : composeMap sectionMap arrow.carrier = CoverModels.identity B.carrier)
    (test : DemandTest (Profile) scope) (noCalls : GuardUsesOnly (fun _ => False) test) :
    SupportsGuard covers arrow (ofDiagram covers arrow sectionMap split) test := by
  cases test with
  | defined term => exact structural_supported covers arrow sectionMap split term noCalls
  | equal first next => exact ⟨structural_supported covers arrow sectionMap split first noCalls.1,
      structural_supported covers arrow sectionMap split next noCalls.2⟩

end InputSections

theorem structural_rowCoverage
    (sectionMap : DiagramMap B.carrier A.carrier)
    (split : composeMap sectionMap arrow.carrier = CoverModels.identity B.carrier)
    (structural : ∀ op check, GuardUsesOnly (fun _ => False) ((Tests).test op check)) :
    CoversRows covers arrow :=
  InputSections.rowCoverage covers arrow (InputSections.ofDiagram covers arrow sectionMap split)
    (fun op check => InputSections.structural_guard_supported covers arrow sectionMap split _
      (structural op check))

end SectionLifts

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedRowCoverage
