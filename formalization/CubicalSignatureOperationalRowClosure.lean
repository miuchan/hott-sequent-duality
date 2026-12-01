import CubicalSignatureOperationalInitiality

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalRowClosure

open Signature LedgerIteration ConstructorCharts ScheduledTarget
open RawPrefixRecovery.Models (Rows Full)
open OperationalPathModels (Program Derives OutputComplete records evaluation_iff guard_iff)
open OperationalInitiality (Agrees RowReplay)
open RecursivePathModels (Claim)

universe m

section Closure

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {sig : Signature J} (written : Presentation sig) (program : Program sig C)
  {X : Diagram.{m,m,m} J} (original : Rows (C := C) sig X)

set_option hygiene false in
local notation "P" => sig.profile C
set_option hygiene false in
local notation "Tests" => written.domains.templates C

/-- A dependency names the actual original row witness together with
    its typed operation. Operations may recur along distinct rows. -/
abbrev RowKey := (op : sig.Operation) × original.Row op

private def input (key : RowKey original) : ((P).scopeOf key.1).Env X :=
  fun slot => original.input key.2 slot

-- Restriction keeps all geometric values and changes only which
-- witnesses may be used during actual term formation.
def restricted (earlier : RowKey original → Prop) : Rows (C := C) sig X where
  Row op := {row : original.Row op // earlier ⟨op,row⟩}
  input row slot := original.input row.val slot
  output row := original.output row.val

def forget (earlier : RowKey original → Prop) :
    DemandInterpretation.Map (restricted original earlier) original (CoverModels.identity X) :=
  ⟨Subtype.val,fun _ _ => rfl,fun _ => rfl⟩

def includeRows {first next : RowKey original → Prop} (subset : ∀ key, first key → next key) :
    DemandInterpretation.Map (restricted original first) (restricted original next) (CoverModels.identity X) :=
  ⟨fun row => ⟨row.val,subset _ row.property⟩,fun _ _ => rfl,fun _ => rfl⟩

/-- The positive operator checks the actual original guards and the
    actual body using only the given earlier witnesses. -/
def Ready (earlier : RowKey original → Prop) (key : RowKey original) : Prop :=
  (∀ guard, ((Tests).test key.1 guard).Holds (restricted original earlier) (input original key)) ∧
    DemandTerm.Eval (restricted original earlier) (input original key) (program.body key.1)
      (original.output key.2)

theorem ready_mono {first next : RowKey original → Prop} (subset : ∀ key, first key → next key) {key : RowKey original}
    (ready : Ready written program original first key) : Ready written program original next key :=
  ⟨fun guard => DemandTest.holds_map (includeRows original subset) (ready.1 guard),
    ready.2.map (includeRows original subset)⟩

def Replayed (key : RowKey original) : Prop :=
  RowReplay written program original key.1 key.2

private def replayRestricted {earlier : RowKey original → Prop}
    (known : ∀ key, earlier key → Replayed written program original key) :
    DemandInterpretation.Map (restricted original earlier) (records written program X) (CoverModels.identity X) where
  row {op} row :=
    let replay := known ⟨op,row.val⟩ row.property
    ⟨fun slot => original.input row.val slot,original.output row.val,replay.1,replay.2⟩
  input _ _ := rfl
  output _ := rfl

theorem ready_replays {earlier : RowKey original → Prop}
    (known : ∀ key, earlier key → Replayed written program original key)
    {key : RowKey original} (ready : Ready written program original earlier key) :
    Replayed written program original key := by
  let move := replayRestricted written program original known
  refine ⟨.admit (fun guard => ?_),?_⟩
  · exact (OperationalPathModels.guard_iff written program (input original key) ((Tests).test key.1 guard)).mpr
      (DemandTest.holds_map move (ready.1 guard))
  · exact (OperationalPathModels.evaluation_iff written program (input original key) (program.body key.1)
      (original.output key.2)).mpr (ready.2.map move)

def Closed (rows : RowKey original → Prop) : Prop :=
  ∀ key, Ready written program original rows key → rows key

theorem replayed_closed : Closed written program original (Replayed written program original) :=
  fun _ ready => ready_replays written program original (fun _ proof => proof) ready

section Least

variable (full : FullTarget original (Tests)) (bodyLaws : Agrees program original)
  (earlier : RowKey original → Prop) (closed : Closed written program original earlier)

private def Within : Claim sig C X → Prop
  | .admitted op input => ∀ guard, ((Tests).test op guard).Holds (restricted original earlier) input
  | .evaluation input term observed => DemandTerm.Eval (restricted original earlier) input term observed
  | .guard input test => test.Holds (restricted original earlier) input

include full bodyLaws closed in
/-- Interpret a proof tree inside any closed collection of actual
    original witnesses. At a call, original eligibility supplies a
    row on the exact input tuple. Its independent actual body law
    identifies the recorded output with the recursively read value. -/
private theorem within_closed {claim : Claim sig C X} (proof : Derives written program X claim) :
    Within written original earlier claim := by
  induction proof with
  | admit _ guards => exact guards
  | var _ name => exact .var name
  | restrict move _ reading => exact .restrict move reading
  | project move _ reading => exact .project move reading
  | @call scope input op arguments operands result _ _ _ each guards body =>
    obtain ⟨actual,readsInputs⟩ := full.eligible operands (fun check => DemandTest.holds_map (forget original earlier) (guards check))
    have sameInput : (fun slot => original.input actual slot) = operands := funext readsInputs
    have originalBody : DemandTerm.Eval original operands (program.body op) (original.output actual) :=
      sameInput ▸ bodyLaws actual
    have sameOutput : original.output actual = result :=
      TargetEvaluation.unique original operands full.functional (program.body op) originalBody (body.map (forget original earlier))
    let key : RowKey original := ⟨op,actual⟩
    have keyReady : Ready written program original earlier key := by
      constructor
      · intro guard
        change ((Tests).test op guard).Holds (restricted original earlier) (fun slot => original.input actual slot)
        exact sameInput.symm ▸ guards guard
      · change DemandTerm.Eval (restricted original earlier) (fun slot => original.input actual slot)
          (program.body op) (original.output actual)
        have atTuple : DemandTerm.Eval (restricted original earlier) (fun slot => original.input actual slot)
            (program.body op) result := sameInput.symm ▸ body
        exact sameOutput.symm ▸ atTuple
    let row : (restricted original earlier).Row op := ⟨actual,closed key keyReady⟩
    exact sameOutput ▸ (DemandTerm.Eval.call (records := restricted original earlier) (env := input)
      arguments row (fun slot => (readsInputs slot).symm ▸ each slot))
  | defined _ reading => exact ⟨_,reading⟩
  | equal _ _ lower upper => exact ⟨_,lower,upper⟩

include full bodyLaws closed in
/-- Readback is the least closed collection of actual original
    guarded rows, including when the original row witnesses repeat. -/
theorem replayed_least (key : RowKey original) (read : Replayed written program original key) :
    earlier key :=
  closed key ⟨within_closed written program original full bodyLaws earlier closed read.1,
    within_closed written program original full bodyLaws earlier closed read.2⟩

end Least

variable (full : FullTarget original (Tests)) (bodyLaws : Agrees program original)

include full bodyLaws in
theorem replayed_fixed_point (key : RowKey original) :
    Replayed written program original key ↔ Ready written program original (Replayed written program original) key := by
  refine ⟨?_,replayed_closed written program original key⟩
  apply replayed_least written program original full bodyLaws
    (Ready written program original (Replayed written program original)) _ key
  intro witness readiness
  exact ready_mono written program original (replayed_closed written program original) readiness

include full bodyLaws in
theorem replayed_iff_every_closed (key : RowKey original) :
    Replayed written program original key ↔ (∀ rows, Closed written program original rows → rows key) :=
  ⟨fun read rows closed => replayed_least written program original full bodyLaws rows closed key read,
    fun present => present (Replayed written program original) (replayed_closed written program original)⟩

section Accessibility

variable (precedes : RowKey original → RowKey original → Prop)
  (supports : ∀ key, Ready written program original (fun prior => precedes prior key) key)

include supports in
/-- Accessibility is required only for the actual witness being
    reconstructed. A chosen earlier subset licenses its actual
    finite or infinitary operand table. -/
theorem replays_accessible {key : RowKey original} (access : Acc precedes key) :
    Replayed written program original key := by
  induction access with
  | intro key smaller prior =>
    exact ready_replays written program original prior (supports key)

include supports in
theorem replays_wellFounded (wellFounded : WellFounded precedes) (key : RowKey original) :
    Replayed written program original key :=
  replays_accessible written program original precedes supports (wellFounded.apply key)

end Accessibility


section Dormant

variable (next : Program sig C)
  (same : ∀ key : RowKey original, program.body key.1 = next.body key.1)

include same in
theorem ready_body_eq (earlier : RowKey original → Prop) (key : RowKey original) :
    Ready written program original earlier key ↔ Ready written next original earlier key := by
  unfold Ready
  rw [same key]

include full bodyLaws same in
/-- Program bodies on operations without original rows can be
    changed freely, including introducing dormant cycles. The
    actual row guard operator, and hence its least closure, agree. -/
theorem replayed_body_eq (key : RowKey original) :
    Replayed written program original key ↔ Replayed written next original key := by
  have lawsNext : Agrees next original := by
    intro op row
    exact same ⟨op,row⟩ ▸ bodyLaws row
  constructor
  · apply replayed_least written program original full bodyLaws (Replayed written next original) _ key
    intro actual evidence
    exact replayed_closed written next original actual ((ready_body_eq written program original next same _ actual).mp evidence)
  · apply replayed_least written next original full lawsNext (Replayed written program original) _ key
    intro actual evidence
    exact replayed_closed written program original actual ((ready_body_eq written program original next same _ actual).mpr evidence)

include full bodyLaws in
theorem replayed_dormant_change (inactive : sig.Operation)
    (absent : original.Row inactive → False)
    (outside : ∀ op, op ≠ inactive → program.body op = next.body op)
    (key : RowKey original) :
    Replayed written program original key ↔ Replayed written next original key := by
  apply replayed_body_eq written program original full bodyLaws next _ key
  rintro ⟨op,row⟩
  exact outside op (fun same => absent (same ▸ row))

/-- A direct self-call excludes global operation stratification,
    whether or not the operation has an original admitted row. -/
theorem self_call_no_stratification (op : sig.Operation)
    (arguments : ∀ slot : (P).Slot op,
      DemandTerm (P) ((P).scopeOf op) ((P).inputSort op slot) ((P).inputCube op slot))
    (self : next.body op = DemandTerm.call (R := (P)) (scope := (P).scopeOf op) op arguments) :
    ¬ Nonempty (OperationalInitiality.Stratification written next) := by
  rintro ⟨order⟩
  have born := order.bodies op
  have call : RankedOperationalTotality.CallsEarlier (fun called => order.before called op)
      (DemandTerm.call (R := (P)) (scope := (P).scopeOf op) op arguments) := self ▸ born
  have impossible : ∀ actual, ¬ order.before actual actual := by
    intro actual
    induction actual using order.wellFounded.induction with
    | h actual previous =>
      intro same
      exact previous actual same same
  exact impossible op call.1

end Dormant

section FullReplay

variable (every : ∀ key, Replayed written program original key)

def replayAll : DemandInterpretation.Map original (records written program X) (CoverModels.identity X) where
  row {op} row :=
    let found := every ⟨op,row⟩
    ⟨fun slot => original.input row slot,original.output row,found.1,found.2⟩
  input _ _ := rfl
  output _ := rfl

include every full bodyLaws in
theorem complete_of_all_replayed : OutputComplete written program X := by
  intro op requested admitted
  have facts : ∀ check, ((Tests).test op check).Holds original requested :=
    OperationalInitiality.interpreted written program original full bodyLaws admitted
  obtain ⟨row,exactInputs⟩ := full.eligible requested facts
  exact ⟨original.output row,(funext exactInputs) ▸ (every ⟨op,row⟩).2⟩

include bodyLaws every in
/-- The positive-closure criterion transfers both the actual domain
    and the original written laws, at their original observed values. -/
theorem full_of_all_replayed (originalFull : Full written original) : Full written (records written program X) := by
  refine ⟨(OperationalPathModels.full_domains_iff written program).mpr
    (complete_of_all_replayed written program original originalFull.1 bodyLaws every),?_⟩
  intro i d law
  dsimp only
  intro row
  let interpret := OperationalInitiality.interpretRows written program original originalFull.1 bodyLaws (CoverModels.identity X)
  let actual := interpret.row row
  have old := (originalFull.2 law actual).map (replayAll written program original every)
  have sameInputs : (DemandScope.Env.map (CoverModels.identity X)
      (fun slot => original.input actual slot)) = fun slot => (records written program X).input row slot :=
    funext fun slot => interpret.input row slot
  have sameOutput := congrArg ((written.equation law).lower C).observe (interpret.output row)
  exact sameOutput ▸ (sameInputs ▸ old)

include full bodyLaws every in
theorem interpretations_are_section {op : sig.Operation} (row : (records written program X).Row op) :
    (replayAll written program original every).row
      ((OperationalInitiality.interpretRows written program original full bodyLaws (CoverModels.identity X)).row row) = row := by
  apply OperationalInitiality.generated_rowSeparated written program
  intro slot
  exact (OperationalInitiality.interpretRows written program original full bodyLaws (CoverModels.identity X)).input row slot

include full bodyLaws every in
theorem replay_is_inverse_for_separated (separated : RoofNerves.RowSeparated original)
    {op : sig.Operation} (row : original.Row op) :
    (OperationalInitiality.interpretRows written program original full bodyLaws
      (CoverModels.identity X)).row ((replayAll written program original every).row row) = row := by
  apply separated
  intro slot
  exact (OperationalInitiality.interpretRows written program original full bodyLaws (CoverModels.identity X)).input _ slot

end FullReplay

end Closure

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

variable (program : Program header.signature C) (original : Models) (agrees : Agrees program original.rows)
  (every : ∀ key, Replayed (Written) program original.rows key)

noncomputable def generated : Models :=
  ⟨original.carrier,records (Written) program original.carrier,
    full_of_all_replayed (Written) program original.rows agrees every original.full⟩

noncomputable def readback : (Cat).Hom original (generated covers program original agrees every) :=
  ⟨CoverModels.identity original.carrier,replayAll (Written) program original.rows every⟩

noncomputable def interpret : (Cat).Hom (generated covers program original agrees every) original :=
  ⟨CoverModels.identity original.carrier,
    OperationalInitiality.interpretRows (Written) program original.rows original.full.1 agrees
      (CoverModels.identity original.carrier)⟩

theorem readback_splits :
    interpret covers program original agrees every ≫ₘ readback covers program original agrees every =
      (Cat).id (generated covers program original agrees every) :=
  Strict.ext covers rfl (fun _ row =>
    interpretations_are_section (Written) program original.rows original.full.1 agrees every row)

/-- Under the actual row-closure condition the strict readback is
    a guarded denominator, including models with repeated witnesses. -/
theorem readback_denominator : Denominator covers (readback covers program original agrees every) :=
  ⟨⟨BrownDenominators.UniformLeg.identity original.carrier Cofibrations.original⟩,
    Denominator.rows_of_split covers (interpret covers program original agrees every)
      (readback_splits covers program original agrees every)⟩

/-- Input separation promotes this exact carrier replay to a strict
    isomorphism of full models. -/
noncomputable def readback_inverse (separated : RoofNerves.RowSeparated original.rows) :
    Inverse (readback covers program original agrees every) where
  inv := interpret covers program original agrees every
  forward_inv := Strict.ext covers rfl (fun _ row =>
    replay_is_inverse_for_separated (Written) program original.rows original.full.1 agrees every separated row)
  inv_forward := readback_splits covers program original agrees every

end PrintedModels

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalRowClosure

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalRowClosure.ActualDormantCycle

open BoundSides (CubeSub)
open CoherentTableSeedComparison (space project discrete)
open OperationalRowClosure
open OperationalInitiality (Agrees Stratification)
open OperationalPathModels (Program Derives Laws OutputComplete records evaluation_iff guard_iff)
open StructuralPathModels (Structural)
open RecursivePathModels (Claim)
open StructuralPathModels (Structural)
open StructuralPathModels.ProbeTables (space higherLoop higherLoop_end higherLoop_nonconstant)

open Signature LedgerIteration ConstructorCharts ScheduledTarget
open AppendConstruction FiniteRawScope
open DeclarativeRaw.Named (Names)

private inductive Endo
  | identity | zero | one
  deriving DecidableEq

private def endoThen (first next : Endo) : Endo :=
  match next with
  | .identity => first
  | .zero => .zero
  | .one => .one

private def sort : SortCategory.{0,0} where
  Obj := Unit
  Hom _ _ := Endo
  id _ := .identity
  thenDo := endoThen
  id_then arrow := by cases arrow <;> rfl
  then_id _ := rfl
  assoc first next last := by cases last <;> rfl

private def diagram (carrier : Presheaf.{0}) : Diagram.{0,0,0} sort where
  carrier _ := carrier
  arrow _ := Map.identityMap _
  identity _ := rfl
  compose _ _ _ := rfl

private def chain : DiagramChain DirectedStages.natural sort where
  stage _ := diagram Russell.terminalContext
  advance _ := CoverModels.identity _
  identity _ := rfl
  compose _ _ _ := rfl

private def rootNames : Names Bool Bool where
  lookup name := some name
  denotes name branch := name = branch
  exact _ _ := ⟨Option.some.inj,congrArg some⟩

private def noNames {A : Type} : Names Unit A where
  lookup _ := none
  denotes _ _ := False
  exact _ _ := by simp

private def names : Names Unit sort.Obj where
  lookup _ := some ()
  denotes _ x := () = x
  exact _ _ := ⟨Option.some.inj,congrArg some⟩

private def table : ProfileCompiler.Table Unit Unit Unit Bool Bool where
  names := rootNames
  declare
    | false => .product PUnit noNames (fun _ => .literal () 0) (.result noNames (.literal () 0))
    | true => .product PUnit noNames (fun _ => .literal () 0) <|
      .product PUnit noNames (fun _ => .literal () 0) (.result noNames (.literal () 0))

private def firstNames : Names Unit (Sum PEmpty PUnit) where
  lookup _ := some (.inr PUnit.unit)
  denotes _ slot := .inr PUnit.unit = slot
  exact _ _ := ⟨Option.some.inj,congrArg some⟩

private def body : Body (J := sort) table where
  arguments := by
    rintro ⟨root,branch⟩
    cases root
    · cases branch
      exact .extend .empty noNames (fun _ => none)
    · cases branch
      exact .extend (.extend .empty noNames (fun _ => none)) firstNames
        (fun _ => some ⟨(),0,⟨(),0,Endo.zero,CubeSub.identity⟩,.project () () Endo.one (.var ())⟩)
  IndexLaw _ _ := PEmpty
  index law := law.elim
  Identity := PEmpty
  identity law := law.elim

private def roots : ConstructorOperands.Layout Bool where
  size := 2
  slot := Fin.cases false (fun _ => true)
  number value := if value then 1 else 0
  slot_number value := by cases value <;> rfl
  number_slot address := by
    refine Fin.cases rfl (fun rem => ?_) address
    have same : rem = 0 := Subsingleton.elim _ _
    cases same
    rfl

private def layouts : WrittenLayouts body where
  roots := roots
  binders root := by
    cases root
    · exact .product ConstructorOperands.Layout.unit .result
    · exact .product ConstructorOperands.Layout.unit (.product ConstructorOperands.Layout.unit .result)
  indices := ⟨[],fun a => a.2.2.elim⟩
  cells := FiniteNamedCompiler.Cover.empty

private def sortEq : DecidableEq sort.Obj := inferInstanceAs (DecidableEq Unit)
private def arrowEq (_ _ : Unit) : DecidableEq Endo := inferInstance

/-- Actual accepted raw source with two written arguments. -/
def accepted : AdaptiveSequential.Stage (VarLabel := Unit) (Token := Unit) chain names sortEq :=
  ⟨Bool,Bool,table,body,(layouts.compile chain names sortEq arrowEq).get (by decide)⟩

open ProfileCompiler.Independent
open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)
open AppendConstruction
open RawPrefixRecovery.ScopedDependencyAssembly

private def chainOf {J : SortCategory.{0,0}} {S : DirectedStages.{0}}
    {C : DiagramChain.{0,0,0,0} S J} {sorts : Names Unit J.Obj} {sortEq : DecidableEq J.Obj}
    (_ : AdaptiveSequential.Stage (VarLabel := Unit) (Token := Unit) C sorts sortEq) := C

private abbrev actualChain := chainOf accepted

private def namesOf {J : SortCategory.{0,0}} {S : DirectedStages.{0}}
    {C : DiagramChain.{0,0,0,0} S J} {sorts : Names Unit J.Obj} {sortEq : DecidableEq J.Obj}
    (_ : AdaptiveSequential.Stage (VarLabel := Unit) (Token := Unit) C sorts sortEq) := sorts

private abbrev decisionOf {J : SortCategory.{0,0}} {S : DirectedStages.{0}}
    {C : DiagramChain.{0,0,0,0} S J} {sorts : Names Unit J.Obj} {sortEq : DecidableEq J.Obj}
    (_ : AdaptiveSequential.Stage (VarLabel := Unit) (Token := Unit) C sorts sortEq) := sortEq


private noncomputable def scopeSource : ScopedRaw accepted.compiled.headers accepted.body :=
  Classical.choice ((scoped_raw_iff accepted.compiled.headers accepted.body sortEq).mpr
    ⟨accepted.compiled.named, accepted.compiled.read, accepted.compiled.scope,
      accepted.compiled.named.scope_replay sortEq Assembly.classical Assembly.classical_complete accepted.compiled.scope,
      accepted.compiled.guards.2.2.1⟩)

private def retainAll : Selection accepted.compiled.headers accepted.body where
  keeps _ := True
  closed _ _ := True.intro

private theorem foundPrefix :
    ∃ part : PrefixLimits.Prefix (C := actualChain) accepted.compiled.headers accepted.body, part.visible = (fun _ => True) := by
  have original := (whole_check_conditions scopeSource _ sortEq).mp (Option.isSome_of_eq_some accepted.replays)
  have guards := conditions_restrict scopeSource _ sortEq retainAll original
  let checked := accept scopeSource retainAll _ sortEq guards
  obtain ⟨part, same, _, _, _⟩ :=
    PrefixLimits.Prefix.exists_of_compiled
      (header := accepted.compiled.headers) (body := accepted.body) (fun _ => True) checked rfl
      (fun key => key.val) (fun key => key.val)
      (scoped_raw_domain scopeSource retainAll)
      (scoped_raw_index scopeSource retainAll)
      (scoped_raw_cell scopeSource retainAll)
  exact ⟨part,same⟩

private noncomputable def parts (_ : Unit) :
    PrefixLimits.Prefix (C := actualChain) accepted.compiled.headers accepted.body := Classical.choose foundPrefix

private theorem cover : PrefixLimits.Cover accepted.compiled.headers accepted.body parts :=
  PrefixLimits.Cover.of_roots accepted.compiled.headers accepted.body (parts := parts)
    (fun root => ⟨(), congrFun (Classical.choose_spec foundPrefix).symm root ▸ True.intro⟩)
    (fun name => name.elim) (fun name => name.elim)

private theorem joinedCompilation : PrefixLimits.compile (sortEq := sortEq) cover = accepted.compiled :=
  Option.some.inj ((PrefixLimits.compiler_exact (sortEq := sortEq) cover).symm.trans accepted.replays)

private theorem sameWritten : (PrefixLimits.stage (sortEq := sortEq) cover).written = accepted.written := by
  let read (candidate : AdaptiveSequential.Compiled actualChain (namesOf accepted) sortEq accepted.body) :=
    ({ accepted with compiled := candidate }).written
  have keep {first next} (same : first = next) : HEq (read first) (read next) := by
    cases same
    rfl
  exact eq_of_heq (keep joinedCompilation)


private noncomputable abbrev Written := (PrefixLimits.stage (sortEq := sortEq) cover).written
private abbrev Profile := accepted.signature.profile actualChain

private def liveOp : accepted.signature.Operation := ⟨false,PUnit.unit⟩
private def deadOp : accepted.signature.Operation := ⟨true,PUnit.unit⟩
private abbrev DeadScope := (Profile).scopeOf deadOp

private def liveInput : ((Profile).scopeOf liveOp).Variable := .inr PUnit.unit
private def firstSlot : DeadScope.Variable := .inl (.inr PUnit.unit)
private def secondSlot : DeadScope.Variable := .inr PUnit.unit

private def zeroTerm : DemandTerm Profile DeadScope () 0 :=
  .project Endo.zero (.restrict CubeSub.identity (.var secondSlot))

private def oneTerm : DemandTerm Profile DeadScope () 0 :=
  .project Endo.one (.var firstSlot)

private noncomputable def contradictionGuard : (Written.domains.templates actualChain).Index deadOp := by
  unfold Written
  rw [sameWritten]
  exact .inr ⟨PUnit.unit,rfl⟩

private theorem impossible_guard : (Written.domains.templates actualChain).test deadOp contradictionGuard = .equal zeroTerm oneTerm := by
  have all : ∀ g : (Written.domains.templates actualChain).Index deadOp,
      (Written.domains.templates actualChain).test deadOp g = .equal zeroTerm oneTerm := by
    unfold Written
    rw [sameWritten]
    rintro ((no | ⟨_,impossible⟩) | ⟨named,visible⟩)
    · exact no.elim
    · cases impossible
    · cases named; rfl
  exact all contradictionGuard

private def baseProgram : Program accepted.signature actualChain where
  body := by
    rintro ⟨root,branch⟩
    cases root <;> cases branch
    · exact .var liveInput
    · exact .var firstSlot

private def selfArgs : DemandSubstitution Profile DeadScope DeadScope := fun slot => .var slot

private def cyclic : Program accepted.signature actualChain where
  body := by
    rintro ⟨root,branch⟩
    cases root <;> cases branch
    · exact .var liveInput
    · exact DemandTerm.call (R := Profile) (scope := DeadScope) deadOp selfArgs

private theorem outside (op : accepted.signature.Operation) (notDead : op ≠ deadOp) :
    baseProgram.body op = cyclic.body op := by
  rcases op with ⟨root,branch⟩
  cases root <;> cases branch
  · rfl
  · exact (notDead rfl).elim

private def truthLabels : Presheaf.{0} :=
  ⟨fun _ => Bool,fun b _ => b,fun _ => rfl,fun _ _ _ => rfl,fun {_ _} _ {_ _} _ => rfl⟩

private def interpretEndo : Endo → Bool → Bool
  | .identity => id
  | .zero => fun _ => false
  | .one => fun _ => true

private def actualCarrier : Diagram.{0,0,0} sort where
  carrier _ := truthLabels
  arrow aimed := ⟨interpretEndo aimed,fun _ _ => rfl⟩
  identity _ := rfl
  compose first next value := by cases next <;> rfl

private theorem baseLaws : Laws Written baseProgram :=
  Laws.noLaws Written baseProgram (by
    unfold Written
    rw [sameWritten]
    intro i d law
    cases law with
    | index name => exact name.elim
    | endpoint name _ => exact name.elim)

private theorem baseComplete : OutputComplete Written baseProgram actualCarrier :=
  OperationalPathModels.complete_of_witnesses Written baseProgram (by
    rintro ⟨root,branch⟩
    cases root <;> cases branch <;> exact .geometric True.intro)

private noncomputable abbrev baseModel :=
  OperationalPathModels.model cover baseProgram baseLaws actualCarrier baseComplete

private theorem empty_dead (row : baseModel.rows.Row deadOp) : False := by
  let input : DeadScope.Env actualCarrier := row.input
  have holds := baseModel.full.1.reverse row contradictionGuard
  change ((Written.domains.templates actualChain).test deadOp contradictionGuard).Holds baseModel.rows input at holds
  rw [impossible_guard] at holds
  obtain ⟨value,low,high⟩ := holds
  have lowRead : DemandTerm.Eval baseModel.rows input zeroTerm false :=
    .project Endo.zero (.restrict CubeSub.identity (.var secondSlot))
  have highRead : DemandTerm.Eval baseModel.rows input oneTerm true :=
    .project Endo.one (.var firstSlot)
  let functional : TargetEvaluation.Functional baseModel.rows := baseModel.full.1.functional
  exact Bool.noConfusion ((TargetEvaluation.unique baseModel.rows input functional zeroTerm lowRead low).trans
    (TargetEvaluation.unique baseModel.rows input functional oneTerm high highRead))

private theorem baseAgreement : Agrees baseProgram baseModel.rows := by
  intro op row
  exact (evaluation_iff Written baseProgram row.input (baseProgram.body op) row.output).mp row.calculated

private theorem changedAgreement : Agrees cyclic baseModel.rows := by
  intro op row
  have notDead : op ≠ deadOp := fun same => empty_dead (same ▸ row)
  exact (outside op notDead) ▸ baseAgreement row

private theorem newReplaysAll : ∀ key,
    Replayed Written cyclic baseModel.rows key := by
  rintro ⟨op,row⟩
  exact (replayed_dormant_change Written baseProgram baseModel.rows baseModel.full.1 baseAgreement cyclic
    deadOp empty_dead outside ⟨op,row⟩).mp ⟨row.admitted,row.calculated⟩

theorem actual_dormant_cycle_no_global_rank :
    ¬ Nonempty (Stratification Written cyclic) :=
  self_call_no_stratification Written cyclic deadOp selfArgs rfl

theorem actual_dormant_cycle_is_full : RawPrefixRecovery.Models.Full Written (records Written cyclic actualCarrier) :=
  full_of_all_replayed Written cyclic baseModel.rows changedAgreement newReplaysAll baseModel.full

theorem actual_dormant_cycle_keeps_live_row : Nonempty ((records Written cyclic actualCarrier).Row liveOp) := by
  let input : ((Profile).scopeOf liveOp).Env actualCarrier := fun _ => true
  have legal : ∀ guard, ((Written.domains.templates actualChain).test liveOp guard).Holds
      (records Written cyclic actualCarrier) input := by
    have noCheck : (Written.domains.templates actualChain).Index liveOp → False := by
      unfold Written
      rw [sameWritten]
      rintro (impossible | ⟨_,no⟩)
      · exact impossible.elim
      · cases no
    exact fun guard => (noCheck guard).elim
  exact (actual_dormant_cycle_is_full.1.eligible input legal).elim (fun row _ => ⟨row⟩)


noncomputable def actual_dormant_strict_inverse :=
  readback_inverse cover cyclic baseModel changedAgreement newReplaysAll
    (OperationalInitiality.generated_rowSeparated Written baseProgram)

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalRowClosure.ActualDormantCycle
