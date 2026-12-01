import CubicalSignatureOperationalRowClosure

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.ReplayDependencySynthesis

open Signature LedgerIteration ConstructorCharts ScheduledTarget
open RawPrefixRecovery.Models (Rows)
open RecursivePathModels (Claim)
open OperationalPathModels (Program Derives)
open OperationalInitiality (Agrees RowReplay GuardCalls)
open OperationalRowClosure (RowKey Replayed)
open RankedOperationalTotality (CallsEarlier)

universe m

section Syntax

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {sig : Signature J} (written : Presentation sig) (program : Program sig C)

set_option hygiene false in
local notation "P" => sig.profile C
set_option hygiene false in
local notation "Tests" => written.domains.templates C

variable {scope : DemandScope.{m,m,m} J}

/-- Operation mentions retain the actual constructor at a call site
    and every nested call in its typed, possibly external, slots. -/
def Mentions (called : sig.Operation) : ∀ {i d}, DemandTerm (P) scope i d → Prop
  | _, _, .var _ => False
  | _, _, .restrict _ term => Mentions called term
  | _, _, .project _ term => Mentions called term
  | _, _, .call op arguments => called = op ∨ ∃ slot, Mentions called (arguments slot)

def GuardMentions (called : sig.Operation) (test : DemandTest (P) scope) : Prop :=
  match test with
  | .defined term => Mentions called term
  | .equal first next => Mentions called first ∨ Mentions called next

/-- The actual compiled tests and typed body induce the immediate
    dependency relation, including calls nested within operands. -/
def Depends (called caller : sig.Operation) : Prop :=
  Mentions called (program.body caller) ∨
    ∃ guard, GuardMentions called ((Tests).test caller guard)

theorem earlier_of_mentions (earlier : sig.Operation → Prop) {i d}
    (term : DemandTerm (P) scope i d) :
    (∀ called, Mentions called term → earlier called) → CallsEarlier earlier term := by
  induction term with
  | var _ => intro _; trivial
  | restrict _ _ ih => exact ih
  | project _ _ ih => exact ih
  | call op operands ih =>
    intro allowed
    exact ⟨allowed op (.inl rfl),fun slot => ih slot (fun called found => allowed called (.inr ⟨slot,found⟩))⟩

theorem guard_earlier_of_mentions (earlier : sig.Operation → Prop) (test : DemandTest (P) scope) :
    (∀ called, GuardMentions called test → earlier called) → GuardCalls earlier test := by
  cases test with
  | defined term => exact earlier_of_mentions earlier term
  | equal first next =>
    intro allowed
    exact ⟨earlier_of_mentions earlier first (fun called found => allowed called (.inl found)),
      earlier_of_mentions earlier next (fun called found => allowed called (.inr found))⟩

end Syntax

section Exact

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {sig : Signature J} (written : Presentation sig) (program : Program sig C)
  {X : Diagram.{m,m,m} J}

set_option hygiene false in
local notation "P" => sig.profile C
set_option hygiene false in
local notation "Tests" => written.domains.templates C
set_option hygiene false in
local notation "Graph" => Depends written program

private def AccessibleReads : Claim sig C X → Prop
  | .admitted caller _ => ∀ guard called, GuardMentions called ((Tests).test caller guard) → Acc (Graph) called
  | .evaluation _ term _ => ∀ called, Mentions called term → Acc (Graph) called
  | .guard _ test => ∀ called, GuardMentions called test → Acc (Graph) called

/-- A completed proof tree visits every syntactic occurrence of
    its term and every source guard. In the call case the entire
    operation dependency tree is accessible. -/
private theorem derivation_accessible {claim : Claim sig C X} (reading : Derives written program X claim) :
    AccessibleReads written program claim := by
  induction reading with
  | admit _ each => exact each
  | var _ _ => intro called impossible; exact impossible.elim
  | restrict _ _ lower => exact lower
  | project _ _ lower => exact lower
  | @call scope input op arguments operands result _ _ _ each admitted body =>
    intro called mentioned
    rcases mentioned with head | ⟨slot,nested⟩
    · have accessible : Acc (Graph) op := Acc.intro op fun needed request =>
        request.elim (body needed) (fun ⟨guard,found⟩ => admitted guard needed found)
      exact head.symm ▸ accessible
    · exact each slot called nested
  | defined _ read => exact read
  | equal _ _ first next =>
    intro called side
    rcases side with before | after
    · exact first called before
    · exact next called after

theorem accessible_of_completed {op : sig.Operation} {input : ((P).scopeOf op).Env X}
    {output : (X.carrier ((P).outputSort op)).At ((P).outputCube op)}
    (admitted : Derives written program X (.admitted op input))
    (computed : Derives written program X (.evaluation input (program.body op) output)) :
    Acc (Graph) op := by
  have guards := derivation_accessible written program admitted
  have body := derivation_accessible written program computed
  exact Acc.intro op fun called needed => needed.elim
    (body called) (fun ⟨guard,present⟩ => guards guard called present)

theorem accessible_of_guard_call {op : sig.Operation} {input : ((P).scopeOf op).Env X}
    (admitted : Derives written program X (.admitted op input))
    {guard : (Tests).Index op} {called : sig.Operation}
    (present : GuardMentions called ((Tests).test op guard)) : Acc (Graph) called :=
  derivation_accessible written program admitted guard called present

variable (original : Rows (C := C) sig X) (full : FullTarget original (Tests)) (bodyLaws : Agrees program original)

include full bodyLaws in
/-- A rank on the reachable dependencies of this operation is
    sufficient for reading every old row of it. The other
    operation bodies can participate in arbitrary dormant cycles. -/
theorem replay_of_accessible (op : sig.Operation) (access : Acc (Graph) op) :
    ∀ row : original.Row op, RowReplay written program original op row := by
  induction access with
  | intro caller _ previous =>
    intro row
    let prior called := (Graph) called caller
    refine ⟨.admit (fun guard => ?_),?_⟩
    · exact OperationalInitiality.replay_guard written program original prior previous ((Tests).test caller guard)
        (guard_earlier_of_mentions prior _ (fun called mentioned => .inr ⟨guard,mentioned⟩)) (full.reverse row guard)
    · exact OperationalInitiality.replay_evaluation written program original prior previous (bodyLaws row)
        (earlier_of_mentions prior _ (fun called mentioned => .inl mentioned))

include full bodyLaws in
/-- For deterministic strict syntax, every original row of a
    particular operation replays exactly when its own dependency
    graph is accessible. The test uses syntax and ignores the row's
    choice of witnesses or geometric tuple. -/
theorem replayed_iff_accessible (key : RowKey original) :
    Replayed written program original key ↔ Acc (Graph) key.1 :=
  ⟨fun read => accessible_of_completed written program read.1 read.2,
    fun access => replay_of_accessible written program original full bodyLaws key.1 access key.2⟩

private theorem no_loop_of_accessible {A : Type m} {r : A → A → Prop} {point : A} (access : Acc r point) :
    ¬ r point point := by
  induction access with
  | intro point _ previous => exact fun cycle => previous point cycle cycle

/-- A genuine reachable cycle of operations prevents replay
    independently of the chosen old geometric values. -/
theorem no_replay_of_reachable_cycle (key : RowKey original) {cyclic : sig.Operation}
    (reachable : Relation.TransGen (Graph) cyclic key.1) (loop : Relation.TransGen (Graph) cyclic cyclic) :
    ¬ Replayed written program original key := by
  intro result
  have access := accessible_of_completed written program result.1 result.2
  exact no_loop_of_accessible ((access.inv_of_transGen reachable).transGen) loop

end Exact

section FiniteTables

open FiniteNamedCompiler (Cover)

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {sig : Signature J} (written : Presentation sig) (program : Program sig C)

set_option hygiene false in
local notation "P" => sig.profile C
set_option hygiene false in
local notation "Tests" => written.domains.templates C
set_option hygiene false in
local notation "Graph" => Depends written program

/-- These finite covers enumerate the actual typed operation,
    slot and guard tables. They may enumerate any entry twice. -/
structure Tables where
  operations : FiniteNamedCompiler.Cover sig.Operation
  slots : ∀ op : sig.Operation, FiniteNamedCompiler.Cover ((P).Slot op)
  guards : ∀ op : sig.Operation, FiniteNamedCompiler.Cover ((Tests).Index op)

namespace Tables

variable (tables : Tables written) {scope : DemandScope.{m,m,m} J}

/-- Enumerate the original call heads, including those in any
    nested typed argument family. -/
def termCalls : ∀ {i d}, DemandTerm (P) scope i d → List sig.Operation
  | _, _, .var _ => []
  | _, _, .restrict _ term => termCalls term
  | _, _, .project _ term => termCalls term
  | _, _, .call op arguments => op :: (tables.slots op).entries.flatMap (fun slot => termCalls (arguments slot))

theorem mem_termCalls {i d} (term : DemandTerm (P) scope i d) (called : sig.Operation) :
    called ∈ tables.termCalls written term ↔ Mentions called term := by
  induction term with
  | var _ =>
    refine ⟨?_,fun impossible => impossible.elim⟩
    intro impossible
    cases impossible
  | restrict _ _ ih => exact ih
  | project _ _ ih => exact ih
  | call op _arguments ih =>
    refine List.mem_cons.trans (or_congr Iff.rfl ?_)
    constructor
    · intro present
      obtain ⟨slot,_,inside⟩ := List.mem_flatMap.mp present
      exact ⟨slot,(ih slot).mp inside⟩
    · rintro ⟨slot,contained⟩
      exact List.mem_flatMap.mpr ⟨slot,(tables.slots op).covers slot,(ih slot).mpr contained⟩

def testCalls : DemandTest (P) scope → List sig.Operation
  | .defined body => tables.termCalls written body
  | .equal first next => tables.termCalls written first ++ tables.termCalls written next

theorem mem_testCalls (test : DemandTest (P) scope) (called : sig.Operation) :
    called ∈ tables.testCalls written test ↔ GuardMentions called test := by
  cases test with
  | defined body => exact mem_termCalls written tables body called
  | equal first next =>
    exact List.mem_append.trans (or_congr (mem_termCalls written tables first called) (mem_termCalls written tables next called))

def callTable (op : sig.Operation) : List sig.Operation :=
  tables.termCalls written (program.body op) ++
    (tables.guards op).entries.flatMap (fun guard => tables.testCalls written ((Tests).test op guard))

theorem mem_callTable (op called : sig.Operation) :
    called ∈ tables.callTable written program op ↔ (Graph) called op := by
  refine List.mem_append.trans (or_congr (mem_termCalls written tables (program.body op) called) ?_)
  constructor
  · intro present
    obtain ⟨guard,_,inside⟩ := List.mem_flatMap.mp present
    exact ⟨guard,(mem_testCalls written tables ((Tests).test op guard) called).mp inside⟩
  · rintro ⟨guard,found⟩
    exact List.mem_flatMap.mpr ⟨guard,(tables.guards op).covers guard,
      (mem_testCalls written tables ((Tests).test op guard) called).mpr found⟩

variable [DecidableEq sig.Operation]

private theorem erase_decreases (op : sig.Operation) (available : List sig.Operation)
    (found : op ∈ available) : (available.erase op).length < available.length := by
  rw [List.length_erase_of_mem found]
  have positive := List.length_pos_of_mem found
  omega

/-- Depth-first dependency checking consumes one available address
    at each descent. Its recursion is bounded by the original
    finite declaration table and needs no chosen geometric model. -/
def checkIn (available : List sig.Operation) (op : sig.Operation) : Bool :=
  if _found : op ∈ available then
    (tables.callTable written program op).all (fun called => checkIn (available.erase op) called)
  else false
termination_by available.length
decreasing_by exact erase_decreases op available _found

theorem checkIn_sound (available : List sig.Operation) (op : sig.Operation)
    (accepted : checkIn written program tables available op = true) : Acc (Graph) op := by
  rw [checkIn] at accepted
  by_cases found : op ∈ available
  · rw [dite_eq_left found] at accepted
    refine Acc.intro op fun called edge => ?_
    exact checkIn_sound (available.erase op) called
      (List.all_eq_true.mp accepted called ((mem_callTable written program tables op called).mpr edge))
  · rw [dite_eq_right found] at accepted
    cases accepted
termination_by available.length
decreasing_by exact erase_decreases op available found

private theorem checkIn_complete (available : List sig.Operation) (op : sig.Operation)
    (accessible : Acc (Graph) op)
    (retains : ∀ called, called = op ∨ Relation.TransGen (Graph) called op → called ∈ available) :
    checkIn written program tables available op = true := by
  induction accessible generalizing available with
  | intro op below ih =>
    have found := retains op (.inl rfl)
    rw [checkIn,dite_eq_left found]
    apply List.all_eq_true.mpr
    intro called listed
    have edge := (mem_callTable written program tables op called).mp listed
    apply ih called edge (available.erase op)
    intro needed path
    have reaches : Relation.TransGen (Graph) needed op := by
      rcases path with same | starts
      · exact same.symm ▸ Relation.TransGen.single edge
      · exact Relation.TransGen.tail starts edge
    have noReturn : needed ≠ op := fun equal =>
      no_loop_of_accessible ((Acc.intro op below).transGen) (equal ▸ reaches)
    exact List.mem_erase_of_ne noReturn |>.mpr (retains needed (.inr reaches))

/-- The executable check for an original operation. -/
def check (op : sig.Operation) : Bool :=
  checkIn written program tables (tables.operations.entries) op

theorem check_exact (op : sig.Operation) :
    check written program tables op = true ↔ Acc (Graph) op :=
  ⟨checkIn_sound written program tables tables.operations.entries op,
    fun reachable => checkIn_complete written program tables tables.operations.entries op reachable
      (fun called _ => tables.operations.covers called)⟩

variable {X : Diagram.{m,m,m} J} (original : Rows (C := C) sig X)

/-- For a finite checked source the computed dependency test
    classifies each old witness in any full body-agreeing model. -/
theorem check_replayed (full : FullTarget original (Tests)) (laws : Agrees program original) (key : RowKey original) :
    check written program tables key.1 = true ↔ Replayed written program original key :=
  (check_exact written program tables key.1).trans
    (replayed_iff_accessible written program original full laws key).symm

theorem check_rejected (full : FullTarget original (Tests)) (laws : Agrees program original)
    (key : RowKey original) :
    check written program tables key.1 = false ↔ ¬ Replayed written program original key := by
  constructor
  · intro rejected actual
    exact Bool.noConfusion (rejected.symm.trans ((check_replayed written program tables original full laws key).mpr actual))
  · intro rejected
    cases result : check written program tables key.1
    · rfl
    · exact (rejected ((check_replayed written program tables original full laws key).mp result)).elim

/-- Exact replay of a full old model can be certified by checking
    just its inhabited operations. Dormant rejections are harmless. -/
theorem replay_all_of_checked_inhabited (full : FullTarget original (Tests)) (laws : Agrees program original)
    (checked : ∀ op, Nonempty (original.Row op) → check written program tables op = true) :
    ∀ key, Replayed written program original key :=
  fun key => (check_replayed written program tables original full laws key).mp (checked key.1 ⟨key.2⟩)

end Tables

end FiniteTables

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.ReplayDependencySynthesis

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.ReplayDependencySynthesis.ParsedGuardedCycle

open BoundSides (CubeSub)
open ReplayDependencySynthesis
open OperationalPathModels (Program)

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

private abbrev Profile := accepted.signature.profile chain
private abbrev Written := accepted.written

private def liveOp : accepted.signature.Operation := ⟨false,PUnit.unit⟩
private def deadOp : accepted.signature.Operation := ⟨true,PUnit.unit⟩
private abbrev LiveScope := (Profile).scopeOf liveOp
private abbrev DeadScope := (Profile).scopeOf deadOp

private def liveInput : LiveScope.Variable := .inr PUnit.unit
private def firstSlot : DeadScope.Variable := .inl (.inr PUnit.unit)
private def secondSlot : DeadScope.Variable := .inr PUnit.unit

private def deadGuard : (Written.domains.templates chain).Index deadOp :=
  .inr ⟨PUnit.unit,rfl⟩

private def program : Program accepted.signature chain where
  body := by
    rintro ⟨root,branch⟩
    cases root <;> cases branch
    · exact .var liveInput
    · exact DemandTerm.call (R := Profile) (scope := DeadScope) deadOp (fun slot => .var slot)

private def reachesDead : Program accepted.signature chain where
  body := by
    rintro ⟨root,branch⟩
    cases root <;> cases branch
    · apply DemandTerm.call (R := Profile) (scope := LiveScope) deadOp
      rintro ((no | named) | named)
      · exact no.elim
      · cases named; exact .var liveInput
      · cases named; exact .var liveInput
    · exact DemandTerm.call (R := Profile) (scope := DeadScope) deadOp (fun slot => .var slot)

private def finite : Tables (C := chain) Written where
  operations := ⟨[liveOp,deadOp],by
    rintro ⟨root,branch⟩
    cases root <;> cases branch <;> simp [liveOp,deadOp]⟩
  slots := by
    rintro ⟨root,branch⟩
    cases root <;> cases branch
    · refine ⟨[liveInput],?_⟩
      rintro (impossible | named)
      · exact impossible.elim
      · cases named; exact List.mem_cons_self
    · refine ⟨[firstSlot,secondSlot],?_⟩
      rintro ((impossible | named) | named)
      · exact impossible.elim
      · cases named; exact List.mem_cons_self
      · cases named; exact List.mem_cons_of_mem _ List.mem_cons_self
  guards := by
    rintro ⟨root,branch⟩
    cases root <;> cases branch
    · refine ⟨[],?_⟩
      rintro (none | ⟨_,impossible⟩)
      · exact none.elim
      · cases impossible
    · refine ⟨[deadGuard],?_⟩
      rintro ((none | ⟨_,impossible⟩) | ⟨named,visible⟩)
      · exact none.elim
      · cases impossible
      · cases named; exact List.mem_cons_self

private instance : DecidableEq accepted.signature.Operation := by
  rintro ⟨root,tag⟩ ⟨next,witness⟩
  cases root <;> cases next <;> cases tag <;> cases witness <;>
    first
    | exact isTrue rfl
    | exact isFalse (fun impossible => Bool.noConfusion (congrArg Sigma.fst impossible))

-- The parser and the executable dependency extraction use actual
-- guarded syntax. The independent live request succeeds even
-- though the other body is self-recursive.
#guard Tables.check Written program finite liveOp
#guard !(Tables.check Written program finite deadOp)

-- Reaching the cycle rejects even a request at a non-self body.
#guard !(Tables.check Written reachesDead finite liveOp)

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.ReplayDependencySynthesis.ParsedGuardedCycle
