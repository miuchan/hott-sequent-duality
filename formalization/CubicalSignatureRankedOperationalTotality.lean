import CubicalSignatureOperationalPathModels

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RankedOperationalTotality

open BoundSides (CubeSub)
open Signature LedgerIteration ConstructorCharts ScheduledTarget
open RawPrefixRecovery.Models (Rows)
open OperationalPathModels (Program Derives OutputComplete records evaluation_unique evaluation_iff guard_iff sound)
open RecursivePathModels (Claim)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {sig : Signature J} (written : Presentation sig)

set_option hygiene false in
local notation "P" => sig.profile C
set_option hygiene false in
local notation "Tests" => written.domains.templates C

section Guards

variable {scope : DemandScope.{m,m,m} J}

/-- Consequences are evaluated in functional rows, without assuming
    all guarded inputs already have outputs. This avoids using the
    completeness that the ranked certificate is intended to prove. -/
def Entails (basis : DemandTest (P) scope → Prop) (test : DemandTest (P) scope) : Prop :=
  ∀ {carrier : Diagram.{m,m,m} J} (target : Rows (C := C) sig carrier),
    TargetEvaluation.Functional target → ∀ input : scope.Env carrier,
    (∀ prior, basis prior → prior.Holds target input) → test.Holds target input

namespace Entails

theorem given {basis : DemandTest (P) scope → Prop} {test : DemandTest (P) scope}
    (present : basis test) : Entails basis test :=
  fun _ _ _ truth => truth test present

theorem equal_symm {basis : DemandTest (P) scope → Prop} {i d}
    {first next : DemandTerm (P) scope i d} (law : Entails basis (.equal first next)) :
    Entails basis (.equal next first) := by
  intro carrier target functional input known
  obtain ⟨value,left,right⟩ := law target functional input known
  exact ⟨value,right,left⟩

theorem equal_trans {basis : DemandTest (P) scope → Prop} {i d}
    {first next last : DemandTerm (P) scope i d}
    (left : Entails basis (.equal first next)) (right : Entails basis (.equal next last)) :
    Entails basis (.equal first last) := by
  intro carrier target functional input known
  obtain ⟨value,firstRead,nextRead⟩ := left target functional input known
  obtain ⟨other,nextAgain,lastRead⟩ := right target functional input known
  have same := TargetEvaluation.unique target input functional next nextRead nextAgain
  exact ⟨value,firstRead,same.symm ▸ lastRead⟩

theorem defined_left {basis : DemandTest (P) scope → Prop} {i d}
    {first next : DemandTerm (P) scope i d} (law : Entails basis (.equal first next)) :
    Entails basis (.defined first) :=
  fun target functional input known => (law target functional input known).elim
    fun value readings => ⟨value,readings.1⟩

end Entails

/-- A premise addresses a guard in the actual original caller's
    telescope. No extra hypotheses about the output are inserted. -/
def OriginalGuard (caller : sig.Operation) (test : DemandTest (P) ((P).scopeOf caller)) : Prop :=
  ∃ address, (Tests).test caller address = test

end Guards

section License

variable {scope : DemandScope.{m,m,m} J} (earlier : sig.Operation → Prop)
  (assumed : DemandTest (P) scope → Prop)

/-- Calling requires the instantiated guards of the exact complete
    argument tuple and a decrease in the operation order. A known
    definedness premise can be reused without replaying its calls. -/
inductive RankedLicense :
    ∀ {i d}, DemandTerm (P) scope i d → Prop where
  | var (name : scope.Variable) : RankedLicense (.var name)
  | restrict {i d e} (move : CubeSub d e) {term : DemandTerm (P) scope i d} :
      RankedLicense term → RankedLicense (.restrict move term)
  | project {i k d} (arrow : J.Hom i k) {term : DemandTerm (P) scope i d} :
      RankedLicense term → RankedLicense (.project arrow term)
  | call (op : sig.Operation) (arguments : DemandSubstitution (P) ((P).scopeOf op) scope) :
      earlier op →
      (∀ slot, RankedLicense (arguments slot)) →
      (∀ guard, assumed (((Tests).test op guard).substitutePositive arguments)) →
      RankedLicense (DemandTerm.call (R := (P)) (scope := scope) op arguments)
  | hypothesis {i d} (term : DemandTerm (P) scope i d) :
      assumed (.defined term) → RankedLicense term

/-- A simple syntactic ranking condition for reusing an existing
    checked license. It inspects all declared argument slots. -/
def CallsEarlier : ∀ {i d}, DemandTerm (P) scope i d → Prop
  | _, _, .var _ => True
  | _, _, .restrict _ term => CallsEarlier term
  | _, _, .project _ term => CallsEarlier term
  | _, _, .call op args => earlier op ∧ ∀ slot, CallsEarlier (args slot)

theorem ranked_of_licensed {i d} {term : DemandTerm (P) scope i d}
    (original : term.Licensed (Tests) assumed) :
    CallsEarlier earlier term → RankedLicense written earlier assumed term := by
  induction original with
  | var name => intro _; exact .var name
  | restrict move _ previous => exact fun support => .restrict move (previous support)
  | project arrow _ previous => exact fun support => .project arrow (previous support)
  | call op arguments _ demands previous =>
    intro support
    exact .call op arguments support.1 (fun slot => previous slot (support.2 slot)) demands
  | hypothesis term found => intro _; exact .hypothesis term found

variable (program : Program sig C) {X : Diagram.{m,m,m} J}

/-- Functionality follows directly from determinacy of body
    derivations, including at carriers with partial operations. -/
theorem generated_functional : TargetEvaluation.Functional (records written program X) := by
  intro op first next agreement
  have inputs : first.input = next.input := funext agreement
  exact evaluation_unique written program first.calculated (inputs.symm ▸ next.calculated)

variable (input : scope.Env X)
  (present : ∀ test, assumed test → test.Holds (records written program X) input)
  (previous : ∀ op, earlier op → ∀ operands : ((P).scopeOf op).Env X,
    Derives written program X (.admitted op operands) →
    ∃ value, Derives written program X (.evaluation operands (program.body op) value))

include present previous in
/-- Execute a ranked body with exact typed substitution, proving
    each callee's written guards at the actual evaluated operands. -/
theorem evaluate {i d} {term : DemandTerm (P) scope i d}
    (licensed : RankedLicense written earlier assumed term) :
    ∃ value, Derives written program X (.evaluation input term value) := by
  induction licensed with
  | var name => exact ⟨input name,.var input name⟩
  | restrict move _ ih =>
    obtain ⟨_,found⟩ := ih
    exact ⟨_,.restrict move found⟩
  | project arrow _ ih =>
    obtain ⟨_,found⟩ := ih
    exact ⟨_,.project arrow found⟩
  | call op arguments precedes _ guards each =>
    let operands : ((P).scopeOf op).Env X := fun slot => Classical.choose (each slot)
    have evaluations : ∀ slot, Derives written program X (.evaluation input (arguments slot) (operands slot)) :=
      fun slot => Classical.choose_spec (each slot)
    have ordinary : ∀ slot, DemandTerm.Eval (records written program X) input (arguments slot) (operands slot) :=
      fun slot => (evaluation_iff written program input (arguments slot) (operands slot)).mp (evaluations slot)
    have admitted : Derives written program X (.admitted op operands) := .admit fun guard =>
      (guard_iff written program operands ((Tests).test op guard)).mpr
        ((DemandTest.holds_substitutePositive_iff arguments ordinary (generated_functional written program)
          ((Tests).test op guard)).mp (present _ (guards guard)))
    obtain ⟨result,body⟩ := previous op precedes operands admitted
    exact ⟨result,.call arguments operands evaluations admitted body⟩
  | hypothesis term found =>
    obtain ⟨value,reading⟩ := present (.defined term) found
    exact ⟨value,(evaluation_iff written program input term value).mpr reading⟩

end License

section Total

variable (program : Program sig C)

/-- The dependency order concerns actual introduced body calls.
    Each body carries an independent checked proof of its callee
    demands from the original guards of the caller. -/
structure Schedule where
  before : sig.Operation → sig.Operation → Prop
  wellFounded : WellFounded before
  licensed : ∀ op, RankedLicense written (fun called => before called op)
    (Entails (OriginalGuard written op)) (program.body op)

variable (schedule : Schedule written program) {X : Diagram.{m,m,m} J}

include schedule in
/-- All admitted inputs have computed outputs. The proof uses the
    same certificate at arbitrary diagrams, so full paths retain
    the original admitted domains and recursive body semantics. -/
theorem complete : OutputComplete written program X := by
  intro op
  induction op using schedule.wellFounded.induction with
  | h caller lower =>
    intro input admitted
    have original : ∀ guard, ((Tests).test caller guard).Holds (records written program X) input :=
      sound written program admitted
    have active : ∀ obligation, Entails (OriginalGuard written caller) obligation →
        obligation.Holds (records written program X) input := by
      intro obligation entailment
      apply entailment (records written program X) (generated_functional written program) input
      rintro premise ⟨address,exactTest⟩
      exact exactTest ▸ original address
    exact evaluate written (fun called => schedule.before called caller)
      (Entails (OriginalGuard written caller)) program input active lower (schedule.licensed caller)

end Total

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RankedOperationalTotality

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RankedOperationalTotality.ActualGuardedBody

open BoundSides (CubeSub)
open CoherentTableSeedComparison (space project discrete)
open RankedOperationalTotality
open OperationalPathModels (Program Derives OutputComplete Laws ResultWitness checkedPaths full_domains_iff records evaluation_unique)
open RecursivePathModels (Claim)
open StructuralPathModels (Structural)
open StructuralPathModels.ProbeTables (space higherLoop higherLoop_end higherLoop_nonconstant)

open Signature LedgerIteration ConstructorCharts ScheduledTarget
open AppendConstruction FiniteRawScope
open DeclarativeRaw.Named (Names)

private def sort : SortCategory.{0,0} where
  Obj := Unit
  Hom _ _ := Unit
  id _ := ()
  thenDo _ _ := ()
  id_then _ := Subsingleton.elim _ _
  then_id _ := Subsingleton.elim _ _
  assoc _ _ _ := rfl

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
    | false => .product PUnit noNames (fun _ => .literal () 1) <|
      .product PUnit noNames (fun _ => .literal () 2) (.result noNames (.literal () 1))
    | true => .product PUnit noNames (fun _ => .literal () 1) <|
      .product PUnit noNames (fun _ => .literal () 2) (.result noNames (.literal () 1))

private def firstNames : Names Unit (Sum PEmpty PUnit) where
  lookup _ := some (.inr PUnit.unit)
  denotes _ slot := .inr PUnit.unit = slot
  exact _ _ := ⟨Option.some.inj,congrArg some⟩

private def body : Body (J := sort) table where
  arguments := by
    rintro ⟨root,branch⟩
    cases root <;> cases branch <;>
      exact .extend (.extend .empty noNames (fun _ => none)) firstNames
        (fun _ => some ⟨(),1,⟨(),2,(),CubeSub.close false⟩,.var ()⟩)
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
    all_goals exact .product ConstructorOperands.Layout.unit (.product ConstructorOperands.Layout.unit .result)
  indices := ⟨[],fun a => a.2.2.elim⟩
  cells := FiniteNamedCompiler.Cover.empty

private def sortEq : DecidableEq sort.Obj := inferInstanceAs (DecidableEq Unit)
private def arrowEq (_ _ : Unit) : DecidableEq Unit := inferInstance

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


open BrownMappingPaths (pathDiagram)

private noncomputable abbrev Written := (PrefixLimits.stage (sortEq := sortEq) cover).written
private abbrev Profile := accepted.signature.profile actualChain

private def callee : accepted.signature.Operation := ⟨false,PUnit.unit⟩
private def caller : accepted.signature.Operation := ⟨true,PUnit.unit⟩

private abbrev InputScope := (Profile).scopeOf caller
private def earlierSlot : InputScope.Variable := .inl (.inr PUnit.unit)
private def lineSlot : InputScope.Variable := .inr PUnit.unit

private def lowerView : DemandTerm Profile InputScope () 1 :=
  .project () (.restrict (CubeSub.close false) (.var lineSlot))

private def originalInput : DemandTerm Profile InputScope () 1 := .var earlierSlot

private def arguments : DemandSubstitution Profile ((Profile).scopeOf callee) InputScope :=
  fun slot => .var slot

private def calledBody : DemandTerm Profile InputScope () 1 :=
  DemandTerm.call (R := Profile) (scope := InputScope) callee arguments

private theorem caller_guard : ∀ (g : (Written.domains.templates actualChain).Index caller),
    (Written.domains.templates actualChain).test caller g = .equal lowerView originalInput := by
  unfold Written
  rw [sameWritten]
  rintro ((no | ⟨_,impossible⟩) | ⟨named,visible⟩)
  · exact no.elim
  · cases impossible
  · cases named
    rfl

private theorem callee_guard : ∀ (g : (Written.domains.templates actualChain).Index callee),
    ((Written.domains.templates actualChain).test callee g).substitutePositive arguments =
      .equal lowerView originalInput := by
  unfold Written
  rw [sameWritten]
  rintro ((no | ⟨_,impossible⟩) | ⟨named,visible⟩)
  · exact no.elim
  · cases impossible
  · cases named
    rfl

private noncomputable def originalGuard : (Written.domains.templates actualChain).Index caller := by
  unfold Written
  rw [sameWritten]
  exact .inr ⟨PUnit.unit,rfl⟩

private noncomputable def calledGuard : (Written.domains.templates actualChain).Index callee := by
  unfold Written
  rw [sameWritten]
  exact .inr ⟨PUnit.unit,rfl⟩

private def program : Program accepted.signature actualChain where
  body := by
    rintro ⟨root,branch⟩
    cases root <;> cases branch
    · exact .var earlierSlot
    · exact calledBody

private def rank (op : accepted.signature.Operation) : Nat := if (show Bool from op.1) then 1 else 0

private theorem original_license :
    calledBody.Licensed (Written.domains.templates actualChain) (Entails (OriginalGuard Written caller)) := by
  refine DemandTerm.Licensed.call (R := Profile) (Γ := InputScope)
    (templates := Written.domains.templates actualChain)
    (assumed := Entails (OriginalGuard Written caller)) callee arguments ?_ ?_
  · intro slot
    exact .var slot
  · intro check
    exact Entails.given ⟨originalGuard,(caller_guard originalGuard).trans (callee_guard check).symm⟩

private theorem strict_rank :
    CallsEarlier (fun callee => rank callee < rank caller) calledBody :=
  ⟨by decide,fun _ => True.intro⟩

private noncomputable def schedule : Schedule Written program where
  before first next := rank first < rank next
  wellFounded := (measure rank).wf
  licensed := by
    rintro ⟨root,branch⟩
    cases root <;> cases branch
    · exact .var earlierSlot
    · exact ranked_of_licensed Written _ _ original_license strict_rank

private def isCall {i d} : DemandTerm Profile InputScope i d → Bool
  | .call _ _ => true
  | _ => false

private def mentionsCall : DemandTest Profile InputScope → Bool
  | .defined term => isCall term
  | .equal first next => isCall first || isCall next

private theorem no_call_in_original_guard (guard : (Written.domains.templates actualChain).Index caller) :
    mentionsCall ((Written.domains.templates actualChain).test caller guard) = false := by
  rw [caller_guard guard]
  rfl

/-- This actual body uses the new criterion. Its output is a call and
    the written guard tests only the two structural expressions. -/
theorem old_witness_is_impossible : ¬ ResultWitness Written program caller := by
  intro witness
  cases witness with
  | geometric structural => exact structural.elim
  | defined guard observed =>
    have found : mentionsCall ((Written.domains.templates actualChain).test caller guard) = true := by
      rw [observed]
      rfl
    exact Bool.noConfusion ((no_call_in_original_guard guard).symm.trans found)
  | equalLeft guard other observed =>
    have found : mentionsCall ((Written.domains.templates actualChain).test caller guard) = true := by
      rw [observed]
      rfl
    exact Bool.noConfusion ((no_call_in_original_guard guard).symm.trans found)
  | equalRight guard other observed =>
    have found : mentionsCall ((Written.domains.templates actualChain).test caller guard) = true := by
      rw [observed]
      change (isCall other || true) = true
      cases isCall other <;> rfl
    exact Bool.noConfusion ((no_call_in_original_guard guard).symm.trans found)

private theorem callee_guard_direct (g : (Written.domains.templates actualChain).Index callee) :
    (Written.domains.templates actualChain).test callee g = .equal lowerView originalInput := by
  revert g
  unfold Written
  rw [sameWritten]
  rintro ((no | ⟨_,impossible⟩) | ⟨named,visible⟩)
  · exact no.elim
  · cases impossible
  · cases named
    rfl

private theorem laws : Laws Written program :=
  Laws.noLaws Written program (by
    unfold Written
    rw [sameWritten]
    intro i d law
    cases law with
    | index name => exact name.elim
    | endpoint name _ => exact name.elim)

private abbrev Space := space 1 Bool
private abbrev D := diagram Space
private abbrev Path := pathDiagram D

noncomputable def codePaths := checkedPaths cover program laws D
  (complete Written program schedule) (complete Written program schedule)

private def inputTuple (base : Space.At 2) (line : Space.At 3) : InputScope.Env Path := by
  rintro ((no | named) | named)
  · exact no.elim
  · cases named; exact base
  · cases named; exact line

private def twoCube : Space.At 2 := (Path.carrier ()).restrict higherLoop CubeSub.weaken
private def threeCube : Space.At 3 := (Path.carrier ()).restrict twoCube CubeSub.weaken
private def tuple := inputTuple twoCube threeCube

private theorem twoCube_nonconstant : twoCube ≠ fun _ => false := by
  intro same
  have read := congrArg (fun cube => (Path.carrier ()).restrict cube (CubeSub.close false)) same
  exact higherLoop_nonconstant ((restrict_weaken_close (Path.carrier ()) higherLoop false).symm.trans read)

private theorem equality_guard :
    Derives Written program Path (.guard tuple (.equal lowerView originalInput)) := by
  have moved : Derives Written program Path (.evaluation tuple lowerView
      (Space.restrict threeCube (CubeSub.close false).lift)) :=
    .project () (.restrict (CubeSub.close false) (.var tuple lineSlot))
  have exactRead := restrict_weaken_close (Path.carrier ()) twoCube false
  refine .equal ?_ (.var tuple earlierSlot)
  exact (congrArg (fun point => Derives Written program Path (.evaluation tuple lowerView point)) exactRead).mp moved

private theorem callee_admits : Derives Written program Path (.admitted callee tuple) :=
  .admit (fun check => (callee_guard_direct check).symm ▸ equality_guard)

private theorem caller_admits : Derives Written program Path (.admitted caller tuple) :=
  .admit (fun check => (caller_guard check).symm ▸ equality_guard)

/-- The inherited geometric guard licenses the actual guarded call.
    The output is the original nonconstant higher cube. -/
theorem computes_higher_output_with_guarded_call :
    ∃ row : codePaths.rows.Row caller, codePaths.rows.output row = twoCube ∧
      codePaths.rows.output row ≠ fun _ => false := by
  have planned : Derives Written program Path (.evaluation tuple (program.body caller) twoCube) :=
    .call arguments tuple (fun slot => .var tuple slot) callee_admits (.var tuple earlierSlot)
  obtain ⟨result,reading⟩ := (complete Written program schedule) caller tuple caller_admits
  have same := evaluation_unique Written program reading planned
  exact ⟨⟨tuple,result,caller_admits,reading⟩,same,fun different => twoCube_nonconstant (same.symm.trans different)⟩

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RankedOperationalTotality.ActualGuardedBody
