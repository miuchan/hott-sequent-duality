import CubicalSignatureRankedOperationalTotality

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.ValueIndexedRecursion

open BoundSides (CubeSub)
open Signature LedgerIteration ConstructorCharts ScheduledTarget
open RawPrefixRecovery.Models (Rows Full)
open RecursivePathModels (Claim)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {sig : Signature J} (written : Presentation sig)

set_option hygiene false in
local notation "P" => sig.profile C
set_option hygiene false in
local notation "Tests" => written.domains.templates C

/-- At a constructor invocation, the current input may select a term
    of the original output sort, cube rank, and scope. All calls in
    a selected term and all original written guards are still strict. -/
abbrev BodyAt (sig : Signature J) (C : DiagramChain.{m,m,m,m} S J) (X : Diagram.{m,m,m} J) :=
  ∀ (op : sig.Operation), ((P).scopeOf op).Env X →
    DemandTerm (P) ((P).scopeOf op) ((P).outputSort op) ((P).outputCube op)

variable {X Y : Diagram.{m,m,m} J}

/-- A strict map has to transport the branch decision as well as
    its input cube. In particular this holds for fixed observable
    tags and maps over their tag diagram. -/
def PreservesBody (body : BodyAt sig C X) (next : BodyAt sig C Y) (map : DiagramMap X Y) : Prop :=
  ∀ op input, next op (input.map map) = body op input

/-- A row's output is read by a recursive proof tree following its
    actual program body. The call rule also checks the full original
    guard at the recursively computed input tuple. -/
inductive Derives (written : Presentation sig) (body : BodyAt sig C X) :
    Claim sig C X → Prop where
  | admit {op : sig.Operation} {input : ((P).scopeOf op).Env X}
      (checks : ∀ guard, Derives written body (.guard input ((Tests).test op guard))) :
      Derives written body (.admitted op input)
  | var {scope : DemandScope.{m,m,m} J} (input : scope.Env X) (name : scope.Variable) :
      Derives written body (.evaluation input (.var name) (input name))
  | restrict {scope : DemandScope.{m,m,m} J} {input : scope.Env X} {i d e} (move : CubeSub d e)
      {term : DemandTerm (P) scope i d} {observed : (X.carrier i).At d}
      (reading : Derives written body (.evaluation input term observed)) :
      Derives written body (.evaluation input (.restrict move term) ((X.carrier i).restrict observed move))
  | project {scope : DemandScope.{m,m,m} J} {input : scope.Env X} {i k d} (arrow : J.Hom i k)
      {term : DemandTerm (P) scope i d} {observed : (X.carrier i).At d}
      (reading : Derives written body (.evaluation input term observed)) :
      Derives written body (.evaluation input (.project arrow term) ((X.arrow arrow).apply observed))
  | call {scope : DemandScope.{m,m,m} J} {input : scope.Env X} {op : sig.Operation}
      (arguments : ∀ slot : (P).Slot op, DemandTerm (P) scope ((P).inputSort op slot) ((P).inputCube op slot))
      (operands : ((P).scopeOf op).Env X)
      {result : (X.carrier ((P).outputSort op)).At ((P).outputCube op)}
      (readings : ∀ slot, Derives written body (.evaluation input (arguments slot) (operands slot)))
      (admitted : Derives written body (.admitted op operands))
      (calculated : Derives written body (.evaluation operands (body op operands) result)) :
      Derives written body (.evaluation input (.call op arguments) result)
  | defined {scope : DemandScope.{m,m,m} J} {input : scope.Env X} {i d}
      {term : DemandTerm (P) scope i d} {observed : (X.carrier i).At d}
      (reading : Derives written body (.evaluation input term observed)) :
      Derives written body (.guard input (.defined term))
  | equal {scope : DemandScope.{m,m,m} J} {input : scope.Env X} {i d}
      {first next : DemandTerm (P) scope i d} {observed : (X.carrier i).At d}
      (lower : Derives written body (.evaluation input first observed))
      (upper : Derives written body (.evaluation input next observed)) :
      Derives written body (.guard input (.equal first next))

variable (body : BodyAt sig C X)

theorem derives_natural (map : DiagramMap X Y) {next : BodyAt sig C Y}
    (stable : PreservesBody body next map) {claim : Claim sig C X}
    (proof : Derives written body claim) : Derives written next (claim.push map) := by
  induction proof with
  | admit _ same => exact .admit same
  | var input name => exact .var (input.map map) name
  | restrict move _ ih =>
    simp only [Claim.push] at ih ⊢
    rw [← (map.component _).natural]
    exact .restrict move ih
  | project arrow _ ih =>
    simp only [Claim.push] at ih ⊢
    rw [← map.commutes]
    exact .project arrow ih
  | @call scope input op arguments operands value _ _ _ readings admitted result =>
    exact .call arguments (operands.map map) readings admitted ((stable op operands).symm ▸ result)
  | defined _ ih => exact .defined ih
  | equal _ _ first next => exact .equal first next

private def InspectTerm {scope : DemandScope.{m,m,m} J} (input : scope.Env X) :
    {i : J.Obj} → {d : Nat} → (term : DemandTerm (P) scope i d) → (X.carrier i).At d → Prop
  | _, _, .var name, observed => input name = observed
  | _, _, .restrict move term, observed =>
    ∃ earlier, Derives written body (.evaluation input term earlier) ∧
      (X.carrier _).restrict earlier move = observed
  | _, _, .project arrow term, observed =>
    ∃ earlier, Derives written body (.evaluation input term earlier) ∧
      (X.arrow arrow).apply earlier = observed
  | _, _, .call op arguments, observed =>
    ∃ operands : ((P).scopeOf op).Env X,
      (∀ slot, Derives written body (.evaluation input (arguments slot) (operands slot))) ∧
      Derives written body (.admitted op operands) ∧
      Derives written body (.evaluation operands (body op operands) observed)

private def Inspect : Claim sig C X → Prop
  | .evaluation input term observed => InspectTerm written body input term observed
  | .admitted op input => ∀ guard, Derives written body (.guard input ((Tests).test op guard))
  | .guard input (.defined term) => ∃ output, Derives written body (.evaluation input term output)
  | .guard input (.equal first next) => ∃ output,
    Derives written body (.evaluation input first output) ∧
    Derives written body (.evaluation input next output)

private theorem inspect {claim : Claim sig C X} (proof : Derives written body claim) :
    Inspect written body claim := by
  cases proof with
  | admit checks => exact checks
  | var _ _ => rfl
  | restrict _ reading => exact ⟨_,reading,rfl⟩
  | project _ reading => exact ⟨_,reading,rfl⟩
  | call _ operands reads valid result => exact ⟨operands,reads,valid,result⟩
  | defined reading => exact ⟨_,reading⟩
  | equal lower upper => exact ⟨_,lower,upper⟩

private def Determines : Claim sig C X → Prop
  | .evaluation input term value =>
    ∀ other, Derives written body (.evaluation input term other) → value = other
  | _ => True

/-- Compare completed derivations by their actual recursive output
    subtrees. Global termination is not required for uniqueness. -/
private theorem derives_determines {claim : Claim sig C X} (proof : Derives written body claim) :
    Determines written body claim := by
  induction proof with
  | admit _ _ => trivial
  | var input name =>
    intro other read
    exact inspect written body read
  | restrict move _ ih =>
    intro other read
    obtain ⟨_,child,reads⟩ := inspect written body read
    exact (congrArg (fun cube => (X.carrier _).restrict cube move) (ih _ child)).trans reads
  | project arrow _ ih =>
    intro other read
    obtain ⟨_,child,reads⟩ := inspect written body read
    exact (congrArg (X.arrow arrow).apply (ih _ child)).trans reads
  | call arguments operands _ _ _ each _ result =>
    intro other read
    obtain ⟨others,otherReads,_,computed⟩ := inspect written body read
    have same : operands = others := funext fun slot => each slot _ (otherReads slot)
    cases same
    exact result _ computed
  | defined _ _ => trivial
  | equal _ _ _ _ => trivial

theorem evaluation_unique {scope : DemandScope.{m,m,m} J} {input : scope.Env X} {i d}
    {term : DemandTerm (P) scope i d} {a b : (X.carrier i).At d}
    (one : Derives written body (.evaluation input term a))
    (two : Derives written body (.evaluation input term b)) : a = b :=
  derives_determines written body one b two

/-- A generated row stores the literal guard proofs and the proof
    of its computed output, including all recursed calls. -/
structure Row (op : sig.Operation) where
  input : ((P).scopeOf op).Env X
  output : (X.carrier ((P).outputSort op)).At ((P).outputCube op)
  admitted : Derives written body (.admitted op input)
  calculated : Derives written body (.evaluation input (body op input) output)

namespace Row

theorem ext {op : sig.Operation} {first next : Row written body op}
    (inputs : first.input = next.input) (outputs : first.output = next.output) : first = next := by
  cases first
  cases next
  cases inputs
  cases outputs
  rfl

end Row

def records : Rows (C := C) sig X where
  Row op := Row written body op
  input row slot := row.input slot
  output row := row.output

private def Meaning : Claim sig C X → Prop
  | .admitted op input => ∀ guard, ((Tests).test op guard).Holds (records written body) input
  | .evaluation input term observed => DemandTerm.Eval (records written body) input term observed
  | .guard input test => test.Holds (records written body) input

theorem sound {claim : Claim sig C X} (proof : Derives written body claim) :
    Meaning written body claim := by
  induction proof with
  | admit _ checks => exact checks
  | var _ name => exact .var name
  | restrict move _ reading => exact .restrict move reading
  | project arrow _ reading => exact .project arrow reading
  | @call scope input op arguments operands result _ admitted calculated each _ _ =>
    let row : Row written body op := ⟨operands,result,admitted,calculated⟩
    exact DemandTerm.Eval.call (records := records written body) (env := input) arguments row each
  | defined _ reading => exact ⟨_,reading⟩
  | equal _ _ lower upper => exact ⟨_,lower,upper⟩

theorem complete_evaluation {scope : DemandScope.{m,m,m} J} {input : scope.Env X} {i d}
    {term : DemandTerm (P) scope i d} {observed : (X.carrier i).At d}
    (proof : DemandTerm.Eval (records written body) input term observed) :
    Derives written body (.evaluation input term observed) := by
  induction proof with
  | var name => exact .var input name
  | restrict move _ reading => exact .restrict move reading
  | project arrow _ reading => exact .project arrow reading
  | call arguments row _ each => exact .call arguments row.input each row.admitted row.calculated

theorem evaluation_iff {scope : DemandScope.{m,m,m} J} (input : scope.Env X) {i d}
    (term : DemandTerm (P) scope i d) (value : (X.carrier i).At d) :
    Derives written body (.evaluation input term value) ↔
      DemandTerm.Eval (records written body) input term value :=
  ⟨sound written body,complete_evaluation written body⟩

theorem guard_iff {scope : DemandScope.{m,m,m} J} (input : scope.Env X) (test : DemandTest (P) scope) :
    Derives written body (.guard input test) ↔ test.Holds (records written body) input := by
  refine ⟨sound written body,?_⟩
  cases test with
  | defined term =>
    rintro ⟨_,reading⟩
    exact .defined (complete_evaluation written body reading)
  | equal first next =>
    rintro ⟨_,lower,upper⟩
    exact .equal (complete_evaluation written body lower) (complete_evaluation written body upper)

/-- Completeness is required only on tuples satisfying the original
    guards. Undefined output cannot remove such a tuple from the
    written constructor domain. -/
def OutputComplete : Prop :=
  ∀ (op : sig.Operation) (input : ((P).scopeOf op).Env X),
    Derives written body (.admitted op input) →
    ∃ value, Derives written body (.evaluation input (body op input) value)

theorem full_domains_iff :
    FullTarget (records written body) (Tests) ↔ OutputComplete written body := by
  constructor
  · intro full op input allowed
    obtain ⟨row,exactInput⟩ := full.eligible input (sound written body allowed)
    exact ⟨row.output,(funext exactInput) ▸ row.calculated⟩
  · intro total
    refine ⟨?_,?_,?_⟩
    · intro op first next same
      have equals : first.input = next.input := funext same
      exact evaluation_unique written body first.calculated (equals.symm ▸ next.calculated)
    · intro op input checked
      have admitted : Derives written body (.admitted op input) :=
        .admit fun guard => (guard_iff written body input ((Tests).test op guard)).mpr (checked guard)
      obtain ⟨value,calculated⟩ := total op input admitted
      exact ⟨⟨input,value,admitted,calculated⟩,fun _ => rfl⟩
    · intro op row test
      exact sound written body row.admitted test


/-- The rank concerns the operation together with the exact environment
    of its declared input telescope. -/
abbrev Invocation (sig : Signature J) (C : DiagramChain.{m,m,m,m} S J)
    (X : Diagram.{m,m,m} J) :=
  Σ op : sig.Operation, ((P).scopeOf op).Env X

section Totality

variable {scope : DemandScope.{m,m,m} J} (input : scope.Env X)
  (smaller : Invocation sig C X → Prop)

/-- A call certificate checks the actual evaluated operands, proves the
    original callee guards there, and decreases at that invocation.
    Known readings may also be used directly, without a fresh call. -/
inductive License : ∀ {i d}, DemandTerm (P) scope i d → Prop where
  | var (name : scope.Variable) : License (.var name)
  | restrict {i d e} (move : CubeSub d e) {term : DemandTerm (P) scope i d} :
      License term → License (.restrict move term)
  | project {i k d} (arrow : J.Hom i k) {term : DemandTerm (P) scope i d} :
      License term → License (.project arrow term)
  | call (op : sig.Operation) (arguments : DemandSubstitution (P) ((P).scopeOf op) scope)
      (each : ∀ slot, License (arguments slot))
      (check : ∀ operands : ((P).scopeOf op).Env X,
        (∀ slot, Derives written body (.evaluation input (arguments slot) (operands slot))) →
        (∀ guard, Derives written body (.guard operands ((Tests).test op guard))) ∧
          smaller ⟨op,operands⟩) :
      License (DemandTerm.call (R := (P)) (scope := scope) op arguments)
  | known {i d} {term : DemandTerm (P) scope i d} {value : (X.carrier i).At d}
      (reading : Derives written body (.evaluation input term value)) : License term

theorem functional : TargetEvaluation.Functional (records written body) := by
  intro op first next exactInput
  have same : first.input = next.input := funext exactInput
  exact evaluation_unique written body first.calculated (same.symm ▸ next.calculated)

/-- Verify the callee checks before substitution in the caller input,
    and use the actual recursively computed operands for the rank. -/
theorem call_of_substituted_guards {op : sig.Operation}
    (arguments : DemandSubstitution (P) ((P).scopeOf op) scope)
    (each : ∀ slot, License written body input smaller (arguments slot))
    (guards : ∀ guard,
      Derives written body (.guard input (((Tests).test op guard).substitutePositive arguments)))
    (decrease : ∀ operands : ((P).scopeOf op).Env X,
      (∀ slot, Derives written body (.evaluation input (arguments slot) (operands slot))) →
      smaller ⟨op,operands⟩) :
    License written body input smaller (DemandTerm.call (R := (P)) (scope := scope) op arguments) := by
  refine .call op arguments each fun operands readings => ⟨?_,decrease operands readings⟩
  intro guard
  apply (guard_iff written body operands ((Tests).test op guard)).mpr
  apply (DemandTest.holds_substitutePositive_iff arguments
    (fun slot => sound written body (readings slot)) (functional written body) ((Tests).test op guard)).mp
  exact sound written body (guards guard)

theorem evaluate {i d} {term : DemandTerm (P) scope i d}
    (licensed : License written body input smaller term)
    (previous : ∀ op (operands : ((P).scopeOf op).Env X), smaller ⟨op,operands⟩ →
      Derives written body (.admitted op operands) →
      ∃ value, Derives written body (.evaluation operands (body op operands) value)) :
    ∃ value, Derives written body (.evaluation input term value) := by
  induction licensed with
  | var name => exact ⟨_,.var input name⟩
  | restrict move _ result =>
    obtain ⟨_,read⟩ := result
    exact ⟨_,.restrict move read⟩
  | project arrow _ result =>
    obtain ⟨_,read⟩ := result
    exact ⟨_,.project arrow read⟩
  | call op arguments _ check each =>
    let operands : ((P).scopeOf op).Env X := fun slot => Classical.choose (each slot)
    have readings : ∀ slot, Derives written body (.evaluation input (arguments slot) (operands slot)) :=
      fun slot => Classical.choose_spec (each slot)
    obtain ⟨checks,less⟩ := check operands readings
    have admitted : Derives written body (.admitted op operands) := .admit checks
    obtain ⟨result,calculated⟩ := previous op operands less admitted
    exact ⟨result,.call arguments operands readings admitted calculated⟩
  | known reading => exact ⟨_,reading⟩

structure Schedule where
  before : Invocation sig C X → Invocation sig C X → Prop
  wellFounded : WellFounded before
  licensed : ∀ op (input : ((P).scopeOf op).Env X),
    Derives written body (.admitted op input) →
    License written body input (fun called => before called ⟨op,input⟩) (body op input)

/-- Every admitted tuple in an invocation-ranked program has a
    computed output. This constructs the actual generated rows. -/
theorem complete (schedule : Schedule written body) : OutputComplete written body := by
  have all : ∀ current : Invocation sig C X,
      Derives written body (.admitted current.1 current.2) →
      ∃ value, Derives written body (.evaluation current.2 (body current.1 current.2) value) := by
    intro current
    induction current using schedule.wellFounded.induction with
    | h invocation previous =>
      intro admitted
      exact evaluate written body invocation.2 _ (schedule.licensed invocation.1 invocation.2 admitted)
        (fun op operands less => previous ⟨op,operands⟩ less)
  exact fun op input => all ⟨op,input⟩

end Totality

section Models

def Laws : Prop :=
  ∀ {i d} (law : written.Law i d)
    (row : (records written body).Row (written.equation law).op),
    Derives written body (.evaluation row.input ((written.equation law).result.lower C)
      (((written.equation law).lower C).observe row.output))

theorem Laws.noLaws (absent : ∀ i d, written.Law i d → False) : Laws written body := by
  intro i d law row
  exact (absent i d law).elim

theorem full (complete : OutputComplete written body) (laws : Laws written body) :
    Full written (records written body) := by
  refine ⟨(full_domains_iff written body).mpr complete,?_⟩
  intro i d law
  dsimp only
  intro row
  exact sound written body (laws law row)

def rowMap {next : BodyAt sig C Y} (map : DiagramMap X Y) (stable : PreservesBody body next map) :
    DemandInterpretation.Map (records written body) (records written next) map where
  row {op} row := ⟨row.input.map map,(map.component _).apply row.output,
    derives_natural written body map stable row.admitted,
    (stable op row.input).symm ▸ derives_natural written body map stable row.calculated⟩
  input _ _ := rfl
  output _ := rfl

/-- Fixing a tag diagram makes branch decisions natural for maps
    over those tags, without requiring all geometric maps to
    preserve tests such as inequality on the underlying carriers. -/
def bodyOver {T : Diagram.{m,m,m} J} (tag : DiagramMap X T) (choices : BodyAt sig C T) : BodyAt sig C X :=
  fun op input => choices op (input.map tag)

theorem preserves_bodyOver {T : Diagram.{m,m,m} J} (source : DiagramMap X T) (target : DiagramMap Y T)
    (choices : BodyAt sig C T) (map : DiagramMap X Y) (over : composeMap map target = source) :
    PreservesBody (bodyOver source choices) (bodyOver target choices) map := by
  cases over
  intro op input
  rfl

end Models

section Interpretation

variable {next : BodyAt sig C Y} (target : Rows (C := C) sig Y)

/-- Every recorded output in the target satisfies its selected body
    equation on the actual input, using the original strict term language. -/
def Agrees : Prop :=
  ∀ {op : sig.Operation} (row : target.Row op),
    DemandTerm.Eval target (fun slot => target.input row slot)
      (next op (fun slot => target.input row slot)) (target.output row)

private def Reads : Claim sig C Y → Prop
  | .admitted op input => ∀ guard, ((Tests).test op guard).Holds target input
  | .evaluation input term value => DemandTerm.Eval target input term value
  | .guard input guard => guard.Holds target input

variable (targetFull : FullTarget target (Tests)) (agrees : Agrees (next := next) target)

include targetFull agrees in
theorem interpreted {claim : Claim sig C Y} (proof : Derives written next claim) :
    Reads written target claim := by
  induction proof with
  | admit _ checks => exact checks
  | var _ name => exact .var name
  | restrict move _ read => exact .restrict move read
  | project arrow _ read => exact .project arrow read
  | @call scope input op arguments operands result _ _ _ each guards computed =>
    obtain ⟨row,inputsExact⟩ := targetFull.eligible operands guards
    have bodyReading : DemandTerm.Eval target operands (next op operands) (target.output row) :=
      (funext inputsExact) ▸ agrees row
    have same : target.output row = result :=
      TargetEvaluation.unique target operands targetFull.functional (next op operands) bodyReading computed
    exact same ▸ (DemandTerm.Eval.call (records := target) (env := input) arguments row
      (fun slot => (inputsExact slot).symm ▸ each slot))
  | defined _ reading => exact ⟨_,reading⟩
  | equal _ _ first last => exact ⟨_,first,last⟩

variable (map : DiagramMap X Y) (stable : PreservesBody body next map)

include targetFull agrees stable in
private theorem exists_row {op : sig.Operation} (row : (records written body).Row op) :
    ∃ actual : target.Row op, ∀ slot, target.input actual slot = (row.input.map map) slot :=
  targetFull.eligible (row.input.map map)
    (interpreted written target targetFull agrees (derives_natural written body map stable row.admitted))

/-- Interpretation over a branch-preserving geometric map into a
    full model, without imposing a syntactic operation order. -/
noncomputable def interpretRows :
    DemandInterpretation.Map (records written body) target map where
  row row := Classical.choose (exists_row written body target targetFull agrees map stable row)
  input row slot := Classical.choose_spec (exists_row written body target targetFull agrees map stable row) slot
  output {op} row := by
    let actual := Classical.choose (exists_row written body target targetFull agrees map stable row)
    let inputs := Classical.choose_spec (exists_row written body target targetFull agrees map stable row)
    have atTuple : DemandTerm.Eval target (row.input.map map) (next op (row.input.map map)) (target.output actual) :=
      (funext inputs) ▸ agrees actual
    have calculated : Derives written next (.evaluation (row.input.map map) (next op (row.input.map map))
        ((map.component _).apply row.output)) :=
      (stable op row.input).symm ▸ derives_natural written body map stable row.calculated
    exact TargetEvaluation.unique target _ targetFull.functional _ atTuple
      (interpreted written target targetFull agrees calculated)

private theorem rowMaps_equal
    {first nextMap : DemandInterpretation.Map (records written body) target map}
    (same : ∀ {op : sig.Operation} (row : (records written body).Row op), first.row row = nextMap.row row) :
    first = nextMap := by
  cases first with
  | mk pick _ _ =>
    cases nextMap with
    | mk chosen _ _ =>
      have functions : @pick = @chosen := funext fun op => funext fun row => same row
      cases functions
      rfl

/-- Separated targets have a unique interpretation over each fixed
    branch-preserving geometric map. -/
theorem interpretRows_unique (separated : RoofNerves.RowSeparated target)
    (other : DemandInterpretation.Map (records written body) target map) :
    other = interpretRows written body target targetFull agrees map stable := by
  apply rowMaps_equal
  intro op row
  apply separated
  intro slot
  exact (other.input row slot).trans
    ((interpretRows written body target targetFull agrees map stable).input row slot).symm

end Interpretation

section OldPrograms

/-- A constant selector recovers exactly the original operational
    proof trees. The earlier strict body language is a special case. -/
theorem constant_derives_iff (program : OperationalPathModels.Program sig C)
    {claim : Claim sig C X} :
    Derives written (fun op _ => program.body op) claim ↔
      OperationalPathModels.Derives written program X claim := by
  constructor
  · intro proof
    induction proof with
    | admit _ checks => exact .admit checks
    | var input name => exact .var input name
    | restrict move _ reading => exact .restrict move reading
    | project arrow _ reading => exact .project arrow reading
    | call arguments operands _ _ _ readings admitted computed =>
      exact .call arguments operands readings admitted computed
    | defined _ reading => exact .defined reading
    | equal _ _ first last => exact .equal first last
  · intro proof
    induction proof with
    | admit _ checks => exact .admit checks
    | var input name => exact .var input name
    | restrict move _ reading => exact .restrict move reading
    | project arrow _ reading => exact .project arrow reading
    | call arguments operands _ _ _ readings admitted computed =>
      exact .call arguments operands readings admitted computed
    | defined _ reading => exact .defined reading
    | equal _ _ first last => exact .equal first last

end OldPrograms

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.ValueIndexedRecursion

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.ValueIndexedRecursion.ActualGuardedRecursion

open BoundSides (CubeSub)
open ValueIndexedRecursion
open CoherentTableSeedComparison (space TableMap)
open BrownMappingPaths (pathDiagram endpointDiagram constantDiagram)
open Signature LedgerIteration ConstructorCharts ScheduledTarget
open AppendConstruction FiniteRawScope
open DeclarativeRaw.Named (Names)

private abbrev sort : SortCategory.{0,0} := {
  Obj := Unit
  Hom _ _ := Nat
  id _ := 0
  thenDo first next := first + next
  id_then := Nat.zero_add
  then_id := Nat.add_zero
  assoc := Nat.add_assoc
}

private def predecessor {a b : sort.Obj} : sort.Hom a b := 1

/-- The structural endomorphisms decrease the discrete counter but
    preserve the full Boolean cube labels. -/
private def diagram (labels : Type) (initial : labels) : Diagram.{0,0,0} sort where
  carrier _ := space ⟨Nat,labels,⟨initial⟩⟩
  arrow steps := (TableMap.cubical
    (A := ⟨Nat,labels,⟨initial⟩⟩) (B := ⟨Nat,labels,⟨initial⟩⟩)
    ⟨fun counter => counter - (show Nat from steps),fun _ => id⟩)
  identity _ := rfl
  compose first next value := Prod.ext (Nat.sub_sub value.1 first next) rfl

private abbrev D := diagram Bool false
private abbrev Tags := diagram PUnit PUnit.unit

private def tag : DiagramMap D Tags where
  component _ := TableMap.cubical
    (A := ⟨Nat,Bool,⟨false⟩⟩) (B := ⟨Nat,PUnit,⟨PUnit.unit⟩⟩)
    ⟨id,fun _ _ => PUnit.unit⟩
  commutes _ _ := rfl

private def chain : DiagramChain DirectedStages.natural sort where
  stage _ := Tags
  advance _ := CoverModels.identity _
  identity _ := rfl
  compose _ _ _ := rfl

private def noNames {A : Type} : Names Unit A where
  lookup _ := none
  denotes _ _ := False
  exact _ _ := by simp

private def names : Names Unit sort.Obj where
  lookup _ := some ()
  denotes _ x := () = x
  exact _ _ := ⟨Option.some.inj,congrArg some⟩

private def table : ProfileCompiler.Table Unit Unit Unit Unit Unit where
  names := names
  declare _ := .product PUnit noNames (fun _ => .literal () 1) <|
    .product PUnit noNames (fun _ => .literal () 2) (.result noNames (.literal () 1))

private def firstNames : Names Unit (Sum PEmpty PUnit) where
  lookup _ := some (.inr PUnit.unit)
  denotes _ slot := .inr PUnit.unit = slot
  exact _ _ := ⟨Option.some.inj,congrArg some⟩

private def rawBody : Body (J := sort) table where
  arguments := by
    rintro ⟨root,branch⟩
    cases root
    cases branch
    exact .extend (.extend .empty noNames (fun _ => none)) firstNames
      (fun _ => some ⟨(),1,⟨(),2,predecessor,CubeSub.close false⟩,.var ()⟩)
  IndexLaw _ _ := PEmpty
  index law := law.elim
  Identity := PEmpty
  identity law := law.elim

private def layouts : WrittenLayouts rawBody where
  roots := ⟨1,fun _ => (),fun _ => 0,fun _ => rfl,fun _ => Subsingleton.elim _ _⟩
  binders _ := .product ConstructorOperands.Layout.unit (.product ConstructorOperands.Layout.unit .result)
  indices := ⟨[],fun address => address.2.2.elim⟩
  cells := FiniteNamedCompiler.Cover.empty

private def sortEq : DecidableEq sort.Obj := inferInstanceAs (DecidableEq Unit)
private def arrowEq (_ _ : Unit) : DecidableEq Nat := inferInstance

/-- The written constructor is checked by the raw compiler. Its
    rank-two input has a rank-one lower face with counter decreased
    by one, required to equal the other input. -/
def accepted : AdaptiveSequential.Stage (VarLabel := Unit) (Token := Unit) chain names sortEq :=
  ⟨Unit,Unit,table,rawBody,(layouts.compile chain names sortEq arrowEq).get (by decide)⟩

private abbrev Profile := accepted.signature.profile chain
private abbrev Written := accepted.written
private abbrev op : accepted.signature.Operation := ⟨(),PUnit.unit⟩
private abbrev InputScope := (Profile).scopeOf op
private def baseSlot : InputScope.Variable := .inl (.inr PUnit.unit)
private def lineSlot : InputScope.Variable := .inr PUnit.unit

private theorem op_unique (called : accepted.signature.Operation) : called = op := by
  rcases called with ⟨root,tag⟩
  cases root
  cases tag
  rfl

private def lower : DemandTerm Profile InputScope () 1 :=
  .project (predecessor (a := ())) (.restrict (CubeSub.close false) (.var lineSlot))

private def guardAddress : (Written.domains.templates chain).Index op :=
  .inr ⟨PUnit.unit,rfl⟩

private theorem original_guard (guard : (Written.domains.templates chain).Index op) :
    (Written.domains.templates chain).test op guard = .equal lower (.var baseSlot) := by
  rcases guard with (empty | ⟨_,impossible⟩) | ⟨name,available⟩
  · exact empty.elim
  · cases impossible
  · cases name
    rfl

private def arguments : DemandSubstitution Profile InputScope InputScope :=
  fun slot => .project predecessor (.var slot)

private def recurse : DemandTerm Profile InputScope () 1 :=
  DemandTerm.call (R := Profile) (scope := InputScope) op arguments

private def choices : BodyAt accepted.signature chain Tags := by
  rintro ⟨root,name⟩
  cases root
  cases name
  intro input
  exact if (input lineSlot).1 = 0 then .var baseSlot else recurse

private def on {X : Diagram.{0,0,0} sort} (mark : DiagramMap X Tags) :
    BodyAt accepted.signature chain X := bodyOver mark choices

private def atInput {X : Diagram.{0,0,0} sort} (mark : DiagramMap X Tags) (input : InputScope.Env X) : Nat :=
  (((mark.component ()).apply (input lineSlot)) : (Tags.carrier ()).At 2).1

private def rank {X : Diagram.{0,0,0} sort} (mark : DiagramMap X Tags)
    (invocation : Invocation accepted.signature chain X) : Nat :=
  match invocation with
  | ⟨⟨(),PUnit.unit⟩,inputs⟩ => atInput mark inputs

private theorem rank_at_op {X : Diagram.{0,0,0} sort} (mark : DiagramMap X Tags) (input : InputScope.Env X) :
    rank mark ⟨op,input⟩ = atInput mark input := rfl

private theorem selected {X : Diagram.{0,0,0} sort} (mark : DiagramMap X Tags) (input : InputScope.Env X) :
    on mark op input = (if atInput mark input = 0 then .var baseSlot else recurse) := rfl

variable {X : Diagram.{0,0,0} sort} (mark : DiagramMap X Tags)

private theorem actual_equality (input : InputScope.Env X)
    (ready : Derives Written (on mark) (.admitted op input)) :
    (X.arrow predecessor).apply ((X.carrier ()).restrict (input lineSlot) (CubeSub.close false)) =
      input baseSlot := by
  have checks : ∀ guard, Derives Written (on mark)
      (.guard input ((Written.domains.templates chain).test op guard)) := inspect Written (on mark) ready
  have eqRead := checks guardAddress
  rw [original_guard guardAddress] at eqRead
  have observed := inspect Written (on mark) eqRead
  obtain ⟨_,left,right⟩ := observed
  have knownLeft : Derives Written (on mark) (.evaluation input lower
      ((X.arrow predecessor).apply ((X.carrier ()).restrict (input lineSlot) (CubeSub.close false)))) :=
    .project predecessor (.restrict (CubeSub.close false) (.var input lineSlot))
  exact (evaluation_unique Written (on mark) knownLeft left).trans
    (evaluation_unique Written (on mark) right (.var input baseSlot))

private theorem licensed (input : InputScope.Env X)
    (ready : Derives Written (on mark) (.admitted op input)) :
    License Written (on mark) input (fun smaller => rank mark smaller < rank mark ⟨op,input⟩) (on mark op input) := by
  by_cases zero : atInput mark input = 0
  · have chosen : on mark op input = DemandTerm.var (R := Profile) baseSlot :=
      (selected mark input).trans (ite_eq_left zero)
    exact chosen.symm ▸ License.var baseSlot
  · have chosen : on mark op input = recurse :=
      (selected mark input).trans (ite_eq_right zero)
    refine chosen.symm ▸ (License.call op arguments (fun slot => .project predecessor (.var slot))
      fun operands readings => ?_)
    have projected : ∀ slot : InputScope.Variable,
        operands slot = (X.arrow predecessor).apply (input slot) := by
      intro slot
      exact evaluation_unique Written (on mark) (readings slot) (.project predecessor (.var input slot))
    refine ⟨?_,?_⟩
    · intro guard
      rw [original_guard guard]
      have same : (X.arrow predecessor).apply
          ((X.carrier ()).restrict (operands lineSlot) (CubeSub.close false)) = operands baseSlot := by
        rw [projected lineSlot, projected baseSlot]
        have commute := (X.arrow (predecessor (a := ()) (b := ()))).natural
          (input lineSlot) (CubeSub.close false)
        exact congrArg (X.arrow (predecessor (a := ()) (b := ()))).apply
          (commute.trans (actual_equality mark input ready))
      have left : Derives Written (on mark) (.evaluation operands lower
          ((X.arrow predecessor).apply ((X.carrier ()).restrict (operands lineSlot) (CubeSub.close false)))) :=
        .project predecessor (.restrict (CubeSub.close false) (.var operands lineSlot))
      exact .equal (same ▸ left) (.var operands baseSlot)
    · rw [rank_at_op, rank_at_op]
      have decreases : atInput mark operands = atInput mark input - 1 := by
        unfold atInput
        rw [projected lineSlot]
        exact congrArg (fun value : (Tags.carrier ()).At 2 => value.1)
          (mark.commutes (predecessor (a := ()) (b := ())) (input lineSlot)).symm
      rw [decreases]
      omega

private def schedule (mark : DiagramMap X Tags) : Schedule Written (on mark) where
  before first next := rank mark first < rank mark next
  wellFounded := (measure (rank mark)).wf
  licensed called inputs ready := by
    cases op_unique called
    exact licensed mark inputs ready

/-- No original model is assumed. The same proof covers every marked
    carrier, including the literal path carrier below. -/
theorem computed_domains (mark : DiagramMap X Tags) : OutputComplete Written (on mark) :=
  complete Written (on mark) (schedule mark)

private def pathTag : DiagramMap (pathDiagram D) Tags := composeMap (endpointDiagram D false) tag

private theorem baseOver (side : Bool) : composeMap (endpointDiagram D side) tag = pathTag := by
  apply DiagramMap.ext_components
  intro sort d cube
  rfl

private theorem constantOver : composeMap (constantDiagram D) pathTag = tag := by
  apply DiagramMap.ext_components
  intro sort d cube
  rfl

private theorem absent : ∀ i d, Written.Law i d → False := by
  intro i d law
  rcases law with index | cell
  · exact index.elim
  · exact cell.elim

theorem full_carrier : RawPrefixRecovery.Models.Full Written (records Written (on tag)) :=
  full Written (on tag) (computed_domains tag) (Laws.noLaws Written (on tag) absent)

theorem full_literal_paths : RawPrefixRecovery.Models.Full Written (records Written (on pathTag)) :=
  full Written (on pathTag) (computed_domains pathTag) (Laws.noLaws Written (on pathTag) absent)

def strict_endpoint (side : Bool) :=
  rowMap Written (on pathTag) (endpointDiagram D side)
    (preserves_bodyOver pathTag tag choices (endpointDiagram D side) (baseOver side))

def strict_constant :=
  rowMap Written (on tag) (constantDiagram D)
    (preserves_bodyOver tag pathTag choices (constantDiagram D) constantOver)


theorem endpoint_of_constant (side : Bool) {called : accepted.signature.Operation}
    (row : (records Written (on tag)).Row called) :
    (strict_endpoint side).row ((strict_constant).row row) = row := by
  apply Row.ext
  · funext slot
    exact restrict_weaken_close _ (row.input slot) side
  · exact restrict_weaken_close _ row.output side

private def tupleAt (steps : Nat) (labels : VertexLabelKernel.Vertex 3 → Bool) : InputScope.Env (pathDiagram D) := by
  rintro ((none | base) | line)
  · exact none.elim
  · cases base
    exact (steps - 1,fun vertex => labels (VertexLabelKernel.pre ((CubeSub.close false).lift) vertex))
  · cases line
    exact (steps,labels)

private theorem tuple_admitted (steps : Nat) (labels : VertexLabelKernel.Vertex 3 → Bool) :
    Derives Written (on pathTag) (.admitted op (tupleAt steps labels)) := by
  refine .admit fun guard => ?_
  rw [original_guard guard]
  exact Derives.equal (.project predecessor (.restrict (CubeSub.close false) (.var (tupleAt steps labels) lineSlot)))
    (.var (tupleAt steps labels) baseSlot)

/-- For any natural counter the guarded recursive call can run to
    zero. Its output retains the entire original lower-face labelling
    of the rank-three path cube. -/
theorem computes_literal_path (steps : Nat) (labels : VertexLabelKernel.Vertex 3 → Bool) :
    Derives Written (on pathTag) (.evaluation (tupleAt steps labels) (on pathTag op (tupleAt steps labels))
      ((tupleAt 0 labels) baseSlot)) := by
  induction steps with
  | zero => exact .var (tupleAt 0 labels) baseSlot
  | succ elapsed previous =>
    have readings : ∀ slot : InputScope.Variable,
        Derives Written (on pathTag) (.evaluation (tupleAt (elapsed + 1) labels)
          (arguments slot) (tupleAt elapsed labels slot)) := by
      rintro ((none | base) | line)
      · exact none.elim
      · cases base
        exact .project predecessor (.var (tupleAt (elapsed + 1) labels) baseSlot)
      · cases line
        exact .project predecessor (.var (tupleAt (elapsed + 1) labels) lineSlot)
    exact .call arguments (tupleAt elapsed labels) readings (tuple_admitted elapsed labels) previous

/-- Positive inputs really select a call to the same constructor
    head. An operation-only schedule cannot strictly rank this call. -/
theorem no_operation_only_descent (before : accepted.signature.Operation → accepted.signature.Operation → Prop)
    (wf : WellFounded before) (steps : Nat) (labels : VertexLabelKernel.Vertex 3 → Bool) :
    ¬ RankedOperationalTotality.CallsEarlier (fun called => before called op)
      (on pathTag op (tupleAt (steps + 1) labels)) := by
  intro support
  have distinct (head : accepted.signature.Operation) : ¬ before head head := by
    induction head using wf.induction with
    | h current smaller =>
      intro same
      exact smaller current same same
  exact distinct op support.1

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.ValueIndexedRecursion.ActualGuardedRecursion
