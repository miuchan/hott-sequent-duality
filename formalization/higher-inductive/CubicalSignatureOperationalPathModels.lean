import CubicalSignatureRecursivePathModels

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalPathModels

open BoundSides (CubeSub)
open Signature LedgerIteration ConstructorCharts ScheduledTarget
open RawPrefixRecovery.Models (Rows Full)
open DeclarativeRaw.Named (Names)
open RecursivePathModels (Claim)
open BrownMappingPaths (pathDiagram endpointDiagram constantDiagram CheckedPathRows)

universe m

section Programs

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {sig : Signature J} (written : Presentation sig)

set_option hygiene false in
local notation "P" => sig.profile C
set_option hygiene false in
local notation "Tests" => written.domains.templates C

/-- Each body is a typed expression in its original input scope.
    The body may call constructors, at their own declared cube ranks. -/
structure Program (sig : Signature J) (C : DiagramChain.{m,m,m,m} S J) where
  body : ∀ op : sig.Operation,
    DemandTerm (sig.profile C) ((sig.profile C).scopeOf op) ((sig.profile C).outputSort op) ((sig.profile C).outputCube op)

variable (program : Program sig C)
variable {X Y : Diagram.{m,m,m} J}

/-- A row's output is read by a recursive proof tree following its
    actual program body. The call rule also checks the full original
    guard at the recursively computed input tuple. -/
inductive Derives (written : Presentation sig) (program : Program sig C) (X : Diagram.{m,m,m} J) :
    Claim sig C X → Prop where
  | admit {op : sig.Operation} {input : ((P).scopeOf op).Env X}
      (checks : ∀ guard, Derives written program X (.guard input ((Tests).test op guard))) :
      Derives written program X (.admitted op input)
  | var {scope : DemandScope.{m,m,m} J} (input : scope.Env X) (name : scope.Variable) :
      Derives written program X (.evaluation input (.var name) (input name))
  | restrict {scope : DemandScope.{m,m,m} J} {input : scope.Env X} {i d e} (move : CubeSub d e)
      {term : DemandTerm (P) scope i d} {observed : (X.carrier i).At d}
      (reading : Derives written program X (.evaluation input term observed)) :
      Derives written program X (.evaluation input (.restrict move term) ((X.carrier i).restrict observed move))
  | project {scope : DemandScope.{m,m,m} J} {input : scope.Env X} {i k d} (arrow : J.Hom i k)
      {term : DemandTerm (P) scope i d} {observed : (X.carrier i).At d}
      (reading : Derives written program X (.evaluation input term observed)) :
      Derives written program X (.evaluation input (.project arrow term) ((X.arrow arrow).apply observed))
  | call {scope : DemandScope.{m,m,m} J} {input : scope.Env X} {op : sig.Operation}
      (arguments : ∀ slot : (P).Slot op, DemandTerm (P) scope ((P).inputSort op slot) ((P).inputCube op slot))
      (operands : ((P).scopeOf op).Env X)
      {result : (X.carrier ((P).outputSort op)).At ((P).outputCube op)}
      (readings : ∀ slot, Derives written program X (.evaluation input (arguments slot) (operands slot)))
      (admitted : Derives written program X (.admitted op operands))
      (calculated : Derives written program X (.evaluation operands (program.body op) result)) :
      Derives written program X (.evaluation input (.call op arguments) result)
  | defined {scope : DemandScope.{m,m,m} J} {input : scope.Env X} {i d}
      {term : DemandTerm (P) scope i d} {observed : (X.carrier i).At d}
      (reading : Derives written program X (.evaluation input term observed)) :
      Derives written program X (.guard input (.defined term))
  | equal {scope : DemandScope.{m,m,m} J} {input : scope.Env X} {i d}
      {first next : DemandTerm (P) scope i d} {observed : (X.carrier i).At d}
      (lower : Derives written program X (.evaluation input first observed))
      (upper : Derives written program X (.evaluation input next observed)) :
      Derives written program X (.guard input (.equal first next))

theorem derives_natural (map : DiagramMap X Y) {claim : Claim sig C X}
    (proof : Derives written program X claim) : Derives written program Y (claim.push map) := by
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
  | call arguments operands _ _ _ readings admitted result =>
    exact .call arguments (operands.map map) readings admitted result
  | defined _ ih => exact .defined ih
  | equal _ _ first next => exact .equal first next

private def InspectTerm {scope : DemandScope.{m,m,m} J} (input : scope.Env X) :
    {i : J.Obj} → {d : Nat} → (term : DemandTerm (P) scope i d) → (X.carrier i).At d → Prop
  | _, _, .var name, observed => input name = observed
  | _, _, .restrict move term, observed =>
    ∃ earlier, Derives written program X (.evaluation input term earlier) ∧
      (X.carrier _).restrict earlier move = observed
  | _, _, .project arrow term, observed =>
    ∃ earlier, Derives written program X (.evaluation input term earlier) ∧
      (X.arrow arrow).apply earlier = observed
  | _, _, .call op arguments, observed =>
    ∃ operands : ((P).scopeOf op).Env X,
      (∀ slot, Derives written program X (.evaluation input (arguments slot) (operands slot))) ∧
      Derives written program X (.admitted op operands) ∧
      Derives written program X (.evaluation operands (program.body op) observed)

private def Inspect : Claim sig C X → Prop
  | .evaluation input term observed => InspectTerm written program input term observed
  | .admitted op input => ∀ guard, Derives written program X (.guard input ((Tests).test op guard))
  | .guard input (.defined term) => ∃ output, Derives written program X (.evaluation input term output)
  | .guard input (.equal first next) => ∃ output,
    Derives written program X (.evaluation input first output) ∧
    Derives written program X (.evaluation input next output)

private theorem inspect {claim : Claim sig C X} (proof : Derives written program X claim) :
    Inspect written program claim := by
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
    ∀ other, Derives written program X (.evaluation input term other) → value = other
  | _ => True

/-- Compare completed derivations by their actual recursive output
    subtrees. Global termination is not required for uniqueness. -/
private theorem derives_determines {claim : Claim sig C X} (proof : Derives written program X claim) :
    Determines written program claim := by
  induction proof with
  | admit _ _ => trivial
  | var input name =>
    intro other read
    exact inspect written program read
  | restrict move _ ih =>
    intro other read
    obtain ⟨_,child,reads⟩ := inspect written program read
    exact (congrArg (fun cube => (X.carrier _).restrict cube move) (ih _ child)).trans reads
  | project arrow _ ih =>
    intro other read
    obtain ⟨_,child,reads⟩ := inspect written program read
    exact (congrArg (X.arrow arrow).apply (ih _ child)).trans reads
  | call arguments operands _ _ _ each _ result =>
    intro other read
    obtain ⟨others,otherReads,_,body⟩ := inspect written program read
    have same : operands = others := funext fun slot => each slot _ (otherReads slot)
    cases same
    exact result _ body
  | defined _ _ => trivial
  | equal _ _ _ _ => trivial

theorem evaluation_unique {scope : DemandScope.{m,m,m} J} {input : scope.Env X} {i d}
    {term : DemandTerm (P) scope i d} {a b : (X.carrier i).At d}
    (one : Derives written program X (.evaluation input term a))
    (two : Derives written program X (.evaluation input term b)) : a = b :=
  derives_determines written program one b two

/-- A generated row stores the literal guard proofs and the proof
    of its computed output, including all recursed calls. -/
structure Row (op : sig.Operation) (X : Diagram.{m,m,m} J) where
  input : ((P).scopeOf op).Env X
  output : (X.carrier ((P).outputSort op)).At ((P).outputCube op)
  admitted : Derives written program X (.admitted op input)
  calculated : Derives written program X (.evaluation input (program.body op) output)

namespace Row

theorem ext {op : sig.Operation} {first next : Row written program op X}
    (inputs : first.input = next.input) (outputs : first.output = next.output) : first = next := by
  cases first
  cases next
  cases inputs
  cases outputs
  rfl

end Row

def records (X : Diagram.{m,m,m} J) : Rows (C := C) sig X where
  Row op := Row written program op X
  input row slot := row.input slot
  output row := row.output

private def Meaning : Claim sig C X → Prop
  | .admitted op input => ∀ guard, ((Tests).test op guard).Holds (records written program X) input
  | .evaluation input term observed => DemandTerm.Eval (records written program X) input term observed
  | .guard input test => test.Holds (records written program X) input

theorem sound {claim : Claim sig C X} (proof : Derives written program X claim) :
    Meaning written program claim := by
  induction proof with
  | admit _ checks => exact checks
  | var _ name => exact .var name
  | restrict move _ reading => exact .restrict move reading
  | project arrow _ reading => exact .project arrow reading
  | @call scope input op arguments operands result _ admitted calculated each _ _ =>
    let row : Row written program op X := ⟨operands,result,admitted,calculated⟩
    exact DemandTerm.Eval.call (records := records written program X) (env := input) arguments row each
  | defined _ reading => exact ⟨_,reading⟩
  | equal _ _ lower upper => exact ⟨_,lower,upper⟩

theorem complete_evaluation {scope : DemandScope.{m,m,m} J} {input : scope.Env X} {i d}
    {term : DemandTerm (P) scope i d} {observed : (X.carrier i).At d}
    (proof : DemandTerm.Eval (records written program X) input term observed) :
    Derives written program X (.evaluation input term observed) := by
  induction proof with
  | var name => exact .var input name
  | restrict move _ reading => exact .restrict move reading
  | project arrow _ reading => exact .project arrow reading
  | call arguments row _ each => exact .call arguments row.input each row.admitted row.calculated

theorem evaluation_iff {scope : DemandScope.{m,m,m} J} (input : scope.Env X) {i d}
    (term : DemandTerm (P) scope i d) (value : (X.carrier i).At d) :
    Derives written program X (.evaluation input term value) ↔
      DemandTerm.Eval (records written program X) input term value :=
  ⟨sound written program,complete_evaluation written program⟩

theorem guard_iff {scope : DemandScope.{m,m,m} J} (input : scope.Env X) (test : DemandTest (P) scope) :
    Derives written program X (.guard input test) ↔ test.Holds (records written program X) input := by
  refine ⟨sound written program,?_⟩
  cases test with
  | defined term =>
    rintro ⟨_,reading⟩
    exact .defined (complete_evaluation written program reading)
  | equal first next =>
    rintro ⟨_,lower,upper⟩
    exact .equal (complete_evaluation written program lower) (complete_evaluation written program upper)

/-- Completeness is required only on tuples satisfying the original
    guards. Undefined output cannot remove such a tuple from the
    written constructor domain. -/
def OutputComplete (X : Diagram.{m,m,m} J) : Prop :=
  ∀ (op : sig.Operation) (input : ((P).scopeOf op).Env X),
    Derives written program X (.admitted op input) →
    ∃ value, Derives written program X (.evaluation input (program.body op) value)

theorem full_domains_iff :
    FullTarget (records written program X) (Tests) ↔ OutputComplete written program X := by
  constructor
  · intro full op input allowed
    obtain ⟨row,exactInput⟩ := full.eligible input (sound written program allowed)
    exact ⟨row.output,(funext exactInput) ▸ row.calculated⟩
  · intro total
    refine ⟨?_,?_,?_⟩
    · intro op first next same
      have equals : first.input = next.input := funext same
      exact evaluation_unique written program first.calculated (equals.symm ▸ next.calculated)
    · intro op input checked
      have admitted : Derives written program X (.admitted op input) :=
        .admit fun guard => (guard_iff written program input ((Tests).test op guard)).mpr (checked guard)
      obtain ⟨value,calculated⟩ := total op input admitted
      exact ⟨⟨input,value,admitted,calculated⟩,fun _ => rfl⟩
    · intro op row test
      exact sound written program row.admitted test

/-- The exact originally written law is witnessed by an operational
    proof tree on each generated row. -/
def Laws : Prop :=
  ∀ (carrier : Diagram.{m,m,m} J) {i d} (law : written.Law i d)
    (row : (records written program carrier).Row (written.equation law).op),
    Derives written program carrier (.evaluation row.input ((written.equation law).result.lower C)
      (((written.equation law).lower C).observe row.output))

theorem Laws.noLaws (absent : ∀ i d, written.Law i d → False) : Laws written program := by
  intro carrier i d law row
  exact (absent i d law).elim

theorem full (complete : OutputComplete written program X) (laws : Laws written program) :
    Full written (records written program X) := by
  refine ⟨(full_domains_iff written program).mpr complete,?_⟩
  intro i d law
  dsimp only
  intro row
  exact sound written program (laws X law row)

def rowMap (map : DiagramMap X Y) :
    DemandInterpretation.Map (records written program X) (records written program Y) map where
  row row := ⟨row.input.map map,(map.component _).apply row.output,
    derives_natural written program map row.admitted,derives_natural written program map row.calculated⟩
  input _ _ := rfl
  output _ := rfl

section Totality

open StructuralPathModels (Structural value)

private theorem geometric_reading {scope : DemandScope.{m,m,m} J} (input : scope.Env X)
    {i d} (term : DemandTerm (P) scope i d) (structural : Structural term) :
    Derives written program X (.evaluation input term (value input term structural)) := by
  induction term with
  | var name => exact .var input name
  | restrict change _ reading => exact .restrict change (reading structural)
  | project arrow _ reading => exact .project arrow (reading structural)
  | call _ _ _ => exact structural.elim

/-- A body can be structural, or its evaluation can already be a
    mandatory part of the original written guard. In the latter case
    the body can call arbitrary constructors. -/
inductive ResultWitness (op : sig.Operation) : Prop where
  | geometric : Structural (program.body op) → ResultWitness op
  | defined (guard : (Tests).Index op)
      (reads : (Tests).test op guard = .defined (program.body op)) : ResultWitness op
  | equalLeft (guard : (Tests).Index op)
      (other : DemandTerm (P) ((P).scopeOf op) ((P).outputSort op) ((P).outputCube op))
      (reads : (Tests).test op guard = .equal (program.body op) other) : ResultWitness op
  | equalRight (guard : (Tests).Index op)
      (other : DemandTerm (P) ((P).scopeOf op) ((P).outputSort op) ((P).outputCube op))
      (reads : (Tests).test op guard = .equal other (program.body op)) : ResultWitness op

/-- This syntactic certificate suffices on every diagram, and hence
    also on literal and relative path diagrams. -/
theorem complete_of_witnesses (witnesses : ∀ op, ResultWitness written program op) :
    OutputComplete written program X := by
  intro op input accepted
  have checks : ∀ guard, Derives written program X (.guard input ((Tests).test op guard)) :=
    inspect written program accepted
  rcases witnesses op with structural | ⟨guard,same⟩ | ⟨guard,other,same⟩ | ⟨guard,other,same⟩
  · exact ⟨_,geometric_reading written program input _ structural⟩
  · have body : Derives written program X (.guard input (.defined (program.body op))) :=
      same ▸ checks guard
    exact inspect written program body
  · have body : Derives written program X (.guard input (.equal (program.body op) other)) :=
      same ▸ checks guard
    obtain ⟨found,read,_⟩ := inspect written program body
    exact ⟨found,read⟩
  · have body : Derives written program X (.guard input (.equal other (program.body op))) :=
      same ▸ checks guard
    obtain ⟨found,_,read⟩ := inspect written program body
    exact ⟨found,read⟩

end Totality

section Obstruction

variable (op : sig.Operation)
  (arguments : ∀ slot : (P).Slot op, DemandTerm (P) ((P).scopeOf op) ((P).inputSort op slot) ((P).inputCube op slot))
  (self : program.body op = DemandTerm.call (R := (P)) (scope := (P).scopeOf op) op arguments)

private def AvoidsHead : Claim sig C X → Prop
  | .evaluation _ (.call called _) _ => called ≠ op
  | _ => True

include self in
private theorem no_call_head {claim : Claim sig C X} (proof : Derives written program X claim) : AvoidsHead op claim := by
  induction proof with
  | @call scope input called args operands found _ _ _ _ _ body =>
    intro equal
    subst called
    change AvoidsHead op (.evaluation operands (program.body op) found) at body
    rw [self] at body
    exact body rfl
  | admit _ _ | var _ _ | restrict _ _ _ | project _ _ _ | defined _ _ | equal _ _ _ _ => trivial

include self in
/-- An admitted self-call supplies no output proof. Its generated
    rows fail completeness for the original constructor domain. -/
theorem self_call_obstruction (input : ((P).scopeOf op).Env X)
    (admitted : Derives written program X (.admitted op input)) :
    ¬ FullTarget (records written program X) (Tests) := by
  intro full
  obtain ⟨value,reading⟩ := ((full_domains_iff written program).mp full) op input admitted
  have noHead := no_call_head written program op arguments self reading
  change AvoidsHead op (.evaluation input (program.body op) value) at noHead
  rw [self] at noHead
  exact noHead rfl

end Obstruction

end Programs

section Models

open RoofLocalization (Model Strict)

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} {header : Table.Checked sorts table}
  {body : Body (J := J) table} {I : Type m} {parts : I → Prefix (C := C) header body}
  (covers : Cover header body parts)

set_option hygiene false in
local notation "Written" => (stage (sortEq := sortEq) covers).written

variable (program : Program header.signature C) (laws : Laws (Written) program)

noncomputable def model (carrier : Diagram.{m,m,m} J) (complete : OutputComplete (Written) program carrier) :
    Model covers sortEq :=
  ⟨carrier,records (Written) program carrier,full (Written) program complete laws⟩

noncomputable def map {X Y : Diagram.{m,m,m} J} {xTotal : OutputComplete (Written) program X}
    {yTotal : OutputComplete (Written) program Y} (arrow : DiagramMap X Y) :
    Strict covers (model covers program laws X xTotal) (model covers program laws Y yTotal) :=
  ⟨arrow,rowMap (Written) program arrow⟩

/-- The literal path output is the actual recursion result at the
    enlarged cube. Both endpoint maps transport its computation
    proof and preserve the original static guard language. -/
noncomputable def checkedPaths (carrier : Diagram.{m,m,m} J)
    (complete : OutputComplete (Written) program carrier)
    (completePaths : OutputComplete (Written) program (pathDiagram carrier)) :
    CheckedPathRows covers (model covers program laws carrier complete) where
  rows := records (Written) program (pathDiagram carrier)
  full := full (Written) program completePaths laws
  atEnd side := rowMap (Written) program (endpointDiagram carrier side)
  reflexive := rowMap (Written) program (constantDiagram carrier)
  constantEnds side _ row := by
    apply Row.ext
    · funext slot
      exact restrict_weaken_close _ (row.input slot) side
    · exact restrict_weaken_close _ row.output side

end Models

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalPathModels

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalPathModels.ActualRecursiveOutput

open BoundSides (CubeSub)
open CoherentTableSeedComparison (space project discrete)
open OperationalPathModels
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
    | false => .product PUnit noNames (fun _ => .literal () 1) (.result noNames (.literal () 1))
    | true => .product PUnit noNames (fun _ => .literal () 1) <|
      .product PUnit noNames (fun _ => .literal () 2) (.result noNames (.literal () 1))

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
        (fun _ => some ⟨(),1,⟨(),2,(),CubeSub.close false⟩,.call (false,[]) (fun _ _ => .var ())⟩)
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

private def firstOp : accepted.signature.Operation := ⟨false,PUnit.unit⟩
private def higherOp : accepted.signature.Operation := ⟨true,PUnit.unit⟩

private noncomputable abbrev Written := (PrefixLimits.stage (sortEq := sortEq) cover).written
private abbrev Profile := accepted.signature.profile actualChain
private abbrev HigherScope := (Profile).scopeOf higherOp

private def firstSlot : ((Profile).scopeOf firstOp).Variable := .inr PUnit.unit
private def baseSlot : HigherScope.Variable := .inl (.inr PUnit.unit)
private def lineSlot : HigherScope.Variable := .inr PUnit.unit

private def callArguments : ∀ slot : (Profile).Slot firstOp,
    DemandTerm Profile HigherScope ((Profile).inputSort firstOp slot) ((Profile).inputCube firstOp slot) := by
  rintro (impossible | slot)
  · exact impossible.elim
  · cases slot
    exact .var baseSlot

private def nestedCall : DemandTerm Profile HigherScope () 1 :=
  DemandTerm.call (R := Profile) (scope := HigherScope) firstOp callArguments

private def lowerView : DemandTerm Profile HigherScope () 1 :=
  .project () (.restrict (CubeSub.close false) (.var lineSlot))

private theorem no_first_guard : (Written.domains.templates actualChain).Index firstOp → False := by
  unfold Written
  rw [sameWritten]
  rintro (impossible | ⟨_,visible⟩)
  · exact impossible.elim
  · cases visible

private theorem guard_exact : ∀ (g : (Written.domains.templates actualChain).Index higherOp),
    (Written.domains.templates actualChain).test higherOp g = .equal lowerView nestedCall := by
  unfold Written
  rw [sameWritten]
  rintro ((no | ⟨_,impossible⟩) | ⟨named,visible⟩)
  · exact no.elim
  · cases impossible
  · cases named
    apply congrArg (DemandTest.equal lowerView)
    change DemandTerm.call (R := Profile) (scope := HigherScope) firstOp _ = nestedCall
    unfold nestedCall
    apply congrArg (DemandTerm.call (R := Profile) (scope := HigherScope) firstOp)
    funext slot
    rcases slot with impossible | chosen
    · exact impossible.elim
    · cases chosen
      rfl

private noncomputable def actualGuard : (Written.domains.templates actualChain).Index higherOp := by
  unfold Written
  rw [sameWritten]
  exact .inr ⟨PUnit.unit,rfl⟩

private def program : Program accepted.signature actualChain where
  body := by
    rintro ⟨root,branch⟩
    cases root <;> cases branch
    · exact .var firstSlot
    · exact nestedCall

private theorem bodyTotal : ∀ (carrier : Diagram.{0,0,0} sort), OutputComplete Written program carrier := by
  intro carrier
  apply complete_of_witnesses
  rintro ⟨root,branch⟩
  cases root <;> cases branch
  · exact .geometric True.intro
  · exact .equalRight actualGuard lowerView (guard_exact actualGuard)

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

noncomputable def actualOperationalPaths := checkedPaths cover program laws D (bodyTotal D) (bodyTotal Path)

private def tuple (base : Space.At 2) (line : Space.At 3) : HigherScope.Env Path := by
  rintro ((no | named) | named)
  · exact no.elim
  · cases named; exact base
  · cases named; exact line

private def twoCube : Space.At 2 := (Path.carrier ()).restrict higherLoop CubeSub.weaken

private theorem twoCube_nonconstant : twoCube ≠ fun _ => false := by
  intro same
  have read := congrArg (fun cube => (Path.carrier ()).restrict cube (CubeSub.close false)) same
  exact higherLoop_nonconstant ((restrict_weaken_close (Path.carrier ()) higherLoop false).symm.trans read)

private theorem call_reads (input : HigherScope.Env Path) :
    Derives Written program Path (.evaluation input nestedCall (input baseSlot)) := by
  let actual : ((Profile).scopeOf firstOp).Env Path := by
    rintro (impossible | chosen)
    · exact impossible.elim
    · cases chosen
      exact input baseSlot
  have reads : ∀ slot, Derives Written program Path (.evaluation input (callArguments slot) (actual slot)) := by
    rintro (impossible | chosen)
    · exact impossible.elim
    · cases chosen
      exact .var input baseSlot
  have legal : Derives Written program Path (.admitted firstOp actual) :=
    .admit (fun guard => (no_first_guard guard).elim)
  have bodyReads : Derives Written program Path (.evaluation actual (program.body firstOp) (input baseSlot)) :=
    .var actual firstSlot
  exact .call callArguments actual reads legal bodyReads

private theorem view_reads (base : Space.At 2) (line : Space.At 3) :
    Derives Written program Path (.evaluation (tuple base line) lowerView
      (Space.restrict line (CubeSub.close false).lift)) :=
  .project () (.restrict (CubeSub.close false) (.var (tuple base line) lineSlot))

/-- The higher output itself calls the first constructor. The
    resulting actual 2-cube is nonconstant and read back unchanged. -/
theorem recursive_body_computes_higher_cube :
    ∃ row : actualOperationalPaths.rows.Row higherOp,
      actualOperationalPaths.rows.output row = twoCube ∧
      actualOperationalPaths.rows.output row ≠ fun _ => false := by
  let genuine := (Path.carrier ()).restrict twoCube CubeSub.weaken
  let input := tuple twoCube genuine
  have lineReads : Derives Written program Path (.evaluation input lowerView twoCube) := by
    let read := view_reads twoCube genuine
    have same := restrict_weaken_close (Path.carrier ()) twoCube false
    exact (congrArg (fun observed => Derives Written program Path (.evaluation input lowerView observed)) same).mp read
  have admitted : Derives Written program Path (.admitted higherOp input) := by
    apply Derives.admit
    intro guard
    rw [guard_exact guard]
    exact .equal lineReads (call_reads input)
  exact ⟨⟨input,twoCube,admitted,call_reads input⟩,rfl,twoCube_nonconstant⟩

private def selfArguments : ∀ slot : (Profile).Slot firstOp,
    DemandTerm Profile ((Profile).scopeOf firstOp) ((Profile).inputSort firstOp slot) ((Profile).inputCube firstOp slot) :=
  fun slot => .var slot

private def cyclic : Program accepted.signature actualChain where
  body := by
    rintro ⟨root,branch⟩
    cases root <;> cases branch
    · exact DemandTerm.call (R := Profile) (scope := (Profile).scopeOf firstOp) firstOp selfArguments
    · exact nestedCall

/-- The checked signature still admits an input at the first
    constructor, but its recursive self-body has no full model in
    the generated rows. -/
theorem actual_cyclic_output_obstruction :
    ¬ FullTarget (records Written cyclic D) (Written.domains.templates actualChain) := by
  let input : ((Profile).scopeOf firstOp).Env D := by
    rintro (impossible | chosen)
    · exact impossible.elim
    · cases chosen
      exact higherLoop
  exact self_call_obstruction Written cyclic firstOp selfArguments rfl input
    (.admit (fun guard => (no_first_guard guard).elim))

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalPathModels.ActualRecursiveOutput
