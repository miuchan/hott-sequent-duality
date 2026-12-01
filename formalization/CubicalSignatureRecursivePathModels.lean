import CubicalSignatureStructuralPathModels
import CubicalSignatureGuardedSaturatedEquivalences

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RecursivePathModels

open BoundSides (CubeSub)
open Signature LedgerIteration ConstructorCharts ScheduledTarget
open RawPrefixRecovery.Models (Rows Full)
open DeclarativeRaw.Named (Names)
open StructuralPathModels (Structural value value_natural)
open BrownMappingPaths (pathDiagram endpointDiagram constantDiagram CheckedPathRows)

universe m

section Programs

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {sig : Signature J} (written : Presentation sig)

set_option hygiene false in
local notation "Profile" => sig.profile C
set_option hygiene false in
local notation "Tests" => written.domains.templates C

/-- Outputs are computed by typed geometric selectors. Guards may
    call actual constructors, including nested calls at different
    sorts and cube degrees. -/
structure Program (sig : Signature J) (C : DiagramChain.{m,m,m,m} S J) where
  output : ∀ op : sig.Operation,
    DemandTerm (sig.profile C) ((sig.profile C).scopeOf op) ((sig.profile C).outputSort op) ((sig.profile C).outputCube op)
  structural : ∀ op, Structural (output op)

variable (program : Program sig C)

def result {X : Diagram.{m,m,m} J} {op : sig.Operation} (input : ((Profile).scopeOf op).Env X) :
    (X.carrier ((Profile).outputSort op)).At ((Profile).outputCube op) :=
  value input (program.output op) (program.structural op)

/-- The three judgements retain their original typed inputs. A
    constructor request is checked at exactly its declared scope. -/
inductive Claim (sig : Signature J) (C : DiagramChain.{m,m,m,m} S J) (X : Diagram.{m,m,m} J) where
  | admitted (op : sig.Operation) (input : ((sig.profile C).scopeOf op).Env X)
  | evaluation {scope : DemandScope.{m,m,m} J} (input : scope.Env X)
      {i d} (term : DemandTerm (sig.profile C) scope i d) (value : (X.carrier i).At d)
  | guard {scope : DemandScope.{m,m,m} J} (input : scope.Env X) (test : DemandTest (sig.profile C) scope)

variable {X Y : Diagram.{m,m,m} J}

def Claim.push (map : DiagramMap X Y) : Claim sig C X → Claim sig C Y
  | .admitted op input => .admitted op (input.map map)
  | .evaluation input term observed => .evaluation (input.map map) term ((map.component _).apply observed)
  | .guard input test => .guard (input.map map) test

/-- The least positive proof-tree interpretation of the written
    guards. Every constructor call explicitly requires its admitted
    argument tuple, as well as the reading of every operand. -/
inductive Derives (written : Presentation sig) (program : Program sig C) (X : Diagram.{m,m,m} J) :
    Claim sig C X → Prop where
  | admit {op : sig.Operation} {input : ((Profile).scopeOf op).Env X}
      (checks : ∀ guard, Derives written program X (.guard input ((Tests).test op guard))) :
      Derives written program X (.admitted op input)
  | var {scope : DemandScope.{m,m,m} J} (input : scope.Env X) (name : scope.Variable) :
      Derives written program X (.evaluation input (.var name) (input name))
  | restrict {scope : DemandScope.{m,m,m} J} {input : scope.Env X} {i d e} (move : CubeSub d e)
      {term : DemandTerm (Profile) scope i d} {observed : (X.carrier i).At d}
      (reading : Derives written program X (.evaluation input term observed)) :
      Derives written program X (.evaluation input (.restrict move term) ((X.carrier i).restrict observed move))
  | project {scope : DemandScope.{m,m,m} J} {input : scope.Env X} {i k d} (arrow : J.Hom i k)
      {term : DemandTerm (Profile) scope i d} {observed : (X.carrier i).At d}
      (reading : Derives written program X (.evaluation input term observed)) :
      Derives written program X (.evaluation input (.project arrow term) ((X.arrow arrow).apply observed))
  | call {scope : DemandScope.{m,m,m} J} {input : scope.Env X} {op : sig.Operation}
      (arguments : ∀ slot : (Profile).Slot op, DemandTerm (Profile) scope ((Profile).inputSort op slot) ((Profile).inputCube op slot))
      (operands : ((Profile).scopeOf op).Env X)
      (readings : ∀ slot, Derives written program X (.evaluation input (arguments slot) (operands slot)))
      (admitted : Derives written program X (.admitted op operands)) :
      Derives written program X (.evaluation input (.call op arguments) (result program operands))
  | defined {scope : DemandScope.{m,m,m} J} {input : scope.Env X} {i d}
      {term : DemandTerm (Profile) scope i d} {observed : (X.carrier i).At d}
      (reading : Derives written program X (.evaluation input term observed)) :
      Derives written program X (.guard input (.defined term))
  | equal {scope : DemandScope.{m,m,m} J} {input : scope.Env X} {i d}
      {first next : DemandTerm (Profile) scope i d} {observed : (X.carrier i).At d}
      (lower : Derives written program X (.evaluation input first observed))
      (upper : Derives written program X (.evaluation input next observed)) :
      Derives written program X (.guard input (.equal first next))

/-- Every geometric diagram map carries the whole typed proof tree.
    Guard evidence is carried along with the original row, including
    the recursive subtrees of constructor calls. -/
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
  | call arguments operands _ _ readings accepted =>
    simp only [Claim.push, result] at readings accepted ⊢
    rw [value_natural map operands (program.output _) (program.structural _)]
    exact .call arguments (operands.map map) readings accepted
  | defined _ ih => exact .defined ih
  | equal _ _ first next => exact .equal first next

/-- Every row is a typed input tuple with a derivation for its
    complete list of original guards. -/
def records (X : Diagram.{m,m,m} J) : Rows (C := C) sig X where
  Row op := {input : ((Profile).scopeOf op).Env X // Derives written program X (.admitted op input)}
  input row slot := row.val slot
  output row := result program row.val

private def Meaning : Claim sig C X → Prop
  | .admitted op input => ∀ guard, ((Tests).test op guard).Holds (records written program X) input
  | .evaluation input term observed => DemandTerm.Eval (records written program X) input term observed
  | .guard input test => test.Holds (records written program X) input

/-- Proof trees read exactly as actual constructor evaluations and
    guard checks, with no replacement of the output cube. -/
theorem sound {claim : Claim sig C X} (proof : Derives written program X claim) :
    Meaning written program claim := by
  induction proof with
  | admit _ checks => exact checks
  | var _ name => exact .var name
  | restrict move _ ih => exact .restrict move ih
  | project arrow _ ih => exact .project arrow ih
  | @call scope input op arguments operands _ admitted each _ =>
    let row : (records written program X).Row op := ⟨operands,admitted⟩
    exact .call arguments row each
  | defined _ ih => exact ⟨_,ih⟩
  | equal _ _ first next => exact ⟨_,first,next⟩

theorem complete_evaluation {scope : DemandScope.{m,m,m} J} {input : scope.Env X} {i d}
    {term : DemandTerm (Profile) scope i d} {observed : (X.carrier i).At d}
    (proof : DemandTerm.Eval (records written program X) input term observed) :
    Derives written program X (.evaluation input term observed) := by
  induction proof with
  | var name => exact .var input name
  | restrict move _ ih => exact .restrict move ih
  | project arrow _ ih => exact .project arrow ih
  | call arguments row _ ih => exact .call arguments row.val ih row.property

theorem evaluation_iff {scope : DemandScope.{m,m,m} J} (input : scope.Env X) {i d}
    (term : DemandTerm (Profile) scope i d) (observed : (X.carrier i).At d) :
    Derives written program X (.evaluation input term observed) ↔
      DemandTerm.Eval (records written program X) input term observed :=
  ⟨sound written program,complete_evaluation written program⟩

theorem guard_iff {scope : DemandScope.{m,m,m} J} (input : scope.Env X) (test : DemandTest (Profile) scope) :
    Derives written program X (.guard input test) ↔ test.Holds (records written program X) input := by
  refine ⟨sound written program,?_⟩
  cases test with
  | defined term =>
    rintro ⟨_,reading⟩
    exact .defined (complete_evaluation written program reading)
  | equal first next =>
    rintro ⟨_,lower,upper⟩
    exact .equal (complete_evaluation written program lower) (complete_evaluation written program upper)

/-- The actual original rule domain is reflected by the same proof
    trees at any carriers, including all literal higher path cubes. -/
theorem full_domains : FullTarget (records written program X) (Tests) where
  functional _ _ equal := congrArg (result program) (funext equal)
  eligible {op} input guards := ⟨⟨input,.admit (fun check =>
    (guard_iff written program input ((Tests).test op check)).mpr (guards check))⟩,fun _ => rfl⟩
  reverse row check := sound written program row.property check

/-- A written law may itself call constructors. It is certified by
    a proof tree at the actual observed output of its admitted row. -/
def Laws : Prop :=
  ∀ (carrier : Diagram.{m,m,m} J) {i d} (law : written.Law i d)
    (row : (records written program carrier).Row (written.equation law).op),
    Derives written program carrier (.evaluation row.val ((written.equation law).result.lower C)
      (((written.equation law).lower C).observe ((records written program carrier).output row)))

theorem Laws.noLaws (absent : ∀ i d, written.Law i d → False) : Laws written program := by
  intro carrier i d law row
  exact (absent i d law).elim

theorem full (laws : Laws written program) : Full written (records written program X) := by
  refine ⟨full_domains written program,?_⟩
  intro i d law
  dsimp only
  intro row
  exact sound written program (laws X law row)

def rowMap (map : DiagramMap X Y) :
    DemandInterpretation.Map (records written program X) (records written program Y) map where
  row row := ⟨row.val.map map, derives_natural written program map row.property⟩
  input _ _ := rfl
  output row := (value_natural map row.val _ _).symm

end Programs

section Models

open RoofLocalization (Model Strict)
open GuardedRoofComposition (Denominator)
open StructuralPathModels (relativeDiagram relativeEnd relativeConstant relativeBase fixedLowerUniform)

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} {header : Table.Checked sorts table}
  {body : Body (J := J) table} {I : Type m} {parts : I → Prefix (C := C) header body}
  (covers : Cover header body parts)

set_option hygiene false in
local notation "Written" => (stage (sortEq := sortEq) covers).written

variable (program : Program header.signature C) (laws : Laws (Written) program)

noncomputable def model (carrier : Diagram.{m,m,m} J) : Model covers sortEq :=
  ⟨carrier,records (Written) program carrier,full (Written) program laws⟩

noncomputable def map {X Y : Diagram.{m,m,m} J} (arrow : DiagramMap X Y) :
    Strict covers (model covers program laws X) (model covers program laws Y) :=
  ⟨arrow,rowMap (Written) program arrow⟩

/-- The actual full path model reads recursive guard proofs at the
    full path data of the original operation. Endpoint and constant
    maps carry every dependent operand and guard proof strictly. -/
noncomputable def checkedPaths (carrier : Diagram.{m,m,m} J) :
    CheckedPathRows covers (model covers program laws carrier) where
  rows := records (Written) program (pathDiagram carrier)
  full := full (Written) program laws
  atEnd side := rowMap (Written) program (endpointDiagram carrier side)
  reflexive := rowMap (Written) program (constantDiagram carrier)
  constantEnds side _ row := by
    apply Subtype.ext
    funext slot
    exact restrict_weaken_close _ (row.val slot) side

section Relative

variable {X B : Diagram.{m,m,m} J} (over : DiagramMap X B)

noncomputable def relativeModel : Model covers sortEq :=
  model covers program laws (relativeDiagram over)

noncomputable def strictRelativeEnd (side : Bool) :
    Strict covers (relativeModel covers program laws over) (model covers program laws X) :=
  map covers program laws (relativeEnd over side)

noncomputable def strictRelativeBase :
    Strict covers (relativeModel covers program laws over) (model covers program laws B) :=
  map covers program laws (relativeBase over)

noncomputable def strictRelativeConstant :
    Strict covers (model covers program laws X) (relativeModel covers program laws over) :=
  map covers program laws (relativeConstant over)

theorem endpoints_over_base (side : Bool) :
    Strict.compose covers (strictRelativeEnd covers program laws over side) (map covers program laws over) =
      strictRelativeBase covers program laws over :=
  congrArg (map covers program laws) (StructuralPathModels.relativeEnd_over over side)

theorem constant_splits (side : Bool) :
    Strict.compose covers (strictRelativeConstant covers program laws over) (strictRelativeEnd covers program laws over side) =
      Strict.identity covers (model covers program laws X) :=
  congrArg (map covers program laws) (StructuralPathModels.relativeConstant_end over side)

/-- The actual guarded lower endpoint inherits whole-line uniform
    fills from the original Kan maps, and its strict section covers
    every admitted original row, including recursively tested rows. -/
theorem lower_denominator (kan : ∀ sort, Kan Cofibrations.original (over.component sort)) :
    Denominator covers (strictRelativeEnd covers program laws over false) :=
  ⟨⟨fun sort => fixedLowerUniform (over.component sort) (kan sort)⟩,
    Denominator.rows_of_split covers (strictRelativeConstant covers program laws over)
      (constant_splits covers program laws over false)⟩

end Relative

end Models

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RecursivePathModels

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RecursivePathModels.ActualGuardCalls

open BoundSides (CubeSub)
open CoherentTableSeedComparison (space project discrete)
open RecursivePathModels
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
    | false => .product PUnit noNames (fun _ => .literal () 0) (.result noNames (.literal () 0))
    | true => .product PUnit noNames (fun _ => .literal () 0) <|
      .product PUnit noNames (fun _ => .literal () 1) (.result noNames (.literal () 1))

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
        (fun _ => some ⟨(),0,⟨(),1,(),CubeSub.close false⟩,.call (false,[]) (fun _ _ => .var ())⟩)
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

private def nestedCall : DemandTerm Profile HigherScope () 0 :=
  DemandTerm.call (R := Profile) (scope := HigherScope) firstOp callArguments

private def lowerView : DemandTerm Profile HigherScope () 0 :=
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

private def select : ∀ op : accepted.signature.Operation,
    DemandTerm Profile ((Profile).scopeOf op) ((Profile).outputSort op) ((Profile).outputCube op) := by
  rintro ⟨root,branch⟩
  cases root <;> cases branch
  · exact .var firstSlot
  · exact .var lineSlot

private def program : Program accepted.signature actualChain where
  output := select
  structural := by rintro ⟨root,branch⟩; cases root <;> cases branch <;> exact True.intro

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

noncomputable def actualPathRows := checkedPaths cover program laws D

private def tuple (base : Space.At 1) (line : Space.At 2) : HigherScope.Env Path := by
  rintro ((no | named) | named)
  · exact no.elim
  · cases named; exact base
  · cases named; exact line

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
  exact .call callArguments actual reads legal

private theorem view_reads (base : Space.At 1) (line : Space.At 2) :
    Derives Written program Path (.evaluation (tuple base line) lowerView
      (Space.restrict line (CubeSub.close false).lift)) :=
  .project () (.restrict (CubeSub.close false) (.var (tuple base line) lineSlot))

/-- A checked operation with a constructor-call guard accepts the
    genuine 2-cube, retaining both its original input and output. -/
theorem guarded_call_retains_higher_cell :
    let genuine := (Path.carrier ()).restrict higherLoop CubeSub.weaken
    ∃ row : actualPathRows.rows.Row higherOp,
      actualPathRows.rows.input row baseSlot = higherLoop ∧
      actualPathRows.rows.output row = genuine := by
  let genuine := (Path.carrier ()).restrict higherLoop CubeSub.weaken
  let input := tuple higherLoop genuine
  have lineReads : Derives Written program Path (.evaluation input lowerView higherLoop) := by
    let read := view_reads higherLoop genuine
    have same := restrict_weaken_close (Path.carrier ()) higherLoop false
    exact (congrArg (fun observed => Derives Written program Path (.evaluation input lowerView observed)) same).mp read
  have admitted : Derives Written program Path (.admitted higherOp input) := by
    apply Derives.admit
    intro guard
    rw [guard_exact guard]
    exact .equal lineReads (call_reads input)
  exact ⟨⟨input,admitted⟩,rfl,rfl⟩

/-- Replacing the higher cube by the all-false cube loses the guard,
    despite the independent path's constant endpoints. -/
theorem recursive_guard_rejects_erased_interior :
    let input := tuple higherLoop (fun _ => false)
    ¬ ∃ row : actualPathRows.rows.Row higherOp,
      ∀ slot, actualPathRows.rows.input row slot = input slot := by
  let input := tuple higherLoop (fun _ => false)
  dsimp only
  rintro ⟨row,reads⟩
  have checked := actualPathRows.full.1.reverse row actualGuard
  let actual := (Written.domains.templates actualChain).test higherOp actualGuard
  have atActual : actual.Holds actualPathRows.rows input :=
    (congrArg (actual.Holds actualPathRows.rows) (funext reads)).mp checked
  have atInput : (.equal lowerView nestedCall : DemandTest Profile HigherScope).Holds actualPathRows.rows input :=
    (congrArg (fun guard => guard.Holds actualPathRows.rows input) (guard_exact actualGuard)).mp atActual
  obtain ⟨common,low,called⟩ := atInput
  have left := (evaluation_iff Written program input lowerView (fun _ => false)).mp (view_reads higherLoop (fun _ => false))
  have right := (evaluation_iff Written program input nestedCall higherLoop).mp (call_reads input)
  have functional : TargetEvaluation.Functional actualPathRows.rows := actualPathRows.full.1.functional
  exact higherLoop_nonconstant
    ((TargetEvaluation.unique actualPathRows.rows input functional _ right called).trans
      (TargetEvaluation.unique actualPathRows.rows input functional _ low left))


private def relativeProjection : DiagramMap D (diagram (StructuralPathModels.ProbeTables.point.{0})) :=
  ⟨fun _ => StructuralPathModels.ProbeTables.forget 1 Bool,fun _ _ => rfl⟩

theorem actual_recursive_lower_denominator :
    GuardedRoofComposition.Denominator cover (strictRelativeEnd cover program laws relativeProjection false) :=
  lower_denominator cover program laws relativeProjection
    (fun _ => (StructuralPathModels.ProbeTables.uniform (probeDegree := 1) false).kan)

section IntrinsicPaths

open GuardedSaturatedEquivalences (AdmittedPathConnected CheckedEndpointGuards rowTuple)
open GuardedSaturatedEquivalences.GeneralizedCubes (component exists_path_of_component)
open BrownMappingPathDenominators (CarrierKan)
open BrownMappingPaths (endpointDiagram)

private noncomputable abbrev Base := model cover program laws D

private noncomputable def actualKan : CarrierKan Space :=
  (StructuralPathModels.ProbeTables.uniform (probeDegree := 1) false).kan

private theorem call_reads_base (input : HigherScope.Env D) :
    Derives Written program D (.evaluation input nestedCall (input baseSlot)) := by
  let actual : ((Profile).scopeOf firstOp).Env D := by
    rintro (impossible | chosen)
    · exact impossible.elim
    · cases chosen
      exact input baseSlot
  have reads : ∀ slot, Derives Written program D (.evaluation input (callArguments slot) (actual slot)) := by
    rintro (impossible | chosen)
    · exact impossible.elim
    · cases chosen
      exact .var input baseSlot
  have legal : Derives Written program D (.admitted firstOp actual) :=
    .admit (fun guard => (no_first_guard guard).elim)
  exact .call callArguments actual reads legal

private theorem view_reads_base (input : HigherScope.Env D) :
    Derives Written program D (.evaluation input lowerView (Space.restrict (input lineSlot) (CubeSub.close false))) :=
  .project () (.restrict (CubeSub.close false) (.var input lineSlot))

private theorem admitted_low_face (row : Base.rows.Row higherOp) :
    Space.restrict (Base.rows.input row lineSlot) (CubeSub.close false) = Base.rows.input row baseSlot := by
  let input : HigherScope.Env D := fun slot => Base.rows.input row slot
  have check := Base.full.1.reverse row actualGuard
  change ((Written.domains.templates actualChain).test higherOp actualGuard).Holds Base.rows input at check
  rw [guard_exact] at check
  obtain ⟨_,observed,called⟩ := check
  have readsLow := (evaluation_iff Written program input lowerView _).mp (view_reads_base input)
  have readsCall := (evaluation_iff Written program input nestedCall _).mp (call_reads_base input)
  exact (TargetEvaluation.unique Base.rows input Base.full.1.functional _ readsLow observed).trans
    (TargetEvaluation.unique Base.rows input Base.full.1.functional _ called readsCall)

/-- The mixed-cube constructor has an admitted connecting row in
each admitted component tuple. The low argument is the exact face
of the one chosen path through the high argument. -/
theorem actual_admittedPathConnected : AdmittedPathConnected cover actualPathRows := by
  intro op first next equal
  rcases op with ⟨which,tag⟩
  cases which <;> cases tag
  · change Base.rows.Row firstOp at first next
    have connected : component (Base.rows.input first firstSlot) = component (Base.rows.input next firstSlot) :=
      congrFun equal firstSlot
    let path := Classical.choice (exists_path_of_component actualKan connected)
    let input : ((Profile).scopeOf firstOp).Env Path := by
      rintro (impossible | chosen)
      · exact impossible.elim
      · cases chosen
        exact path.line
    let joined : actualPathRows.rows.Row firstOp := ⟨input,.admit (fun guard => (no_first_guard guard).elim)⟩
    refine ⟨joined, ?_, ?_⟩
    · rintro (impossible | chosen)
      · exact impossible.elim
      · cases chosen
        exact ((actualPathRows.atEnd false).input joined firstSlot).trans path.lower
    · rintro (impossible | chosen)
      · exact impossible.elim
      · cases chosen
        exact ((actualPathRows.atEnd true).input joined firstSlot).trans path.upper
  · change Base.rows.Row higherOp at first next
    have connected : component (Base.rows.input first lineSlot) = component (Base.rows.input next lineSlot) :=
      congrFun equal lineSlot
    let path := Classical.choice (exists_path_of_component actualKan connected)
    let face : CubeSub 1 0 := CubeSub.close false
    let lower := Space.restrict path.line face.lift
    let input := tuple lower path.line
    have admitted : Derives Written program Path (.admitted higherOp input) := by
      apply Derives.admit
      intro guard
      rw [guard_exact guard]
      exact .equal (view_reads lower path.line) (call_reads input)
    let joined : actualPathRows.rows.Row higherOp := ⟨input,admitted⟩
    have reads (side : Bool) (candidate : Base.rows.Row higherOp)
        (high : Space.restrict path.line (CubeSub.close side) = Base.rows.input candidate lineSlot) :
        ∀ slot, Base.rows.input ((actualPathRows.atEnd side).row joined) slot = Base.rows.input candidate slot := by
      rintro ((impossible | chosen) | chosen)
      · exact impossible.elim
      · cases chosen
        exact ((actualPathRows.atEnd side).input joined baseSlot).trans
          ((Box.end_restrict path.line face side).symm.trans
            ((congrArg (fun value : Space.At 1 => Space.restrict value face) high).trans (admitted_low_face candidate)))
      · cases chosen
        exact ((actualPathRows.atEnd side).input joined lineSlot).trans high
    exact ⟨joined,reads false first path.lower,reads true next path.upper⟩

private def zeroTuple : HigherScope.Env D := by
  rintro ((impossible | base) | high)
  · exact impossible.elim
  · cases base
    exact fun _ => false
  · cases high
    exact fun _ => false

private theorem zeroTuple_admitted : Derives Written program D (.admitted higherOp zeroTuple) := by
  apply Derives.admit
  intro guard
  rw [guard_exact guard]
  exact .equal (view_reads_base zeroTuple) (call_reads_base zeroTuple)

/-- The rejected erased-interior tuple connects two admitted endpoint
tuples. Thus intrinsic admitted paths hold even when universal
endpoint guard testing fails on the actual written call guard. -/
theorem actual_rejects_universal_endpointGuards : ¬ CheckedEndpointGuards cover actualPathRows := by
  intro universal
  let input := tuple higherLoop (fun _ => false)
  have equalsEndpoint (side : Bool) : input.map (endpointDiagram D side) = zeroTuple := by
    funext slot
    rcases slot with (impossible | base) | high
    · exact impossible.elim
    · cases base
      exact higherLoop_end side
    · cases high
      rfl
  let row : Base.rows.Row higherOp := ⟨zeroTuple,zeroTuple_admitted⟩
  have accepted side guard :
      ((Written.domains.context higherOp).test actualChain guard).Holds Base.rows (input.map (endpointDiagram D side)) :=
    (equalsEndpoint side).symm ▸ Base.full.1.reverse row guard
  exact recursive_guard_rejects_erased_interior
    (actualPathRows.full.1.eligible input (universal higherOp input accepted))

end IntrinsicPaths

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RecursivePathModels.ActualGuardCalls
