import CubicalCheckedDependentAbstraction

namespace NatCubical.Glue.Sections.DependentAbstractionSynthesis

open BoundSides (CubeSub)
open ComposedKanInference (Family PiPresentation Term)
open ComposedKanInference.NestedSystems (CheckedTerm)
open ComposedKanInference.NestedSystems.OpenPrograms (OpenExpr Environment)
open CheckedDependentAbstraction (Certificate Function Value check check_iff semantic)
open ReadyCuts (Process)

variable {domain : Family} (presentation : PiPresentation domain)
variable {site : domain.context.Code d} (body : Certificate presentation site)

/-- Search a finite catalogue, using the certified finite body tests
to select an actual function code. -/
def synthesize (codes : List (presentation.functionFamily.Code d)) :
    Option (presentation.functionFamily.Code d) :=
  codes.find? (check presentation body)

theorem synthesized_test {codes : List (presentation.functionFamily.Code d)}
    {code : presentation.functionFamily.Code d}
    (found : synthesize presentation body codes = some code) :
    check presentation body code = true :=
  List.find?_some (p := check presentation body) found

theorem synthesized_sound {codes : List (presentation.functionFamily.Code d)}
    {code : presentation.functionFamily.Code d}
    (found : synthesize presentation body codes = some code) :
    code ∈ codes ∧ presentation.functions.denote code = semantic presentation body :=
  ⟨List.mem_of_find?_eq_some found,
    (check_iff presentation body code).mp (synthesized_test presentation body found)⟩

/-- Acceptance is decidable. Completeness is relative to the actual
denotation coverage of the supplied finite catalogue. -/
theorem accepted_iff (codes : List (presentation.functionFamily.Code d)) :
    (synthesize presentation body codes).isSome = true ↔
      ∃ code ∈ codes, presentation.functions.denote code = semantic presentation body := by
  unfold synthesize
  rw [List.find?_isSome]
  exact ⟨fun ⟨code, listed, accepted⟩ => ⟨code, listed, (check_iff presentation body code).mp accepted⟩,
    fun ⟨code, listed, exact⟩ => ⟨code, listed, (check_iff presentation body code).mpr exact⟩⟩

/-- Coverage asks for a code of every semantic function at this site.
It does not choose the code of the body being synthesized. -/
structure Catalogue (site : domain.context.Code d) where
  codes : List (presentation.functionFamily.Code d)
  covers : ∀ member : Function presentation d, member.1 = domain.context.denote site →
    ∃ code ∈ codes, presentation.functions.denote code = member

theorem synthesize_complete (catalogue : Catalogue presentation site) :
    (synthesize presentation body catalogue.codes).isSome = true :=
  (accepted_iff presentation body _).mpr (catalogue.covers (semantic presentation body) rfl)

private def checked (code : presentation.functionFamily.Code d) : CheckedTerm presentation.functionFamily d :=
  ⟨.given code, code, rfl⟩

/-- The explicit machine first searches codes, then runs the selected
certificate's ordinary probe graphs. They are not replayed for each
rejected candidate. -/
def compile (codes : List (presentation.functionFamily.Code d)) :
    Process.{1,0} (Option (CheckedTerm presentation.functionFamily d)) :=
  .delay fun _ => match synthesize presentation body codes with
    | none => .done none
    | some name => CheckedDependentAbstraction.compile presentation body name

theorem compile_exact (codes : List (presentation.functionFamily.Code d)) :
    (compile presentation body codes).result = (synthesize presentation body codes).map (checked presentation) := by
  unfold compile
  cases ready : synthesize presentation body codes with
  | none => rfl
  | some code =>
    change (CheckedDependentAbstraction.compile presentation body code).result = _
    rw [CheckedDependentAbstraction.compile_exact]
    rw [ite_eq_left (synthesized_test presentation body ready)]
    rfl

theorem compile_complete (catalogue : Catalogue presentation site) :
    ∃ lowered, (compile presentation body catalogue.codes).run = some lowered ∧
      presentation.functions.denote lowered.code = semantic presentation body := by
  have present := synthesize_complete presentation body catalogue
  let code := (synthesize presentation body catalogue.codes).get present
  have found : synthesize presentation body catalogue.codes = some code := (Option.some_get present).symm
  refine ⟨checked presentation code, ?_, (synthesized_sound presentation body found).2⟩
  rw [Process.run_exact, compile_exact, found]
  rfl

theorem compile_terminal (codes : List (presentation.functionFamily.Code d))
    {state : Process.State.{1,0} (Option (CheckedTerm presentation.functionFamily d))}
    (steps : Process.Steps (.prepare (compile presentation body codes)) state)
    (terminal : Process.Terminal state) :
    state = .finished ((synthesize presentation body codes).map (checked presentation)) := by
  rw [Process.terminal_output steps terminal, Process.run_exact, compile_exact]

/-- Rechecking may pick a different representative. The actual
synthesized member is the signed restriction of the original result. -/
theorem synthesize_reindex (sub : CubeSub d e)
    (pulled : Certificate presentation (domain.context.rename site sub))
    (agrees : semantic presentation pulled = presentation.functionFamily.restrict (semantic presentation body) sub)
    {codes : List (presentation.functionFamily.Code d)} {code : presentation.functionFamily.Code d}
    (found : synthesize presentation body codes = some code) :
    ∃ next, synthesize presentation pulled (codes.map (fun q => presentation.functions.rename q sub)) = some next ∧
      presentation.functions.denote next = presentation.functionFamily.restrict (presentation.functions.denote code) sub := by
  let moved := codes.map (fun q => presentation.functions.rename q sub)
  let renamed := presentation.functions.rename code sub
  have checked := CheckedDependentAbstraction.check_reindex presentation body code
    (synthesized_test presentation body found) sub pulled agrees
  have success : (synthesize presentation pulled moved).isSome = true := (accepted_iff presentation pulled moved).mpr
    ⟨renamed, List.mem_map.mpr ⟨code, (synthesized_sound presentation body found).1, rfl⟩,
      (check_iff presentation pulled renamed).mp checked⟩
  let next := (synthesize presentation pulled moved).get success
  have selected : synthesize presentation pulled moved = some next := (Option.some_get success).symm
  exact ⟨next, selected, (synthesized_sound presentation pulled selected).2.trans
    (agrees.trans (congrArg (fun member => presentation.functionFamily.restrict member sub)
      (synthesized_sound presentation body found).2.symm))⟩

/-- Ordinary application consumes the synthesized abstraction after
checking and executing its separating probes. -/
def applySynthesized (codes : List (presentation.functionFamily.Code d))
    (argument : OpenExpr context domain d) (sub : CubeSub d e) (environment : Environment context e) :
    Process.{0,0} (Option (Value presentation e)) :=
  .delay fun _ => match synthesize presentation body codes with
    | none => .done none
    | some name => CheckedDependentAbstraction.applyProcess presentation body name argument sub environment

theorem apply_beta (codes : List (presentation.functionFamily.Code d))
    {name : presentation.functionFamily.Code d} (synthesized : synthesize presentation body codes = some name)
    (argument : OpenExpr context domain d) (sub : CubeSub d e) (environment : Environment context e)
    (value : CheckedTerm domain e) (lowered : (argument.process sub environment).result = some value)
    (fits : domain.type.family.projection.apply (domain.codes.denote value.code) =
      domain.context.family.restrict (domain.context.denote site) sub) :
    (applySynthesized presentation body codes argument sub environment).result =
      some (body.body.apply sub (domain.codes.denote value.code) fits) := by
  unfold applySynthesized
  rw [synthesized]
  exact CheckedDependentAbstraction.applyProcess_beta presentation body name
    (synthesized_test presentation body synthesized) argument sub environment value lowered fits


namespace FiniteTables

private def replace {a : Type} {b : a → Type} [DecidableEq a]
    (key : a) (written : b key) (rest : (i : a) → b i) (query : a) : b query :=
  if same : key = query then cast (congrArg b same) written else rest query

/-- List every dependent assignment on the specified coordinates.
Defaults only supply the initial assignment; every listed coordinate
is overwritten from its actual finite type. -/
def assignments {a : Type} {b : a → Type} [DecidableEq a]
    (choices : (i : a) → List (b i)) (fallback : (i : a) → b i) :
    List a → List ((i : a) → b i)
  | [] => [fallback]
  | key :: keys =>
    (choices key).flatMap fun written => (assignments choices fallback keys).map (replace key written)

private theorem agrees_on {a : Type} {b : a → Type} [DecidableEq a]
    (choices : (i : a) → List (b i)) (fallback : (i : a) → b i)
    (complete : ∀ i (value : b i), value ∈ choices i) (wanted : (i : a) → b i) (keys : List a) :
    ∃ assignment ∈ assignments choices fallback keys, ∀ key ∈ keys, assignment key = wanted key := by
  induction keys with
  | nil =>
    exact ⟨fallback, List.Mem.head _, fun point known => (List.not_mem_nil known).elim⟩
  | cons first rest ih =>
    obtain ⟨previous, listed, agreement⟩ := ih
    refine ⟨replace first (wanted first) previous,
      List.mem_flatMap.mpr ⟨wanted first, complete first _, List.mem_map.mpr ⟨previous, listed, rfl⟩⟩, ?_⟩
    intro point seen
    by_cases same : first = point
    · subst point
      simp [replace]
    · refine Eq.trans ?_ (agreement point ?_)
      · simp [replace, same]
      · exact (List.mem_cons.mp seen).resolve_left (fun reversed => same reversed.symm)

theorem assignments_complete {a : Type} {b : a → Type} [DecidableEq a]
    (choices : (i : a) → List (b i)) (fallback : (i : a) → b i)
    (complete : ∀ i (value : b i), value ∈ choices i) (keys : List a)
    (allKeys : ∀ key, key ∈ keys) (wanted : (i : a) → b i) :
    wanted ∈ assignments choices fallback keys := by
  obtain ⟨assignment, listed, same⟩ := agrees_on choices fallback complete wanted keys
  exact (funext fun key => same key (allKeys key)) ▸ listed

open VertexLabelKernel (Vertex)
open DependentVectors.RecursiveCircle (booleanVertices mem_booleanVertices)

private def vertexEquality (d : Nat) : DecidableEq (Vertex d) := fun first next =>
  if ok : (List.finRange d).all (fun i => first i == next i) = true then
    .isTrue (funext fun i => beq_iff_eq.mp (List.all_eq_true.mp ok i (List.mem_finRange i)))
  else
    .isFalse fun same => ok (List.all_eq_true.mpr fun i _ => beq_iff_eq.mpr (congrFun same i))

/-- Effective finite data for an arbitrary dependent label carrier.
Neither the grades nor the fibres need be presented as ordinal types. -/
structure Enumeration {a : Type} (b : a → Type) where
  grades : List a
  grades_complete : ∀ grade, grade ∈ grades
  labels : (grade : a) → List (b grade)
  labels_complete : ∀ grade (label : b grade), label ∈ labels grade

variable {a : Type} {b : a → Type} [DecidableEq a]
variable (data : Enumeration b) (fallback : (grade : a) → b grade)

private def sections : List ((grade : a) → b grade) :=
  assignments data.labels fallback data.grades

def tables (d : Nat) : List (VertexLabelPiKernel.FunctionTable b d) :=
  letI := vertexEquality d
  assignments (fun _ => sections data fallback) (fun _ => fallback) (booleanVertices d)

theorem tables_complete (table : VertexLabelPiKernel.FunctionTable b d) : table ∈ tables data fallback d := by
  letI := vertexEquality d
  exact assignments_complete (fun _ => sections data fallback) (fun _ => fallback)
    (fun _ labels => assignments_complete data.labels fallback data.labels_complete data.grades data.grades_complete labels)
    (booleanVertices d) mem_booleanVertices table

section Reference

variable [BEq a] [LawfulBEq a] [BEq (Sigma b)] [LawfulBEq (Sigma b)]
variable [BEq ((grade : a) → b grade)] [LawfulBEq ((grade : a) → b grade)]

private noncomputable abbrev reference := VertexLabelPiKernel.presentation fallback

/-- The enumeration covers every actual function in the chosen
vertex-labelled dependent product, at every exterior dimension. -/
noncomputable def catalogue (d : Nat) : Catalogue (reference fallback) (d := d) (() : Unit) where
  codes := tables data fallback d
  covers member _ := ⟨VertexLabelPiKernel.read member, tables_complete data fallback _,
    VertexLabelPiKernel.denote_read member⟩

end Reference

end FiniteTables


namespace MovingCatalogue

open MovingFaceGlueInference (interval)
open MovingGluePiKernel (forgetInterval productIso)

variable {b : Bool → Type} [BEq (Sigma b)] [LawfulBEq (Sigma b)]
variable [BEq ((flag : Bool) → b flag)] [LawfulBEq ((flag : Bool) → b flag)]
variable (fallback : (flag : Bool) → b flag)

private noncomputable abbrev moving := MovingGluePiKernel.presentation fallback
private noncomputable abbrev reference := VertexLabelPiKernel.presentation fallback

private def atSite (site : interval.Code d) (table : VertexLabelPiKernel.FunctionTable b d) :
    (moving fallback).functionFamily.Code d :=
  (⟨site, table, rfl⟩ : NamedKernelPullback.PullCode forgetInterval (reference fallback).functions d)

/-- At one signed name, enumerate the actual moving Glue-domain
product via its exact Cartesian comparison. The name stays literal. -/
noncomputable def catalogue (data : FiniteTables.Enumeration b) (site : interval.Code d) :
    Catalogue (moving fallback) site where
  codes := (FiniteTables.tables data fallback d).map (atSite fallback site)
  covers member same := by
    let iso := productIso fallback
    let old := (reference fallback).functionFamily.type
    let target := iso.forward.value.apply member
    let visible := (old.family.reindexFamilyMap forgetInterval.map).value.apply target
    let table := VertexLabelPiKernel.read visible
    let selected := atSite fallback site table
    refine ⟨selected, List.mem_map.mpr ⟨table, FiniteTables.tables_complete data fallback table, rfl⟩, ?_⟩
    let lifted := (old.family.reindexLift forgetInterval.map).lift (interval.denote site)
      (VertexLabelPiKernel.denote table) (Unit.ext _ _)
    have exactPair : lifted = target := by
      apply (old.family.reindexLift forgetInterval.map).ext
      · exact same.symm.trans (iso.forward.over member).symm
      · exact ((old.family.reindexLift forgetInterval.map).lift_value _ _ _).trans
          (VertexLabelPiKernel.denote_read visible)
    exact (congrArg iso.backward.value.apply exactPair).trans (iso.backward_forward member)

end MovingCatalogue


namespace Example

open VertexLabelKernel (Vertex)
open ComposedKanInference.NestedSystems (Expr)

private abbrev Grade (i : Fin 3) := Fin (i.val + 2)
private def zeroLabel (i : Fin 3) : Grade i := ⟨0, by omega⟩

private def finite : FiniteTables.Enumeration Grade where
  grades := List.finRange 3
  grades_complete := List.mem_finRange
  labels i := List.finRange (i.val + 2)
  labels_complete _ := List.mem_finRange

private noncomputable abbrev model := CheckedDependentAbstraction.Example.model
private noncomputable abbrev exampleBody := CheckedDependentAbstraction.Example.certificate
private abbrev required := CheckedDependentAbstraction.Example.resultCode

def codes : List (VertexLabelPiKernel.FunctionTable Grade 0) := FiniteTables.tables finite zeroLabel 0

private def probeResult (grade : Fin 3) : Grade grade := ⟨grade.val + 1, by omega⟩

private def codeTest (table : VertexLabelPiKernel.FunctionTable Grade 0) : Bool :=
  (List.finRange 3).all fun grade => table Fin.elim0 grade == probeResult grade

private theorem codeTest_iff (table : VertexLabelPiKernel.FunctionTable Grade 0) :
    codeTest table = true ↔ table = required := by
  unfold codeTest
  rw [List.all_eq_true]
  constructor
  · intro passed
    funext vertex grade
    have unique : vertex = (Fin.elim0 : Vertex 0) := funext fun impossible => impossible.elim0
    rw [unique]
    exact beq_iff_eq.mp (passed grade (List.mem_finRange grade))
  · intro same
    rw [same]
    exact fun _ _ => beq_iff_eq.mpr rfl

private theorem codeTest_exact (table : model.functionFamily.Code 0) :
    codeTest table = check model exampleBody table := by
  apply Bool.eq_iff_iff.mpr
  refine (codeTest_iff (show VertexLabelPiKernel.FunctionTable Grade 0 from table)).trans ?_
  refine Iff.trans ?_ (check_iff model exampleBody table).symm
  have exactRequired := (check_iff model exampleBody required).mp CheckedDependentAbstraction.Example.accepted
  constructor
  · intro same
    exact (congrArg model.functions.denote same).trans exactRequired
  · intro equal
    have value := equal.trans exactRequired.symm
    exact (VertexLabelPiKernel.read_denote table).symm.trans
      ((congrArg VertexLabelPiKernel.read value).trans (VertexLabelPiKernel.read_denote required))

/-- This evaluator enumerates the entire finite table space and tests
each candidate using the same compiled observations as the certificate. -/
def runWritten : Option (VertexLabelPiKernel.FunctionTable Grade 0) :=
  codes.find? codeTest

#guard codes.length == 24
#guard runWritten.map (fun table => (List.finRange 3).map fun i => (table Fin.elim0 i).val) == some [1, 2, 3]

theorem executable_exact : runWritten = synthesize model exampleBody codes :=
  congrArg (fun test => codes.find? test) (funext codeTest_exact)

theorem complete_example : (synthesize model exampleBody codes).isSome = true := by
  apply synthesize_complete model exampleBody
    (⟨codes, fun member _ => ⟨VertexLabelPiKernel.read member, FiniteTables.tables_complete finite zeroLabel _,
      VertexLabelPiKernel.denote_read member⟩⟩ : Catalogue model (d := 0) (() : Unit))

private noncomputable abbrev carrier := VertexLabelPiKernel.domainFamily (Fin 3)
private noncomputable def argument : OpenExpr [carrier] carrier 0 := .var .here
private def incoming : CubeSub 0 1 := fun i => i.elim0
private def varied (v : Vertex 1) : Fin 3 := if v 0 then 2 else 0
private def empty : Environment [] 1 := fun {_} name => nomatch name
private noncomputable def environment : Environment [carrier] 1 :=
  Environment.extend empty (Expr.ordinary (.given varied))

private noncomputable def expected : Value model 1 :=
  ⟨⟨(), varied⟩, fun v => required Fin.elim0 (varied v)⟩

private noncomputable def execution :=
  applySynthesized model exampleBody codes argument incoming environment

/-- The synthesized function is used by the actual ordinary machine
on a nonconstant argument outside the closed probe list. -/
theorem synthesized_application : execution.run = some expected := by
  let name := (synthesize model exampleBody codes).get complete_example
  have found : synthesize model exampleBody codes = some name := (Option.some_get complete_example).symm
  let value := (argument.process incoming environment).result.get (by rfl)
  rw [Process.run_exact]
  exact apply_beta model exampleBody codes found argument incoming environment value rfl (Unit.ext _ _)

end Example

end NatCubical.Glue.Sections.DependentAbstractionSynthesis
