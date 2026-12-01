import ReadyCutRooted

namespace ReadyCuts

universe u
variable {A : Type u} {B : A → Type u}

/-- The dependency shape is known before the cut. Its slot types and
evaluation functions are families over the actual cut argument. -/
structure DependentTemplate (A : Type u) (B : A → Type u) where
  count : Nat
  Value : A → Fin count → Type u
  dependencies : Fin count → List (Fin count)
  earlier : ∀ i j, j ∈ dependencies i → j.val < i.val
  evaluate : ∀ a i, ((j : Fin count) → j ∈ dependencies i → Value a j) → Value a i
  root : Fin count
  resultType : ∀ a, Value a root = B a

namespace DependentTemplate

def specialize (template : DependentTemplate A B) (a : A) : Rooted (B a) where
  program := ⟨template.count, template.Value a, template.dependencies, template.earlier, template.evaluate a⟩
  root := template.root
  resultType := template.resultType a

/-- A one-rule dependent continuation. Larger templates can have their
own prerequisite nodes with types depending on the same argument. -/
def single (compute : (a : A) → B a) : DependentTemplate A B where
  count := 1
  Value := fun a _ => B a
  dependencies := fun _ => []
  earlier := fun _ _ impossible => False.elim (by simp at impossible)
  evaluate := fun a _ _ => compute a
  root := 0
  resultType _ := rfl

theorem single_canonical (compute : (a : A) → B a) (a : A) :
    ((single compute).specialize a).canonical = compute a := by
  exact Rooted.canonical_atom _

/-- The types at the actual argument are identified with the types in
the statically allocated slots by the read argument's exact certificate. -/
def evaluateAt (template : DependentTemplate A B) {expected : A} (ready : {actual : A // actual = expected})
    (node : Fin template.count)
    (inputs : (j : Fin template.count) → j ∈ template.dependencies node → template.Value expected j) :
    template.Value expected node :=
  cast (congrArg (fun a => template.Value a node) ready.property)
    (template.evaluate ready.val node (fun j h =>
      cast (congrArg (fun a => template.Value a j) ready.property.symm) (inputs j h)))

theorem evaluateAt_exact (template : DependentTemplate A B) {expected : A}
    (ready : {actual : A // actual = expected}) (node : Fin template.count)
    (inputs : (j : Fin template.count) → j ∈ template.dependencies node → template.Value expected j) :
    template.evaluateAt ready node inputs = template.evaluate expected node inputs := by
  obtain ⟨actual, same⟩ := ready
  subst actual
  rfl

end DependentTemplate

namespace GatedGraph

variable (argument : Rooted A) (template : DependentTemplate A B)

private abbrev left := argument.certified
private abbrev right := template.specialize argument.canonical
private abbrev baseProgram :=
  DisjointGraph.program (left argument).program (right argument template).program

def argumentRoot : Fin (baseProgram argument template).count :=
  Fin.castAdd (right argument template).program.count (left argument).root

private def deps : Fin (baseProgram argument template).count → List (Fin (baseProgram argument template).count) :=
  Fin.addCases
    (fun i => (baseProgram argument template).dependencies (i.castAdd (right argument template).program.count))
    (fun i => argumentRoot argument template ::
      (baseProgram argument template).dependencies (Fin.natAdd (left argument).program.count i))

private theorem includes (i j : Fin (baseProgram argument template).count)
    (direct : j ∈ (baseProgram argument template).dependencies i) : j ∈ deps argument template i := by
  refine Fin.addCases ?_ ?_ i j direct
  · intro k prior appears
    simpa only [deps, Fin.addCases_left] using appears
  · intro k prior appears
    rw [deps, Fin.addCases_right]
    exact List.mem_cons_of_mem _ appears

private theorem earlier (i j : Fin (baseProgram argument template).count) (linked : j ∈ deps argument template i) :
    j.val < i.val := by
  refine Fin.addCases ?_ ?_ i j linked
  · intro k prior appears
    exact (baseProgram argument template).earlier _ _ (by simpa only [deps, Fin.addCases_left] using appears)
  · intro k prior appears
    rw [deps, Fin.addCases_right] at appears
    rcases List.mem_cons.mp appears with rfl | original
    · exact Nat.lt_of_lt_of_le (left argument).root.isLt (Nat.le_add_right _ _)
    · exact (baseProgram argument template).earlier _ _ original

private def readLeft (a : (baseProgram argument template).Value (argumentRoot argument template)) :
    {actual : A // actual = argument.canonical} :=
  cast (left argument).resultType
    (cast (DisjointGraph.value_left (left argument).program (right argument template).program (left argument).root) a)

private def evaluate (i : Fin (baseProgram argument template).count) :
    ((j : Fin (baseProgram argument template).count) → j ∈ deps argument template i →
      (baseProgram argument template).Value j) → (baseProgram argument template).Value i := by
  refine Fin.addCases ?_ ?_ i
  · intro node inputs
    exact (baseProgram argument template).evaluate (node.castAdd (right argument template).program.count)
      (fun j direct => inputs j (includes argument template _ _ direct))
  · intro node inputs
    let read := readLeft argument template (inputs (argumentRoot argument template)
      (by rw [deps, Fin.addCases_right]; exact List.mem_cons_self))
    let direct : (j : Fin (right argument template).program.count) →
        j ∈ (right argument template).program.dependencies node →
        template.Value argument.canonical j := fun j dependency =>
      cast (DisjointGraph.value_right (left argument).program (right argument template).program j)
        (inputs (Fin.natAdd (left argument).program.count j) (by
          rw [deps, Fin.addCases_right]
          apply List.mem_cons_of_mem
          change Fin.natAdd (left argument).program.count j ∈ DisjointGraph.dependencies
            (left argument).program (right argument template).program (Fin.natAdd (left argument).program.count node)
          unfold DisjointGraph.dependencies
          erw [Fin.addCases_right]
          exact List.mem_map_of_mem (f := Fin.natAdd (left argument).program.count) dependency))
    exact cast (DisjointGraph.value_right (left argument).program (right argument template).program node).symm
      (template.evaluateAt read node direct)

private theorem evaluate_exact (i : Fin (baseProgram argument template).count)
    (inputs : (j : Fin (baseProgram argument template).count) → j ∈ deps argument template i →
      (baseProgram argument template).Value j) :
    evaluate argument template i inputs =
      (baseProgram argument template).evaluate i (fun j direct => inputs j (includes argument template _ _ direct)) := by
  refine Fin.addCases ?_ ?_ i inputs
  · intro node input
    unfold evaluate
    erw [Fin.addCases_left]
  · intro node input
    unfold evaluate
    erw [Fin.addCases_right]
    dsimp only
    erw [DependentTemplate.evaluateAt_exact]
    change _ = (DisjointGraph.program (left argument).program
      (right argument template).program).evaluate _ _
    unfold DisjointGraph.program
    dsimp only
    erw [Fin.addCases_right]
    rfl

/-- Concatenate the original argument graph and the single continuation
graph. Every continuation node receives an edge from the actual cut root. -/
def program : Program.{u} where
  count := (baseProgram argument template).count
  Value := (baseProgram argument template).Value
  dependencies := deps argument template
  earlier := earlier argument template
  evaluate := evaluate argument template

private theorem canonical_agrees (node : Fin (program argument template).count) :
    canonical (program argument template) node = canonical (baseProgram argument template) node := by
  have result (n : Nat) : ∀ bound : n < (program argument template).count,
      canonical (program argument template) ⟨n, bound⟩ =
        canonical (baseProgram argument template) ⟨n, bound⟩ := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro bound
      let node : Fin (baseProgram argument template).count := ⟨n, bound⟩
      rw [canonical.eq_def (program argument template), canonical.eq_def (baseProgram argument template)]
      change evaluate argument template node _ = _
      refine (evaluate_exact argument template node _).trans ?_
      apply congrArg ((baseProgram argument template).evaluate node)
      funext j occurs
      exact ih j.val ((baseProgram argument template).earlier node j occurs) j.isLt
  exact result node.val node.isLt

/-- A shared dependent cut allocates each graph once. The conclusion's
type is the continuation fibre at the certified cut value. -/
def rooted : Rooted (B argument.canonical) where
  program := program argument template
  root := Fin.natAdd (left argument).program.count template.root
  resultType :=
    (DisjointGraph.value_right (left argument).program (right argument template).program template.root).trans
      (template.resultType argument.canonical)

theorem rooted_count :
    (rooted argument template).program.count = argument.program.count + template.count := rfl

theorem root_waits {node : Fin template.count} :
    argumentRoot argument template ∈
      (program argument template).dependencies (Fin.natAdd argument.program.count node) := by
  let next : Fin (right argument template).program.count := node
  change argumentRoot argument template ∈ deps argument template (Fin.natAdd (left argument).program.count next)
  rw [deps, Fin.addCases_right]
  exact List.mem_cons_self

/-- In any reachable state, observing a completed continuation node
requires the shared cut argument already to be present. -/
theorem argument_ready {state : State (program argument template)}
    (reached : Reaches (initial (program argument template)) state) (node : Fin template.count) :
    state.values (Fin.natAdd argument.program.count node) ≠ none →
      state.values (argumentRoot argument template) ≠ none := by
  induction reached with
  | refl => intro impossible; exact False.elim (impossible rfl)
  | @next middle target _ move earlier =>
    intro computed missing
    obtain ⟨executed, inputs, _, available, _, wrote, unchanged⟩ := move.performed
    by_cases wasRoot : argumentRoot argument template = executed
    · rw [wasRoot, wrote] at missing
      cases missing
    · have pastMissing := (unchanged (argumentRoot argument template) wasRoot).symm.trans missing
      by_cases wasNode : Fin.natAdd argument.program.count node = executed
      · have dependency : argumentRoot argument template ∈ (program argument template).dependencies executed :=
          wasNode ▸ root_waits argument template (node := node)
        have present := available (argumentRoot argument template) dependency
        rw [pastMissing] at present
        cases present
      · exact earlier (fun absent => computed ((unchanged _ wasNode).trans absent)) pastMissing

theorem rooted_canonical :
    (rooted argument template).canonical = (template.specialize argument.canonical).canonical := by
  let r := right argument template
  let l := left argument
  let atRoot := DisjointGraph.value_right l.program r.program r.root
  let index := Fin.natAdd l.program.count r.root
  change cast (atRoot.trans r.resultType) (canonical (program argument template) index) =
    cast r.resultType (canonical r.program r.root)
  calc
    _ = cast (atRoot.trans r.resultType) (canonical (baseProgram argument template) index) :=
      congrArg (cast (atRoot.trans r.resultType)) (canonical_agrees argument template index)
    _ = cast r.resultType (cast atRoot (canonical (baseProgram argument template) index)) := by
      rw [cast_cast]
    _ = _ := congrArg (cast r.resultType) (DisjointGraph.canonical_right l.program r.program r.root)

theorem rooted_terminal {state : State (rooted argument template).program}
    (reached : Reaches (initial (rooted argument template).program) state) (terminal : Terminal state) :
    (state.values (rooted argument template).root).map (cast (rooted argument template).resultType) =
      some ((template.specialize argument.canonical).canonical) :=
  ((rooted argument template).terminal_value reached terminal).trans (congrArg some (rooted_canonical argument template))

end GatedGraph

end ReadyCuts
