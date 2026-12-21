import ReadyCutCertificates

namespace ReadyCuts

structure Rooted (A : Type u) where
  program : Program.{u}
  root : Fin program.count
  resultType : program.Value root = A

def Rooted.canonical (graph : Rooted A) : A :=
  cast graph.resultType (ReadyCuts.canonical graph.program graph.root)

def Rooted.atom (value : A) : Rooted A where
  program :=
    { count := 1
      Value := fun _ => A
      dependencies := fun _ => []
      earlier := fun _ _ member => False.elim (by simp at member)
      evaluate := fun _ _ => value }
  root := 0
  resultType := rfl

@[simp] theorem Rooted.canonical_atom (value : A) : (Rooted.atom value).canonical = value := by
  unfold Rooted.canonical
  rw [ReadyCuts.canonical.eq_def]
  rfl

/-- Carry a certificate of the originally chosen value along every
    dependency. Evaluators still consume the actual predecessor data. -/
def Program.certified (p : Program.{u}) : Program.{u} where
  count := p.count
  Value node := { value : p.Value node // value = canonical p node }
  dependencies := p.dependencies
  earlier := p.earlier
  evaluate node reads :=
    ⟨p.evaluate node (fun prev member => (reads prev member).val), by
      rw [canonical.eq_def]
      congr 1
      funext prev member
      exact (reads prev member).property⟩

def Rooted.certified (graph : Rooted.{u} A) : Rooted { value : A // value = graph.canonical } where
  program := graph.program.certified
  root := graph.root
  resultType := by
    obtain ⟨p, root, equality⟩ := graph
    cases equality
    rfl

universe w

/-- Widen the universe of slot types without adding nodes or changing dependencies. -/
def Program.lift (p : Program.{u}) : Program.{max u w} where
  count := p.count
  Value i := ULift.{w} (p.Value i)
  dependencies := p.dependencies
  earlier := p.earlier
  evaluate i inputs := ⟨p.evaluate i (fun j member => (inputs j member).down)⟩

theorem Program.canonical_lift (p : Program.{u}) (i : Fin p.count) :
    canonical (Program.lift.{w, u} p) i = ULift.up.{w} (canonical p i) := by
  have all (n : Nat) : ∀ bound : n < p.count,
      canonical (Program.lift.{w, u} p) ⟨n, bound⟩ = ULift.up.{w} (canonical p ⟨n, bound⟩) := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro bound
      let node : Fin p.count := ⟨n, bound⟩
      let lifted := Program.lift.{w, u} p
      let inputs := fun j (_ : j ∈ p.dependencies node) => (canonical lifted j).down
      have computed : canonical lifted node = ULift.up.{w, u} (p.evaluate node inputs) := by
        erw [canonical.eq_def]
        rfl
      have correct : p.evaluate node inputs = canonical p node := by
        rw [canonical.eq_def (program := p) (i := node)]
        apply congrArg (p.evaluate node)
        funext j member
        exact congrArg ULift.down (ih j.val (p.earlier node j member) j.isLt)
      exact computed.trans (congrArg ULift.up.{w, u} correct)
  exact all i.val i.isLt

def Rooted.lift (graph : Rooted.{u} A) : Rooted (ULift.{w} A) where
  program := Program.lift.{w, u} graph.program
  root := graph.root
  resultType := congrArg (fun value : Type u => ULift.{w} value) graph.resultType

@[simp] theorem Rooted.canonical_lift (graph : Rooted.{u} A) :
    graph.lift.canonical = ULift.up.{w} graph.canonical := by
  unfold Rooted.lift Rooted.canonical
  rw [Program.canonical_lift]
  have up_cast {B C : Type u} (equal : B = C) (value : B) :
      cast (congrArg (fun V : Type u => ULift.{w} V) equal) (ULift.up value) =
        ULift.up (cast equal value) := by
    cases equal
    rfl
  exact up_cast graph.resultType _

namespace AppendSink

def value (p : Program.{u}) (B : Type u) : Fin (p.count + 1) → Type u :=
  Fin.lastCases B p.Value

def dependencies (p : Program) (reads : List (Fin p.count)) : Fin (p.count + 1) → List (Fin (p.count + 1)) :=
  Fin.lastCases (reads.map Fin.castSucc) (fun i => (p.dependencies i).map Fin.castSucc)

private theorem earlier (p : Program) (reads : List (Fin p.count)) :
    ∀ i j, j ∈ dependencies p reads i → j.val < i.val := by
  intro i
  refine Fin.lastCases ?_ ?_ i
  · intro j member
    simp only [dependencies, Fin.lastCases_last, List.mem_map] at member
    obtain ⟨source, _, rfl⟩ := member
    exact source.isLt
  · intro i j member
    simp only [dependencies, Fin.lastCases_castSucc, List.mem_map] at member
    obtain ⟨source, inside, rfl⟩ := member
    exact p.earlier i source inside

def program (p : Program.{u}) (reads : List (Fin p.count))
    (finish : ((j : Fin p.count) → j ∈ reads → p.Value j) → B) : Program.{u} where
  count := p.count + 1
  Value := value p B
  dependencies := dependencies p reads
  earlier := earlier p reads
  evaluate i := by
    refine Fin.lastCases ?_ ?_ i
    · intro inputs
      apply cast (show B = value p B (Fin.last p.count) by simp [value])
      exact finish fun j member => cast (show value p B j.castSucc = p.Value j by simp [value])
        (inputs j.castSucc (by simpa [dependencies] using List.mem_map_of_mem (f := Fin.castSucc) member))
    · intro node inputs
      apply cast (show p.Value node = value p B node.castSucc by simp [value])
      exact p.evaluate node fun j member => cast (show value p B j.castSucc = p.Value j by simp [value])
        (inputs j.castSucc (by simpa [dependencies] using List.mem_map_of_mem (f := Fin.castSucc) member))

private theorem value_before (p : Program.{u}) (reads : List (Fin p.count))
    (finish : ((j : Fin p.count) → j ∈ reads → p.Value j) → B) (i : Fin p.count) :
    (program p reads finish).Value i.castSucc = p.Value i := by
  simp [program, value]

private theorem value_last (p : Program.{u}) (reads : List (Fin p.count))
    (finish : ((j : Fin p.count) → j ∈ reads → p.Value j) → B) :
    (program p reads finish).Value (Fin.last p.count) = B := by
  simp [program, value]

theorem canonical_before (p : Program.{u}) (reads : List (Fin p.count))
    (finish : ((j : Fin p.count) → j ∈ reads → p.Value j) → B) (i : Fin p.count) :
    cast (value_before p reads finish i) (canonical (program p reads finish) i.castSucc) = canonical p i := by
  have all (n : Nat) : ∀ bound : n < p.count,
      cast (value_before p reads finish ⟨n, bound⟩)
        (canonical (program p reads finish) (Fin.castSucc ⟨n, bound⟩)) = canonical p ⟨n, bound⟩ := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro bound
      let i : Fin p.count := ⟨n, bound⟩
      change cast (value_before p reads finish i) (canonical (program p reads finish) i.castSucc) = canonical p i
      erw [canonical.eq_def (program p reads finish), canonical.eq_def p]
      simp only [program, Fin.lastCases_castSucc]
      apply eq_of_heq
      refine (cast_heq _ _).trans ((cast_heq _ _).trans ?_)
      apply heq_of_eq
      apply congrArg (p.evaluate i)
      funext j member
      exact ih j.val (p.earlier i j member) j.isLt
  exact all i.val i.isLt

theorem canonical_last (p : Program.{u}) (reads : List (Fin p.count))
    (finish : ((j : Fin p.count) → j ∈ reads → p.Value j) → B) :
    cast (value_last p reads finish) (canonical (program p reads finish) (Fin.last p.count)) =
      finish (fun j _ => canonical p j) := by
  erw [canonical.eq_def]
  simp only [program, Fin.lastCases_last]
  apply eq_of_heq
  refine (cast_heq _ _).trans ((cast_heq _ _).trans ?_)
  apply heq_of_eq
  apply congrArg finish
  funext j member
  exact canonical_before p reads finish j

end AppendSink

private def Rooted.readAt (graph : Rooted A) :
    ((j : Fin graph.program.count) → j ∈ [graph.root] → graph.program.Value j) → A :=
  fun reads => cast graph.resultType (reads graph.root List.mem_cons_self)

def Rooted.map (graph : Rooted A) (finish : A → B) : Rooted B where
  program := AppendSink.program graph.program [graph.root] (fun values => finish (graph.readAt values))
  root := Fin.last graph.program.count
  resultType := by simp [AppendSink.program, AppendSink.value]

@[simp] theorem Rooted.canonical_map (graph : Rooted A) (finish : A → B) :
    (graph.map finish).canonical = finish graph.canonical := by
  exact AppendSink.canonical_last graph.program [graph.root] (fun values => finish (graph.readAt values))

namespace DisjointGraph

def value (left right : Program.{u}) : Fin (left.count + right.count) → Type u :=
  Fin.addCases left.Value right.Value

def dependencies (left right : Program) : Fin (left.count + right.count) → List (Fin (left.count + right.count)) :=
  Fin.addCases (fun i => (left.dependencies i).map (Fin.castAdd right.count))
    (fun i => (right.dependencies i).map (Fin.natAdd left.count))

private theorem earlier (left right : Program) :
    ∀ i j, j ∈ dependencies left right i → j.val < i.val := by
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro i j member
    simp only [dependencies, Fin.addCases_left, List.mem_map] at member
    obtain ⟨origin, inside, rfl⟩ := member
    exact left.earlier i origin inside
  · intro i j member
    simp only [dependencies, Fin.addCases_right, List.mem_map] at member
    obtain ⟨origin, inside, rfl⟩ := member
    exact Nat.add_lt_add_left (right.earlier i origin inside) left.count

def program (left right : Program.{u}) : Program.{u} where
  count := left.count + right.count
  Value := value left right
  dependencies := dependencies left right
  earlier := earlier left right
  evaluate i := by
    refine Fin.addCases ?_ ?_ i
    · intro node inputs
      apply cast (show left.Value node = value left right (Fin.castAdd right.count node) by simp [value])
      exact left.evaluate node fun j member =>
        cast (show value left right (Fin.castAdd right.count j) = left.Value j by simp [value])
          (inputs (Fin.castAdd right.count j)
            (by simpa [dependencies] using List.mem_map_of_mem (f := Fin.castAdd right.count) member))
    · intro node inputs
      apply cast (show right.Value node = value left right (Fin.natAdd left.count node) by simp [value])
      exact right.evaluate node fun j member =>
        cast (show value left right (Fin.natAdd left.count j) = right.Value j by simp [value])
          (inputs (Fin.natAdd left.count j)
            (by simpa [dependencies] using List.mem_map_of_mem (f := Fin.natAdd left.count) member))

theorem value_left (left right : Program.{u}) (node : Fin left.count) :
    (program left right).Value (Fin.castAdd right.count node) = left.Value node := by
  simp [program, value]

theorem value_right (left right : Program.{u}) (node : Fin right.count) :
    (program left right).Value (Fin.natAdd left.count node) = right.Value node := by
  simp [program, value]

theorem canonical_left (left right : Program.{u}) (node : Fin left.count) :
    cast (value_left left right node) (canonical (program left right) (Fin.castAdd right.count node)) = canonical left node := by
  have all (n : Nat) : ∀ bound : n < left.count,
      cast (value_left left right ⟨n, bound⟩)
        (canonical (program left right) (Fin.castAdd right.count ⟨n, bound⟩)) = canonical left ⟨n, bound⟩ := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro bound
      let node : Fin left.count := ⟨n, bound⟩
      change cast (value_left left right node) (canonical (program left right) (Fin.castAdd right.count node)) = canonical left node
      erw [canonical.eq_def (program left right), canonical.eq_def left]
      simp only [program, Fin.addCases_left]
      apply eq_of_heq
      refine (cast_heq _ _).trans ((cast_heq _ _).trans ?_)
      apply heq_of_eq
      apply congrArg (left.evaluate node)
      funext j member
      exact ih j.val (left.earlier node j member) j.isLt
  exact all node.val node.isLt

theorem canonical_right (left right : Program.{u}) (node : Fin right.count) :
    cast (value_right left right node) (canonical (program left right) (Fin.natAdd left.count node)) = canonical right node := by
  have all (n : Nat) : ∀ bound : n < right.count,
      cast (value_right left right ⟨n, bound⟩)
        (canonical (program left right) (Fin.natAdd left.count ⟨n, bound⟩)) = canonical right ⟨n, bound⟩ := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro bound
      let node : Fin right.count := ⟨n, bound⟩
      change cast (value_right left right node) (canonical (program left right) (Fin.natAdd left.count node)) = canonical right node
      erw [canonical.eq_def (program left right), canonical.eq_def right]
      simp only [program, Fin.addCases_right]
      apply eq_of_heq
      refine (cast_heq _ _).trans ((cast_heq _ _).trans ?_)
      apply heq_of_eq
      apply congrArg (right.evaluate node)
      funext j member
      exact ih j.val (right.earlier node j member) j.isLt
  exact all node.val node.isLt

end DisjointGraph

private def rootInputs (left : Rooted A) (right : Rooted B) :
    List (Fin (DisjointGraph.program left.program right.program).count) :=
  [Fin.castAdd right.program.count left.root, Fin.natAdd left.program.count right.root]

private def readRoots (left : Rooted A) (right : Rooted B) (finish : A → B → C)
    (inputs : (j : Fin (DisjointGraph.program left.program right.program).count) →
      j ∈ rootInputs left right → (DisjointGraph.program left.program right.program).Value j) : C :=
  finish
    (cast left.resultType (cast (DisjointGraph.value_left left.program right.program left.root)
      (inputs (Fin.castAdd right.program.count left.root) List.mem_cons_self)))
    (cast right.resultType (cast (DisjointGraph.value_right left.program right.program right.root)
      (inputs (Fin.natAdd left.program.count right.root) (List.mem_cons_of_mem _ List.mem_cons_self))))

/-- Run two disjoint prerequisite graphs and append a node using both roots. -/
def Rooted.map₂ (left : Rooted A) (right : Rooted B) (finish : A → B → C) : Rooted C where
  program := AppendSink.program (DisjointGraph.program left.program right.program)
    (rootInputs left right) (readRoots left right finish)
  root := Fin.last (DisjointGraph.program left.program right.program).count
  resultType := by simp [AppendSink.program, AppendSink.value]

@[simp] theorem Rooted.canonical_map₂ (left : Rooted A) (right : Rooted B) (finish : A → B → C) :
    (left.map₂ right finish).canonical = finish left.canonical right.canonical := by
  have sink := AppendSink.canonical_last (DisjointGraph.program left.program right.program)
    (rootInputs left right) (readRoots left right finish)
  change (left.map₂ right finish).canonical = _ at sink
  refine sink.trans ?_
  unfold readRoots
  erw [DisjointGraph.canonical_left, DisjointGraph.canonical_right]
  rfl

theorem Rooted.terminal_value (graph : Rooted A) {state : State graph.program}
    (reached : Reaches (initial graph.program) state) (terminal : Terminal state) :
    (state.values graph.root).map (cast graph.resultType) = some graph.canonical := by
  rw [final_values reached terminal graph.root]
  rfl

theorem Rooted.run_value (graph : Rooted A) :
    ((run (initial graph.program)).target.values graph.root).map (cast graph.resultType) =
      some graph.canonical :=
  graph.terminal_value (run (initial graph.program)).trace.reaches (run (initial graph.program)).terminal

end ReadyCuts
