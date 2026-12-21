import ReadyCutRooted
import CubicalLocalSemantics

namespace NatCubical.DependentVectors

open SimpleFunctions (OpenNativeCode SymbolicValuation Ty)

abbrev LocalField (numbers : Fin v → Nat) (ctx : LocalContext Γ d) (family : Family Γ d) :=
  (ordinary : SymbolicValuation v d Γ) → LocalValuation numbers ordinary ctx → family.eval numbers ordinary

private abbrev IndexField (v : Nat) (index : NatIndex Γ d) :=
  (ordinary : SymbolicValuation v d Γ) → { code : OpenNativeCode v d // code = index.evalSymbolic ordinary }

private def indexGraph (v : Nat) (index : NatIndex Γ d) : ReadyCuts.Rooted (IndexField v index) :=
  .atom fun ordinary => ⟨index.evalSymbolic ordinary, rfl⟩

@[simp] private theorem indexGraph_canonical (v : Nat) (index : NatIndex Γ d) :
    (indexGraph v index).canonical = fun ordinary => ⟨index.evalSymbolic ordinary, rfl⟩ :=
  ReadyCuts.Rooted.canonical_atom _

private def applyWithIndex {body : Family (.nat :: Γ) d} {result : Family Γ d} {index : NatIndex Γ d}
    (numbers : Fin v → Nat) (ordinary : SymbolicValuation v d Γ) (cut : body.instantiate index = result)
    (function : (arg : OpenNativeCode v d) → body.eval numbers (ordinary.extend (A := .nat) arg))
    (argument : { code : OpenNativeCode v d // code = index.evalSymbolic ordinary }) :
    result.eval numbers ordinary :=
  let typeAt (arg : OpenNativeCode v d) := body.eval numbers (ordinary.extend (A := .nat) arg)
  let specialized := (body.eval_instantiate index numbers ordinary).symm.trans (congrArg (Family.eval numbers ordinary) cut)
  cast ((congrArg typeAt argument.property).trans specialized) (function argument.val)

private def replicateWithIndex (numbers : Fin v → Nat) (ordinary : SymbolicValuation v d Γ) (length : NatIndex Γ d)
    (argument : { code : OpenNativeCode v d // code = length.evalSymbolic ordinary }) (value : OpenNativeCode v d) :
    (Family.vec length).eval numbers ordinary :=
  let count (code : OpenNativeCode v d) := BoundSides.readNat numbers code.code
  let vector : Fin (count argument.val) → OpenNativeCode v d := fun _ => value
  cast (congrArg (fun n => Fin n → OpenNativeCode v d) (congrArg count argument.property)) vector

abbrev DependentField (numbers : Fin v → Nat) (family : Family Γ d) :=
  (ordinary : SymbolicValuation v d Γ) → family.eval numbers ordinary

/-- Compile the inherited dependent constructors as their own field graph.
    Checked simple values and indices form the atomic boundary. -/
def compileDependentFields (numbers : Fin v → Nat) : Term Γ d family → ReadyCuts.Rooted (DependentField numbers family)
  | .base value => .atom (fun ordinary => value.evalSymbolic ordinary)
  | .nilOf length atZero => .atom (fun ordinary i =>
    Fin.elim0 (Fin.cast ((congrArg (indexValue numbers ordinary) atZero).symm.trans
      (indexValue_zero numbers ordinary)) i))
  | .cons first rest =>
    (compileDependentFields numbers first).map₂ (compileDependentFields numbers rest)
      (fun head tail ordinary => Fin.cases (head ordinary) (tail ordinary))
  | .head (length := length) vector =>
    (compileDependentFields numbers vector).map fun field ordinary =>
      field ordinary (Fin.cast (indexValue_succ numbers ordinary length).symm 0)
  | .tail vector =>
    (compileDependentFields numbers vector).map fun field ordinary pos => field ordinary pos.succ
  | .replicate length element =>
    (indexGraph v length).map₂ (compileDependentFields numbers element) fun index value ordinary =>
      replicateWithIndex numbers ordinary length (index ordinary) (value ordinary)
  | .lam body =>
    (compileDependentFields numbers body).map fun field ordinary argument =>
      field (ordinary.extend (A := .nat) argument)
  | .appOf function index cut =>
    (compileDependentFields numbers function).map₂ (indexGraph v index) fun field code ordinary =>
      applyWithIndex numbers ordinary cut (field ordinary) (code ordinary)

theorem compileDependentFields_correct (numbers : Fin v → Nat) (term : Term Γ d family) :
    (compileDependentFields numbers term).canonical = fun ordinary => term.eval numbers ordinary := by
  induction term with
  | base value => exact ReadyCuts.Rooted.canonical_atom _
  | nilOf length atZero => exact ReadyCuts.Rooted.canonical_atom _
  | cons first rest ihFirst ihRest =>
    simp only [compileDependentFields, Term.eval]
    erw [ReadyCuts.Rooted.canonical_map₂, ihFirst, ihRest]
  | head vector ih =>
    simp only [compileDependentFields, Term.eval]
    erw [ReadyCuts.Rooted.canonical_map, ih]
  | tail vector ih =>
    simp only [compileDependentFields, Term.eval]
    erw [ReadyCuts.Rooted.canonical_map, ih]
  | replicate length element ih =>
    simp only [compileDependentFields, ReadyCuts.Rooted.canonical_map₂, indexGraph_canonical, ih]
    rfl
  | lam body ih =>
    simp only [compileDependentFields, Term.eval]
    erw [ReadyCuts.Rooted.canonical_map, ih]
  | appOf function index cut ih =>
    simp only [compileDependentFields, ReadyCuts.Rooted.canonical_map₂, indexGraph_canonical, ih]
    rfl

/-- Compile proper local constructor fields to a finite typed ready graph.
    Binder nodes build closures from the compiled body. Applications and
    replication also use a separately scheduled certified Nat index. -/
def compileLocalFields (numbers : Fin v → Nat) :
    LocalTerm Γ d ctx family → ReadyCuts.Rooted (LocalField numbers ctx family)
  | .inherited term => (compileDependentFields numbers term).map fun field ordinary _ => field ordinary
  | .var name => .atom (fun _ locals => locals name)
  | .cons first rest =>
    (compileLocalFields numbers first).map₂ (compileLocalFields numbers rest)
      (fun head tail ordinary locals => Fin.cases (head ordinary locals) (tail ordinary locals))
  | .head (length := length) vector =>
    (compileLocalFields numbers vector).map fun field ordinary locals =>
      field ordinary locals (Fin.cast (indexValue_succ numbers ordinary length).symm 0)
  | .tail vector =>
    (compileLocalFields numbers vector).map fun field ordinary locals pos => field ordinary locals pos.succ
  | .replicate length element =>
    (indexGraph v length).map₂ (compileLocalFields numbers element) fun index value ordinary locals =>
      replicateWithIndex numbers ordinary length (index ordinary) (value ordinary locals)
  | .lamOf body extension =>
    (compileLocalFields numbers body).map fun field ordinary locals argument =>
      field (ordinary.extend (A := .nat) argument)
        (LocalValuation.castContext (LocalValuation.weaken locals argument) extension)
  | .appOf function index cut =>
    (compileLocalFields numbers function).map₂ (indexGraph v index) fun field code ordinary locals =>
      applyWithIndex numbers ordinary cut (field ordinary locals) (code ordinary)

theorem compileLocalFields_correct (numbers : Fin v → Nat) (term : LocalTerm Γ d ctx family) :
    (compileLocalFields numbers term).canonical = fun ordinary locals => term.eval numbers ordinary locals := by
  induction term with
  | inherited term =>
    simp only [compileLocalFields, LocalTerm.eval]
    erw [ReadyCuts.Rooted.canonical_map, compileDependentFields_correct]
  | var name => exact ReadyCuts.Rooted.canonical_atom _
  | cons first rest ihFirst ihRest =>
    simp only [compileLocalFields, LocalTerm.eval]
    erw [ReadyCuts.Rooted.canonical_map₂, ihFirst, ihRest]
  | head vector ih =>
    simp only [compileLocalFields, LocalTerm.eval]
    erw [ReadyCuts.Rooted.canonical_map, ih]
  | tail vector ih =>
    simp only [compileLocalFields, LocalTerm.eval]
    erw [ReadyCuts.Rooted.canonical_map, ih]
  | replicate length element ih =>
    simp only [compileLocalFields, ReadyCuts.Rooted.canonical_map₂, indexGraph_canonical, ih]
    rfl
  | lamOf body extension ih =>
    simp only [compileLocalFields, LocalTerm.eval]
    erw [ReadyCuts.Rooted.canonical_map, ih]
  | appOf function index cut ih =>
    simp only [compileLocalFields, ReadyCuts.Rooted.canonical_map₂, indexGraph_canonical, ih]
    rfl

theorem compileLocalFields_terminal (numbers : Fin v → Nat) (term : LocalTerm Γ d ctx family)
    {state : ReadyCuts.State (compileLocalFields numbers term).program}
    (reached : ReadyCuts.Reaches (ReadyCuts.initial (compileLocalFields numbers term).program) state)
    (terminal : ReadyCuts.Terminal state) :
    (state.values (compileLocalFields numbers term).root).map (cast (compileLocalFields numbers term).resultType) =
      some (fun ordinary locals => term.eval numbers ordinary locals) :=
  ((compileLocalFields numbers term).terminal_value reached terminal).trans (congrArg some (compileLocalFields_correct numbers term))

/-- Run the certified ready schedule and read its root at a typed valuation. -/
def runLocalFields (numbers : Fin v → Nat) (term : LocalTerm Γ d ctx family)
    (ordinary : SymbolicValuation v d Γ) (locals : LocalValuation numbers ordinary ctx) :
    Option (family.eval numbers ordinary) :=
  let graph := compileLocalFields numbers term
  let done := ReadyCuts.run (ReadyCuts.initial graph.program)
  ((done.target.values graph.root).map (cast graph.resultType)).map (fun field => field ordinary locals)

theorem runLocalFields_correct (numbers : Fin v → Nat) (term : LocalTerm Γ d ctx family)
    (ordinary : SymbolicValuation v d Γ) (locals : LocalValuation numbers ordinary ctx) :
    runLocalFields numbers term ordinary locals = some (term.eval numbers ordinary locals) := by
  unfold runLocalFields
  dsimp only
  erw [ReadyCuts.Rooted.run_value, compileLocalFields_correct]
  rfl

namespace Examples

private def natIndex : NatIndex [] 0 := natSucc natZero

private def successorReplica : LocalTerm [] 0 [] (.piNat (.vec (natSucc (.var .here)))) :=
  .lam (.replicate (natSucc (.var .here)) (.inherited (.base (.var .here))))

private def projectedApplication : LocalTerm [] 0 [] (.base .nat) :=
  .head (successorReplica.app natIndex)

private def noOrdinary : SymbolicValuation 0 0 [] := fun {_} name => nomatch name
private def noLocals : LocalValuation Fin.elim0 noOrdinary ([] : LocalContext [] 0) := fun {_} name => nomatch name

private def graph := compileLocalFields (v := 0) Fin.elim0 projectedApplication

#guard graph.program.count == 8
#guard (ReadyCuts.replay (ReadyCuts.initial graph.program) ([5, 1, 2, 0, 3, 4, 6, 7] : List (Fin 8))).isSome
#guard (ReadyCuts.replay (ReadyCuts.initial graph.program) ([7] : List (Fin 8))).isNone
#guard (runLocalFields Fin.elim0 projectedApplication noOrdinary noLocals).map
  (fun code => BoundSides.readNat Fin.elim0 code.code) == some 1

private def vectorHypothesis : LocalContext [] 0 := [.vec natIndex]

private def projectHypothesis : LocalTerm [] 0 vectorHypothesis (.base .nat) :=
  .head (.var .here)

private def suppliedVector : LocalValuation Fin.elim0 noOrdinary vectorHypothesis := fun {_} name =>
  match name with
  | .here => fun _ => ⟨.succ (.succ .zero), .succ (.succ .zero)⟩
  | .there prior => nomatch prior

#guard (runLocalFields Fin.elim0 projectHypothesis noOrdinary suppliedVector).map
  (fun code => BoundSides.readNat Fin.elim0 code.code) == some 2

end Examples

end NatCubical.DependentVectors
