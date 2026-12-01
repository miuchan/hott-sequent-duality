import CubicalSignatureDeclarationCompiler

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors

open ConstructorOperands HeadResolution

universe m

namespace ConstructorOperands.Layout

def empty : Layout (PEmpty : Type m) where
  size := 0
  slot point := point.elim0
  number point := point.elim
  slot_number point := point.elim
  number_slot point := point.elim0

def unit : Layout (PUnit : Type m) where
  size := 1
  slot _ := PUnit.unit
  number _ := 0
  slot_number point := Subsingleton.elim _ point
  number_slot point := Subsingleton.elim _ point

def ordinal (n : Nat) : Layout (ULift.{m,0} (Fin n)) where
  size := n
  slot := ULift.up
  number := ULift.down
  slot_number _ := rfl
  number_slot _ := rfl

def merge {A B : Type m} (a : Layout A) (b : Layout B) : Layout (Sum A B) where
  size := a.size + b.size
  slot := Fin.addCases (fun i => .inl (a.slot i)) (fun i => .inr (b.slot i))
  number := Sum.elim (fun p => (a.number p).castAdd b.size) (fun p => (b.number p).natAdd a.size)
  slot_number := by
    rintro (left | right)
    · exact (Fin.addCases_left (a.number left)).trans (congrArg Sum.inl (a.slot_number left))
    · exact (Fin.addCases_right (b.number right)).trans (congrArg Sum.inr (b.slot_number right))
  number_slot := by
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro left
      rw [Fin.addCases_left]
      exact congrArg (·.castAdd b.size) (a.number_slot left)
    · intro right
      rw [Fin.addCases_right]
      exact congrArg (·.natAdd a.size) (b.number_slot right)

def all {A : Type m} (layout : Layout A) (P : A → Prop) (decidePoint : ∀ x, Decidable (P x)) : Decidable (∀ x, P x) :=
  match Finite.all layout.size _ (fun i => decidePoint (layout.slot i)) with
  | .isTrue yes => .isTrue fun x => (layout.slot_number x) ▸ yes (layout.number x)
  | .isFalse no => .isFalse fun universal => no fun i => universal (layout.slot i)

def names {A : Type m} (layout : Layout A) : Names A where
  read token := if valid : token < layout.size then some (layout.slot ⟨token, valid⟩) else none
  denotes token point := token = (layout.number point).val
  exact_read token point := by
    by_cases valid : token < layout.size
    · rw [dite_eq_left valid]
      constructor
      · intro same
        exact congrArg Fin.val ((layout.number_slot ⟨token, valid⟩).symm.trans (congrArg layout.number (Option.some.inj same)))
      · intro same
        have located : (⟨token, valid⟩ : Fin layout.size) = layout.number point := Fin.ext same
        exact congrArg some ((congrArg layout.slot located).trans (layout.slot_number point))
    · rw [dite_eq_right valid]
      constructor
      · intro impossible
        cases impossible
      · intro same
        exact (valid (same.symm ▸ (layout.number point).isLt)).elim

end ConstructorOperands.Layout

namespace FiniteDeclarations

open DeclarationCompiler

variable {J : SortCategory.{m,m}} (sortNames : Names J.Obj)

/-- The syntax records a finite enumeration only at a retained product
    or at an external branching node. Scalar binders have one position. -/
inductive FiniteBinders : Written.{m} → Type (m+1) where
  | result {sort cube} : FiniteBinders (.result sort cube)
  | small {sort cube raw} : FiniteBinders raw → FiniteBinders (.small sort cube raw)
  | product {I : Type m} {sort cube : I → Nat} {raw} :
      Layout I → FiniteBinders raw → FiniteBinders (.product I sort cube raw)
  | external {I : Type m} {names : Names I} {raw : I → Written.{m}} :
      Layout I → (∀ i, FiniteBinders (raw i)) → FiniteBinders (.external I names raw)

structure Checked (prior : Arity J) (raw : Written.{m}) where
  compiled : DeclarationCompiler.Checked sortNames prior raw
  positions : ∀ tag : compiled.telescope.Instance, Layout (compiled.telescope.head tag).inputs.scope.Variable

private def readSort (token : Nat) : Option (ULift.{m+1,m} {sort : J.Obj // sortNames.denotes token sort}) :=
  ((sortNames.read token).attach).map fun selected => ⟨⟨selected.val, (sortNames.exact_read _ _).mp selected.property⟩⟩

private def ready {I : Type m} {A : I → Type (m+1)} (layout : Layout I)
    (attempts : ∀ i, Option (A i)) : Option (Defined attempts) :=
  match layout.all (fun i => (attempts i).isSome) (fun _ => inferInstance) with
  | .isTrue proof => some ⟨proof⟩
  | .isFalse _ => none

private theorem readSort_found (token : Nat) (sort : J.Obj) (named : sortNames.denotes token sort) :
    readSort sortNames token = some ⟨⟨sort, named⟩⟩ := by
  unfold readSort
  rw [Option.attach_eq_some (sortNames.read token) ⟨sort, (sortNames.exact_read _ _).mpr named⟩]
  rfl

private theorem ready_found {I : Type m} {A : I → Type (m+1)} (layout : Layout I)
    (attempts : ∀ i, Option (A i)) (defined : ∀ i, (attempts i).isSome) :
    ready layout attempts = some ⟨defined⟩ := by
  unfold ready
  cases layout.all (fun i => (attempts i).isSome) (fun i => inferInstance) with
  | isTrue _ => rfl
  | isFalse impossible => exact (impossible defined).elim

/-- Every finite declaration compiles using only host sort lookup and
    exact finite traversal. Output slot layouts are assembled by the
    very same recursion that constructs its telescope and reader. -/
def check : {raw : Written.{m}} → (support : FiniteBinders raw) →
    (prior : Arity J) → Layout prior.scope.Variable → Option (Checked sortNames prior raw)
  | _, .result (sort := token) (cube := cube), prior, retained =>
    (readSort sortNames token).map fun selected =>
      let compiled : DeclarationCompiler.Checked sortNames prior (.result token cube) :=
        ⟨Telescope.result (prior := prior) selected.down.val cube, .result, .result selected.down.property⟩
      ⟨compiled, fun _ => by change Layout prior.scope.Variable; exact retained⟩
  | _, .small (sort := token) (cube := cube) rest, prior, retained => do
    let selected ← readSort sortNames token
    let accepted ← check rest (prior.small selected.down.val cube) (retained.merge Layout.unit)
    return ⟨⟨.small selected.down.val cube accepted.compiled.telescope, .small accepted.compiled.reader,
      .small selected.down.property accepted.compiled.reads⟩, accepted.positions⟩
  | _, .product (sort := tokens) (cube := cubes) index rest, prior, retained => do
    let attempts := fun tag => readSort sortNames (tokens tag)
    let supplied ← ready index attempts
    let sorts := fun tag => ((attempts tag).get (supplied.atIndex tag)).down.val
    let accepted ← check rest (.extend prior _ sorts cubes) (retained.merge index)
    return ⟨⟨.smallProduct _ sorts cubes accepted.compiled.telescope, .smallProduct accepted.compiled.reader,
      .product (fun tag => ((attempts tag).get (supplied.atIndex tag)).down.property) accepted.compiled.reads⟩,
      accepted.positions⟩
  | _, .external (names := names) index child, prior, retained => do
    let attempts := fun tag => check (child tag) prior retained
    let supplied ← ready index attempts
    let actual := fun tag => (attempts tag).get (supplied.atIndex tag)
    return ⟨⟨.external _ (fun tag => (actual tag).compiled.telescope), .external names (fun tag => (actual tag).compiled.reader),
      .external (fun tag => (actual tag).compiled.reads)⟩, fun label => (actual label.1).positions label.2⟩
termination_by structural _ support _ _ => support

theorem check_of_reads {raw : Written.{m}} {prior : Arity J} {decoded : Telescope J prior}
    {reader : HeadResolution.Reader decoded} (reads : DeclarationCompiler.Reads sortNames raw decoded reader) :
    (support : FiniteBinders raw) → (retained : Layout prior.scope.Variable) →
    ∃ accepted, check sortNames support prior retained = some accepted ∧ accepted.compiled.telescope = decoded := by
  induction reads with
  | @result prior token cube sort named =>
    intro support retained
    cases support
    rw [check, readSort_found sortNames token sort named]
    exact ⟨_, rfl, rfl⟩
  | @small prior token cube sort raw next _ named _ previous =>
    intro support retained
    cases support with
    | small rest =>
      obtain ⟨sub, found, retainedEq⟩ := previous rest (retained.merge Layout.unit)
      rw [check, readSort_found sortNames token sort named]
      change ∃ accepted, (check sortNames rest (prior.small sort cube) (retained.merge Layout.unit)).bind _ = some accepted ∧ _
      rw [found]
      exact ⟨_, rfl, congrArg (Telescope.small sort cube) retainedEq⟩
  | @product prior I tokens cubes sorts raw next _ named _ previous =>
    intro support retained
    cases support with
    | product layout rest =>
      let attempts := fun tag => readSort sortNames (tokens tag)
      have yes tag : attempts tag = some ⟨⟨sorts tag, named tag⟩⟩ :=
        readSort_found sortNames (tokens tag) (sorts tag) (named tag)
      let defined := fun tag => Option.isSome_of_eq_some (yes tag)
      let actual := fun tag => ((attempts tag).get (defined tag)).down.val
      have agrees : actual = sorts := funext fun tag =>
        congrArg (fun selected => selected.down.val) (Option.get_of_eq_some (defined tag) (yes tag))
      have output (given : I → J.Obj) (agrees : given = sorts) :
          ∃ accepted, check sortNames rest (.extend prior I given cubes) (retained.merge layout) = some accepted ∧
            Telescope.smallProduct I given cubes accepted.compiled.telescope = Telescope.smallProduct I sorts cubes next := by
        subst given
        obtain ⟨sub, found, equal⟩ := previous rest (retained.merge layout)
        exact ⟨sub, found, congrArg (Telescope.smallProduct I sorts cubes) equal⟩
      rw [check, ready_found layout attempts defined]
      obtain ⟨accepted, found, matching⟩ := output actual agrees
      change ∃ result, (check sortNames rest (.extend prior I actual cubes) (retained.merge layout)).bind _ = some result ∧ _
      rw [found]
      exact ⟨_, rfl, matching⟩
  | @external prior I names raw next _ _ previous =>
    intro support retained
    cases support with
    | external layout child =>
      let attempts := fun tag => check sortNames (child tag) prior retained
      let defined (tag : I) : (attempts tag).isSome := by
        obtain ⟨accepted, read, _⟩ := previous tag (child tag) retained
        exact Option.isSome_of_eq_some read
      have branches (tag : I) : ((attempts tag).get (defined tag)).compiled.telescope = next tag := by
        obtain ⟨accepted, read, equal⟩ := previous tag (child tag) retained
        exact (congrArg (fun cooked => cooked.compiled.telescope) (Option.get_of_eq_some (defined tag) read)).trans equal
      rw [check, ready_found layout attempts defined]
      exact ⟨_, rfl, congrArg (Telescope.external I) (funext branches)⟩

theorem check_iff {raw : Written.{m}} (support : FiniteBinders raw) (prior : Arity J)
    (retained : Layout prior.scope.Variable) :
    (∃ accepted, check sortNames support prior retained = some accepted) ↔
      ∃ decoded : Telescope J prior, ∃ reader, DeclarationCompiler.Reads sortNames raw decoded reader := by
  constructor
  · rintro ⟨accepted, _⟩
    exact ⟨accepted.compiled.telescope, accepted.compiled.reader, accepted.compiled.reads⟩
  · rintro ⟨_, _, reads⟩
    obtain ⟨accepted, found, _⟩ := check_of_reads sortNames reads support retained
    exact ⟨accepted, found⟩

section Module

variable (written : DeclarationCompiler.Table.{m}) (support : ∀ root, FiniteBinders (written.declare root))

structure Module where
  distinct : written.Distinct
  members : ∀ root, Checked sortNames .empty (written.declare root)

namespace Module

variable {sortNames written} (compiled : Module sortNames written)

def headTable : DeclarationCompiler.Table.Accepted sortNames written :=
  ⟨compiled.distinct, fun root => (compiled.members root).compiled⟩

abbrev signature := compiled.headTable.signature
abbrev registry := compiled.headTable.registry

def positions (op : compiled.signature.lower.Operation) : Layout (InfinitaryOperands.Slot op) :=
  let source := compiled.signature.decode op
  let aligns := (compiled.signature.head_lower source).symm.trans
    (congrArg compiled.signature.lower.head (compiled.signature.encode_decode op))
  cast (congrArg (fun head => Layout head.inputs.scope.Variable) aligns)
    ((compiled.members source.1.down).positions source.2)

end Module

def checkModule : Option (Module sortNames written) :=
  letI := written.distinctDecision
  if distinct : written.Distinct then
    (Finite.tables written.count (fun root => check sortNames (support root) .empty Layout.empty)).map
      (fun members => ⟨distinct, members⟩)
  else none

theorem checkModule_iff :
    (∃ compiled, checkModule sortNames written support = some compiled) ↔
      written.Distinct ∧ ∀ root, ∃ decoded : Telescope J .empty,
        ∃ reader, DeclarationCompiler.Reads sortNames (written.declare root) decoded reader := by
  constructor
  · rintro ⟨compiled, _⟩
    exact ⟨compiled.distinct, fun root => ⟨(compiled.members root).compiled.telescope,
      (compiled.members root).compiled.reader, (compiled.members root).compiled.reads⟩⟩
  · rintro ⟨distinct, declared⟩
    let attempt := fun root => check sortNames (support root) .empty Layout.empty
    have defined root : (attempt root).isSome := by
      obtain ⟨accepted, found⟩ := (check_iff sortNames (support root) .empty Layout.empty).mpr (declared root)
      exact Option.isSome_of_eq_some found
    let members := fun root => (attempt root).get (defined root)
    have found : Finite.tables written.count attempt = some members :=
      (Finite.tables_eq_some _ _ _).mpr (fun root => (Option.some_get (defined root)).symm)
    unfold checkModule
    rw [dite_eq_left distinct, found]
    exact ⟨⟨distinct, members⟩, rfl⟩

end Module

end FiniteDeclarations
end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors
