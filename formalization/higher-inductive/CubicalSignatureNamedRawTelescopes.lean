import CubicalSignatureNamedRawTerms

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.DeclarativeRaw.Named

open Signature
open BoundSides (CubeSub)

universe m

namespace Assembly

variable (solver : DeclarativeRaw.Assembly.{m})

/-- A pointwise supplier retains exactly the values returned at every
    index, even when there is no finite enumeration of the index type. -/
def collect {I : Type m} {A : I → Type (m+1)} (attempt : ∀ i, Option (A i)) : Option (∀ i, A i) :=
  match solver.supply attempt with
  | none => none
  | some found => some (fun i => (attempt i).get (found.atIndex i))

theorem collect_exact {I : Type m} {A : I → Type (m+1)} {attempt : ∀ i, Option (A i)}
    {table : ∀ i, A i} (accepts : collect solver attempt = some table) :
    ∀ i, attempt i = some (table i) := by
  unfold collect at accepts
  cases supplied : solver.supply attempt with
  | none =>
    rw [supplied] at accepts
    cases accepts
  | some witness =>
    rw [supplied] at accepts
    cases Option.some.inj accepts
    intro i
    exact (Option.some_get (witness.atIndex i)).symm

theorem collect_of_exact (complete : solver.Complete) {I : Type m} {A : I → Type (m+1)}
    {attempt : ∀ i, Option (A i)} (table : ∀ i, A i)
    (each : ∀ i, attempt i = some (table i)) : collect solver attempt = some table := by
  have ready : Nonempty (DeclarationCompiler.Defined attempt) :=
    ⟨⟨fun i => Option.isSome_of_eq_some (each i)⟩⟩
  obtain ⟨found, supplied⟩ := complete attempt ready
  unfold collect
  rw [supplied]
  exact congrArg some (funext fun i => Option.get_of_eq_some (found.atIndex i) (each i))

end Assembly

variable {J : SortCategory.{m,m}} {sig : Signature J} {Var Head : Type m}
  {heads : Names Head sig.Operation}

/-- The raw expected index of a dependent input, in the earlier
    declared argument shape. -/
structure IndexDecl (Var : Type m) (heads : Names Head sig.Operation)
    (earlier : Arity J) (sort : J.Obj) (cube : Nat) where
  parent : J.Obj
  dimension : Nat
  arrow : J.Hom sort parent
  face : CubeSub cube dimension
  expected : Raw Var heads

namespace IndexDecl

variable {earlier : Arity J} {sort : J.Obj} {cube : Nat}
  (index : IndexDecl Var heads earlier sort cube)

def lower (code : Code sig earlier.scope index.parent index.dimension) : IndexAt sig earlier.scope sort cube :=
  ⟨index.parent, index.dimension, index.arrow, index.face, code⟩

end IndexDecl

/-- A named telescope carries each earlier lexical lookup where that
    prefix is used. Two occurrences of the same arity may bind different
    source spellings. -/
inductive Telescope (Var : Type m) (heads : Names Head sig.Operation) : Arity J → Type (m+1) where
  | empty : Telescope Var heads .empty
  | extend {earlier : Arity J} {I : Type m} {sort : I → J.Obj} {cube : I → Nat}
      (previous : Telescope Var heads earlier)
      (variables : Names Var earlier.scope.Variable)
      (fields : ∀ slot, Option (IndexDecl Var heads earlier (sort slot) (cube slot))) :
      Telescope Var heads (.extend earlier I sort cube)

namespace Telescope

variable {earlier : Arity J} {sort : J.Obj} {cube : Nat}
  (variables : Names Var earlier.scope.Variable)

inductive FieldRead : Option (IndexDecl Var heads earlier sort cube) →
    Option (IndexAt sig earlier.scope sort cube) → Prop where
  | absent : FieldRead none none
  | present (raw : IndexDecl Var heads earlier sort cube)
      {code : Code sig earlier.scope raw.parent raw.dimension} :
      Named.Reads variables raw.expected code → FieldRead (some raw) (some (raw.lower code))

structure FieldChecked (raw : Option (IndexDecl Var heads earlier sort cube)) where
  decoded : Option (IndexAt sig earlier.scope sort cube)
  reads : FieldRead variables raw decoded

variable (sortEq : DecidableEq J.Obj) (solver : DeclarativeRaw.Assembly.{m})

def readField : (raw : Option (IndexDecl Var heads earlier sort cube)) → Option (FieldChecked variables raw)
  | none => some ⟨none, .absent⟩
  | some raw =>
    (Named.check variables sortEq solver raw.expected raw.parent raw.dimension).map fun checked =>
      ⟨some (raw.lower checked.code), .present raw checked.read⟩

theorem readField_of_reads (complete : solver.Complete)
    {raw : Option (IndexDecl Var heads earlier sort cube)} {decoded : Option (IndexAt sig earlier.scope sort cube)}
    (read : FieldRead variables raw decoded) :
    ∃ checked, readField variables sortEq solver raw = some checked ∧ checked.decoded = decoded := by
  cases read with
  | absent => exact ⟨_, rfl, rfl⟩
  | present raw source =>
    obtain ⟨checked, found, same⟩ := Named.check_of_reads variables sortEq solver complete source
    rw [readField, found]
    exact ⟨_, rfl, congrArg (fun code => some (raw.lower code)) same⟩

variable {variables}

inductive Reads : ∀ {arity}, Telescope Var heads arity → Context sig arity → Prop where
  | empty : Reads .empty .empty
  | extend {prior : Arity J} {I : Type m} {sort : I → J.Obj} {cube : I → Nat}
      {raw : Telescope Var heads prior} {previous : Context sig prior} {variables : Names Var prior.scope.Variable}
      {fields : ∀ slot, Option (IndexDecl Var heads prior (sort slot) (cube slot))}
      {indices : ∀ slot, Option (IndexAt sig prior.scope (sort slot) (cube slot))} :
      Reads raw previous → (∀ slot, FieldRead variables (fields slot) (indices slot)) →
      Reads (.extend raw variables fields) (.extend previous indices)

structure Checked {arity} (raw : Telescope Var heads arity) where
  context : Context sig arity
  reads : Reads raw context

/-- First read the earlier prefix. At the extension, elaborate the
    index at every present field and retain the absent fields as well. -/
def check : ∀ {arity} (raw : Telescope Var heads arity), Option (Checked raw)
  | _, .empty => some ⟨.empty, .empty⟩
  | _, .extend raw variables fields => do
    let previous ← check raw
    let checked ← Assembly.collect solver (fun slot => readField variables sortEq solver (fields slot))
    pure ⟨.extend previous.context (fun slot => (checked slot).decoded),
      .extend previous.reads (fun slot => (checked slot).reads)⟩

theorem check_of_reads (complete : solver.Complete) {arity} {raw : Telescope Var heads arity} {context : Context sig arity}
    (read : Reads raw context) :
    ∃ checked, check sortEq solver raw = some checked ∧ checked.context = context := by
  induction read with
  | empty => exact ⟨_, rfl, rfl⟩
  | @extend prior I sort cube raw previous variables fields indices preceding each ih =>
    obtain ⟨base, accepted, same⟩ := ih
    have entries (slot : I) := readField_of_reads variables sortEq solver complete (each slot)
    let table := fun slot => Classical.choose (entries slot)
    have gathered := Assembly.collect_of_exact solver complete table
      (fun slot => (Classical.choose_spec (entries slot)).1)
    rw [check, accepted, gathered]
    refine ⟨_, rfl, ?_⟩
    exact (congrArg (fun ctx => Context.extend ctx (fun slot => (table slot).decoded)) same).trans
      (congrArg (Context.extend previous) (funext fun slot => (Classical.choose_spec (entries slot)).2))

theorem check_iff (complete : solver.Complete) {arity} (raw : Telescope Var heads arity) :
    (∃ found, check sortEq solver raw = some found) ↔ ∃ context, Reads raw context := by
  constructor
  · rintro ⟨found, _⟩
    exact ⟨found.context, found.reads⟩
  · rintro ⟨context, read⟩
    obtain ⟨found, accepts, _⟩ := check_of_reads sortEq solver complete read
    exact ⟨found, accepts⟩

theorem check_replay (complete : solver.Complete) {arity} {raw : Telescope Var heads arity}
    (checked : Checked raw) : check sortEq solver raw = some checked := by
  obtain ⟨same, accepted, equal⟩ := check_of_reads sortEq solver complete checked.reads
  cases checked
  cases same
  cases equal
  exact accepted


theorem check_rejects_previous {prior : Arity J} {I : Type m} {sort : I → J.Obj} {cube : I → Nat}
    (earlier : Telescope Var heads prior) (names : Names Var prior.scope.Variable)
    (fields : ∀ slot, Option (IndexDecl Var heads prior (sort slot) (cube slot)))
    (bad : check sortEq solver earlier = none) :
    check sortEq solver (.extend earlier names fields) = none := by
  rw [check, bad]
  rfl

/-- A missing required name or a mismatched index cannot be hidden by
    choosing a different table witness. -/
theorem check_rejects_field {prior : Arity J} {I : Type m} {sort : I → J.Obj} {cube : I → Nat}
    (earlier : Telescope Var heads prior) (names : Names Var prior.scope.Variable)
    (fields : ∀ slot, Option (IndexDecl Var heads prior (sort slot) (cube slot)))
    (slot : I) (bad : readField names sortEq solver (fields slot) = none) :
    check sortEq solver (.extend earlier names fields) = none := by
  rw [check]
  cases check sortEq solver earlier with
  | none => rfl
  | some read =>
    cases picked : Assembly.collect solver (fun i => readField names sortEq solver (fields i)) with
    | none => rfl
    | some table =>
      have found := Assembly.collect_exact solver picked slot
      rw [bad] at found
      cases found

end Telescope

theorem Checked.check_replay {scope : DemandScope.{m,m,m} J} {variables : Names Var scope.Variable}
    {raw : Raw Var heads} {i d} (one : Checked variables raw i d)
    (sortEq : DecidableEq J.Obj) (solver : DeclarativeRaw.Assembly.{m}) (complete : solver.Complete) :
    check variables sortEq solver raw i d = some one := by
  obtain ⟨two, found, same⟩ := check_of_reads variables sortEq solver complete one.read
  cases one
  cases two
  cases same
  exact found

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.DeclarativeRaw.Named
