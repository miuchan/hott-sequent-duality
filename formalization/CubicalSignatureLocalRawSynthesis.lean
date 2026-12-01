import CubicalSignatureLocalGuardResolution
import CubicalSignatureDeclarativeRawModels
import CubicalSignatureDeclarationCompiler

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.DeclarativeRaw

open Signature
open GuardTransitivity.Local (PrefixSupport)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {sig : Signature J} {arity : Arity J}

/-- The only aggregation assumption concerns actual pointwise checks.
    An infinite family requires a supplier for its table of successful
    checks rather than an enumeration of its underlying type. -/
abbrev Assembly := DeclarationCompiler.Solver

namespace Assembly

variable (solver : Assembly.{m})

private def raised {I : Type m} {P : I → Prop} (attempt : ∀ index, Option (PLift (P index))) :
    ∀ index, Option (ULift.{m+1,0} (PLift (P index))) :=
  fun index => (attempt index).map ULift.up

def gather {I : Type m} {P : I → Prop} (attempt : ∀ index, Option (PLift (P index))) :
    Option (PLift (∀ index, P index)) :=
  match solver.supply (raised attempt) with
  | none => none
  | some found => some ⟨fun index => (((raised attempt index).get (found.atIndex index)).down).down⟩

theorem gather_iff (complete : solver.Complete) {I : Type m} {P : I → Prop}
    (attempt : ∀ index, Option (PLift (P index))) :
    (gather solver attempt).isSome ↔ ∀ index, (attempt index).isSome := by
  unfold gather
  cases supplied : solver.supply (raised attempt) with
  | none =>
    constructor
    · intro impossible
      cases impossible
    · intro all
      have successful : Nonempty (DeclarationCompiler.Defined (raised attempt)) :=
        ⟨⟨fun index => by simpa [raised] using all index⟩⟩
      obtain ⟨_, found⟩ := complete (raised attempt) successful
      rw [supplied] at found
      cases found
  | some found =>
    exact ⟨fun _ index => by simpa [raised] using found.atIndex index, fun _ => rfl⟩

/-- An existence-only supplier, useful for semantic completeness of
    arbitrary tables. Executable clients can supply their own checks. -/
noncomputable def classical : Assembly.{m} where
  supply attempt := by
    open Classical in
    exact if read : ∀ index, (attempt index).isSome then some ⟨read⟩ else none

theorem classical_complete : classical.{m}.Complete := by
  intro index element attempt given
  obtain ⟨given⟩ := given
  open Classical in
  change ∃ proof, (if read : ∀ i, (attempt i).isSome then some (⟨read⟩ : DeclarationCompiler.Defined attempt) else none) = some proof
  rw [dite_eq_left given.atIndex]
  exact ⟨_, rfl⟩

def pair {P Q : Prop} (first : Option (PLift P)) (next : Option (PLift Q)) :
    Option (PLift (P ∧ Q)) := do
  let a ← first
  let b ← next
  pure ⟨a.down, b.down⟩

theorem pair_iff {P Q : Prop} (first : Option (PLift P)) (next : Option (PLift Q)) :
    (pair first next).isSome ↔ first.isSome ∧ next.isSome := by
  cases first <;> cases next <;> simp [pair]

end Assembly

namespace PrefixSupport

variable {earlier : Context sig arity} (support : PrefixSupport C earlier)

def checkTest (test : DemandTest (sig.profile C) arity.scope) : Option (PLift (support.CertifiedQuery test)) :=
  match support.decides test with
  | .isTrue proof => some ⟨proof⟩
  | .isFalse _ => none

theorem checkTest_iff (test : DemandTest (sig.profile C) arity.scope) :
    (checkTest support test).isSome ↔ support.CertifiedQuery test := by
  unfold checkTest
  cases support.decides test with
  | isFalse failed =>
    constructor
    · intro impossible
      cases impossible
    · intro found
      exact (failed found).elim
  | isTrue checked => exact ⟨fun _ => checked, fun _ => rfl⟩

end PrefixSupport

namespace LocalCode

variable (domains : Domains sig) {earlier : Context sig arity} (support : PrefixSupport C earlier)

/-- The independent success criterion visits precisely the recursively
    written applications and their actual instantiated domain guards. -/
def Conditions : ∀ {i d}, Code sig arity.scope i d → Prop
  | _, _, .var _ => True
  | _, _, .restrict _ term => Conditions term
  | _, _, .project _ term => Conditions term
  | _, _, .apply op operands =>
    (∀ slot, Conditions (operands slot)) ∧
      ∀ guard, support.CertifiedQuery (((domains.context op).test C guard).substitutePositive
        (fun slot => (operands slot).lower C))

theorem licensed_iff {i d} (code : Code sig arity.scope i d) :
    code.Licensed domains C support.CertifiedQuery ↔ Conditions domains support code := by
  constructor
  · intro license
    induction license with
    | var _ => trivial
    | restrict _ _ child => exact child
    | project _ _ child => exact child
    | apply _ _ _ tests args => exact ⟨args, tests⟩
  · induction code with
    | var name => exact fun _ => .var name
    | restrict sub _ ih => exact fun one => .restrict sub (ih one)
    | project arrow _ ih => exact fun one => .project arrow (ih one)
    | apply op operands ih =>
      rintro ⟨each, certified⟩
      exact .apply op operands (fun slot => ih slot (each slot)) certified

variable (solver : Assembly.{m})

def run : ∀ {i d} (code : Code sig arity.scope i d), Option (PLift (Conditions domains support code))
  | _, _, .var _ => some ⟨True.intro⟩
  | _, _, .restrict _ child => run child
  | _, _, .project _ child => run child
  | _, _, .apply op operands =>
    Assembly.pair (Assembly.gather solver (fun slot => run (operands slot)))
      (Assembly.gather solver (fun guard => PrefixSupport.checkTest support
        (((domains.context op).test C guard).substitutePositive (fun slot => (operands slot).lower C))))

theorem run_iff (complete : solver.Complete) {i d} (code : Code sig arity.scope i d) :
    (run domains support solver code).isSome ↔ Conditions domains support code := by
  induction code with
  | var _ => exact ⟨fun _ => True.intro, fun _ => rfl⟩
  | restrict _ _ previous => exact previous
  | project _ _ previous => exact previous
  | apply op operands previous =>
    let args := Assembly.gather solver (fun slot => run domains support solver (operands slot))
    let guards := Assembly.gather solver (fun guard =>
      PrefixSupport.checkTest support (((domains.context op).test C guard).substitutePositive
        (fun slot => (operands slot).lower C)))
    have gatherArgs : args.isSome ↔ ∀ slot, Conditions domains support (operands slot) :=
      (Assembly.gather_iff solver complete _).trans ⟨fun each slot => (previous slot).mp (each slot),
        fun each slot => (previous slot).mpr (each slot)⟩
    have gatherGuards : guards.isSome ↔
        ∀ guard, support.CertifiedQuery (((domains.context op).test C guard).substitutePositive
          (fun slot => (operands slot).lower C)) :=
      (Assembly.gather_iff solver complete _).trans ⟨fun each guard => (PrefixSupport.checkTest_iff support _).mp (each guard),
        fun each guard => (PrefixSupport.checkTest_iff support _).mpr (each guard)⟩
    rw [run]
    exact (Assembly.pair_iff args guards).trans (and_congr gatherArgs gatherGuards)

/-- A positive structural check supplies unrestricted typed entailment
    proofs for all guards it actually consumes. -/
theorem checked_licensed {i d} {code : Code sig arity.scope i d}
    (success : Conditions domains support code) :
    code.Licensed domains C (DemandTest.Entails (domains.templates C) (PrefixAssumptions C earlier)) := by
  induction code with
  | var name => exact .var name
  | restrict sub _ child => exact .restrict sub (child success)
  | project arrow _ child => exact .project arrow (child success)
  | apply op operands children =>
    exact .apply op operands (fun slot => children slot (success.1 slot))
      (fun guard => support.entails domains (success.2 guard))

end LocalCode

/-- Each telescope extension chooses support in its earlier context.
    That support can be smaller than the entire decoded telescope. -/
inductive PrefixPlan (C : DiagramChain.{m,m,m,m} S J) :
    ∀ {arity : Arity J}, Context sig arity → Type (m+1) where
  | empty : PrefixPlan C .empty
  | extend {prior : Arity J} {I : Type m} {sort : I → J.Obj} {cube : I → Nat}
      {earlier : Context sig prior} {fields : ∀ index, Option (IndexAt sig prior.scope (sort index) (cube index))} :
      PrefixPlan C earlier → PrefixSupport C earlier → PrefixPlan C (.extend earlier fields)

namespace PrefixPlan

variable (domains : Domains sig) (solver : Assembly.{m})

def Conditions : ∀ {arity : Arity J} {context : Context sig arity}, PrefixPlan C context → Prop
  | _, _, .empty => True
  | _, _, .extend (fields := fields) previous support => Conditions previous ∧
      ∀ index : {index // (fields index).isSome},
        LocalCode.Conditions domains support ((fields index.val).get index.property).expected

def run : ∀ {arity : Arity J} {context : Context sig arity} (plan : PrefixPlan C context),
    Option (PLift (Conditions domains plan))
  | _, _, .empty => some ⟨True.intro⟩
  | _, _, .extend (fields := fields) previous support =>
    Assembly.pair (run previous)
      (Assembly.gather solver (fun index : {index // (fields index).isSome} =>
        LocalCode.run domains support solver ((fields index.val).get index.property).expected))

theorem run_iff (complete : solver.Complete) {context : Context sig arity} (plan : PrefixPlan C context) :
    (run domains solver plan).isSome ↔ Conditions domains plan := by
  induction plan with
  | empty => exact ⟨fun _ => True.intro, fun _ => rfl⟩
  | @extend prior I sort cube earlier fields previous support ih =>
    let prior := run domains solver previous
    let allFields := Assembly.gather solver (fun index : {index // (fields index).isSome} =>
      LocalCode.run domains support solver ((fields index.val).get index.property).expected)
    have projected : allFields.isSome ↔ ∀ index : {index // (fields index).isSome},
        LocalCode.Conditions domains support ((fields index.val).get index.property).expected :=
      (Assembly.gather_iff solver complete _).trans ⟨fun each index =>
        (LocalCode.run_iff domains support solver complete _).mp (each index),
        fun each index => (LocalCode.run_iff domains support solver complete _).mpr (each index)⟩
    rw [run]
    exact (Assembly.pair_iff prior allFields).trans (and_congr ih projected)

theorem checked_prefix {context : Context sig arity} {plan : PrefixPlan C context}
    (success : Conditions domains plan) : PrefixTyped C domains context := by
  induction plan with
  | empty => exact True.intro
  | extend previous support ih =>
    exact ⟨ih success.1, fun index => LocalCode.checked_licensed domains support (success.2 index)⟩

end PrefixPlan

namespace Source

variable (source : Source sig)

abbrev IndexAddress := (i : J.Obj) × (d : Nat) × source.IndexLaw i d

/-- The scope pass is independent of guard licensing, which uses the
    decoded domains of all declarations. -/
structure Scoped where
  domains : Domains sig
  arguments : ∀ op, Telescope.Reads (source.arguments op) (domains.context op)
  index : ∀ a : source.IndexAddress, Code sig (sig.head (source.index a.2.2).op).inputs.scope a.1 a.2.1
  indexRead : ∀ a, Expr.Reads (source.index a.2.2).rhs (index a)
  endpoint : ∀ cell : source.Cell, Bool →
    Code sig (sig.head (source.cell cell)).inputs.scope (sig.head (source.cell cell)).sort (source.dimension cell)
  endpointRead : ∀ cell side, Expr.Reads (source.endpoint cell side) (endpoint cell side)

structure Plan (C : DiagramChain.{m,m,m,m} S J) where
  shape : source.Scoped
  earlier : ∀ op, PrefixPlan C (shape.domains.context op)
  completeScope : ∀ op, PrefixSupport C (shape.domains.context op)

namespace Plan

variable {source} (plan : source.Plan C) (solver : Assembly.{m})

def Conditions : Prop :=
  (∀ op, PrefixPlan.Conditions plan.shape.domains (plan.earlier op)) ∧
  (∀ a : source.IndexAddress, LocalCode.Conditions plan.shape.domains
    (plan.completeScope (source.index a.2.2).op) (plan.shape.index a)) ∧
  (∀ cell, (sig.head (source.cell cell)).cube = source.dimension cell + 1) ∧
  (∀ a : source.Cell × Bool, LocalCode.Conditions plan.shape.domains
    (plan.completeScope (source.cell a.1)) (plan.shape.endpoint a.1 a.2))

private def dimensions (cell : source.Cell) :
    Option (PLift ((sig.head (source.cell cell)).cube = source.dimension cell + 1)) :=
  if dimensions : (sig.head (source.cell cell)).cube = source.dimension cell + 1 then some ⟨dimensions⟩ else none

private theorem dimensions_iff (cell : source.Cell) :
    (dimensions (source := source) cell).isSome ↔ (sig.head (source.cell cell)).cube = source.dimension cell + 1 := by
  unfold dimensions
  split <;> simp_all

def run : Option (PLift plan.Conditions) :=
  Assembly.pair (Assembly.gather solver (fun op => PrefixPlan.run plan.shape.domains solver (plan.earlier op)))
    (Assembly.pair (Assembly.gather solver (fun a =>
      LocalCode.run plan.shape.domains (plan.completeScope (source.index a.2.2).op) solver (plan.shape.index a)))
      (Assembly.pair (Assembly.gather solver dimensions) (Assembly.gather solver (fun a =>
        LocalCode.run plan.shape.domains (plan.completeScope (source.cell a.1)) solver (plan.shape.endpoint a.1 a.2)))))

private theorem all_iff {I : Type m} {P Q : I → Prop} (attempt : ∀ i, Option (PLift (P i)))
    (complete : solver.Complete) (localExact : ∀ i, (attempt i).isSome ↔ Q i) :
    (Assembly.gather solver attempt).isSome ↔ ∀ i, Q i :=
  (Assembly.gather_iff solver complete attempt).trans
    ⟨fun all i => (localExact i).mp (all i), fun all i => (localExact i).mpr (all i)⟩

theorem run_iff (complete : solver.Complete) : (plan.run solver).isSome ↔ plan.Conditions := by
  simp only [run, Conditions, Assembly.pair_iff]
  exact and_congr
    (all_iff solver _ complete (fun op => PrefixPlan.run_iff plan.shape.domains solver complete (plan.earlier op)))
    (and_congr
      (all_iff solver _ complete (fun _ => LocalCode.run_iff _ _ solver complete _))
      (and_congr
        (all_iff solver _ complete dimensions_iff)
        (all_iff solver _ complete (fun _ => LocalCode.run_iff _ _ solver complete _))))

def certify (checked : plan.Conditions) : source.Certificate C where
  domains := plan.shape.domains
  reads := plan.shape.arguments
  prefixes op := PrefixPlan.checked_prefix _ (checked.1 op)
  index {i d} name :=
    let a : source.IndexAddress := ⟨i, d, name⟩
    ⟨plan.shape.index a, plan.shape.indexRead a, LocalCode.checked_licensed _ (plan.completeScope (source.index name).op) (checked.2.1 a)⟩
  dimension := checked.2.2.1
  face cell side := ⟨plan.shape.endpoint cell side, plan.shape.endpointRead cell side,
    LocalCode.checked_licensed _ (plan.completeScope (source.cell cell)) (checked.2.2.2 (cell, side))⟩

/-- The automatic guard pass produces the original declarative
    certificate consumed by strict seed initiality and displayed laws. -/
def check : Option (source.Certificate C) :=
  match plan.run solver with
  | none => none
  | some read => some (plan.certify read.down)

theorem check_iff (complete : solver.Complete) : (plan.check solver).isSome ↔ plan.Conditions := by
  have same : (plan.check solver).isSome = (plan.run solver).isSome := by
    unfold check
    cases plan.run solver <;> rfl
  rw [same]
  exact plan.run_iff solver complete

end Plan

end Source

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.DeclarativeRaw
