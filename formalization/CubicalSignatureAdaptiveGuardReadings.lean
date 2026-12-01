import CubicalSignatureIndexedLegacyPrefixAvailability

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.AdaptiveGuards

open Signature LedgerIteration ConstructorCharts DeclarativeRaw
open DemandComparison (Packed pack)
open GuardTransitivity.Local (PrefixSupport)
open DeclarativeRaw.Named (Names)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {R : SupportBoundRowChain.{m,m,m,m,m,m,m} C} {scope : DemandScope.{m,m,m} J}

set_option hygiene false in
local notation "Test" => DemandTest R scope

variable (provided : Test → Prop)

/-- The same nonempty equality-path calculus over arbitrary written
    premises. Definedness still requires a written premise. -/
def Edge (one next : Packed R scope) : Prop :=
  ∃ query : Test, provided query ∧
    (GuardTransitivity.ends query = some (one, next) ∨ GuardTransitivity.ends query = some (next, one))

def Known : Test → Prop
  | .defined body => provided (.defined body)
  | .equal lhs rhs => FiniteGuardPaths.Path (Edge provided) (pack lhs) (pack rhs)

structure Witness (query : Test) where
  basis : List Test
  written : ∀ test, test ∈ basis → provided test
  path : GuardTransitivity.Known basis query

private theorem lift_list_path {basis : List Test} (written : ∀ test, test ∈ basis → provided test)
    {one next : Packed R scope} (path : FiniteGuardPaths.Path (GuardTransitivity.Edge basis) one next) :
    FiniteGuardPaths.Path (Edge provided) one next := by
  induction path with
  | edge edge =>
    rcases edge with forward | backward
    · obtain ⟨test, found, selected⟩ := List.mem_filterMap.mp forward
      exact .edge ⟨test, written test found, Or.inl selected⟩
    · obtain ⟨test, found, selected⟩ := List.mem_filterMap.mp backward
      exact .edge ⟨test, written test found, Or.inr selected⟩
  | trans _ _ first next => exact .trans first next

private theorem extend_list_path {before after : List Test}
    (covers : ∀ q, q ∈ before → q ∈ after) {one next : Packed R scope}
    (path : FiniteGuardPaths.Path (GuardTransitivity.Edge before) one next) :
    FiniteGuardPaths.Path (GuardTransitivity.Edge after) one next := by
  induction path with
  | edge edge =>
    rcases edge with forward | backward
    · obtain ⟨test, found, selected⟩ := List.mem_filterMap.mp forward
      exact .edge (Or.inl (List.mem_filterMap.mpr ⟨test, covers test found, selected⟩))
    · obtain ⟨test, found, selected⟩ := List.mem_filterMap.mp backward
      exact .edge (Or.inr (List.mem_filterMap.mpr ⟨test, covers test found, selected⟩))
  | trans _ _ first next => exact .trans first next

private theorem finite_path {one next : Packed R scope} (read : FiniteGuardPaths.Path (Edge provided) one next) :
    ∃ basis : List Test, (∀ test, test ∈ basis → provided test) ∧
      FiniteGuardPaths.Path (GuardTransitivity.Edge basis) one next := by
  induction read with
  | edge step =>
    obtain ⟨test, written, chosen⟩ := step
    refine ⟨[test], ?_, ?_⟩
    · intro current member
      cases List.mem_singleton.mp member
      exact written
    · apply FiniteGuardPaths.Path.edge
      rcases chosen with forward | backward
      · exact Or.inl (List.mem_filterMap.mpr ⟨test, by simp, forward⟩)
      · exact Or.inr (List.mem_filterMap.mpr ⟨test, by simp, backward⟩)
  | trans _ _ first next =>
    obtain ⟨a, aWritten, aPath⟩ := first
    obtain ⟨b, bWritten, bPath⟩ := next
    refine ⟨a ++ b, ?_, .trans (extend_list_path (fun _ => List.mem_append_left _) aPath)
      (extend_list_path (fun _ => List.mem_append_right _) bPath)⟩
    intro test belongs
    exact (List.mem_append.mp belongs).elim (aWritten test) (bWritten test)

/-- A query always has its own finite proof basis, even if the context
    from which its premises are drawn has infinitely many guards. -/
theorem witness_iff (query : Test) : Nonempty (Witness provided query) ↔ Known provided query := by
  constructor
  · rintro ⟨found⟩
    have known := found.path
    cases query with
    | defined term => exact found.written _ known
    | equal lhs rhs => exact lift_list_path provided found.written known
  · intro read
    cases query with
    | defined term =>
      exact ⟨⟨[.defined term], fun test belongs => List.mem_singleton.mp belongs |>.symm ▸ read, by simp [GuardTransitivity.Known]⟩⟩
    | equal lhs rhs =>
      obtain ⟨basis, written, path⟩ := finite_path provided read
      exact ⟨⟨basis, written, path⟩⟩

theorem known_entails (templates : ReverseTemplates.{m,m,m,m,m,m,m,m} R)
    {query : Test} (proved : Known provided query) : DemandTest.Entails templates provided query := by
  obtain ⟨finite⟩ := (witness_iff provided query).mpr proved
  exact GuardTransitivity.entails_of finite.basis finite.written finite.path

/-- A noncomputable witness extractor for ordinary finite path proofs.
    It chooses a finite basis separately for each requested query. -/
noncomputable def read (query : Test) : Option (Witness provided query) := by
  classical
  exact if yes : Known provided query then some (Classical.choice ((witness_iff provided query).mpr yes)) else none

theorem read_iff (query : Test) : (read provided query).isSome ↔ Known provided query := by
  classical
  unfold read
  by_cases proof : Known provided query
  · rw [dite_eq_left proof]
    exact ⟨fun _ => proof, fun _ => rfl⟩
  · rw [dite_eq_right proof]
    constructor
    · intro impossible
      cases impossible
    · intro impossible
      exact (proof impossible).elim

section Reindex

variable (base : Signature J) {Label : Type m} (lookup : Label → base.Constructor)

set_option hygiene false in
local notation "Small" => OperationReindex.indexed base lookup
set_option hygiene false in
local notation "Rename" => OperationReindex.test base lookup C
set_option hygiene false in
local notation "Move" => OperationReindex.packed base lookup

variable {old : DemandTest ((Small).profile C) scope → Prop} {later : DemandTest (base.profile C) scope → Prop}
  (keeps : ∀ query, old query → later (Rename query))

include keeps in
private theorem reindex_path {one next : Packed ((Small).profile C) scope}
    (input : FiniteGuardPaths.Path (Edge old) one next) :
    FiniteGuardPaths.Path (Edge later) (Move one) (Move next) := by
  induction input with
  | edge entry =>
    obtain ⟨query, written, found⟩ := entry
    have translate := keeps query written
    cases query with
    | defined value => cases found with
      | inl impossible => cases impossible
      | inr impossible => cases impossible
    | equal lhs rhs =>
      rcases found with forward | backward
      · cases Option.some.inj forward
        exact .edge ⟨_, translate, Or.inl rfl⟩
      · cases Option.some.inj backward
        exact .edge ⟨_, translate, Or.inr rfl⟩
  | trans _ _ first next => exact .trans first next

include keeps in
/-- Transport a query's proof to the new context without supplying a
    new list of all target premises. -/
theorem known_reindex (query : DemandTest ((Small).profile C) scope) (found : Known old query) :
    Known later (Rename query) := by
  cases query with
  | defined _ => exact keeps _ found
  | equal _ _ => exact reindex_path base lookup keeps found

theorem written_reindex {arity : Arity J} (context : Context Small arity)
    (query : DemandTest ((Small).profile C) arity.scope) (proof : Known (PrefixAssumptions C context) query) :
    Known (PrefixAssumptions C (OperationReindex.context base lookup context)) (Rename query) :=
  known_reindex base lookup (fun _ => OperationReindex.assumption base lookup context) query proof

end Reindex

section Clause

variable {sig : Signature J} {arity : Arity J} (ctx : Context sig arity) (domains : Domains sig)

abbrev Writer := Known (PrefixAssumptions C ctx)

theorem licensed_map {i d} {available actual : DemandTest (sig.profile C) arity.scope → Prop}
    (translates : ∀ ask, available ask → actual ask)
    {body : Code sig arity.scope i d} (read : body.Licensed domains C available) :
    body.Licensed domains C actual := by
  induction read with
  | var name => exact .var name
  | restrict face _ child => exact .restrict face child
  | project arrow _ child => exact .project arrow child
  | apply op args _ tested children => exact .apply op args children (fun guard => translates _ (tested guard))

theorem licensed_actual {i d} (body : Code sig arity.scope i d) (yes : body.Licensed domains C (Writer ctx)) :
    body.Licensed domains C (DemandTest.Entails (domains.templates C) (PrefixAssumptions C ctx)) :=
  licensed_map domains (fun _ => known_entails _ _) yes

theorem licensed_from_finite (support : PrefixSupport C ctx) {i d}
    (body : Code sig arity.scope i d) (yes : LocalCode.Conditions domains support body) :
    body.Licensed domains C (Writer ctx) :=
  licensed_map domains
    (fun query proof => (witness_iff (PrefixAssumptions C ctx) query).mp ⟨support.basis, support.written, proof.2⟩)
    ((LocalCode.licensed_iff domains support body).mpr yes)

private noncomputable def readWritten (ask : DemandTest (sig.profile C) arity.scope) :
    Option (PLift (Writer ctx ask)) :=
  (read (PrefixAssumptions C ctx) ask).map
    (fun witness => ⟨(witness_iff (PrefixAssumptions C ctx) ask).mp ⟨witness⟩⟩)

private theorem readWritten_iff (ask : DemandTest (sig.profile C) arity.scope) :
    (readWritten ctx ask).isSome ↔ Writer ctx ask := by
  simp only [readWritten, Option.isSome_map]
  exact read_iff _ ask

/-- A structural proof-producing local checker. Each actual instantiated
    test gets its own finite written-premise witness. -/
noncomputable def checkCode (solver : Assembly.{m}) :
    ∀ {i d} (body : Code sig arity.scope i d), Option (PLift (body.Licensed domains C (Writer ctx)))
  | _, _, .var name => some ⟨.var name⟩
  | _, _, .restrict face child => (checkCode solver child).map (fun proof => ⟨.restrict face proof.down⟩)
  | _, _, .project arrow child => (checkCode solver child).map (fun proof => ⟨.project arrow proof.down⟩)
  | _, _, .apply op args =>
    (Assembly.pair (Assembly.gather solver (fun slot => checkCode solver (args slot)))
      (Assembly.gather solver (fun guard => readWritten ctx (((domains.context op).test C guard).substitutePositive
        (fun slot => (args slot).lower C))))).map
      (fun proof => ⟨.apply op args proof.down.1 proof.down.2⟩)

private def LocalConditions : ∀ {i d}, Code sig arity.scope i d → Prop
  | _, _, .var _ => True
  | _, _, .restrict _ child => LocalConditions child
  | _, _, .project _ child => LocalConditions child
  | _, _, .apply op args => (∀ slot, LocalConditions (args slot)) ∧
      ∀ guard, Writer ctx (((domains.context op).test C guard).substitutePositive (fun slot => (args slot).lower C))

private theorem checkCode_conditions (solver : Assembly.{m}) (complete : solver.Complete) {i d}
    (body : Code sig arity.scope i d) :
    (checkCode (C := C) ctx domains solver body).isSome ↔ LocalConditions (C := C) ctx domains body := by
  induction body with
  | var _ => exact ⟨fun _ => True.intro, fun _ => rfl⟩
  | restrict face child ih => rw [checkCode, Option.isSome_map]; exact ih
  | project arrow child ih => rw [checkCode, Option.isSome_map]; exact ih
  | apply op args ih =>
    rw [checkCode, Option.isSome_map, Assembly.pair_iff,
      Assembly.gather_iff solver complete, Assembly.gather_iff solver complete]
    exact and_congr (forall_congr' ih) (forall_congr' (fun _ => readWritten_iff ctx _))

theorem checkCode_iff (solver : Assembly.{m}) (complete : solver.Complete) {i d} (body : Code sig arity.scope i d) :
    (checkCode (C := C) ctx domains solver body).isSome ↔ body.Licensed domains C (Writer ctx) := by
  refine (checkCode_conditions ctx domains solver complete body).trans ?_
  constructor
  · intro conditions
    induction body with
    | var name => exact .var name
    | restrict face _ ih => exact .restrict face (ih conditions)
    | project arrow _ ih => exact .project arrow (ih conditions)
    | apply op args ih => exact .apply op args (fun slot => ih slot (conditions.1 slot)) conditions.2
  · intro proved
    induction proved with
    | var _ => exact True.intro
    | restrict _ _ child => exact child
    | project _ _ child => exact child
    | apply _ _ _ guards args => exact ⟨args, guards⟩

end Clause

section Prefix

variable {sig : Signature J} (domains : Domains sig)

/-- The actual dependent fields check against their own earlier
    written context, with no fixed guard basis per context. -/
def PrefixReads : ∀ {arity : Arity J}, Context sig arity → Prop
  | _, .empty => True
  | _, .extend earlier fields => PrefixReads earlier ∧
      ∀ slot : {slot // (fields slot).isSome},
        ((fields slot.val).get slot.property).expected.Licensed domains C (Writer earlier)

theorem prefix_typed {arity : Arity J} (ctx : Context sig arity) (read : PrefixReads (C := C) domains ctx) :
    PrefixTyped C domains ctx := by
  induction ctx with
  | empty => exact True.intro
  | extend earlier fields ih =>
    exact ⟨ih read.1, fun slot => licensed_actual earlier domains _ (read.2 slot)⟩

theorem prefixes_from_finite {arity : Arity J} {ctx : Context sig arity} (plan : PrefixPlan C ctx)
    (accepted : PrefixPlan.Conditions domains plan) : PrefixReads (C := C) domains ctx := by
  induction plan with
  | empty => exact True.intro
  | @extend prior I sort cube earlier fields original localSupport ih =>
    exact ⟨ih accepted.1, fun slot => licensed_from_finite earlier domains localSupport _ (accepted.2 slot)⟩

noncomputable def checkPrefix (solver : Assembly.{m}) :
    ∀ {arity : Arity J} (ctx : Context sig arity), Option (PLift (PrefixReads (C := C) domains ctx))
  | _, .empty => some ⟨True.intro⟩
  | _, .extend earlier fields =>
    Assembly.pair (checkPrefix solver earlier)
      (Assembly.gather solver (fun slot : {slot // (fields slot).isSome} =>
        checkCode earlier domains solver ((fields slot.val).get slot.property).expected))

theorem checkPrefix_iff (solver : Assembly.{m}) (complete : solver.Complete) {arity : Arity J}
    (ctx : Context sig arity) :
    (checkPrefix (C := C) domains solver ctx).isSome ↔ PrefixReads (C := C) domains ctx := by
  induction ctx with
  | empty => exact ⟨fun _ => True.intro, fun _ => rfl⟩
  | extend earlier fields ih =>
    let fieldsCheck := fun slot : {slot // (fields slot).isSome} =>
      checkCode (C := C) earlier domains solver ((fields slot.val).get slot.property).expected
    have fieldsExact := (Assembly.gather_iff solver complete fieldsCheck).trans
      (forall_congr' (fun slot => checkCode_iff earlier domains solver complete ((fields slot.val).get slot.property).expected))
    exact (Assembly.pair_iff (checkPrefix (C := C) domains solver earlier)
      (Assembly.gather solver fieldsCheck)).trans (and_congr ih fieldsExact)

end Prefix

namespace Scoped

variable {sig : Signature J} {source : DeclarativeRaw.Source sig} (shape : source.Scoped)

/-- All actual clauses of an already scoped source, checked with
    one finite derivation per demanded query, including both endpoints. -/
def Conditions (C : DiagramChain.{m,m,m,m} S J) : Prop :=
  (∀ op, PrefixReads (C := C) shape.domains (shape.domains.context op)) ∧
  (∀ name : source.IndexAddress, (shape.index name).Licensed shape.domains C
    (Writer (shape.domains.context (source.index name.2.2).op))) ∧
  (∀ name, (sig.head (source.cell name)).cube = source.dimension name + 1) ∧
  (∀ tag : source.Cell × Bool, (shape.endpoint tag.1 tag.2).Licensed shape.domains C
    (Writer (shape.domains.context (source.cell tag.1))))

def certify (checks : Conditions shape C) : source.Certificate C where
  domains := shape.domains
  reads := shape.arguments
  prefixes op := prefix_typed shape.domains (shape.domains.context op) (checks.1 op)
  index {i d} name :=
    let address : source.IndexAddress := ⟨i, d, name⟩
    ⟨shape.index address, shape.indexRead address,
      licensed_actual (shape.domains.context (source.index name).op) shape.domains _ (checks.2.1 address)⟩
  dimension := checks.2.2.1
  face name side := ⟨shape.endpoint name side, shape.endpointRead name side,
    licensed_actual (shape.domains.context (source.cell name)) shape.domains _ (checks.2.2.2 (name, side))⟩

theorem of_finite_plan (plan : source.Plan C) (accepted : plan.Conditions) :
    Conditions plan.shape C :=
  ⟨fun op => prefixes_from_finite plan.shape.domains (plan.earlier op) (accepted.1 op),
    fun address => licensed_from_finite (plan.shape.domains.context (source.index address.2.2).op) plan.shape.domains
      (plan.completeScope (source.index address.2.2).op) (plan.shape.index address) (accepted.2.1 address),
    accepted.2.2.1,
    fun address => licensed_from_finite (plan.shape.domains.context (source.cell address.1)) plan.shape.domains
      (plan.completeScope (source.cell address.1)) (plan.shape.endpoint address.1 address.2) (accepted.2.2.2 address)⟩

private def readDimension (name : source.Cell) :
    Option (PLift ((sig.head (source.cell name)).cube = source.dimension name + 1)) :=
  if valid : (sig.head (source.cell name)).cube = source.dimension name + 1 then some ⟨valid⟩ else none

private theorem readDimension_iff (name : source.Cell) :
    (readDimension (source := source) name).isSome ↔
      (sig.head (source.cell name)).cube = source.dimension name + 1 := by
  unfold readDimension
  split <;> simp_all

noncomputable def run (C : DiagramChain.{m,m,m,m} S J) (solver : Assembly.{m}) : Option (PLift (Conditions shape C)) :=
  Assembly.pair (Assembly.gather solver (fun op => checkPrefix (C := C) shape.domains solver (shape.domains.context op)))
    (Assembly.pair (Assembly.gather solver (fun address => checkCode (C := C) (shape.domains.context (source.index address.2.2).op)
        shape.domains solver (shape.index address)))
      (Assembly.pair (Assembly.gather solver (readDimension (source := source)))
        (Assembly.gather solver (fun tag => checkCode (C := C) (shape.domains.context (source.cell tag.1))
          shape.domains solver (shape.endpoint tag.1 tag.2)))))

theorem run_iff (C : DiagramChain.{m,m,m,m} S J) (solver : Assembly.{m}) (complete : solver.Complete) :
    (run shape C solver).isSome ↔ Conditions shape C := by
  simp only [run, Conditions, Assembly.pair_iff, Assembly.gather_iff solver complete]
  exact and_congr (forall_congr' fun _ => checkPrefix_iff _ solver complete _)
    (and_congr (forall_congr' fun _ => checkCode_iff _ _ solver complete _)
      (and_congr (forall_congr' fun name => readDimension_iff name)
        (forall_congr' fun _ => checkCode_iff _ _ solver complete _)))

/-- The accepting output is the existing declarative certificate.
    Its original scope, syntax and observations are retained. -/
noncomputable def check (C : DiagramChain.{m,m,m,m} S J) (solver : Assembly.{m}) :
    Option (source.Certificate C) :=
  (run shape C solver).map fun checked => certify shape checked.down

theorem check_iff (C : DiagramChain.{m,m,m,m} S J) (solver : Assembly.{m}) (complete : solver.Complete) :
    (check shape C solver).isSome ↔ Conditions shape C := by
  rw [check, Option.isSome_map]
  exact run_iff shape C solver complete

theorem check_replay (solver : Assembly.{m}) (complete : solver.Complete) (evidence : Conditions shape C) :
    check shape C solver = some (certify shape evidence) := by
  have someRun := (run_iff shape C solver complete).mpr evidence
  unfold check
  cases read : run shape C solver with
  | none => rw [read] at someRun; cases someRun
  | some found => rfl

end Scoped

theorem written_known (query : Test) (premise : provided query) : Known provided query := by
  cases query with
  | defined term => exact premise
  | equal lhs rhs => exact .edge ⟨_, premise, Or.inl rfl⟩

namespace InfiniteSlots

open BoundSides (CubeSub)

variable (sort : J.Obj)

private abbrev firstArity : Arity J := (Arity.empty : Arity J).small sort 0
private abbrev largeArity : Arity J := .extend (firstArity sort) (ULift.{m,0} Nat) (fun _ => sort) (fun _ => 0)

private def signature : Signature J where
  Constructor := PUnit
  declare _ := .decoded ⟨largeArity sort, sort, 0⟩

private def earlierContext : Context (signature sort) (firstArity sort) :=
  .extend .empty (fun _ => none)

private def actualFields (_ : ULift.{m,0} Nat) : Option (IndexAt (signature sort) (firstArity sort).scope sort 0) :=
  some ⟨sort, 0, J.id sort, CubeSub.identity, Code.var (scope := (firstArity sort).scope) (Sum.inr PUnit.unit)⟩

private def actualContext : Context (signature sort) (largeArity sort) :=
  .extend (earlierContext sort) (actualFields sort)

private def actualDomains : Domains (signature sort) :=
  ⟨fun _ => actualContext sort⟩

private def op : (signature sort).Operation := ⟨PUnit.unit, PUnit.unit⟩

/-- A saturated application with one guarded slot for each natural
    number. Its operands are the actual variables in those slots. -/
def application : Code (signature sort) (largeArity sort).scope sort 0 :=
  .apply (op sort) (fun slot => .var slot)

private theorem substitute_vars {sig : Signature J} {scope : DemandScope.{m,m,m} J} {i d}
    (term : DemandTerm (sig.profile C) scope i d) :
    term.substitutePositive (fun slot => DemandTerm.var (scope := scope) slot) = term := by
  induction term with
  | var _ => rfl
  | restrict face _ ih => exact congrArg (DemandTerm.restrict face) ih
  | project arrow _ ih => exact congrArg (DemandTerm.project arrow) ih
  | call op _ ih => exact congrArg (DemandTerm.call (R := sig.profile C) op) (funext ih)

private theorem test_vars {sig : Signature J} {scope : DemandScope.{m,m,m} J}
    (test : DemandTest (sig.profile C) scope) :
    test.substitutePositive (fun slot => DemandTerm.var (scope := scope) slot) = test := by
  cases test with
  | defined term => exact congrArg DemandTest.defined (substitute_vars term)
  | equal lhs rhs =>
    exact (congrArg (fun first => DemandTest.equal first (rhs.substitutePositive (fun slot => DemandTerm.var slot)))
      (substitute_vars lhs)).trans (congrArg (DemandTest.equal lhs) (substitute_vars rhs))

theorem adaptive_application_accepted :
    (checkCode (C := C) (actualContext sort) (actualDomains sort) Assembly.classical (application sort)).isSome := by
  apply (checkCode_iff _ _ Assembly.classical Assembly.classical_complete _).mpr
  refine .apply (op sort) (fun slot => .var slot) (fun slot => .var slot) ?_
  intro guard
  change Known (PrefixAssumptions C (actualContext sort))
    (((actualContext sort).test C guard).substitutePositive (fun slot => DemandTerm.var slot))
  rw [test_vars]
  exact written_known _ _ ⟨guard, rfl⟩

private def recoverIndex (point : Packed ((signature sort).profile C) (largeArity sort).scope) : Nat :=
  match point.2.2 with
  | .project _ (.restrict _ (.var item)) =>
    match (show (firstArity sort).scope.Variable ⊕ ULift.{m,0} Nat from item) with
    | Sum.inl _ => 0
    | Sum.inr index => index.down
  | _ => 0

private theorem member_bounded (list : List Nat) (value : Nat) (member : value ∈ list) :
    value ≤ list.foldr Nat.max 0 := by
  induction list with
  | nil => cases member
  | cons first next ih =>
    rcases List.mem_cons.mp member with rfl | later
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih later) (Nat.le_max_right _ _)

/-- No single finite basis can check this actual guarded application,
    irrespective of the comparisons available on that basis. -/
theorem no_fixed_support (support : PrefixSupport C (actualContext sort)) :
    ¬ LocalCode.Conditions (actualDomains sort) support (application sort) := by
  intro fixed
  let addressed := (GuardTransitivity.pivots support.basis).map (recoverIndex (C := C) sort)
  let tooLarge := (addressed.foldr Nat.max 0) + 1
  let guard : (actualContext sort).Guard :=
    show (earlierContext sort).Guard ⊕ {slot : ULift.{m,0} Nat // (actualFields sort slot).isSome} from
      Sum.inr ⟨⟨tooLarge⟩, rfl⟩
  have checked := (fixed.2 guard).2
  have expanded : GuardTransitivity.Known support.basis
      (((actualContext sort).test C guard).substitutePositive (fun slot => DemandTerm.var slot)) := checked
  rw [test_vars] at expanded
  let first : DemandTerm ((signature sort).profile C) (largeArity sort).scope sort 0 :=
    .project (J.id sort) (.restrict CubeSub.identity
      (DemandTerm.var (scope := (largeArity sort).scope) (Sum.inr (⟨tooLarge⟩ : ULift.{m,0} Nat))))
  let next : DemandTerm ((signature sort).profile C) (largeArity sort).scope sort 0 :=
    DemandTerm.var (scope := (largeArity sort).scope) (Sum.inl (Sum.inr PUnit.unit))
  have path : FiniteGuardPaths.Path (GuardTransitivity.Edge support.basis) (pack first) (pack next) := expanded
  have left := (FiniteGuardPaths.endpoints (GuardTransitivity.Edge support.basis)
    (GuardTransitivity.pivots support.basis) (GuardTransitivity.edge_in_pivots support.basis) path).1
  have present : tooLarge ∈ addressed := List.mem_map.mpr ⟨pack first, left, rfl⟩
  exact Nat.not_succ_le_self (addressed.foldr Nat.max 0) (member_bounded addressed tooLarge present)

end InfiniteSlots

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.AdaptiveGuards

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction.IndexedRawMerge

open Signature LedgerIteration ConstructorCharts ScheduledTarget PresentationEquivalence
open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)
open FiniteAppendTower (Stage Step)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}

set_option hygiene false in
local notation "StageType" => Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq Assembly.classical

variable {earlier : StageType} {I : Type m} (branches : I → Step earlier)

set_option hygiene false in
local notation "Request" => canonicalRequest branches
set_option hygiene false in
local notation "Readings" => synthesizeReadings branches (policy := canonicalNewPolicy branches)
  (overlaps := canonicalShared branches) (coverage := .previouslyCompared)

/-- Use the actual scope assembled from the independent branch reads.
    Its construction precedes any joint guard policy run. -/
noncomputable abbrev adaptiveScope := (Request).assemble (Readings)

set_option hygiene false in
local notation "Scope" => (adaptiveScope branches).scope
set_option hygiene false in
local notation "Joint" => (Request).joined

/-- Check the actual merged scope using a finite witness for each
    individual guard, rather than a single finite list per context. -/
noncomputable def checkAdaptive : Option ((Scope).direct.Certificate C) :=
  AdaptiveGuards.Scoped.check (Scope).directShape C Assembly.classical

theorem checkAdaptive_iff :
    (checkAdaptive branches).isSome ↔ AdaptiveGuards.Scoped.Conditions (Scope).directShape C :=
  AdaptiveGuards.Scoped.check_iff _ C Assembly.classical Assembly.classical_complete

theorem checkAdaptive_replay (proved : AdaptiveGuards.Scoped.Conditions (Scope).directShape C) :
    checkAdaptive branches = some (AdaptiveGuards.Scoped.certify (Scope).directShape proved) :=
  AdaptiveGuards.Scoped.check_replay _ Assembly.classical Assembly.classical_complete proved

/-- A successful older finite-policy check of this same actual scope
    also succeeds through the adaptive checker, with the identical
    declarative result, including its actual original code. -/
theorem checkAdaptive_agrees (guards : (Request).Demands (Readings)) :
    checkAdaptive branches = some (accepted branches (Readings) guards).next.compiled.result.certificate := by
  let stage := (accepted branches (Readings) guards).next
  let plan := stage.compiled.result.named.plan ((Request).joinedPolicy (Joint))
  have read := AdaptiveGuards.Scoped.of_finite_plan plan stage.compiled.result.guards
  exact checkAdaptive_replay branches read

variable {X Y : Diagram.{m,m,m} J} (seed : earlier.Rows X)

set_option hygiene false in
local notation "RawSeed" => Relative.seedRows earlier.compiled.headers (Request).header seed

private def interpretedSeed {target : DemandInterpretation.{m,m,m,m,m,m,m,m,m} ((Joint).signature.profile C) Y}
    {map : DiagramMap X Y} (old : DemandInterpretation.Map seed
      (Relative.reduct earlier.compiled.headers (Request).header target) map) :
    DemandInterpretation.Map RawSeed target map where
  row {op} row := by
    rcases op with ⟨root | root, choice⟩
    · exact old.row (op := ⟨root, choice⟩) row
    · exact row.elim
  input {op} row slot := by
    rcases op with ⟨root | root, choice⟩
    · exact old.input (op := ⟨root, choice⟩) row slot
    · exact row.elim
  output {op} row := by
    rcases op with ⟨root | root, choice⟩
    · exact old.output (op := ⟨root, choice⟩) row
    · exact row.elim

/-- The adaptive certificate supplies the ordinary strict relative
    universal property over the actual old assigned rows. -/
theorem adaptive_relative_initial (certificate : (Scope).direct.Certificate C)
    (target : DemandInterpretation.{m,m,m,m,m,m,m,m,m} ((Joint).signature.profile C) Y)
    (full : FullTarget target (certificate.lower.domains.templates C))
    (laws : certificate.lower.RowsCompute target) (base : DiagramMap X Y)
    (keepsSeed : DemandInterpretation.Map seed (Relative.reduct earlier.compiled.headers (Request).header target) base) :
    ∃ result : DiagramMap (RelativeModel.Free certificate.lower RawSeed) Y,
      Nonempty (DemandInterpretation.Map (RelativeModel.rows certificate.lower RawSeed) target result) ∧
      composeMap (RelativeModel.unit certificate.lower RawSeed) result = base ∧
      ∀ other, DemandInterpretation.Map (RelativeModel.rows certificate.lower RawSeed) target other →
        composeMap (RelativeModel.unit certificate.lower RawSeed) other = base → other = result :=
  RelativeModel.initial certificate.lower RawSeed certificate.typed target full laws base (interpretedSeed branches seed keepsSeed)

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction.IndexedRawMerge
