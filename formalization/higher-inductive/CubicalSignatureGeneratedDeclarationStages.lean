import CubicalSignatureGeneratedPrefixClosures

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.RawPrefixRecovery.GeneratedPrefixes

open Signature
open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)
open OrderedUnion (StageOrder)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m}
  {whole : Table SortLabel VarLabel Token Root Label} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {body : Body (J := J) whole}
  {policy : ∀ checked : Table.Checked sorts whole, DeclarativeRaw.Named.Source.GuardPolicy (sig := checked.signature) C}
  (compiler : Independent.Compiled body sortEq Assembly.classical policy)

/-- A nonempty chain of actual raw dependencies, oriented from the
    prerequisite toward the declaration that uses it. -/
abbrev Strict := Relation.TransGen (Needs body compiler)

theorem strict_wellFounded (descends : WellFounded (Needs body compiler)) : WellFounded (Strict compiler) :=
  descends.transGen

private theorem irreflexive_of_wf {A : Sort _} {relation : A → A → Prop} (descends : WellFounded relation) (value : A) :
    ¬ relation value value := by
  apply descends.induction value
  intro current earlier repeats
  exact earlier current repeats repeats

theorem strict_irreflexive (descends : WellFounded (Needs body compiler)) (value : Address body) :
    ¬ Strict compiler value value :=
  irreflexive_of_wf (strict_wellFounded compiler descends) value

private theorem generated_to_strict {used declared : Address body} (state : Generated body compiler [declared] used) :
    used = declared ∨ Strict compiler used declared := by
  induction state with
  | offered atSource => exact .inl (List.mem_singleton.mp atSource)
  | dependency edge _ ih =>
    rcases ih with rfl | prior
    · exact .inr (.single edge)
    · exact .inr (Relation.TransGen.trans (.single edge) prior)

private theorem strict_to_generated {used declared : Address body} (path : Strict compiler used declared) :
    Generated body compiler [declared] used := by
  induction path with
  | single edge => exact .dependency edge (.offered (by simp))
  | tail before edge ih =>
    exact generated_least ih (P := Generated body compiler [_])
      (fun name named => (List.mem_singleton.mp named).symm ▸ Generated.dependency edge (Generated.offered (by simp)))
      (fun dependency holds => Generated.dependency dependency holds)

theorem singleton_iff {used declared : Address body} :
    Generated body compiler [declared] used ↔ used = declared ∨ Strict compiler used declared :=
  ⟨generated_to_strict compiler, fun visible =>
    match visible with
    | .inl alike => .offered (List.mem_singleton.mpr alike)
    | .inr path => strict_to_generated compiler path⟩

/-- A closed address predicate may contain arbitrarily many addresses.
    It is presented by the original constructor and law identifiers. -/
structure ClosedAddresses where
  allows : Address body → Prop
  contains : ∀ {used declared}, Needs body compiler used declared → allows declared → allows used

section RawInclusions

variable (whole : Table SortLabel VarLabel Token Root Label) {prior next : Root → Prop}
  (includes : ∀ root, prior root → next root)

def liftName (name : {label : Label // StableName (whole := whole) prior label}) :
    {label : Label // StableName (whole := whole) next label} :=
  ⟨name.val, fun root selected => includes root (name.property root selected)⟩

def liftOperation (op : (table whole prior).RawOperation) : (table whole next).RawOperation :=
  ⟨⟨op.1.val, includes op.1.val op.1.property⟩, op.2⟩

private theorem option_map_inj {A B : Type m} (encode : A → B)
    (injective : ∀ {one two}, encode one = encode two → one = two) {left right : Option A}
    (same : left.map encode = right.map encode) : left = right := by
  cases left <;> cases right
  · rfl
  · cases same
  · cases same
  · exact congrArg some (injective (Option.some.inj same))

private theorem raw_operation_inj (keeps : Root → Prop)
    {left right : (table whole keeps).RawOperation}
    (same : (inclusion whole keeps).apply left = (inclusion whole keeps).apply right) : left = right := by
  rcases left with ⟨one, choice⟩
  rcases right with ⟨two, tag⟩
  have sameRoot : one = two := Subtype.ext (congrArg Sigma.fst same)
  subst two
  exact Sigma.ext rfl (Sigma.mk.inj same).2

/-- An inclusion of closed predicates gives an exact inclusion of the
    independently written tables, including their lookup tapes. -/
def monotoneRaw : RawInclusion (table whole prior) (table whole next) where
  name name := (liftName whole includes name.1, name.2)
  apply := liftOperation whole includes
  layout _ := rfl
  lookup name := by
    apply option_map_inj (inclusion whole next).apply (raw_operation_inj whole next)
    rw [← (inclusion whole next).lookup, Option.map_map]
    exact (inclusion whole prior).lookup name

theorem monotone_raw_commutes :
    (monotoneRaw whole includes).trans (inclusion whole next) = inclusion whole prior := rfl

end RawInclusions

namespace ClosedAddresses

variable {compiler}

@[instance_reducible]
def order : StageOrder (ClosedAddresses compiler) where
  le one two := ∀ address, one.allows address → two.allows address
  refl _ _ member := member
  trans first next address member := next address (first address member)
  initial := ⟨fun _ => False, fun _ impossible => impossible⟩

local instance : StageOrder (ClosedAddresses compiler) := order

def visible (set : ClosedAddresses compiler) (root : Root) : Prop := set.allows (.root root)

def laws (set : ClosedAddresses compiler) : LawSelection whole body where
  index name := set.allows (.index name)
  cell name := set.allows (.cell name)

theorem verified (set : ClosedAddresses compiler) :
    Closed whole set.visible body compiler set.laws :=
  (retained_closed_iff compiler set.visible set.laws).mpr (fun {used declared} edge => by
    cases declared <;> cases used <;> exact set.contains edge)

/-- Every closed address predicate is an actual smaller compiler
    generated from the same accepted source. -/
def stages (compiler : Independent.Compiled body sortEq Assembly.classical policy) :
    Models.Family (Index := ClosedAddresses compiler) whole body compiler where
  visible := visible
  selected := laws
  closed := verified
  roots_mono before root found := before (.root root) found
  indices_mono := by intro i j before sort dim name found; exact before (.index name) found
  cells_mono before name found := before (.cell name) found

theorem compiler_exact (set : ClosedAddresses compiler) :
    Independent.check
      ((recoverSource whole set.visible body compiler set.laws set.verified).assembled whole set.visible body compiler set.laws).raw
      sortEq Assembly.classical (synthesizedPolicy whole set.visible compiler.headers (policy compiler.headers)) =
        some ((stages compiler).compiledAt set) :=
  RawPrefixRecovery.compiler_replay whole set.visible body compiler set.laws set.verified

/-- The intersection need never be computed by enumerating roots.
    Predicates may include all dependencies of a small infinitary declaration. -/
def before (compiler : Independent.Compiled body sortEq Assembly.classical policy) (address : Address body) :
    ClosedAddresses compiler where
  allows used := Strict compiler used address
  contains edge current := Relation.TransGen.trans (.single edge) current

def after (compiler : Independent.Compiled body sortEq Assembly.classical policy) (address : Address body) :
    ClosedAddresses compiler where
  allows used := Generated body compiler [address] used
  contains edge current := .dependency edge current

theorem before_le_after (address : Address body) : before compiler address ≤ after compiler address :=
  fun _ found => (singleton_iff compiler).mpr (.inr found)

theorem after_self (address : Address body) : (after compiler address).allows address :=
  .offered (by simp)

theorem before_self (descends : WellFounded (Needs body compiler)) (address : Address body) :
    ¬ (before compiler address).allows address := strict_irreflexive compiler descends address

/-- Every strictly earlier dependency already has its entire actual
    completed prefix present before the declaration under consideration. -/
theorem after_le_before {used declared : Address body} (path : Strict compiler used declared) :
    after compiler used ≤ before compiler declared := by
  intro root appears
  rcases (singleton_iff compiler).mp appears with rfl | earlier
  · exact path
  · exact Relation.TransGen.trans earlier path

theorem before_iff_immediate_union {used declared : Address body} :
    (before compiler declared).allows used ↔
      ∃ parent, Needs body compiler parent declared ∧ (after compiler parent).allows used := by
  constructor
  · intro path
    cases path with
    | single edge => exact ⟨used, edge, after_self used⟩
    | tail earlier edge => exact ⟨_, edge, (singleton_iff compiler).mpr (.inr earlier)⟩
  · rintro ⟨parent, edge, appears⟩
    exact after_le_before (.single edge) _ appears

/-- The new address is exactly the one designated by this stage.
    In particular, a cell stage adds one cell with both endpoint laws. -/
theorem new_address_iff (descends : WellFounded (Needs body compiler)) (declared used : Address body) :
    (after compiler declared).allows used ∧ ¬ (before compiler declared).allows used ↔ used = declared := by
  constructor
  · rintro ⟨after, absent⟩
    rcases (singleton_iff compiler).mp after with chosen | already
    · exact chosen
    · exact False.elim (absent already)
  · rintro rfl
    exact ⟨after_self _, before_self descends _⟩

private theorem strict_source_root {used declared : Address body} (path : Strict compiler used declared) :
    ∃ root, used = .root root := by
  induction path with
  | single actual =>
    cases actual <;> exact ⟨_, rfl⟩
  | tail _ _ earlier => exact earlier

/-- The proper prerequisites of a declaration are constructor roots.
    Index laws and cells enter only through the explicit labelling. -/
theorem before_index_absent (declared : Address body) {i d} (name : body.IndexLaw i d) :
    ¬ (before compiler declared).allows (.index name) := by
  intro known
  obtain ⟨root, impossible⟩ := strict_source_root known
  cases impossible

theorem before_cell_absent (declared : Address body) (name : body.Identity) :
    ¬ (before compiler declared).allows (.cell name) := by
  intro known
  obtain ⟨root, impossible⟩ := strict_source_root known
  cases impossible

theorem index_stage_roots {i d} (name : body.IndexLaw i d) (root : Root) :
    (after compiler (.index name)).visible root ↔ (before compiler (.index name)).visible root := by
  constructor
  · intro visible
    rcases (singleton_iff compiler).mp visible with impossible | before
    · cases impossible
    · exact before
  · exact fun found => before_le_after (.index name) (.root root) found

theorem cell_stage_roots (name : body.Identity) (root : Root) :
    (after compiler (.cell name)).visible root ↔ (before compiler (.cell name)).visible root := by
  constructor
  · intro visible
    rcases (singleton_iff compiler).mp visible with impossible | before
    · cases impossible
    · exact before
  · exact fun found => before_le_after (.cell name) (.root root) found

/-- An arbitrary already closed stage can add one declaration whose
    immediate dependencies are all in its accepted prefix. -/
def addReady (set : ClosedAddresses compiler) (address : Address body)
    (ready : ∀ prerequisite, Needs body compiler prerequisite address → set.allows prerequisite) :
    ClosedAddresses compiler where
  allows used := set.allows used ∨ used = address
  contains edge received := by
    rcases received with already | rfl
    · exact .inl (set.contains edge already)
    · exact .inl (ready _ edge)

theorem addReady_inclusion (set : ClosedAddresses compiler) (address : Address body)
    (ready : ∀ prerequisite, Needs body compiler prerequisite address → set.allows prerequisite) :
    set ≤ addReady set address ready := fun _ belongs => .inl belongs

theorem ready_iff {set : ClosedAddresses compiler} {address : Address body} :
    (∀ prerequisite, Needs body compiler prerequisite address → set.allows prerequisite) ↔
      before compiler address ≤ set := by
  constructor
  · intro ready address' earlier
    obtain ⟨prerequisite, needed, chosen⟩ := before_iff_immediate_union.mp earlier
    exact generated_least chosen
      (fun candidate listed => (List.mem_singleton.mp listed).symm ▸ ready prerequisite needed)
      (fun edge inside => set.contains edge inside)
  · intro includes prerequisite needed
    exact includes prerequisite (.single needed)

theorem addReady_difference (set : ClosedAddresses compiler) (address : Address body)
    (ready : ∀ prerequisite, Needs body compiler prerequisite address → set.allows prerequisite)
    (fresh : ¬ set.allows address) (used : Address body) :
    (addReady set address ready).allows used ∧ ¬ set.allows used ↔ used = address := by
  constructor
  · rintro ⟨already | same, unseen⟩
    · exact False.elim (unseen already)
    · exact same
  · rintro rfl
    exact ⟨.inr rfl, fresh⟩

/-- A declaration on a dependency cycle cannot be freshly added by
    itself to an accepted stage that already contains all its prerequisites. -/
theorem fresh_ready_acyclic {set : ClosedAddresses compiler} {address : Address body}
    (ready : ∀ prerequisite, Needs body compiler prerequisite address → set.allows prerequisite)
    (fresh : ¬ set.allows address) : ¬ Strict compiler address address :=
  fun cycle => fresh (ready_iff.mp ready address cycle)

section ExactExtension

variable {prior next : ClosedAddresses compiler} (advance : prior ≤ next)

def stepRaw (advance : prior ≤ next) : RawInclusion (table whole prior.visible) (table whole next.visible) :=
  monotoneRaw whole (fun root earlier => advance (.root root) earlier)

theorem stepRaw_trans {middle source target : ClosedAddresses compiler}
    (first : source ≤ middle) (later : middle ≤ target) :
    (stepRaw first).trans (stepRaw later) = stepRaw (StageOrder.trans first later) := rfl

set_option hygiene false in
local notation "Recovery(" set ")" => recoverSource whole (set).visible body compiler (set).laws (set).verified
set_option hygiene false in
local notation "RecoveredBody(" set ")" => ((Recovery(set)).assembled whole (set).visible body compiler (set).laws).raw
set_option hygiene false in
local notation "HeaderAt(" set ")" => checkedHeader whole (set).visible compiler.headers
set_option hygiene false in
local notation "PresentationAt(" set ")" => (stages compiler).presentationAt set
set_option hygiene false in
local notation "Moved" => (stages compiler).along advance

theorem old_raw_domain (op : (HeaderAt(prior)).signature.Operation) :
    let moved := OperationReindex.operation (HeaderAt(next)).signature Moved op
    (stepRaw advance).domains ((RecoveredBody(prior)).arguments ((HeaderAt(prior)).rawOperation op)) =
      (RecoveredBody(next)).arguments ((HeaderAt(next)).rawOperation moved) := by
  intro moved
  apply RawInclusion.domains_inj (inclusion whole next.visible) (fun proof => Nested.include_name_inj whole next.visible proof)
  erw [← RawInclusion.domains_trans, stepRaw, monotone_raw_commutes]
  exact ((Recovery(prior)).raw_domain whole prior.visible body compiler prior.laws op).trans
    ((Recovery(next)).raw_domain whole next.visible body compiler next.laws moved).symm

def liftedIndex {i d} (name : {address : body.IndexLaw i d // prior.laws.index address}) :
    {address : body.IndexLaw i d // next.laws.index address} :=
  ⟨name.val, advance (.index name.val) name.property⟩

def liftedCell (name : {address : body.Identity // prior.laws.cell address}) :
    {address : body.Identity // next.laws.cell address} :=
  ⟨name.val, advance (.cell name.val) name.property⟩

theorem old_raw_index {i d} (name : {address : body.IndexLaw i d // prior.laws.index address}) :
    (stepRaw advance).equation ((RecoveredBody(prior)).index name) =
      (RecoveredBody(next)).index (liftedIndex advance name) := by
  apply RawInclusion.equation_inj (inclusion whole next.visible) (fun proof => Nested.include_name_inj whole next.visible proof)
  erw [← RawInclusion.equation_trans, stepRaw, monotone_raw_commutes]
  exact ((Recovery(prior)).raw_index whole prior.visible body compiler prior.laws name).trans
    ((Recovery(next)).raw_index whole next.visible body compiler next.laws (liftedIndex advance name)).symm

theorem old_raw_cell (name : {address : body.Identity // prior.laws.cell address}) :
    (stepRaw advance).cell ((RecoveredBody(prior)).identity name) =
      (RecoveredBody(next)).identity (liftedCell advance name) := by
  apply RawInclusion.cell_inj (inclusion whole next.visible) (fun proof => Nested.include_name_inj whole next.visible proof)
  erw [← RawInclusion.cell_trans, stepRaw, monotone_raw_commutes]
  exact ((Recovery(prior)).raw_cell whole prior.visible body compiler prior.laws name).trans
    ((Recovery(next)).raw_cell whole next.visible body compiler next.laws (liftedCell advance name)).symm

theorem old_typed_domain (op : (HeaderAt(prior)).signature.Operation) :
    OperationReindex.context (HeaderAt(next)).signature Moved ((PresentationAt(prior)).domains.context op) =
      (PresentationAt(next)).domains.context (OperationReindex.operation (HeaderAt(next)).signature Moved op) :=
  ((stages compiler).context_along advance op).symm

theorem old_typed_index {i d} (name : {address : body.IndexLaw i d // prior.laws.index address}) :
    OperationReindex.equation (HeaderAt(next)).signature Moved ((PresentationAt(prior)).indexEquation name) =
      (PresentationAt(next)).indexEquation (liftedIndex advance name) :=
  (stages compiler).index_along advance name

theorem old_typed_cell (name : {address : body.Identity // prior.laws.cell address}) :
    HeaderInclusion.reindexCell (HeaderAt(next)).signature Moved (Models.cellValue (PresentationAt(prior)) name) =
      Models.cellValue (PresentationAt(next)) (liftedCell advance name) :=
  (stages compiler).cell_along advance name

set_option hygiene false in
local notation "RawPolicy(" set ")" =>
  synthesizedPolicy whole (set).visible compiler.headers (policy compiler.headers) (HeaderAt(set))
set_option hygiene false in
local notation "Lift(" set ")" => (fun root : {root : Root // (set).visible root} => root.val)
set_option hygiene false in
local notation "LargerPolicy" =>
  OperationReindex.pullPolicy compiler.headers.signature (Lift(next)) (fun proof => Subtype.ext proof) (policy compiler.headers)

private theorem moved_inj {u v : {root : Root // prior.visible root}} (same : Moved u = Moved v) : u = v :=
  Subtype.ext (congrArg (fun root : {name : Root // next.visible name} => root.val) same)

/-- The already installed prefix policies agree on each translated
    guard query, including comparisons at extended law scopes. -/
theorem guard_along {arity} (ctx : Context (HeaderAt(prior)).signature arity)
    (query : DemandTest ((HeaderAt(prior)).signature.profile C) arity.scope) :
    ((RawPolicy(prior)).earlier ctx).CertifiedQuery query ↔
      ((RawPolicy(next)).earlier (OperationReindex.context (HeaderAt(next)).signature Moved ctx)).CertifiedQuery
        (OperationReindex.test (HeaderAt(next)).signature Moved C query) := by
  rw [synthesizedPolicy_at whole prior.visible, synthesizedPolicy_at whole next.visible]
  have byStages := NestedTyping.earlier_policy_coherent compiler.headers.signature (Lift(next)) Moved
    (fun proof => Subtype.ext proof) (fun proof => moved_inj advance proof) (policy compiler.headers) ctx query
  have actual := OperationReindex.pullSupport_exact (HeaderAt(next)).signature Moved ctx
    ((LargerPolicy).earlier (OperationReindex.context (HeaderAt(next)).signature Moved ctx))
    (fun proof => moved_inj advance proof) query
  exact byStages.symm.trans actual

theorem law_guard_along (op : (HeaderAt(prior)).signature.Operation)
    (ctx : Context (HeaderAt(prior)).signature ((HeaderAt(prior)).signature.head op).inputs)
    (query : DemandTest ((HeaderAt(prior)).signature.profile C) ((HeaderAt(prior)).signature.head op).inputs.scope) :
    ((RawPolicy(prior)).law op ctx).CertifiedQuery query ↔
      ((RawPolicy(next)).law (OperationReindex.operation (HeaderAt(next)).signature Moved op)
        (OperationReindex.context (HeaderAt(next)).signature Moved ctx)).CertifiedQuery
        (OperationReindex.test (HeaderAt(next)).signature Moved C query) := by
  rw [synthesizedPolicy_at whole prior.visible, synthesizedPolicy_at whole next.visible]
  have byStages := NestedTyping.law_policy_coherent compiler.headers.signature (Lift(next)) Moved
    (fun proof => Subtype.ext proof) (fun proof => moved_inj advance proof) (policy compiler.headers) op ctx query
  have actual := OperationReindex.pullSupport_exact (HeaderAt(next)).signature Moved ctx
    ((LargerPolicy).law (OperationReindex.operation (HeaderAt(next)).signature Moved op)
      (OperationReindex.context (HeaderAt(next)).signature Moved ctx)) (fun proof => moved_inj advance proof) query
  exact byStages.symm.trans actual

end ExactExtension

end ClosedAddresses

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.RawPrefixRecovery.GeneratedPrefixes
