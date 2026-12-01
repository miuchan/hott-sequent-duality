import CubicalSignatureRawPrefixAssembly

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.OperationReindex

open Signature LedgerIteration
open DemandComparison (Packed pack)
open GuardTransitivity (Known Edge edges ends)
open GuardTransitivity.Local (PrefixSupport Vertex vocabulary mentioned)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  (base : Signature J) {Labels : Type m} (lookup : Labels → base.Constructor)

set_option hygiene false in
local notation "Small" => OperationReindex.indexed base lookup

variable {scope : DemandScope.{m,m,m} J}

set_option hygiene false in
local notation "Lifted" => OperationReindex.term base lookup C
set_option hygiene false in
local notation "LiftTest" => OperationReindex.test base lookup C

theorem operation_inj (injective : ∀ {a b}, lookup a = lookup b → a = b)
    {first next : (Small).Operation} (same : operation base lookup first = operation base lookup next) :
    first = next := by
  rcases first with ⟨first, f⟩
  rcases next with ⟨next, n⟩
  have root : first = next := injective (congrArg Sigma.fst same)
  subst next
  exact Sigma.ext rfl (Sigma.mk.inj same).2

/-- Injectivity retains the actual face, projection and dependent
    argument family, even when the result sort or cube is indexed. -/
theorem term_heq (injective : ∀ {a b}, lookup a = lookup b → a = b)
    {i d} (first : DemandTerm ((Small).profile C) scope i d)
    {j e} (next : DemandTerm ((Small).profile C) scope j e)
    (sorts : i = j) (cubes : d = e) (same : HEq (Lifted first) (Lifted next)) : HEq first next := by
  induction first generalizing j e next with
  | var name =>
    cases next <;> simp only [OperationReindex.term] at same
    all_goals try exact DemandTerm.noConfusion rfl rfl HEq.rfl HEq.rfl HEq.rfl (heq_of_eq sorts) cubes same
    exact DemandTerm.var.noConfusion sorts cubes same (fun names => by cases names; rfl)
  | restrict sub body ih =>
    cases next <;> simp only [OperationReindex.term] at same
    all_goals try exact DemandTerm.noConfusion rfl rfl HEq.rfl HEq.rfl HEq.rfl (heq_of_eq sorts) cubes same
    exact DemandTerm.restrict.noConfusion sorts cubes same (fun _ origin _ face child => by
      have inner := ih _ sorts origin child
      cases sorts
      cases cubes
      cases origin
      cases face
      cases inner
      rfl)
  | project arrow body ih =>
    cases next <;> simp only [OperationReindex.term] at same
    all_goals try exact DemandTerm.noConfusion rfl rfl HEq.rfl HEq.rfl HEq.rfl (heq_of_eq sorts) cubes same
    exact DemandTerm.project.noConfusion sorts cubes same (fun origin _ _ face child => by
      have inner := ih _ (eq_of_heq origin) cubes child
      cases sorts
      cases cubes
      cases origin
      cases face
      cases inner
      rfl)
  | call op args ih =>
    cases next <;> simp only [OperationReindex.term] at same
    all_goals try exact DemandTerm.noConfusion rfl rfl HEq.rfl HEq.rfl HEq.rfl (heq_of_eq sorts) cubes same
    rename_i later children
    exact DemandTerm.call.noConfusion (R := base.profile C) (op := operation base lookup op)
      (op' := operation base lookup later) sorts cubes same (fun head operands => by
      have exactHead := operation_inj base lookup injective (eq_of_heq head)
      subst later
      have exactArgs := funext fun pos => eq_of_heq (ih pos _ rfl rfl
        (heq_of_eq (congrFun (eq_of_heq operands) pos)))
      cases exactArgs
      rfl)

theorem test_inj (injective : ∀ {a b}, lookup a = lookup b → a = b)
    {first next : DemandTest ((Small).profile C) scope} (same : LiftTest first = LiftTest next) :
    first = next := by
  cases first <;> cases next
  · obtain ⟨is, vs, ts⟩ := DemandTest.defined.inj same
    have remains := term_heq base lookup injective _ _ is vs ts
    cases is
    cases vs
    cases remains
    rfl
  · cases same
  · cases same
  · obtain ⟨is, vs, ls, rs⟩ := DemandTest.equal.inj same
    have left := term_heq base lookup injective _ _ is vs ls
    have right := term_heq base lookup injective _ _ is vs rs
    cases is
    cases vs
    cases left
    cases right
    rfl

/-- Include a packed vertex, retaining its indexed sort and cube. -/
def packed (value : Packed ((Small).profile C) scope) : Packed (base.profile C) scope :=
  ⟨value.1, value.2.1, Lifted value.2.2⟩

theorem packed_inj (injective : ∀ {a b}, lookup a = lookup b → a = b)
    {first next : Packed ((Small).profile C) scope}
    (same : packed base lookup first = packed base lookup next) : first = next := by
  rcases first with ⟨i, d, left⟩
  rcases next with ⟨j, e, right⟩
  have observed := congrArg (fun (value : Packed (base.profile C) scope) => DemandTest.defined value.2.2) same
  have source : DemandTest.defined left = DemandTest.defined right := test_inj base lookup injective observed
  cases source
  rfl

private def edgePair (edge : Packed ((Small).profile C) scope × Packed ((Small).profile C) scope) :
    Packed (base.profile C) scope × Packed (base.profile C) scope :=
  (packed base lookup edge.1, packed base lookup edge.2)

variable (basis : List (DemandTest ((Small).profile C) scope))

private theorem edges_map :
    edges (basis.map LiftTest) = (edges basis).map (edgePair base lookup) := by
  induction basis with
  | nil => rfl
  | cons test earlier ih =>
    cases test with
    | defined term => exact ih
    | equal lhs rhs =>
      exact congrArg (List.cons (pack (Lifted lhs), pack (Lifted rhs))) ih

private theorem edge_image (first last : Packed (base.profile C) scope) :
    Edge (basis.map LiftTest) first last ↔
      ∃ (left right : Packed ((Small).profile C) scope), packed base lookup left = first ∧
        packed base lookup right = last ∧ Edge basis left right := by
  unfold Edge
  rw [edges_map base lookup basis]
  constructor
  · rintro (forwards | backwards)
    · obtain ⟨⟨left, right⟩, member, yes⟩ := List.mem_map.mp forwards
      exact ⟨left, right, congrArg Prod.fst yes, congrArg Prod.snd yes, .inl member⟩
    · obtain ⟨⟨right, left⟩, member, yes⟩ := List.mem_map.mp backwards
      exact ⟨left, right, congrArg Prod.snd yes, congrArg Prod.fst yes, .inr member⟩
  · rintro ⟨left, right, rfl, rfl, forwards | backwards⟩
    · exact .inl (List.mem_map.mpr ⟨(left, right), forwards, rfl⟩)
    · exact .inr (List.mem_map.mpr ⟨(right, left), backwards, rfl⟩)

private theorem path_reflect (injective : ∀ {a b}, lookup a = lookup b → a = b)
    {first last : Packed (base.profile C) scope}
    (path : FiniteGuardPaths.Path (Edge (basis.map LiftTest)) first last) :
    ∃ (left right : Packed ((Small).profile C) scope), packed base lookup left = first ∧
      packed base lookup right = last ∧ FiniteGuardPaths.Path (Edge basis) left right := by
  induction path with
  | edge edge =>
    obtain ⟨left, right, before, after, selected⟩ := (edge_image base lookup basis _ _).mp edge
    exact ⟨left, right, before, after, .edge selected⟩
  | trans first next ihFirst ihNext =>
    obtain ⟨left, middle, firstExact, middleEq, before⟩ := ihFirst
    obtain ⟨start, right, startEq, lastExact, after⟩ := ihNext
    have same : middle = start := packed_inj base lookup injective (middleEq.trans startEq.symm)
    exact ⟨left, right, firstExact, lastExact, .trans before (same.symm ▸ after)⟩

private theorem path_lift {first last : Packed ((Small).profile C) scope}
    (path : FiniteGuardPaths.Path (Edge basis) first last) :
    FiniteGuardPaths.Path (Edge (basis.map LiftTest)) (packed base lookup first) (packed base lookup last) := by
  induction path with
  | edge edge => exact .edge ((edge_image base lookup basis _ _).mpr ⟨_, _, rfl, rfl, edge⟩)
  | trans _ _ first next => exact .trans first next

/-- Both definedness tests and nonempty equality paths are reflected
    through the exact finite-basis image. -/
theorem known_iff (injective : ∀ {a b}, lookup a = lookup b → a = b)
    (query : DemandTest ((Small).profile C) scope) :
    Known (basis.map LiftTest) (LiftTest query) ↔ Known basis query := by
  cases query with
  | defined term =>
    constructor
    · intro holds
      obtain ⟨source, belongs, actual⟩ := List.mem_map.mp holds
      change DemandTest.defined term ∈ basis
      rw [← test_inj base lookup (C := C) injective (next := DemandTest.defined term) actual]
      exact belongs
    · intro holds
      exact List.mem_map.mpr ⟨_, holds, rfl⟩
  | equal lhs rhs =>
    constructor
    · intro holds
      obtain ⟨left, right, first, next, path⟩ := path_reflect base lookup basis injective holds
      have starts : left = pack lhs := packed_inj base lookup injective first
      have ends : right = pack rhs := packed_inj base lookup injective next
      rw [starts, ends] at path
      exact path
    · exact path_lift base lookup basis

private theorem mentioned_image (query : DemandTest ((Small).profile C) scope) :
    mentioned (LiftTest query) = (mentioned query).map (packed base lookup) := by
  cases query <;> rfl

private theorem flattened_image :
    (basis.map LiftTest).flatMap mentioned = (basis.flatMap mentioned).map (packed base lookup) := by
  induction basis with
  | nil => rfl
  | cons query _ ih =>
    simp only [List.map_cons, List.flatMap_cons, List.map_append, mentioned_image, ih]

private theorem vocabulary_image (query : DemandTest ((Small).profile C) scope) :
    vocabulary (basis.map LiftTest) (LiftTest query) = (vocabulary basis query).map (packed base lookup) := by
  unfold vocabulary
  rw [List.map_append, mentioned_image, flattened_image]

private def vertex (query : DemandTest ((Small).profile C) scope) (value : Vertex basis query) :
    Vertex (basis.map LiftTest) (LiftTest query) :=
  ⟨packed base lookup value.val, (vocabulary_image base lookup basis query).symm ▸
    (List.mem_map.mpr ⟨value.val, value.property, rfl⟩)⟩

/-- It suffices to compare the vertices that the outer policy compares.
    The transported decision reflects literal source vertex equality. -/
def compareVertices (injective : ∀ {a b}, lookup a = lookup b → a = b) (query : DemandTest ((Small).profile C) scope)
    (comparison : DecidableEq (Vertex (basis.map LiftTest) (LiftTest query))) :
    DecidableEq (Vertex basis query) :=
  fun first next => decidable_of_iff
    (vertex base lookup basis query first = vertex base lookup basis query next)
    ⟨fun same => Subtype.ext (packed_inj base lookup injective (congrArg Subtype.val same)),
      congrArg (vertex base lookup basis query)⟩

section Support

variable {arity : Arity J} (earlier : Context (Small) arity)
  (after : PrefixSupport C (OperationReindex.context base lookup earlier))

private theorem pull_basis_entry {query : DemandTest (base.profile C) arity.scope} (member : query ∈ after.basis) :
    ∃ written : DemandTest ((Small).profile C) arity.scope,
      DeclarativeRaw.PrefixAssumptions C earlier written ∧ LiftTest written = query := by
  obtain ⟨guard, exact⟩ := after.written query member
  let picked := OperationReindex.oldGuard base lookup earlier guard
  exact ⟨earlier.test C picked, ⟨picked, rfl⟩, (OperationReindex.context_test base lookup earlier guard).symm.trans exact⟩

/-- Lower the finite list of hypotheses through the actual optional
    fields. Source membership follows from an original guard address. -/
noncomputable def pullBasis : List (DemandTest ((Small).profile C) arity.scope) :=
  after.basis.attach.map fun entry => Classical.choose (pull_basis_entry base lookup earlier after entry.property)

theorem pullBasis_exact : (pullBasis base lookup earlier after).map LiftTest = after.basis := by
  unfold pullBasis
  rw [List.map_map]
  have mapEntry : (LiftTest ∘ (fun (entry : {query // query ∈ after.basis}) =>
      Classical.choose (pull_basis_entry base lookup earlier after entry.property))) = Subtype.val :=
    funext fun entry => (Classical.choose_spec (pull_basis_entry base lookup earlier after entry.property)).2
  rw [mapEntry]
  exact (List.attach_map_val (l := after.basis) (f := id)).trans (List.map_id _)

private theorem pulled_premise (query : DemandTest ((Small).profile C) arity.scope)
    (reads : query ∈ pullBasis base lookup earlier after) : DeclarativeRaw.PrefixAssumptions C earlier query := by
  obtain ⟨entry, _, same⟩ := List.mem_map.mp reads
  exact same ▸ (Classical.choose_spec (pull_basis_entry base lookup earlier after entry.property)).1

/-- Restrict an actual guard support. Its basis lifts to the original
    finite list in order. Each optional comparison is inherited at
    the exact query on the transported vocabulary. -/
noncomputable def pullSupport (injective : ∀ {a b}, lookup a = lookup b → a = b) : PrefixSupport C earlier where
  basis := pullBasis base lookup earlier after
  written := pulled_premise base lookup earlier after
  comparison query := (after.comparison (LiftTest query)).map fun available =>
    compareVertices base lookup (pullBasis base lookup earlier after) injective query
      (cast (congrArg (fun names => DecidableEq (Vertex names (LiftTest query)))
        (pullBasis_exact base lookup earlier after).symm) available)

theorem pullSupport_comparison_available (injective : ∀ {a b}, lookup a = lookup b → a = b)
    (query : DemandTest ((Small).profile C) arity.scope) :
    ((pullSupport base lookup earlier after injective).comparison query).isSome =
      (after.comparison (LiftTest query)).isSome :=
  Option.isSome_map

theorem pullSupport_exact (injective : ∀ {a b}, lookup a = lookup b → a = b)
    (query : DemandTest ((Small).profile C) arity.scope) :
    (pullSupport base lookup earlier after injective).CertifiedQuery query ↔ after.CertifiedQuery (LiftTest query) := by
  have comparison := pullSupport_comparison_available base lookup earlier after injective query
  have seen := (known_iff base lookup (pullBasis base lookup earlier after) injective query).symm
  rw [pullBasis_exact base lookup earlier after] at seen
  exact and_congr (Iff.of_eq (congrArg (fun yes : Bool => yes = true) comparison)) seen

end Support

/-- Restrict both local policy lookups. The outer policy still selects
    the basis and the comparison at each query. -/
noncomputable def pullPolicy (injective : ∀ {a b}, lookup a = lookup b → a = b)
    (after : DeclarativeRaw.Named.Source.GuardPolicy (sig := base) C) :
    DeclarativeRaw.Named.Source.GuardPolicy (sig := Small) C where
  earlier context := pullSupport base lookup context (after.earlier (OperationReindex.context base lookup context)) injective
  law op context := pullSupport base lookup context
    (after.law (operation base lookup op) (OperationReindex.context base lookup context)) injective

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.OperationReindex

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.RawPrefixRecovery

open Signature
open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj}
  (whole : Table SortLabel VarLabel Token Root Label) (visible : Root → Prop)

set_option hygiene false in
local notation "Smaller" => table whole visible
set_option hygiene false in
local notation "Include" => (fun root : {root : Root // visible root} => root.val)

variable (header : Table.Checked sorts whole)
  (policy : DeclarativeRaw.Named.Source.GuardPolicy (sig := header.signature) C)

private theorem header_unique (first next : Table.Checked sorts Smaller) : first = next :=
  Option.some.inj ((Table.check_replay sorts Smaller Assembly.classical Assembly.classical_complete first).symm.trans
    (Table.check_replay sorts Smaller Assembly.classical Assembly.classical_complete next))

/-- Every candidate checked header equals the restriction of the
    actual accepted header, by determinacy of the declaration reader. -/
noncomputable def synthesizedPolicy (candidate : Table.Checked sorts Smaller) :
    DeclarativeRaw.Named.Source.GuardPolicy (sig := candidate.signature) C :=
  cast (congrArg (fun next : Table.Checked sorts Smaller =>
    DeclarativeRaw.Named.Source.GuardPolicy (sig := next.signature) C)
    (header_unique whole visible (checkedHeader whole visible header) candidate))
    (OperationReindex.pullPolicy header.signature Include (fun same => Subtype.ext same) policy)

theorem synthesizedPolicy_at :
    synthesizedPolicy whole visible header policy (checkedHeader whole visible header) =
      OperationReindex.pullPolicy header.signature Include (fun same => Subtype.ext same) policy := rfl

section Actual

variable {sortEq : DecidableEq J.Obj} (original : Body (J := J) whole)
  {outer : ∀ header : Table.Checked sorts whole, DeclarativeRaw.Named.Source.GuardPolicy (sig := header.signature) C}
  (compiled : Independent.Compiled original sortEq Assembly.classical outer)

set_option hygiene false in
local notation "Policy" => synthesizedPolicy whole visible compiled.headers (outer compiled.headers)
set_option hygiene false in
local notation "LocalPolicy" => (Policy (checkedHeader whole visible compiled.headers))

theorem synthesized_reflects : RecoveredSource.ReflectsPolicy whole visible original compiled Policy := by
  have same := synthesizedPolicy_at whole visible compiled.headers (outer compiled.headers)
  constructor
  · intro arity context query accepted
    change ((LocalPolicy).earlier context).CertifiedQuery query
    rw [same]
    exact (OperationReindex.pullSupport_exact compiled.headers.signature Include context
      ((outer compiled.headers).earlier (OperationReindex.context compiled.headers.signature Include context))
      (fun same => Subtype.ext same) query).mpr accepted
  · intro op context query accepted
    change ((LocalPolicy).law op context).CertifiedQuery query
    rw [same]
    exact (OperationReindex.pullSupport_exact compiled.headers.signature Include context
      ((outer compiled.headers).law (OperationReindex.operation compiled.headers.signature Include op)
        (OperationReindex.context compiled.headers.signature Include context)) (fun same => Subtype.ext same) query).mpr accepted

variable (selection : LawSelection whole original)
  (closed : Closed whole visible original compiled selection)

set_option hygiene false in
local notation "Recovered" => recoverSource whole visible original compiled selection closed

/-- The full earlier source is accepted from the actual outer result
    and raw dependency closure, with the inherited policy synthesized. -/
noncomputable def compiledPrefix :
    Independent.Compiled ((Recovered).assembled whole visible original compiled selection).raw sortEq Assembly.classical Policy :=
  let earlier := (Recovered).assembled whole visible original compiled selection
  let guards := (Recovered).guards_from_original whole visible original compiled selection Policy
    (synthesized_reflects whole visible original compiled)
  ScopedSource.accepted whole visible earlier Policy guards

theorem compiler_replay :
    Independent.check ((Recovered).assembled whole visible original compiled selection).raw sortEq Assembly.classical Policy =
      some (compiledPrefix whole visible original compiled selection closed) :=
  (Recovered).compiler_replay_of_policy whole visible original compiled selection Policy
    (synthesized_reflects whole visible original compiled)

omit closed in
/-- Exact recoverability forces closure of every selected original
    clause. In particular a dependency outside the prefix obstructs
    the reconstruction even when all other clauses fit. -/
theorem closed_iff_recoverable :
    Closed whole visible original compiled selection ↔
      Nonempty (RecoveredSource whole visible original compiled selection) := by
  constructor
  · exact fun ready => ⟨recoverSource whole visible original compiled selection ready⟩
  · rintro ⟨recovered⟩
    constructor
    · intro op root uses
      have originalUse := (DependencyProvenance.compiler_domains_exact compiled.headers compiled.bodyRead compiled.result
        (OperationReindex.operation compiled.headers.signature Include op) root).mp uses
      have lifted : DependencyProvenance.context root
          (OperationReindex.context compiled.headers.signature Include (recovered.domains op).context) :=
        (recovered.domainTyped op).symm ▸ originalUse
      obtain ⟨selected, matched, _⟩ :=
        (DependencyProvenance.context_reindex compiled.headers.signature Include (recovered.domains op).context root).mp lifted
      exact matched ▸ selected.property
    · intro i d name root uses
      have originalUse := (DependencyProvenance.compiler_index_exact compiled.headers compiled.bodyRead compiled.result
        name.val root).mp uses
      let localLaw := HeaderInclusion.observation (recovered.indices name).checked
      have lifted : DependencyProvenance.equation root
          (OperationReindex.equation compiled.headers.signature Include localLaw) :=
        (recovered.indexTyped name).symm ▸ originalUse
      obtain ⟨selected, matched, _⟩ :=
        (DependencyProvenance.equation_reindex (base := compiled.headers.signature) Include localLaw root).mp lifted
      exact matched ▸ selected.property
    · intro name root side uses
      have originalUse := (DependencyProvenance.compiler_endpoint_exact compiled.headers compiled.bodyRead compiled.result
        name.val root side).mp uses
      let mentions (bundle : HeaderInclusion.CellData compiled.headers.signature) :=
        DependencyProvenance.equation root (bundle.2.2.equation side)
      have lifted := Eq.mpr (congrArg mentions (recovered.cellTyped name)) originalUse
      let cell := recovered.cells name
      let localLaw := (HeaderInclusion.cellData (cell.body.lower (checkedHeader whole visible compiled.headers))
        cell.checked cell.size).2.2.equation side
      change DependencyProvenance.equation root (OperationReindex.equation compiled.headers.signature Include localLaw) at lifted
      obtain ⟨selected, matched, _⟩ :=
        (DependencyProvenance.equation_reindex (base := compiled.headers.signature) Include localLaw root).mp lifted
      exact matched ▸ selected.property

end Actual

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.RawPrefixRecovery
