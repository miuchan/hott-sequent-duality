import CubicalSignatureRecoveredPrefixInitiality

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.RawPrefixRecovery

open Signature
open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)
open OrderedUnion (StageOrder)

universe m

namespace GeneratedPrefixes

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m}
  {whole : Table SortLabel VarLabel Token Root Label} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}

/-- Addresses distinguish actual roots, raw indexed laws, and raw
    cells. Each cell retains both prescribed signed endpoints. -/
inductive Address (body : Body (J := J) whole) : Type m where
  | root (name : Root)
  | index {i : J.Obj} {d : Nat} (name : body.IndexLaw i d)
  | cell (name : body.Identity)

variable (body : Body (J := J) whole)
  {policy : ∀ checked : Table.Checked sorts whole, DeclarativeRaw.Named.Source.GuardPolicy (sig := checked.signature) C}
  (compiler : Independent.Compiled body sortEq Assembly.classical policy)

/-- An edge refers to the actual independently written source. The
    domain case uses the selected external choice of a checked root. -/
inductive Needs : Address body → Address body → Prop where
  | domain (op : compiler.headers.signature.Operation) {needed : Root}
      (uses : DependencyProvenance.domains needed (body.arguments (compiler.headers.rawOperation op))) :
      Needs (.root needed) (.root op.1)
  | index {i : J.Obj} {d : Nat} (name : body.IndexLaw i d) {needed : Root}
      (uses : DependencyProvenance.rawEquation needed (body.index name)) :
      Needs (.root needed) (.index name)
  | cell (name : body.Identity) (side : Bool) {needed : Root}
      (uses : DependencyProvenance.rawCellEndpoint needed (body.identity name) side) :
      Needs (.root needed) (.cell name)

/-- Closing a finite list of requested addresses follows each actual
    dependency. Cycles and arbitrary branching are allowed. -/
inductive Generated (requested : List (Address body)) : Address body → Prop where
  | offered {address} : address ∈ requested → Generated requested address
  | dependency {needed parent} : Needs body compiler needed parent →
      Generated requested parent → Generated requested needed

variable {body compiler}

theorem generated_mono {first next : List (Address body)}
    (includes : ∀ address, address ∈ first → address ∈ next)
    {address : Address body} (found : Generated body compiler first address) :
    Generated body compiler next address := by
  induction found with
  | offered present => exact .offered (includes _ present)
  | dependency needs _ ih => exact .dependency needs ih

theorem generated_least {requested : List (Address body)} {address : Address body}
    (found : Generated body compiler requested address) {P : Address body → Prop}
    (offered : ∀ name, name ∈ requested → P name)
    (closed : ∀ {needed parent}, Needs body compiler needed parent → P parent → P needed) :
    P address := by
  induction found with
  | offered member => exact offered _ member
  | dependency needs _ ih => exact closed needs ih

theorem generated_append {first next : List (Address body)} {address : Address body} :
    Generated body compiler (first ++ next) address ↔
      Generated body compiler first address ∨ Generated body compiler next address := by
  constructor
  · intro found
    apply generated_least found
    · intro name present
      rcases List.mem_append.mp present with one | two
      · exact .inl (.offered one)
      · exact .inr (.offered two)
    · intro needed parent needs prior
      rcases prior with one | two
      · exact .inl (.dependency needs one)
      · exact .inr (.dependency needs two)
  · rintro (one | two)
    · exact generated_mono (fun _ member => List.mem_append_left _ member) one
    · exact generated_mono (fun _ member => List.mem_append_right _ member) two

theorem generated_index_iff {requested : List (Address body)} {i d} (name : body.IndexLaw i d) :
    Generated body compiler requested (.index name) ↔ Address.index name ∈ requested := by
  constructor
  · intro chosen
    cases chosen with
    | offered member => exact member
    | dependency edge parent => cases edge
  · exact Generated.offered

theorem generated_cell_iff {requested : List (Address body)} (name : body.Identity) :
    Generated body compiler requested (.cell name) ↔ Address.cell name ∈ requested := by
  constructor
  · intro chosen
    cases chosen with
    | offered member => exact member
    | dependency edge parent => cases edge
  · exact Generated.offered

/-- Finite requests are ordered by inclusion. The compiler can take
    any request, independent of the order in which its clauses were written. -/
@[instance_reducible] def requestOrder (body : Body (J := J) whole) : StageOrder (List (Address body)) where
  le first next := ∀ name, name ∈ first → name ∈ next
  refl _ _ member := member
  trans first next key member := next key (first key member)
  initial := []

local instance : StageOrder (List (Address body)) := requestOrder body

variable (compiler) (request : List (Address body))

def visible (root : Root) : Prop := Generated body compiler request (.root root)

def selection : LawSelection whole body where
  index name := Address.index name ∈ request
  cell name := Address.cell name ∈ request

/-- The generated raw source is closed under its actual dependencies.
    The argument scope uses each visible root at its exact external choice. -/
theorem closed : Closed whole (visible compiler request) body compiler (selection request) where
  domains op _root found :=
    .dependency (.domain (OperationReindex.operation compiler.headers.signature
      (fun root : {root : Root // visible compiler request root} => root.val) op) found) op.1.property
  indices name _root found := .dependency (.index name.val found) (.offered name.property)
  cells name _root side found := .dependency (.cell name.val side found) (.offered name.property)

/-- This is the actual recovered compiler at a particular request,
    including its synthesized guard policy. -/
noncomputable def compiled :=
  compiledPrefix whole (visible compiler request) body compiler (selection request) (closed compiler request)

theorem compiler_exact :
    Independent.check
      ((recoverSource whole (visible compiler request) body compiler (selection request) (closed compiler request)).assembled
        whole (visible compiler request) body compiler (selection request)).raw sortEq Assembly.classical
      (synthesizedPolicy whole (visible compiler request) compiler.headers (policy compiler.headers)) =
      some (compiled compiler request) :=
  RawPrefixRecovery.compiler_replay whole (visible compiler request) body compiler (selection request) (closed compiler request)

/-- All finite requests form a directed family of actual accepted
    prefixes, with raw closure and rechecking derived for each. -/
def family : Models.Family (Index := List (Address body)) whole body compiler where
  visible request := visible compiler request
  selected := selection
  closed := closed compiler
  roots_mono increases _ found := generated_mono increases found
  indices_mono := by
    intro i j grows sort degree name found
    exact grows (.index name) found
  cells_mono grows name found := grows (.cell name) found

theorem cover : (family compiler).Covers where
  together first next :=
    ⟨first ++ next, fun _ member => List.mem_append_left _ member, fun _ member => List.mem_append_right _ member⟩
  roots root := ⟨[.root root], .offered (by simp)⟩
  indices name := ⟨[.index name], by simp [family, selection]⟩
  cells name := ⟨[.cell name], by simp [family, selection]⟩

theorem family_compiler_exact : (family compiler).compiledAt request = compiled compiler request := rfl

section Minimality

variable (keepsRoot : Root → Prop) (keepsLaw : LawSelection whole body)

def retained : Address body → Prop
  | .root root => keepsRoot root
  | .index name => keepsLaw.index name
  | .cell name => keepsLaw.cell name

omit request in
theorem retained_closed_iff :
    Closed whole keepsRoot body compiler keepsLaw ↔
      ∀ {needed parent}, Needs body compiler needed parent →
        retained keepsRoot keepsLaw parent → retained keepsRoot keepsLaw needed := by
  constructor
  · intro closed needed parent edge member
    cases edge with
    | domain op used =>
      let selected : (checkedHeader whole keepsRoot compiler.headers).signature.Operation :=
        ⟨⟨op.1, member⟩, op.2⟩
      exact closed.domains selected _ used
    | index name used => exact closed.indices ⟨name, member⟩ _ used
    | cell name side used => exact closed.cells ⟨name, member⟩ _ side used
  · intro closed
    refine ⟨?_, ?_, ?_⟩
    · intro op root found
      exact closed (.domain (OperationReindex.operation compiler.headers.signature
        (fun root : {name : Root // keepsRoot name} => root.val) op) found) op.1.property
    · intro i d name root found
      exact closed (.index name.val found) name.property
    · intro name root side found
      exact closed (.cell name.val side found) name.property

theorem minimal (available : Nonempty (RecoveredSource whole keepsRoot body compiler keepsLaw))
    (requests : ∀ name, name ∈ request → retained keepsRoot keepsLaw name)
    {name : Address body} (inGenerated : Generated body compiler request name) : retained keepsRoot keepsLaw name := by
  have closed := (closed_iff_recoverable whole keepsRoot body compiler keepsLaw).mpr available
  exact generated_least inGenerated requests ((retained_closed_iff compiler keepsRoot keepsLaw).mp closed)

omit keepsRoot keepsLaw in
/-- An address is forced precisely when it belongs to every exact
    recoverable prefix that retains the requested original addresses. -/
theorem forced_iff {name : Address body} :
    Generated body compiler request name ↔
      ∀ (roots : Root → Prop) (laws : LawSelection whole body),
        Nonempty (RecoveredSource whole roots body compiler laws) →
        (∀ address, address ∈ request → retained roots laws address) → retained roots laws name := by
  constructor
  · intro generated roots laws available requested
    exact minimal compiler request roots laws available requested generated
  · intro forced
    have available : Nonempty (RecoveredSource whole (visible compiler request) body compiler (selection request)) :=
      ⟨recoverSource whole (visible compiler request) body compiler (selection request) (closed compiler request)⟩
    have contains : ∀ address, address ∈ request → retained (visible compiler request) (selection request) address := by
      intro address written
      cases address with
      | root root => exact .offered written
      | index name => exact written
      | cell name => exact written
    have actual := forced (visible compiler request) (selection request) available contains
    cases name with
    | root root => exact actual
    | index name => exact .offered actual
    | cell name => exact .offered actual

end Minimality

section FiniteFields

private theorem singleton_unfold {parent member : Address body} :
    Generated body compiler [parent] member ↔
      member = parent ∨ ∃ child, Needs body compiler child parent ∧ Generated body compiler [child] member := by
  constructor
  · intro found
    induction found with
    | offered listed => exact .inl (List.mem_singleton.mp listed)
    | @dependency needed current edge _ ih =>
      rcases ih with already | ⟨child, first, later⟩
      · exact .inr ⟨needed, already ▸ edge, .offered (by simp)⟩
      · exact .inr ⟨child, first, .dependency edge later⟩
  · rintro (rfl | ⟨child, first, later⟩)
    · exact Generated.offered (by simp)
    · exact generated_least later
        (fun name listed => (List.mem_singleton.mp listed).symm ▸ Generated.dependency first (Generated.offered (by simp)))
        (fun edge path => Generated.dependency edge path)

/-- For an explicitly finite table of immediate dependencies the
    recursive enumeration uses exactly its actual edges. -/
structure FiniteFieldTable where
  fields : Address body → List (Address body)
  exact : ∀ parent child, child ∈ fields parent ↔ Needs body compiler child parent

variable (fields : FiniteFieldTable compiler) (descending : WellFounded (Needs body compiler))

private def stepAddresses (parent : Address body)
    (before : (child : Address body) → Needs body compiler child parent → List (Address body)) :
    List (Address body) :=
  parent :: (fields.fields parent).attach.flatMap fun child =>
    before child.val ((fields.exact parent child.val).mp child.property)

noncomputable def descendants (parent : Address body) : List (Address body) :=
  descending.fix (stepAddresses compiler fields) parent

private theorem descendants_eq (parent : Address body) :
    descendants compiler fields descending parent =
      parent :: (fields.fields parent).attach.flatMap (fun child => descendants compiler fields descending child.val) :=
  WellFounded.fix_eq descending (stepAddresses compiler fields) parent

/-- The returned list represents the entire finite transitive
    dependency closure, with the original declaration addresses. -/
theorem descendants_exact (parent member : Address body) :
    member ∈ descendants compiler fields descending parent ↔ Generated body compiler [parent] member := by
  apply descending.induction parent
  intro parent ih
  rw [descendants_eq]
  refine Iff.trans ?_ (singleton_unfold (compiler := compiler)).symm
  constructor
  · intro listed
    rcases List.mem_cons.mp listed with named | nested
    · exact .inl named
    · obtain ⟨child, _, present⟩ := List.mem_flatMap.mp nested
      have earlier := (fields.exact parent child.val).mp child.property
      exact .inr ⟨child.val, earlier, (ih child.val earlier).mp present⟩
  · rintro (rfl | ⟨child, earlier, found⟩)
    · exact List.mem_cons.mpr (.inl rfl)
    · let selected : {name : Address body // name ∈ fields.fields parent} := ⟨child, (fields.exact parent child).mpr earlier⟩
      exact List.mem_cons.mpr (.inr (List.mem_flatMap.mpr
        ⟨selected, List.mem_attach _ selected, (ih child earlier).mpr found⟩))

noncomputable def closureList (request : List (Address body)) : List (Address body) :=
  request.flatMap (descendants compiler fields descending)

theorem closureList_exact (request : List (Address body)) (member : Address body) :
    member ∈ closureList compiler fields descending request ↔ Generated body compiler request member := by
  induction request with
  | nil =>
    constructor
    · intro listed
      cases listed
    · intro found
      exact False.elim (generated_least found (P := fun _ => False) (fun _ none => by cases none) (fun _ impossible => impossible))
  | cons parent tail ih =>
    change member ∈ (descendants compiler fields descending parent ++ closureList compiler fields descending tail) ↔
      Generated body compiler ([parent] ++ tail) member
    exact List.mem_append.trans ((or_congr (descendants_exact compiler fields descending parent member) ih).trans
      (generated_append (compiler := compiler)).symm)

end FiniteFields

section ModelConsequences

variable {X Y : Diagram.{m,m,m} J}

/-- Each test is made on the compiled prefix generated by its actual
    requests. They jointly detect fullness of the original model. -/
theorem full_iff_requests (rows : Models.Rows (C := C) compiler.headers.signature X) :
    Models.Full compiler.result.certificate.lower rows ↔
      ∀ requested, Models.Full (compiled compiler requested).result.certificate.lower
        ((family compiler).restrict requested rows) :=
  (family compiler).full_iff (cover compiler) rows

theorem glue_requested_models (rows : (family compiler).CoherentRows X)
    (full : ∀ requested, Models.Full (compiled compiler requested).result.certificate.lower (rows.atLevel requested)) :
    ∃ target : Models.Rows (C := C) compiler.headers.signature X,
      Models.Full compiler.result.certificate.lower target ∧
      (∀ requested, (family compiler).restrict requested target = rows.atLevel requested) ∧
      ∀ other : Models.Rows (C := C) compiler.headers.signature X,
        (∀ requested, (family compiler).restrict requested other = rows.atLevel requested) → other = target :=
  Models.Family.CoherentRows.exists_unique_full (family compiler) (cover compiler) rows full

variable {origin : List (Address body)}
  (assigned : Models.Rows (C := C) ((family compiler).signatureAt origin) X)

/-- The generated family has its actual relative free comparison
    into any compatible full family, including varying carriers. -/
theorem varying_initial (target : (family compiler).SeededFamily assigned) :
    ∃ canonical : Models.Family.SeededFamily.Hom ((family compiler).freeFamily assigned) target,
      ∀ other : Models.Family.SeededFamily.Hom ((family compiler).freeFamily assigned) target, other = canonical :=
  ⟨(family compiler).initialMap assigned target, (family compiler).initialMap_unique assigned target⟩

theorem generated_whole_cocone (target : (family compiler).WholeModel assigned)
    (cocone : Models.Family.SeededFamily.Hom ((family compiler).freeFamily assigned) target.restricted) :
    ∃ canonical : Models.Family.WholeModel.Hom ((family compiler).freeWhole assigned) target,
      ((family compiler).freeCocone assigned).comp canonical.restrict = cocone ∧
      ∀ other : Models.Family.WholeModel.Hom ((family compiler).freeWhole assigned) target, other = canonical :=
  (family compiler).cocone_initial assigned target cocone

end ModelConsequences

end GeneratedPrefixes

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.RawPrefixRecovery
