import CubicalLexicalConnectedNameMerges

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.AnchoredNames

open CutSource

variable {context : Presheaf.{0}} {n : Nat} {scope : Telescope context n} {decls : VariableDeclarations scope}

/-- Bare names and names with one written type ascription. -/
inductive AtomicName (n d : Nat)
  | bare (label : Nat)
  | typed (written : Expr .formation n d) (label : Nat)

namespace AtomicName

def term : AtomicName n scope.dimensionCount → CutSource scope decls
  | .bare label => .name label
  | .typed written label => .ascribeBuilt written (.name label)

def tree : AtomicName n d → SyntaxKey.Tree
  | .bare label => .atom label
  | .typed written label => .fork (SyntaxKey.exprTree written) (.atom label)

def encode (name : AtomicName n d) : Nat := name.tree.number

theorem encode_inj {first next : AtomicName n d} (same : first.encode = next.encode) :
    first = next := by
  have trees := SyntaxKey.Tree.number_inj same
  cases first <;> cases next
  · exact congrArg AtomicName.bare (SyntaxKey.Tree.atom.inj trees)
  · cases trees
  · cases trees
  · obtain ⟨written, label⟩ := SyntaxKey.Tree.fork.inj trees
    rw [(SyntaxKey.exprTree_eq _ _).mp written, SyntaxKey.Tree.atom.inj label]

def read (term : CutSource scope decls) :
    Option {name : AtomicName n scope.dimensionCount // name.term = term} :=
  match term with
  | .name label => some ⟨.bare label, rfl⟩
  | .ascribeBuilt written (.name label) => some ⟨.typed written label, rfl⟩
  | _ => none

theorem read_exact (name : AtomicName n scope.dimensionCount) :
    read (name.term (decls := decls)) = some ⟨name, rfl⟩ := by cases name <;> rfl

end AtomicName

variable {parameters : Presheaf.{0}} (names : AnchoredNames parameters) (host : Host)
variable (catalogue : LostEndpointCatalogue) (profile : PrincipalSelectionProfile (names.install host))
variable (offers : IdentityCatalogue) (tests : names.ParameterTests)

local notation "Base" => (names.repairedRules host catalogue profile offers tests)

abbrev AtomicDescendant (base : RootRelation) (source : CutSource scope decls) :=
  {name : AtomicName n scope.dimensionCount // ContextSteps base source name.term}

def atomicDescendants (source : CutSource scope decls) : List (AtomicDescendant Base source) :=
  (names.repairedDescendants host catalogue profile offers tests source).flatMap fun row =>
    (AtomicName.read row.val).toList.map fun named => ⟨named.val, named.property.symm ▸ row.property⟩

theorem atomicDescendants_exact (source : CutSource scope decls) (name : AtomicName n scope.dimensionCount) :
    (∃ row ∈ names.atomicDescendants host catalogue profile offers tests source, row.val = name) ↔
      ContextSteps Base source name.term := by
  constructor
  · rintro ⟨row, _, rfl⟩
    exact row.property
  · intro actual
    obtain ⟨row, listed, same⟩ :=
      (names.repairedDescendants_exact host catalogue profile offers tests source name.term).mpr actual
    have reads : AtomicName.read row.val = some ⟨name, same.symm⟩ := by
      obtain ⟨found, path⟩ := row
      dsimp only at same
      subst found
      exact name.read_exact
    exact ⟨_, List.mem_flatMap.mpr ⟨row, listed, List.mem_map.mpr ⟨_, Option.mem_toList.mpr reads, rfl⟩⟩, rfl⟩

variable (seeds : MergeSeedCatalogue)

/-- Every edge comes from two literal paths from one listed source.
An identity ascription can therefore place a bare name in the same
component as several different written annotations. -/
def atomicGraph (decls : VariableDeclarations scope) : List LabelGraph.Edge :=
  (seeds decls).flatMap fun origin =>
    let branches := names.atomicDescendants host catalogue profile offers tests origin
    branches.flatMap fun first => branches.map fun next => (first.val.encode, next.val.encode)

theorem atomicGraph_edge (decls : VariableDeclarations scope) (first next : Nat) :
    LabelGraph.Step (names.atomicGraph host catalogue profile offers tests seeds decls) first next ↔
    ∃ origin ∈ seeds decls, ∃ (one two : AtomicName n scope.dimensionCount),
      one.encode = first ∧ two.encode = next ∧
      ContextSteps Base origin one.term ∧ ContextSteps Base origin two.term := by
  constructor
  · intro edge
    obtain ⟨origin, listed, inside⟩ := List.mem_flatMap.mp edge
    obtain ⟨one, leftMem, right⟩ := List.mem_flatMap.mp inside
    obtain ⟨two, rightMem, paired⟩ := List.mem_map.mp right
    obtain ⟨leftCode, rightCode⟩ := Prod.mk.inj paired
    exact ⟨origin, listed, one.val, two.val, leftCode, rightCode, one.property, two.property⟩
  · rintro ⟨origin, listed, one, two, rfl, rfl, firstPath, laterPath⟩
    obtain ⟨first, firstMem, rfl⟩ :=
      (names.atomicDescendants_exact host catalogue profile offers tests origin one).mpr firstPath
    obtain ⟨next, nextMem, rfl⟩ :=
      (names.atomicDescendants_exact host catalogue profile offers tests origin two).mpr laterPath
    exact List.mem_flatMap.mpr ⟨origin, listed, List.mem_flatMap.mpr ⟨first, firstMem,
      List.mem_map.mpr ⟨next, nextMem, rfl⟩⟩⟩

theorem atomicGraph_symmetric (decls : VariableDeclarations scope)
    {first next : Nat} (edge : LabelGraph.Step (names.atomicGraph host catalogue profile offers tests seeds decls) first next) :
    LabelGraph.Step (names.atomicGraph host catalogue profile offers tests seeds decls) next first := by
  obtain ⟨origin, listed, one, two, firstKey, nextKey, onePath, twoPath⟩ :=
    (names.atomicGraph_edge host catalogue profile offers tests seeds decls first next).mp edge
  exact (names.atomicGraph_edge host catalogue profile offers tests seeds decls next first).mpr
    ⟨origin, listed, two, one, nextKey, firstKey, twoPath, onePath⟩

private theorem atomicWalk_carries_term (decls : VariableDeclarations scope) {first next : Nat}
    (walk : LabelGraph.Walk (names.atomicGraph host catalogue profile offers tests seeds decls) first next)
    {source : AtomicName n scope.dimensionCount} (starts : source.encode = first) :
    ∃ target : AtomicName n scope.dimensionCount, target.encode = next ∧
      SourceConversion Base (source.term (decls := decls)) target.term := by
  induction walk generalizing source with
  | refl => exact ⟨source, starts, .refl _⟩
  | @more first middle next edge rest ih =>
    obtain ⟨origin, listed, one, two, firstKey, nextKey, onePath, twoPath⟩ :=
      (names.atomicGraph_edge host catalogue profile offers tests seeds decls first middle).mp edge
    have aligned := AtomicName.encode_inj (starts.trans firstKey.symm)
    subst source
    obtain ⟨target, code, after⟩ := ih nextKey
    let before : SourceConversion Base origin one.term := onePath.lift id (fun step => .single (.inl step))
    let across : SourceConversion Base origin two.term := twoPath.lift id (fun step => .single (.inl step))
    exact ⟨target, code, before.reverse.trans (across.trans after)⟩

theorem atomicWalk_conversion {first next : AtomicName n scope.dimensionCount}
    (walk : LabelGraph.Walk (names.atomicGraph host catalogue profile offers tests seeds decls) first.encode next.encode) :
    SourceConversion Base (first.term (decls := decls)) next.term := by
  obtain ⟨target, code, path⟩ := names.atomicWalk_carries_term host catalogue profile offers tests seeds decls walk (source := first) rfl
  exact AtomicName.encode_inj code ▸ path

theorem namedWalk_atomic {written : Expr .formation n scope.dimensionCount} {first next : Nat}
    (walk : LabelGraph.Walk (names.namedGraph host catalogue profile offers tests seeds written decls) first next) :
    LabelGraph.Walk (names.atomicGraph host catalogue profile offers tests seeds decls)
      (AtomicName.typed written first).encode (AtomicName.typed written next).encode := by
  apply walk.lift (fun label => (AtomicName.typed written label).encode)
  intro left right edge
  obtain ⟨origin, listed, before, after⟩ :=
    (names.namedGraph_edge host catalogue profile offers tests seeds written left right).mp edge
  exact .single ((names.atomicGraph_edge host catalogue profile offers tests seeds decls _ _).mpr
    ⟨origin, listed, .typed written left, .typed written right, rfl, rfl, before, after⟩)

namespace LabelGraph

abbrev BareReach (edges : List Edge) (start : Nat) := {label : Nat // Walk edges start (2 * label)}

private def readBare {edges : List Edge} {start : Nat} (row : Reached edges start) : Option (BareReach edges start) :=
  if even : row.val % 2 = 0 then
    let label := row.val / 2
    have encoded : 2 * label = row.val := by
      have whole := Nat.mod_add_div row.val 2
      omega
    some ⟨label, encoded.symm ▸ row.property⟩
  else none

private def bares (edges : List Edge) (start : Nat) : List (BareReach edges start) :=
  (reachable edges start).filterMap readBare

private theorem bares_exact (edges : List Edge) (start label : Nat) :
    (∃ present ∈ bares edges start, present.val = label) ↔ Walk edges start (2 * label) := by
  constructor
  · rintro ⟨present, _, rfl⟩
    exact present.property
  · intro path
    obtain ⟨row, listed, equal⟩ := (reachable_exact edges start _).mpr path
    obtain ⟨key, reachable⟩ := row
    dsimp only at equal
    subst key
    have even : (2 * label) % 2 = 0 := by omega
    have quotient : 2 * label / 2 = label := by omega
    refine ⟨⟨label, path⟩, List.mem_filterMap.mpr ⟨⟨2 * label, reachable⟩, listed, ?_⟩, rfl⟩
    unfold readBare
    simp [even, quotient]

structure LeastBare (edges : List Edge) (start : Nat) where
  label : Nat
  reaches : Walk edges start (2 * label)
  minimal : ∀ other, Walk edges start (2 * other) → label ≤ other

/-- Bare names are preferred to annotated names in their component.
Choose the least bare label when one exists. -/
def leastBare (edges : List Edge) (start : Nat) : Option (LeastBare edges start) :=
  let choices := bares edges start
  if nonempty : choices = [] then none
  else
    let find := choices.minOn Subtype.val nonempty
    some ⟨find.val, find.property, fun other path => by
      obtain ⟨row, listed, rfl⟩ := (bares_exact edges start other).mpr path
      exact List.apply_minOn_le_of_mem listed⟩

theorem leastBare_present (edges : List Edge) (start : Nat) :
    (leastBare edges start).isSome = true ↔ ∃ label, Walk edges start (2 * label) := by
  constructor
  · intro ok
    obtain ⟨found, _⟩ := Option.isSome_iff_exists.mp ok
    exact ⟨found.label, found.reaches⟩
  · rintro ⟨label, path⟩
    obtain ⟨row, listed, _⟩ := (bares_exact edges start label).mpr path
    have nonempty : bares edges start ≠ [] := fun eq => List.not_mem_nil (eq ▸ listed)
    simp [leastBare, nonempty]

theorem leastBare_connected {edges : List Edge} {first next : Nat}
    (symmetric : ∀ {a b : Nat}, Step edges a b → Step edges b a)
    (walk : Walk edges first next) (before : LeastBare edges first) (after : LeastBare edges next) :
    before.label = after.label :=
  Nat.le_antisymm (before.minimal _ (walk.trans after.reaches))
    (after.minimal _ ((walk_reverse symmetric walk).trans before.reaches))

end LabelGraph

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.AnchoredNames
