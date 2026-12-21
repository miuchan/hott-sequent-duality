import CubicalSignatureAdaptiveAppendChains

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction.AdaptiveSequential.BranchMerge

open Signature LedgerIteration ConstructorCharts
open DeclarativeRaw
open DeclarativeRaw.Named (Names)
open PointwiseCompiler (EquationReading)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}

set_option hygiene false in
local notation "StageType" => Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq

variable {earlier : StageType} {I : Type m} (branches : I → Step earlier)


abbrev blocks (branch : I) := (branches branch).request.table
abbrev table := PointwiseAppend.IndexedBatch.table (blocks branches)

def freshInclusion (branch : I) : RawInclusion (blocks branches branch) (table branches) where
  name label := (⟨branch, label.1⟩, label.2)
  apply := PointwiseAppend.IndexedBatch.rawOperation (blocks branches) branch
  layout := PointwiseAppend.IndexedBatch.raw_layout (blocks branches) branch
  lookup := PointwiseAppend.IndexedBatch.raw_lookup (blocks branches) branch

def branchInclusion (branch : I) :
    RawInclusion (Table.append earlier.table (blocks branches branch)) (Table.append earlier.table (table branches)) :=
  (freshInclusion branches branch).underOriginal earlier.table

/-- The joint raw clauses retain each branch address and reindex
    its old and local constructor references into the joint table. -/
def additions : Additions (J := J) earlier.table (table branches) where
  arguments op := (branchInclusion branches op.1.1).domains ((branches op.1.1).addition.arguments ⟨op.1.2,op.2⟩)
  IndexLaw i d := (branch : I) × (branches branch).addition.IndexLaw i d
  index address := (branchInclusion branches address.1).equation ((branches address.1).addition.index address.2)
  Identity := (branch : I) × (branches branch).addition.Identity
  identity address := (branchInclusion branches address.1).cell ((branches address.1).addition.identity address.2)

def jointHeaders : Table.Checked sorts (table branches) :=
  ⟨fun address => (branches address.1).headers.declarations address.2⟩

def jointRequest : Request earlier where
  Root := (branch : I) × (branches branch).request.Root
  Label := (branch : I) × (branches branch).request.Label
  table := table branches
  headers := jointHeaders branches
  addition := additions branches

def branchLabel (branch : I) :
    earlier.Label ⊕ (branches branch).request.Label → earlier.Label ⊕ ((i : I) × (branches i).request.Label)
  | .inl original => .inl original
  | .inr name => .inr ⟨branch, name⟩

set_option hygiene false in
local notation "CommonHeader" => earlier.compiled.headers
set_option hygiene false in
local notation "FreshHeader" => jointHeaders branches
set_option hygiene false in
local notation "WideTable" => Table.append earlier.table (table branches)
set_option hygiene false in
local notation "WideHeader" => Table.appendChecked earlier.table (table branches) sorts CommonHeader FreshHeader
set_option hygiene false in
local notation "NewBody" => additions branches
set_option hygiene false in
local notation "Solver" => Assembly.classical
set_option hygiene false in
local notation "Complete" => Assembly.classical_complete

def includedRoot (i : I) : (branches i).next.signature.Constructor → (WideHeader).signature.Constructor
  | .inl original => .inl original
  | .inr root => .inr ⟨i, root⟩

theorem prepared_name_lookup (i : I) (name : earlier.Label ⊕ (branches i).request.Label) :
    (WideTable).names.lookup (branchLabel branches i name) =
      ((branches i).next.table.names.lookup name).map (includedRoot branches i) := by
  cases name with
  | inl name =>
    change (earlier.table.names.lookup name).map Sum.inl =
      ((earlier.table.names.lookup name).map Sum.inl).map (includedRoot branches i)
    cases earlier.table.names.lookup name <;> rfl
  | inr name =>
    change (((branches i).request.table.names.lookup name).map (Sigma.mk i)).map Sum.inr =
      (((branches i).request.table.names.lookup name).map Sum.inr).map (includedRoot branches i)
    cases (branches i).request.table.names.lookup name <;> rfl

theorem prepared_table (i : I) :
    (branches i).next.table =
      HeaderInclusion.table (target := WideTable) (branches i).next.table.names (includedRoot branches i) := by
  change Table.mk _ _ = Table.mk _ _
  apply congrArg (Table.mk _)
  funext root
  cases root <;> rfl

private theorem checked_ext {O OL : Type m} {table : Table SortLabel VarLabel Token O OL}
    {one two : Table.Checked sorts table} (same : ∀ root, one.declarations root = two.declarations root) : one = two := by
  cases one
  cases two
  exact congrArg Table.Checked.mk (funext same)

private theorem checked_cast {O OL : Type m} {first next : Table SortLabel VarLabel Token O OL}
    (same : first = next) (checked : Table.Checked sorts first) (root : O) :
    HEq ((cast (congrArg (Table.Checked sorts) same) checked).declarations root) (checked.declarations root) := by
  cases same
  rfl

theorem prepared_header (i : I) :
    cast (congrArg (Table.Checked sorts) (prepared_table branches i)) (branches i).next.compiled.headers =
      HeaderInclusion.checked WideHeader (branches i).next.table.names (includedRoot branches i) := by
  apply checked_ext
  intro root
  apply eq_of_heq
  refine (checked_cast (prepared_table branches i) (branches i).next.compiled.headers root).trans ?_
  cases root <;> rfl

theorem prepared_raw (i : I) :
    RawInclusion.retagSource (prepared_table branches i) (branchInclusion branches i) =
      HeaderInclusion.rawInclusion (target := WideTable) (branches i).next.table.names
        (includedRoot branches i) (branchLabel branches i) (prepared_name_lookup branches i) := by
  apply RawInclusion.retag_extensional
  · funext name
    rcases name with ⟨root | root, tokens⟩ <;> rfl
  · intro op
    let same := prepared_table branches i
    have roots := RawInclusion.rawOperation_cast_root same op
    have choices := RawInclusion.rawOperation_cast_choice same op
    apply Sigma.ext
    · rcases op with ⟨root | root, choice⟩
      all_goals exact congrArg (includedRoot branches i) roots.symm
    · rcases op with ⟨root | root, choice⟩
      all_goals exact choices.symm

/-- The target's checked header is available before any combined
    scope or guard proof. This restriction uses that same candidate. -/
theorem prepared_agreement (i : I) :
    HeaderInclusion.Agreement (branches i).next.compiled.headers WideHeader
      (includedRoot branches i) (branchLabel branches i) (branches i).next.table.names
      (prepared_name_lookup branches i) (branchInclusion branches i) :=
  ⟨prepared_table branches i, prepared_header branches i, prepared_raw branches i⟩

section Replay

variable {Old New OL NL : Type m} {before : Table SortLabel VarLabel Token Old OL}
  {after : Table SortLabel VarLabel Token New NL} {hBefore : Table.Checked sorts before}
  {hAfter : Table.Checked sorts after} {root : Old → New} {label : OL → NL} {names : Names OL Old}
  {lookup : ∀ name, after.names.lookup (label name) = (names.lookup name).map root}
  {included : RawInclusion before after}
  (agreement : HeaderInclusion.Agreement hBefore hAfter root label names lookup included)

include agreement in
private theorem widenedDomain {layout arity} (fit : Layout.Fits J layout arity)
    (raw : Domains (J := J) before layout) {named : DeclarativeRaw.Named.Telescope VarLabel hBefore.names arity}
    (lowered : raw.lower hBefore sortEq Solver fit = some named) (certificate : named.Checked) :
    ∃ next : DeclarativeRaw.Named.Telescope VarLabel hAfter.names arity,
      (included.domains raw).lower hAfter sortEq Solver fit = some next ∧ Nonempty next.Checked := by
  rcases agreement with ⟨same, read, namesExact⟩
  subst before
  dsimp only [cast_eq, RawInclusion.retagSource] at read namesExact
  subst hBefore included
  let next := HeaderInclusion.namedTelescope hAfter names root label lookup named
  obtain ⟨compiled, _, _⟩ := DeclarativeRaw.Named.Telescope.check_of_reads sortEq Solver Complete
    (HeaderInclusion.namedTelescope_reads hAfter names root label lookup certificate.reads)
  exact ⟨next, HeaderInclusion.lower_telescope_replay hAfter names root label lookup sortEq Solver Complete
    fit raw named lowered, ⟨compiled⟩⟩

include agreement in
private theorem widenedIndex {i d} (raw : Equation (J := J) before i d)
    {named : DeclarativeRaw.Named.Equation VarLabel hBefore.names i d}
    (lowered : raw.lower hBefore sortEq = some named) (certificate : named.Checked) :
    ∃ next : DeclarativeRaw.Named.Equation VarLabel hAfter.names i d,
      (included.equation raw).lower hAfter sortEq = some next ∧ Nonempty next.Checked := by
  rcases agreement with ⟨same, read, namesExact⟩
  subst before
  dsimp only [cast_eq, RawInclusion.retagSource] at read namesExact
  subst hBefore included
  obtain ⟨reading, rfl⟩ := EquationReading.reflect (HeaderInclusion.checked hAfter names root) sortEq lowered
  let next := HeaderInclusion.replayObservation hAfter names root label lookup reading
  exact ⟨EquationReading.print hAfter next, EquationReading.lower hAfter sortEq next,
    ⟨HeaderInclusion.replayEquation hAfter names root label lookup reading certificate⟩⟩

include agreement in
private theorem widenedCell (raw : Cell (J := J) before) (certificate : (raw.lower hBefore).Checked) :
    Nonempty (((included.cell raw).lower hAfter).Checked) := by
  rcases agreement with ⟨same, read, namesExact⟩
  subst before
  dsimp only [cast_eq, RawInclusion.retagSource] at read namesExact
  subst hBefore included
  exact ⟨HeaderInclusion.replayCell hAfter names root label lookup raw certificate⟩

include agreement sortEq in
private theorem widenedCellSize (raw : Cell (J := J) before) (old : (raw.lower hBefore).Checked)
    (oldSize : (hBefore.signature.head old.op.val).cube = raw.dimension + 1)
    (actual : ((included.cell raw).lower hAfter).Checked) :
    (hAfter.signature.head actual.op.val).cube = (included.cell raw).dimension + 1 := by
  rcases agreement with ⟨same, read, namesExact⟩
  subst before
  dsimp only [cast_eq, RawInclusion.retagSource] at read namesExact
  subst hBefore included
  have sameScope := HeaderInclusion.checked_cell hAfter names root label lookup sortEq Solver Complete raw old actual
  exact (congrArg (fun checked : (((HeaderInclusion.rawInclusion (target := after) names root label lookup).cell raw).lower hAfter).Checked =>
    (hAfter.signature.head checked.op.val).cube) sameScope).trans oldSize

variable {body : Body (J := J) before}
  {named : DeclarativeRaw.Named.Source VarLabel hBefore.names}
  (lowered : body.lower hBefore sortEq Solver = some named)
  (certificate : named.Scoped)

include lowered certificate in
private theorem sourceDomain (op : hBefore.signature.Operation) :
    ∃ source : DeclarativeRaw.Named.Telescope VarLabel hBefore.names (hBefore.signature.head op).inputs,
      (body.arguments (hBefore.rawOperation op)).lower hBefore sortEq Solver (hBefore.inputFit op) = some source ∧
        Nonempty source.Checked := by
  obtain ⟨arguments, _, readings, _, exactNamed⟩ := body.lower_exact hBefore sortEq Solver lowered
  subst named
  exact ⟨arguments op, readings op, ⟨certificate.arguments op⟩⟩

include lowered certificate in
private theorem sourceIndex {i d} (name : body.IndexLaw i d) :
    ∃ source : DeclarativeRaw.Named.Equation VarLabel hBefore.names i d,
      (body.index name).lower hBefore sortEq = some source ∧ Nonempty source.Checked := by
  obtain ⟨_, laws, _, readings, exactNamed⟩ := body.lower_exact hBefore sortEq Solver lowered
  subst named
  exact ⟨laws ⟨i, d, name⟩, readings ⟨i, d, name⟩, ⟨certificate.indices ⟨i, d, name⟩⟩⟩

include lowered certificate in
private theorem sourceCell (name : body.Identity) : Nonempty (((body.identity name).lower hBefore).Checked) := by
  obtain ⟨_, _, _, _, exactNamed⟩ := body.lower_exact hBefore sortEq Solver lowered
  subst named
  exact ⟨certificate.cells name⟩

private theorem sourceCellSize (found : named.Scoped)
    (guards : AdaptiveGuards.Scoped.Conditions found.directShape C) (name : body.Identity) (bodyRead : body.lower hBefore sortEq Solver = some named) :
    ∃ parsed : ((body.identity name).lower hBefore).Checked,
      (hBefore.signature.head parsed.op.val).cube = (body.identity name).dimension + 1 := by
  obtain ⟨_, _, _, _, exactNamed⟩ := body.lower_exact hBefore sortEq Solver bodyRead
  subst named
  exact ⟨found.cells name, guards.2.2.1 name⟩

end Replay

private theorem indexed_index_ready (address : (i : J.Obj) × (d : Nat) × (NewBody).IndexLaw i d) :
    Nonempty (NewRead.EquationResult CommonHeader FreshHeader NewBody sortEq address) := by
  rcases address with ⟨sort, dim, block, name⟩
  let source := branches block
  obtain ⟨_, lowered, ⟨certificate⟩⟩ := sourceIndex source.next.compiled.read source.next.compiled.scope
    (Sum.inr name)
  obtain ⟨named, lowered, ⟨certificate⟩⟩ := widenedIndex (prepared_agreement branches block)
    (source.next.body.index (Sum.inr name)) lowered certificate
  exact ⟨⟨named, lowered, certificate⟩⟩

private theorem indexed_cell_ready (address : (NewBody).Identity) :
    Nonempty ((((NewBody).identity address).lower WideHeader).Checked) := by
  rcases address with ⟨block, name⟩
  let source := branches block
  obtain ⟨certificate⟩ := sourceCell source.next.compiled.read source.next.compiled.scope (Sum.inr name)
  exact widenedCell (prepared_agreement branches block) (source.next.body.identity (Sum.inr name)) certificate

theorem prepared_cell_size (address : (NewBody).Identity)
    (actual : (((NewBody).identity address).lower WideHeader).Checked) :
    ((WideHeader).signature.head actual.op.val).cube = ((NewBody).identity address).dimension + 1 := by
  rcases address with ⟨block, name⟩
  let source := branches block
  obtain ⟨parsed, size⟩ := sourceCellSize source.next.compiled.scope source.next.compiled.guards (Sum.inr name) source.next.compiled.read
  exact widenedCellSize (sortEq := sortEq) (prepared_agreement branches block) (source.next.body.identity (Sum.inr name)) parsed size actual

private theorem castOperation_shape {Label : Type m} {one two : Label → Declaration J}
    (same : one = two) (op : (Signature.mk Label one).Operation) :
    cast (congrArg Signature.Operation (congrArg (Signature.mk Label) same)) op =
      ⟨op.1, cast (congrArg Declaration.Instance (congrFun same op.1)) op.2⟩ := by
  cases same
  cases op
  rfl

private theorem includedFresh (block : I) (root : (branches block).request.Root)
    (choice : ((branches block).headers.signature.declare root).Instance) :
    OperationReindex.operation (WideHeader).signature (includedRoot branches block)
      (cast (congrArg Signature.Operation (prepared_agreement branches block).signature_eq)
        (⟨Sum.inr root, choice⟩ : (branches block).next.signature.Operation)) =
      newTyped CommonHeader FreshHeader ⟨⟨block, root⟩, choice⟩ := by
  let same := (prepared_agreement branches block).signature_eq
  let declared := eq_of_heq (Signature.mk.inj same).2
  exact congrArg (OperationReindex.operation (WideHeader).signature (includedRoot branches block))
    (castOperation_shape declared (⟨Sum.inr root, choice⟩ : (branches block).next.signature.Operation))

private theorem raw_domain_read (block : I) (raw : (branches block).next.table.RawOperation)
    (fresh : ∃ root, raw.1 = Sum.inr root) :
    HEq ((Body.append earlier.table (table branches) earlier.body NewBody).arguments
      ((branchInclusion branches block).apply raw))
      ((branchInclusion branches block).domains ((branches block).next.body.arguments raw)) := by
  rcases raw with ⟨root | root, label⟩
  · obtain ⟨_, impossible⟩ := fresh
    cases impossible
  · rfl

private theorem domain_lower_heq {one two : Layout.{m}} (sameLayout : one = two)
    {arity : Arity J} (prior : Layout.Fits J one arity) (after : Layout.Fits J two arity)
    {raw : Domains (J := J) WideTable one} {widened : Domains (J := J) WideTable two}
    (same : HEq raw widened)
    {named : DeclarativeRaw.Named.Telescope VarLabel (WideHeader).names arity}
    (lowered : raw.lower WideHeader sortEq Solver prior = some named) :
    widened.lower WideHeader sortEq Solver after = some named := by
  cases sameLayout
  cases same
  have fit : after = prior := Subsingleton.elim _ _
  cases fit
  exact lowered

private theorem indexed_domain_ready (operation : (FreshHeader).signature.Operation) :
    Nonempty (NewRead.DomainResult CommonHeader FreshHeader NewBody sortEq Solver operation) := by
  rcases operation with ⟨⟨block, root⟩, choice⟩
  let source := branches block
  let one : source.next.signature.Operation := ⟨Sum.inr root, choice⟩
  let fresh : (FreshHeader).signature.Operation := ⟨⟨block, root⟩, choice⟩
  let target := newTyped CommonHeader FreshHeader fresh
  let sourceRaw := source.next.compiled.headers.rawOperation one
  let targetRaw := (WideHeader).rawOperation target
  let inclusion := branchInclusion branches block
  let rule := prepared_agreement branches block
  have sameRaw : targetRaw = inclusion.apply sourceRaw :=
    (congrArg (WideHeader).rawOperation (includedFresh branches block root choice)).symm.trans
      (rule.raw_operation one)
  have fromThisBranch : ∃ root, sourceRaw.1 = Sum.inr root := ⟨root, rfl⟩
  have sameLayout : source.next.table.rawLayout sourceRaw = (WideTable).rawLayout targetRaw :=
    (inclusion.layout sourceRaw).symm.trans (congrArg (WideTable).rawLayout sameRaw.symm)
  have sameArguments : HEq (inclusion.domains (source.next.body.arguments sourceRaw))
      (newDomain CommonHeader FreshHeader NewBody fresh) := by
    refine (raw_domain_read branches block sourceRaw fromThisBranch).symm.trans ?_
    exact (HeaderInclusion.body_arguments_heq (Body.append earlier.table (table branches) earlier.body NewBody)
      sameRaw.symm).trans (heq_of_eq (newDomain_eq CommonHeader FreshHeader NewBody earlier.body fresh))
  obtain ⟨oldNamed, oldLower, ⟨oldScope⟩⟩ := sourceDomain source.next.compiled.read source.next.compiled.scope one
  obtain ⟨newNamed, newLower, ⟨newScope⟩⟩ := widenedDomain rule (source.next.compiled.headers.inputFit one)
    (source.next.body.arguments sourceRaw) oldLower oldScope
  have actual := domain_lower_heq branches sameLayout (source.next.compiled.headers.inputFit one)
    ((WideHeader).inputFit target) sameArguments newLower
  exact ⟨⟨newNamed, actual, newScope⟩⟩

/-- Assemble all ordinary domain, index, and cell readings from the
    already checked independent branch sources, prior to guard checks. -/
noncomputable def preparedReads : NewRead CommonHeader FreshHeader NewBody sortEq Solver :=
  let domain := fun op => Classical.choice (indexed_domain_ready branches op)
  let index := fun address => Classical.choice (indexed_index_ready branches address)
  ⟨fun op => (domain op).named, fun op => (domain op).lowered, fun op => (domain op).checked,
    fun address => (index address).named, fun address => (index address).lowered, fun address => (index address).checked,
    fun cell => Classical.choice (indexed_cell_ready branches cell)⟩


/-- The checked scope is constructed from the branches themselves. -/
noncomputable def jointScope :=
  scopedAppend earlier (jointHeaders branches) (additions branches) (preparedReads branches)

set_option hygiene false in
local notation "ScopeType" => ScopedPackage CommonHeader FreshHeader NewBody sortEq Solver earlier.body
set_option hygiene false in
local notation "Whole" => jointScope branches
set_option hygiene false in
local notation "Scope" => (Whole).scope
set_option hygiene false in
local notation "Base" => (WideHeader).signature
set_option hygiene false in
local notation "OldRoot" => (Sum.inl : earlier.Root → (Base).Constructor)
set_option hygiene false in
local notation "Lift(" branch ")" => includedRoot branches branch

abbrev branchView (branch : I) := OperationReindex.indexed Base (Lift(branch))

theorem read_branch_signature (branch : I) : (branches branch).next.signature = branchView branches branch :=
  (prepared_agreement branches branch).signature_eq

private def castDomains {first next : Signature J} (same : first = next) (domains : Signature.Domains first) :
    Signature.Domains next := same ▸ domains

noncomputable def branchDomains (branch : I) : Signature.Domains (branchView branches branch) :=
  castDomains (read_branch_signature branches branch) (branches branch).next.compiled.scope.domains

theorem old_domain (op : earlier.signature.Operation) :
    (Scope).domains.context (OperationReindex.operation Base OldRoot op) =
      OperationReindex.context Base OldRoot (earlier.written.domains.context op) :=
  original_domains_exact earlier FreshHeader NewBody (preparedReads branches) op

section ScopedDomains

variable {Old New OL NL : Type m}
  {firstTable : Table SortLabel VarLabel Token Old OL} {nextTable : Table SortLabel VarLabel Token New NL}
  {oldHeader : Table.Checked sorts firstTable} {newHeader : Table.Checked sorts nextTable}
  {root : Old → New} {label : OL → NL} {names : Names OL Old}
  {lookup : ∀ name, nextTable.names.lookup (label name) = (names.lookup name).map root}
  {included : RawInclusion firstTable nextTable}
  (alignment : HeaderInclusion.Agreement oldHeader newHeader root label names lookup included)
  {oldBody : Body (J := J) firstTable} {newBody : Body (J := J) nextTable}
  {oldNamed : Named.Source VarLabel oldHeader.names} {newNamed : Named.Source VarLabel newHeader.names}
  (oldRead : oldBody.lower oldHeader sortEq Assembly.classical = some oldNamed)
  (newRead : newBody.lower newHeader sortEq Assembly.classical = some newNamed)
  (originalScope : oldNamed.Scoped) (targetScope : newNamed.Scoped)

include oldRead newRead in
private theorem scoped_domain (op : (OperationReindex.indexed newHeader.signature root).Operation)
    (rawEq : HEq (newBody.arguments (newHeader.rawOperation (OperationReindex.operation newHeader.signature root op)))
      (included.domains (oldBody.arguments
        (oldHeader.rawOperation (cast (congrArg Signature.Operation alignment.signature_eq.symm) op))))) :
    targetScope.domains.context (OperationReindex.operation newHeader.signature root op) =
      OperationReindex.context newHeader.signature root
        ((castDomains alignment.signature_eq originalScope.domains).context op) := by
  rcases alignment with ⟨same, read, includedEq⟩
  subst firstTable
  dsimp only [cast_eq, RawInclusion.retagSource] at read includedEq
  subst oldHeader included
  let initial := HeaderInclusion.checked newHeader names root
  let current := OperationReindex.operation newHeader.signature root op
  let parsed := oldBody.arguments (initial.rawOperation op)
  let widened := (HeaderInclusion.rawInclusion (target := nextTable) names root label lookup).domains parsed
  have precise : newBody.arguments (newHeader.rawOperation current) = widened := eq_of_heq rawEq
  obtain ⟨oldArguments, _, oldEach, _, oldExact⟩ := oldBody.lower_exact initial sortEq Assembly.classical oldRead
  obtain ⟨newArguments, _, newEach, _, newExact⟩ := newBody.lower_exact newHeader sortEq Assembly.classical newRead
  subst oldNamed newNamed
  have newest := newEach current
  rw [precise] at newest
  have fit : newHeader.inputFit current = initial.inputFit op := Subsingleton.elim _ _
  have replayed : Domains.lower newHeader sortEq Assembly.classical (initial.inputFit op) widened =
      some (newArguments current) := by
    rw [← fit]
    exact newest
  exact HeaderInclusion.checked_raw_context newHeader names root label lookup sortEq Assembly.classical Assembly.classical_complete
    (initial.inputFit op) parsed (oldEach op) replayed (originalScope.arguments op) (targetScope.arguments current)

end ScopedDomains

private theorem raw_fresh_arguments (branch : I) (raw : (branches branch).next.table.RawOperation)
    (fresh : ∃ root, raw.1 = Sum.inr root) :
    HEq ((jointRequest branches).written.arguments ((branchInclusion branches branch).apply raw))
        ((branchInclusion branches branch).domains ((branches branch).next.body.arguments raw)) := by
  rcases raw with ⟨root | root, external⟩
  · obtain ⟨_, impossible⟩ := fresh
    cases impossible
  · rfl

private theorem fresh_context_on_scope (whole : ScopeType) (branch : I)
    (op : (branchView branches branch).Operation) (fresh : ∃ root, op.1 = Sum.inr root) :
    whole.scope.domains.context (OperationReindex.operation (WideHeader).signature (includedRoot branches branch) op) =
      OperationReindex.context (WideHeader).signature (includedRoot branches branch) ((branchDomains branches branch).context op) := by
  let alignment := prepared_agreement branches branch
  let sourceOp := cast (congrArg Signature.Operation (read_branch_signature branches branch).symm) op
  let raw := (branches branch).next.compiled.headers.rawOperation sourceOp
  have sameRoot : raw.1 = op.1 :=
    (HeaderInclusion.rawOperation_root (branches branch).next.compiled.headers sourceOp).trans
      (HeaderInclusion.castOperation_root_of_signature (read_branch_signature branches branch).symm op)
  obtain ⟨root, isFresh⟩ := fresh
  have rawLookup := alignment.raw_operation_of_view op
  have replay := (HeaderInclusion.body_arguments_heq (jointRequest branches).written rawLookup).trans
    (raw_fresh_arguments branches branch raw ⟨root, sameRoot.trans isFresh⟩)
  exact scoped_domain alignment (branches branch).next.compiled.read whole.lowered
    (branches branch).next.compiled.scope whole.scope op replay

private abbrev ContextData (sig : Signature J) := Σ arity : Arity J, Context sig arity

private def ctxData {sig : Signature J} (doms : Signature.Domains sig) (op : sig.Operation) : ContextData sig :=
  ⟨(sig.head op).inputs, doms.context op⟩

private theorem cast_ctx_data {L : Type m} {before after : L → Declaration J} (same : before = after)
    (doms : Signature.Domains (Signature.mk L before)) (op : (Signature.mk L before).Operation) :
    ctxData (castDomains (congrArg (Signature.mk L) same) doms)
        (⟨op.1, cast (congrArg Declaration.Instance (congrFun same op.1)) op.2⟩) =
      cast (congrArg (fun declare => ContextData (Signature.mk L declare)) same) (ctxData doms op) := by
  cases same
  cases op
  rfl

private theorem cast_ctx_at_arity {L : Type m} {before after : L → Declaration J} (same : before = after)
    {arity : Arity J} (typed : Context (Signature.mk L before) arity) :
    (cast (congrArg (fun declare => ContextData (Signature.mk L declare)) same) ⟨arity, typed⟩) =
      ⟨arity, cast (congrArg (fun declare => Context (Signature.mk L declare) arity) same) typed⟩ := by
  cases same
  rfl

private theorem cast_ctx_reindex {L M : Type m} {before after : L → Declaration J} (same : before = after)
    (lookup : M → L) {arity : Arity J}
    (typed : Context (OperationReindex.indexed (Signature.mk L before) lookup) arity) :
    cast (congrArg (fun declare => Context (Signature.mk L declare) arity) same)
        (OperationReindex.context (Signature.mk L before) lookup typed) =
      OperationReindex.context (Signature.mk L after) lookup
        (cast (congrArg (fun declare => Context (OperationReindex.indexed (Signature.mk L declare) lookup) arity)
          same) typed) := by
  cases same
  rfl

private theorem original_branch_context (branch : I) (op : earlier.signature.Operation) :
    (branchDomains branches branch).context (⟨Sum.inl op.1, op.2⟩ : (branchView branches branch).Operation) =
      OperationReindex.context (branchView branches branch) (Sum.inl : earlier.Root → earlier.Root ⊕ (branches branch).request.Root)
        (earlier.written.domains.context op) := by
  let earlierOp : (branches branch).next.signature.Operation := ⟨Sum.inl op.1, op.2⟩
  let same := eq_of_heq (Signature.mk.inj (read_branch_signature branches branch)).2
  let arity := (earlier.signature.head op).inputs
  have field := cast_ctx_data same (branches branch).next.compiled.scope.domains earlierOp
  change (⟨arity, (branchDomains branches branch).context ⟨Sum.inl op.1, op.2⟩⟩ :
      ContextData (branchView branches branch)) =
    cast (congrArg (fun declare => ContextData (Signature.mk (earlier.Root ⊕ (branches branch).request.Root) declare)) same)
      ⟨arity, (branches branch).next.written.domains.context earlierOp⟩ at field
  let lookup : earlier.Root → earlier.Root ⊕ (branches branch).request.Root := Sum.inl
  let oldType := earlier.written.domains.context op
  let expanded := OperationReindex.context (branches branch).next.signature lookup oldType
  have replaced : (branches branch).next.written.domains.context earlierOp = expanded :=
    (branches branch).retained_context op
  have matched := field.trans
    ((congrArg (fun typed : Context (branches branch).next.signature arity =>
      cast (congrArg (fun declare => ContextData (Signature.mk (earlier.Root ⊕ (branches branch).request.Root) declare)) same)
        ⟨arity, typed⟩) replaced).trans (cast_ctx_at_arity same expanded))
  have observed := matched.trans (congrArg (Sigma.mk arity) (cast_ctx_reindex same lookup oldType))
  exact eq_of_heq (Sigma.mk.inj observed).2

/-- Every decoded domain of each actual branch is aligned in any
    successful combined scope, even before it has passed guard checks. -/
theorem domains_on_scoped_merge (whole : ScopeType) (branch : I) (op : (branchView branches branch).Operation) :
    whole.scope.domains.context (OperationReindex.operation (WideHeader).signature (includedRoot branches branch) op) =
      OperationReindex.context (WideHeader).signature (includedRoot branches branch) ((branchDomains branches branch).context op) := by
  rcases op with ⟨root | root, external⟩
  · let legacy : earlier.signature.Operation := ⟨root, external⟩
    let oldLookup : earlier.Root → earlier.Root ⊕ (branches branch).request.Root := Sum.inl
    let direct := OperationReindex.context_compose (WideHeader).signature (includedRoot branches branch)
      oldLookup (earlier.written.domains.context legacy)
    have inherited := AppendCommutation.original_domains CommonHeader FreshHeader sortEq Assembly.classical Assembly.classical_complete
      earlier.body (NewBody) earlier.compiled.read whole.lowered earlier.compiled.scope whole.scope legacy
    exact (inherited.trans (AppendCommutation.typedContext_eq_operationReindex CommonHeader FreshHeader _)).trans
      (direct.symm.trans (congrArg (OperationReindex.context (WideHeader).signature (includedRoot branches branch))
        (original_branch_context branches branch legacy).symm))
  · exact fresh_context_on_scope branches whole branch ⟨Sum.inr root, external⟩ ⟨root, rfl⟩


private theorem prefix_retag {first target : Signature J} (same : first = target) (source : Signature.Domains first)
    (proof : ∀ op, AdaptiveGuards.PrefixReads (C := C) source (source.context op)) :
    ∀ op, AdaptiveGuards.PrefixReads (C := C) (castDomains same source) ((castDomains same source).context op) := by
  cases same
  exact proof

/-- Every actual merged dependent prefix obtains its adaptive
    computation proofs from its independently accepted source. -/
theorem merged_prefix (op : (Base).Operation) :
    AdaptiveGuards.PrefixReads (C := C) (Scope).domains ((Scope).domains.context op) := by
  rcases op with ⟨root | root, choice⟩
  · let original : earlier.signature.Operation := ⟨root, choice⟩
    have ready := AdaptiveGuards.prefixes_reindex Base OldRoot earlier.compiled.scope.domains (Scope).domains
      (old_domain branches) (earlier.compiled.scope.domains.context original) (earlier.compiled.guards.1 original)
    exact (old_domain branches original).symm ▸ ready
  · rcases root with ⟨branch, root⟩
    let source : (branchView branches branch).Operation := ⟨Sum.inr root, choice⟩
    have prior : AdaptiveGuards.PrefixReads (C := C) (branchDomains branches branch) ((branchDomains branches branch).context source) :=
      prefix_retag (read_branch_signature branches branch) (branches branch).next.compiled.scope.domains
        (branches branch).next.compiled.guards.1 source
    have ready := AdaptiveGuards.prefixes_reindex Base (Lift(branch)) (branchDomains branches branch) (Scope).domains
      (domains_on_scoped_merge branches (Whole) branch) ((branchDomains branches branch).context source) prior
    exact (domains_on_scoped_merge branches (Whole) branch source).symm ▸ ready

section Observations

private def indexedObservation {sig : Signature J} {H : Type m} {headNames : Names H sig.Operation}
    {named : Named.Source VarLabel headNames} (parsed : named.Scoped) {i d} (indexName : named.IndexLaw i d) :
    Signature.Equation sig i d :=
  HeaderInclusion.indexObservation (parsed.indices ⟨i,d,indexName⟩)

private theorem index_address {Old OL : Type m} {table : Table SortLabel VarLabel Token Old OL}
    {header : Table.Checked sorts table} {body : Body (J := J) table}
    {named : Named.Source VarLabel header.names}
    (read : body.lower header sortEq Assembly.classical = some named) (i : J.Obj) (d : Nat) :
    named.IndexLaw i d = body.IndexLaw i d := by
  obtain ⟨_, _, _, _, same⟩ := body.lower_exact header sortEq Assembly.classical read
  exact congrArg (fun source => source.IndexLaw i d) same

private theorem scoped_index_exact
    {Old New OL NL : Type m} {before : Table SortLabel VarLabel Token Old OL} {after : Table SortLabel VarLabel Token New NL}
    {first : Table.Checked sorts before} {next : Table.Checked sorts after}
    {root : Old → New} {label : OL → NL} {names : Names OL Old}
    {lookup : ∀ name, after.names.lookup (label name) = (names.lookup name).map root}
    {included : RawInclusion before after}
    (alignment : HeaderInclusion.Agreement first next root label names lookup included)
    {oldBody : Body (J := J) before} {newBody : Body (J := J) after}
    {oldNamed : Named.Source VarLabel first.names} {newNamed : Named.Source VarLabel next.names}
    (oldRead : oldBody.lower first sortEq Assembly.classical = some oldNamed)
    (newRead : newBody.lower next sortEq Assembly.classical = some newNamed)
    (old : oldNamed.Scoped) (new : newNamed.Scoped)
    {i d} (oldName : oldBody.IndexLaw i d) (newName : newBody.IndexLaw i d)
    (exactRaw : newBody.index newName = included.equation (oldBody.index oldName)) :
    indexedObservation new (cast (index_address newRead i d).symm newName) =
      OperationReindex.equation next.signature root
        (cast (congrArg (fun sig => Signature.Equation sig i d) alignment.signature_eq)
          (indexedObservation old (cast (index_address oldRead i d).symm oldName))) := by
  obtain ⟨_, oldLaws, _, readOld, sameOld⟩ := oldBody.lower_exact first sortEq Assembly.classical oldRead
  obtain ⟨_, newLaws, _, readNew, sameNew⟩ := newBody.lower_exact next sortEq Assembly.classical newRead
  subst oldNamed newNamed
  have ready := readNew ⟨i, d, newName⟩
  erw [exactRaw] at ready
  exact alignment.index_eq sortEq Assembly.classical Assembly.classical_complete (oldBody.index oldName)
    (readOld ⟨i, d, oldName⟩) ready (old.indices ⟨i,d,oldName⟩) (new.indices ⟨i,d,newName⟩)

private theorem retag_licensed_equation {first target : Signature J} (same : first = target)
    (doms : Signature.Domains first) {i d} (observed : Signature.Equation first i d)
    (licensed : observed.result.Licensed doms C (AdaptiveGuards.Writer (doms.context observed.op))) :
    let moved := cast (congrArg (fun sig => Signature.Equation sig i d) same) observed
    moved.result.Licensed (castDomains same doms) C
      (AdaptiveGuards.Writer ((castDomains same doms).context moved.op)) := by
  cases same
  exact licensed

private theorem cast_return {A B : Type m} (same : A = B) (value : A) :
    cast same.symm (cast same value) = value := by
  cases same
  rfl

/-- All actual indexed observations, at both old and freshly
    indexed addresses, inherit their adaptive guard witnesses. -/
theorem merged_index (address : (Scope).direct.IndexAddress) :
    let law := (Scope).direct.index address.2.2
    ((Scope).directShape.index address).Licensed (Scope).domains C (AdaptiveGuards.Writer ((Scope).domains.context law.op)) := by
  rcases address with ⟨i, d, name⟩
  let origin := cast (index_address (Whole).lowered i d) name
  have exactName : cast (index_address (Whole).lowered i d).symm origin = name :=
    cast_return (index_address (Whole).lowered i d) name
  cases originEq : origin with
  | inl old =>
    have selectedEq : cast (index_address (Whole).lowered i d).symm (Sum.inl old) = name :=
      (congrArg (cast (index_address (Whole).lowered i d).symm) originEq.symm).trans exactName
    have carried := AdaptiveSequential.inherited_index earlier FreshHeader NewBody (preparedReads branches) old
    exact selectedEq ▸ carried
  | inr added =>
    obtain ⟨branch, rawName⟩ := added
    let first := (branches branch).next.compiled
    let selected := cast (index_address first.read i d).symm (Sum.inr rawName)
    let previous := indexedObservation first.scope selected
    have licensed : previous.result.Licensed first.scope.domains C
        (AdaptiveGuards.Writer (first.scope.domains.context previous.op)) :=
      (branches branch).next.compiled.guards.2.1 ⟨i,d,selected⟩
    let source := cast (congrArg (fun sig => Signature.Equation sig i d) (read_branch_signature branches branch)) previous
    have now : source.result.Licensed (branchDomains branches branch) C
        (AdaptiveGuards.Writer ((branchDomains branches branch).context source.op)) :=
      retag_licensed_equation (read_branch_signature branches branch) first.scope.domains previous licensed
    have carried := AdaptiveGuards.equation_reindex Base (Lift(branch))
      (branchDomains branches branch) (Scope).domains (domains_on_scoped_merge branches (Whole) branch) source now
    let jointAddress : (NewBody).IndexLaw i d := ⟨branch, rawName⟩
    have selectedEq : cast (index_address (Whole).lowered i d).symm (Sum.inr jointAddress) = name :=
      (congrArg (cast (index_address (Whole).lowered i d).symm) originEq.symm).trans exactName
    let checked := prepared_agreement branches branch
    have observe : indexedObservation (Scope) name = OperationReindex.equation Base (Lift(branch)) source :=
      (congrArg (indexedObservation (Scope) (i := i) (d := d)) selectedEq.symm).trans
        (scoped_index_exact checked first.read (Whole).lowered first.scope (Scope)
          (Sum.inr rawName) (Sum.inr jointAddress) rfl)
    change (indexedObservation (Scope) name).result.Licensed (Scope).domains C
      (AdaptiveGuards.Writer ((Scope).domains.context (indexedObservation (Scope) name).op))
    rw [observe]
    exact carried

private def scopedCellObservation {sig : Signature J} {H : Type m} {headNames : Names H sig.Operation}
    {named : Named.Source VarLabel headNames} (parsed : named.Scoped) (name : named.Identity)
    (size : (sig.head (parsed.cells name).op.val).cube = named.dimension name + 1) :
    HeaderInclusion.CellBundle sig :=
  ⟨named.dimension name, (parsed.cells name).op.val, ⟨size, fun side => ((parsed.cells name).ends side).code⟩⟩

private theorem cell_address {Old OL : Type m} {table : Table SortLabel VarLabel Token Old OL}
    {header : Table.Checked sorts table} {body : Body (J := J) table}
    {named : Named.Source VarLabel header.names}
    (read : body.lower header sortEq Assembly.classical = some named) :
    named.Identity = body.Identity := by
  obtain ⟨_, _, _, _, same⟩ := body.lower_exact header sortEq Assembly.classical read
  exact congrArg (fun source => source.Identity) same

private theorem scoped_cell_exact
    {Old New OL NL : Type m} {before : Table SortLabel VarLabel Token Old OL} {after : Table SortLabel VarLabel Token New NL}
    {first : Table.Checked sorts before} {next : Table.Checked sorts after}
    {root : Old → New} {label : OL → NL} {names : Names OL Old}
    {lookup : ∀ name, after.names.lookup (label name) = (names.lookup name).map root}
    {included : RawInclusion before after}
    (alignment : HeaderInclusion.Agreement first next root label names lookup included)
    {oldBody : Body (J := J) before} {newBody : Body (J := J) after}
    {oldNamed : Named.Source VarLabel first.names} {newNamed : Named.Source VarLabel next.names}
    (oldRead : oldBody.lower first sortEq Assembly.classical = some oldNamed)
    (newRead : newBody.lower next sortEq Assembly.classical = some newNamed)
    (old : oldNamed.Scoped) (new : newNamed.Scoped) (oldName : oldBody.Identity) (newName : newBody.Identity)
    (exactRaw : newBody.identity newName = included.cell (oldBody.identity oldName))
    (oldSize : let name := cast (cell_address oldRead).symm oldName
      (first.signature.head (old.cells name).op.val).cube = oldNamed.dimension name + 1)
    (newSize : let name := cast (cell_address newRead).symm newName
      (next.signature.head (new.cells name).op.val).cube = newNamed.dimension name + 1) :
    scopedCellObservation new (cast (cell_address newRead).symm newName) newSize =
      HeaderInclusion.reindexCellBundle next.signature root
        (cast (congrArg HeaderInclusion.CellBundle alignment.signature_eq)
          (scopedCellObservation old (cast (cell_address oldRead).symm oldName) oldSize)) := by
  obtain ⟨_, _, _, _, sameOld⟩ := oldBody.lower_exact first sortEq Assembly.classical oldRead
  obtain ⟨_, _, _, _, sameNew⟩ := newBody.lower_exact next sortEq Assembly.classical newRead
  subst oldNamed newNamed
  let firstChecked : ((oldBody.identity oldName).lower first).Checked := old.cells oldName
  let nextChecked : ((newBody.identity newName).lower next).Checked := new.cells newName
  exact alignment.cell_bundle_eq sortEq Assembly.classical Assembly.classical_complete
    exactRaw firstChecked nextChecked oldSize newSize

private theorem retag_cell_licensed {first target : Signature J} (same : first = target)
    (doms : Signature.Domains first) (cell : HeaderInclusion.CellBundle first) (side : Bool)
    (licensed : (cell.2.2.endpoint side).Licensed doms C (AdaptiveGuards.Writer (doms.context cell.2.1))) :
    let moved := cast (congrArg HeaderInclusion.CellBundle same) cell
    (moved.2.2.endpoint side).Licensed (castDomains same doms) C
      (AdaptiveGuards.Writer ((castDomains same doms).context moved.2.1)) := by
  cases same
  exact licensed

private def cell_licensed {sig : Signature J} (doms : Signature.Domains sig) (cell : HeaderInclusion.CellBundle sig)
    (side : Bool) : Prop :=
  (cell.2.2.endpoint side).Licensed doms C (AdaptiveGuards.Writer (doms.context cell.2.1))

private theorem assembled_cell_size (name : (NewBody).Identity) :
    let address := cast (cell_address (Whole).lowered).symm (Sum.inr name)
    ((Base).head ((Scope).direct.cell address)).cube = (Whole).named.dimension address + 1 := by
  generalize wholeEq : jointScope branches = whole
  obtain ⟨named, lowered, checked⟩ := whole
  obtain ⟨_, _, _, _, exactNamed⟩ := (jointRequest branches).written.lower_exact WideHeader sortEq Solver lowered
  subst named
  exact prepared_cell_size branches name (checked.cells (Sum.inr name))

/-- Every compiled cell has its actual dimension and both adaptive
    endpoint proofs, carried from its exact source address. -/
theorem merged_cell (name : (Scope).direct.Cell) :
    ((Base).head ((Scope).direct.cell name)).cube = (Scope).direct.dimension name + 1 ∧
      ∀ side, ((Scope).directShape.endpoint name side).Licensed (Scope).domains C
        (AdaptiveGuards.Writer ((Scope).domains.context ((Scope).direct.cell name))) := by
  let needs (selected : (Scope).direct.Cell) : Prop :=
    ((Base).head ((Scope).direct.cell selected)).cube = (Scope).direct.dimension selected + 1 ∧
      ∀ side, ((Scope).directShape.endpoint selected side).Licensed (Scope).domains C
        (AdaptiveGuards.Writer ((Scope).domains.context ((Scope).direct.cell selected)))
  let address := cast (cell_address (Whole).lowered) name
  have recovered : cast (cell_address (Whole).lowered).symm address = name :=
    cast_return (cell_address (Whole).lowered) name
  cases origin : address with
  | inl old =>
    have exactName : cast (cell_address (Whole).lowered).symm (Sum.inl old) = name :=
      (congrArg (cast (cell_address (Whole).lowered).symm) origin.symm).trans recovered
    exact Eq.mp (congrArg needs exactName)
      (AdaptiveSequential.inherited_cell earlier FreshHeader NewBody (preparedReads branches) old)
  | inr added =>
    obtain ⟨branch, rawName⟩ := added
    let previous := (branches branch).next.compiled
    let sourceName := cast (cell_address previous.read).symm (Sum.inr rawName)
    let sourceWidth := (branches branch).next.compiled.guards.2.2.1 sourceName
    let original := scopedCellObservation previous.scope sourceName sourceWidth
    let jointAddress : (NewBody).Identity := ⟨branch, rawName⟩
    have exactName : cast (cell_address (Whole).lowered).symm (Sum.inr jointAddress) = name :=
      (congrArg (cast (cell_address (Whole).lowered).symm) origin.symm).trans recovered
    refine Eq.mp (congrArg needs exactName) ?_
    let width := assembled_cell_size branches jointAddress
    refine ⟨width, ?_⟩
    intro side
    let read := cast (congrArg HeaderInclusion.CellBundle (read_branch_signature branches branch)) original
    have originalLicense : cell_licensed (C := C) previous.scope.domains original side :=
      (branches branch).next.compiled.guards.2.2.2 (sourceName, side)
    have normalized : cell_licensed (C := C) (branchDomains branches branch) read side :=
      retag_cell_licensed (read_branch_signature branches branch) previous.scope.domains original side originalLicense
    let agreement := prepared_agreement branches branch
    have observation : scopedCellObservation (Scope) (cast (cell_address (Whole).lowered).symm (Sum.inr jointAddress)) width =
        HeaderInclusion.reindexCellBundle Base (Lift(branch)) read :=
      scoped_cell_exact agreement previous.read (Whole).lowered previous.scope (Scope)
        (Sum.inr rawName) (Sum.inr jointAddress) rfl sourceWidth width
    change cell_licensed (C := C) (Scope).domains
      (scopedCellObservation (Scope) (cast (cell_address (Whole).lowered).symm (Sum.inr jointAddress)) width) side
    rw [observation]
    exact AdaptiveGuards.equation_reindex Base (Lift(branch)) (branchDomains branches branch) (Scope).domains
      (domains_on_scoped_merge branches (Whole) branch) (read.2.2.equation side) normalized

end Observations

/-- The actual scope assembled from independently accepted branches
    passes every adaptive guard check. The premises can be infinitary:
    each consumed query carries the finite witness from its own branch. -/
theorem joint_conditions : AdaptiveGuards.Scoped.Conditions (Scope).directShape C :=
  ⟨merged_prefix branches, merged_index branches,
    fun name => (merged_cell branches name).1,
    fun address => (merged_cell branches address.1).2 address.2⟩


/-- The joint raw request has its own complete adaptive witness,
    assembled solely from the separately accepted adaptive branches. -/
noncomputable def jointEvidence : (jointRequest branches).Evidence :=
  ⟨preparedReads branches, (scope_conditions_iff earlier FreshHeader NewBody (preparedReads branches)).mp
    (joint_conditions branches)⟩

/-- The result can be used wherever an adaptive append is accepted,
    including as a branch or as the common source of another batch. -/
noncomputable def mergedStep : Step earlier :=
  ⟨jointRequest branches, jointEvidence branches⟩

theorem admission_replay :
    (jointRequest branches).admit = some (jointEvidence branches) :=
  (jointRequest branches).admit_replay (jointEvidence branches)

theorem compiler_replay :
    check (jointRequest branches).written C sorts sortEq = some (mergedStep branches).next.compiled :=
  (jointRequest branches).whole_replay (jointEvidence branches)

section OriginalSeed

open ScheduledTarget PresentationEquivalence

variable {X Y : Diagram.{m,m,m} J} (seed : earlier.Rows X)

noncomputable abbrev free :=
  relativeFree earlier FreshHeader NewBody (preparedReads branches) (jointEvidence branches).guards seed

noncomputable abbrev rows :=
  relativeRows earlier FreshHeader NewBody (preparedReads branches) (jointEvidence branches).guards seed

noncomputable abbrev unit :=
  relativeUnit earlier FreshHeader NewBody (preparedReads branches) (jointEvidence branches).guards seed

theorem free_full : (mergedStep branches).next.Full (rows branches seed) :=
  relative_model earlier FreshHeader NewBody (preparedReads branches) (jointEvidence branches).guards seed

noncomputable def unitRows :
    DemandInterpretation.Map seed ((mergedStep branches).reduct (rows branches seed)) (unit branches seed) :=
  relativeUnitRows earlier FreshHeader NewBody (preparedReads branches) (jointEvidence branches).guards seed

theorem free_initial (target : (mergedStep branches).next.Rows Y) (full : (mergedStep branches).next.Full target)
    (map : DiagramMap X Y) (carries : DemandInterpretation.Map seed ((mergedStep branches).reduct target) map) :
    ∃ comparison : DiagramMap (free branches seed) Y,
      Nonempty (DemandInterpretation.Map (rows branches seed) target comparison) ∧
      composeMap (unit branches seed) comparison = map ∧
      ∀ other, DemandInterpretation.Map (rows branches seed) target other →
        composeMap (unit branches seed) other = map → other = comparison :=
  relative_initial earlier FreshHeader NewBody (preparedReads branches) (jointEvidence branches).guards seed
    target full.1 full.2 map carries

end OriginalSeed

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction.AdaptiveSequential.BranchMerge
