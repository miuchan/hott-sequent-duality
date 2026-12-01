import CubicalSignatureIndexedRawMerge

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction.IndexedRawMerge

open Signature LedgerIteration ConstructorCharts
open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)
open FiniteAppendTower (Stage Step)
open PointwiseCompiler (headers headers_exact EquationReading)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}

set_option hygiene false in
local notation "StageType" => Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq Assembly.classical

variable {earlier : StageType} {I : Type m} (branches : I → Step earlier)

set_option hygiene false in
local notation "CommonHeader" => earlier.compiled.headers
set_option hygiene false in
local notation "FreshHeader" => jointHeaders branches
set_option hygiene false in
local notation "WideTable" => Table.append earlier.table (table branches)
set_option hygiene false in
local notation "WideHeader" => Table.appendChecked earlier.table (table branches) sorts CommonHeader FreshHeader
set_option hygiene false in
local notation "NewBody" => PointwiseAppend.IndexedBatch.additions (blocks branches) (bodies branches)
set_option hygiene false in
local notation "Solver" => Assembly.classical
set_option hygiene false in
local notation "Complete" => Assembly.classical_complete


def includedRoot (i : I) : (branches i).next.signature.Constructor → (WideHeader).signature.Constructor
  | .inl original => .inl original
  | .inr root => .inr ⟨i, root⟩

theorem prepared_name_lookup (i : I) (name : earlier.Label ⊕ (branches i).Label) :
    (WideTable).names.lookup (branchLabel branches i name) =
      ((branches i).next.table.names.lookup name).map (includedRoot branches i) := by
  cases name with
  | inl name =>
    change (earlier.table.names.lookup name).map Sum.inl =
      ((earlier.table.names.lookup name).map Sum.inl).map (includedRoot branches i)
    cases earlier.table.names.lookup name <;> rfl
  | inr name =>
    change (((branches i).table.names.lookup name).map (Sigma.mk i)).map Sum.inr =
      (((branches i).table.names.lookup name).map Sum.inr).map (includedRoot branches i)
    cases (branches i).table.names.lookup name <;> rfl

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

private theorem sourceCellSize {policy : DeclarativeRaw.Named.Source.GuardPolicy (sig := hBefore.signature) C}
    (found : named.Accepted policy) (name : body.Identity) (bodyRead : body.lower hBefore sortEq Solver = some named) :
    ∃ parsed : ((body.identity name).lower hBefore).Checked,
      (hBefore.signature.head parsed.op.val).cube = (body.identity name).dimension + 1 := by
  obtain ⟨_, _, _, _, exactNamed⟩ := body.lower_exact hBefore sortEq Solver bodyRead
  subst named
  exact ⟨found.named.cells name, found.guards.2.2.1 name⟩

end Replay

private theorem indexed_index_ready (address : (i : J.Obj) × (d : Nat) × (NewBody).IndexLaw i d) :
    Nonempty (NewRead.EquationResult CommonHeader FreshHeader NewBody sortEq address) := by
  rcases address with ⟨sort, dim, block, name⟩
  let source := branches block
  obtain ⟨_, lowered, ⟨certificate⟩⟩ := sourceIndex source.next.compiled.bodyRead source.next.compiled.result.named
    (Sum.inr name)
  obtain ⟨named, lowered, ⟨certificate⟩⟩ := widenedIndex (prepared_agreement branches block)
    (source.next.body.index (Sum.inr name)) lowered certificate
  exact ⟨⟨named, lowered, certificate⟩⟩

private theorem indexed_cell_ready (address : (NewBody).Identity) :
    Nonempty ((((NewBody).identity address).lower WideHeader).Checked) := by
  rcases address with ⟨block, name⟩
  let source := branches block
  obtain ⟨certificate⟩ := sourceCell source.next.compiled.bodyRead source.next.compiled.result.named (Sum.inr name)
  exact widenedCell (prepared_agreement branches block) (source.next.body.identity (Sum.inr name)) certificate

theorem prepared_cell_size (address : (NewBody).Identity)
    (actual : (((NewBody).identity address).lower WideHeader).Checked) :
    ((WideHeader).signature.head actual.op.val).cube = ((NewBody).identity address).dimension + 1 := by
  rcases address with ⟨block, name⟩
  let source := branches block
  obtain ⟨parsed, size⟩ := sourceCellSize source.next.compiled.result (Sum.inr name) source.next.compiled.bodyRead
  exact widenedCellSize (sortEq := sortEq) (prepared_agreement branches block) (source.next.body.identity (Sum.inr name)) parsed size actual

private theorem castOperation_shape {Label : Type m} {one two : Label → Declaration J}
    (same : one = two) (op : (Signature.mk Label one).Operation) :
    cast (congrArg Signature.Operation (congrArg (Signature.mk Label) same)) op =
      ⟨op.1, cast (congrArg Declaration.Instance (congrFun same op.1)) op.2⟩ := by
  cases same
  cases op
  rfl

private theorem includedFresh (block : I) (root : (branches block).Root)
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
  obtain ⟨oldNamed, oldLower, ⟨oldScope⟩⟩ := sourceDomain source.next.compiled.bodyRead source.next.compiled.result.named one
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

set_option hygiene false in
local notation "ActualFresh" => headers (PointwiseAppend.IndexedBatch.headers_read (blocks branches) (declarations branches))
set_option hygiene false in
local notation "ActualJoined" => Table.appendChecked earlier.table (table branches) sorts CommonHeader ActualFresh

variable {policy : DeclarativeRaw.Named.Source.GuardPolicy (sig := (ActualJoined).signature) C}
  {overlaps : SharedPolicy.SharedSupport CommonHeader ActualFresh Solver Complete (earlier.policy CommonHeader)}
  {coverage : SharedPolicy.Coverage}

set_option hygiene false in
local notation "Request" => request branches policy overlaps coverage

private theorem actual_prepared_header : (Request).header = FreshHeader :=
  headers_exact (PointwiseAppend.IndexedBatch.headers_read (blocks branches) (declarations branches)) FreshHeader

theorem joint_readings_exist : Nonempty (Request).NewReadings := by
  let changeHeader := actual_prepared_header branches (policy := policy) (overlaps := overlaps) (coverage := coverage)
  let actual : NewRead CommonHeader (Request).header (Request).additions sortEq Solver :=
    Eq.mpr (congrArg (fun header => NewRead CommonHeader header NewBody sortEq Solver) changeHeader)
      (preparedReads branches)
  exact (Request).new_reflects actual

/-- The supplied branches determine an ordinary joint reading. The
    scope proof no longer has to be supplied by the caller. -/
noncomputable def synthesizeReadings : (Request).NewReadings :=
  Classical.choice (joint_readings_exist branches (policy := policy) (overlaps := overlaps) (coverage := coverage))

private theorem cell_size_after_header {header : Table.Checked sorts (table branches)}
    (same : header = FreshHeader) (name : (NewBody).Identity)
    (actual : (((NewBody).identity name).lower
      (Table.appendChecked earlier.table (table branches) sorts CommonHeader header)).Checked) :
    ((Table.appendChecked earlier.table (table branches) sorts CommonHeader header).signature.head actual.op.val).cube =
      ((NewBody).identity name).dimension + 1 := by
  cases same
  exact prepared_cell_size branches name actual

set_option hygiene false in
local notation "ScopeType" =>
  ScopedPackage CommonHeader (Request).header (Request).additions sortEq Solver earlier.body

private theorem scope_cell_names (whole : ScopeType) :
    whole.named.Identity = (earlier.body.Identity ⊕ (NewBody).Identity) := by
  obtain ⟨_, _, _, _, exactNamed⟩ := (Request).written.lower_exact (Request).joined sortEq Solver whole.lowered
  exact congrArg (fun source => source.Identity) exactNamed

/-- Every actual fresh identity constructor in any assembled scope has
    its required dimension from the accepted branch, prior to guards. -/
theorem assembled_cell_size (whole : ScopeType) (name : (NewBody).Identity) :
    let address : whole.named.Identity := cast (scope_cell_names branches whole).symm (Sum.inr name)
    ((Request).joined.signature.head (whole.scope.direct.cell address)).cube =
      whole.named.dimension address + 1 := by
  cases whole with
  | mk named lowered checked =>
    obtain ⟨_, _, _, _, exactNamed⟩ := (Request).written.lower_exact (Request).joined sortEq Solver lowered
    subst named
    exact cell_size_after_header branches
      (actual_prepared_header branches (policy := policy) (overlaps := overlaps) (coverage := coverage))
      name (checked.cells (Sum.inr name))

/-- Exact acceptance now requires only the local guard conditions of
    the generated joint scope and the supplied shared policy support. -/
theorem check_iff_demands :
    (ProfileCompiler.Independent.check (Request).written sortEq Solver (Request).joinedPolicy).isSome ↔
      (Request).Demands (synthesizeReadings branches (policy := policy) (overlaps := overlaps) (coverage := coverage)) :=
  (Request).check_iff_given_reads _

/-- If the generated joint guard obligations hold, the actual compiler
    returns exactly the accepted step computed from the branch readings. -/
theorem compiler_replay_synthesized
    (guards : (Request).Demands (synthesizeReadings branches (policy := policy) (overlaps := overlaps) (coverage := coverage))) :
    ProfileCompiler.Independent.check (Request).written sortEq Solver (Request).joinedPolicy =
      some (accepted branches (synthesizeReadings branches (policy := policy) (overlaps := overlaps) (coverage := coverage))
        guards).next.compiled :=
  (Request).step_replays _ guards

private theorem scope_index_names (whole : ScopeType) (i : J.Obj) (d : Nat) :
    whole.named.IndexLaw i d = (earlier.body.IndexLaw i d ⊕ (NewBody).IndexLaw i d) := by
  obtain ⟨_, _, _, _, exactNamed⟩ := (Request).written.lower_exact (Request).joined sortEq Solver whole.lowered
  exact congrArg (fun source => source.IndexLaw i d) exactNamed

/-- These are the actual remaining obligations under the joint policy:
    dependent prefixes, the right-hand side of each indexed law, and
    both endpoints. Cell dimensions were already checked in the branches. -/
def remainingTests (whole : ScopeType) : Prop :=
  let plan := whole.scope.plan ((Request).joinedPolicy (Request).joined)
  (∀ op : (Request).header.signature.Operation,
    operation whole (Request).joinedPolicy (newTyped CommonHeader (Request).header op)) ∧
  (∀ (i : J.Obj) (d : Nat) (law : (NewBody).IndexLaw i d),
    index whole (Request).joinedPolicy ⟨i, d, cast (scope_index_names branches whole i d).symm (Sum.inr law)⟩) ∧
  ∀ name : (NewBody).Identity,
    let found : whole.named.Identity := cast (scope_cell_names branches whole).symm (Sum.inr name)
    ∀ side : Bool, DeclarativeRaw.LocalCode.Conditions plan.shape.domains
      (plan.completeScope (whole.scope.direct.cell found)) (plan.shape.endpoint found side)

theorem demands_iff_remaining (whole : ScopeType) :
    AddedGuards whole (Request).joinedPolicy ↔ remainingTests branches whole := by
  unfold AddedGuards remainingTests
  constructor
  · intro proof
    exact ⟨proof.1, proof.2.1, fun name => (proof.2.2 name).2⟩
  · intro proof
    exact ⟨proof.1, proof.2.1, fun name => ⟨assembled_cell_size branches whole name, proof.2.2 name⟩⟩

/-- The combined checker reflects only the remaining guards under the
    supplied joint policy, on the scope reconstructed from the branches. -/
theorem check_iff_remaining :
    (ProfileCompiler.Independent.check (Request).written sortEq Solver (Request).joinedPolicy).isSome ↔
      remainingTests branches ((Request).assemble
        (synthesizeReadings branches (policy := policy) (overlaps := overlaps) (coverage := coverage))) :=
  (check_iff_demands branches (policy := policy) (overlaps := overlaps) (coverage := coverage)).trans
    (demands_iff_remaining branches _)

theorem compiler_replay_remaining
    (remaining : remainingTests branches ((Request).assemble
      (synthesizeReadings branches (policy := policy) (overlaps := overlaps) (coverage := coverage)))) :
    ProfileCompiler.Independent.check (Request).written sortEq Solver (Request).joinedPolicy =
      some (accepted branches (synthesizeReadings branches (policy := policy) (overlaps := overlaps) (coverage := coverage))
        ((demands_iff_remaining branches _).mpr remaining)).next.compiled :=
  compiler_replay_synthesized branches ((demands_iff_remaining branches _).mpr remaining)

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction.IndexedRawMerge
