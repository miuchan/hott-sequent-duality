import CubicalSignatureAdaptiveGuardTransport

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction.IndexedRawMerge

open Signature LedgerIteration ConstructorCharts ScheduledTarget PresentationEquivalence
open DeclarativeRaw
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
local notation "Whole" => adaptiveScope branches
set_option hygiene false in
local notation "Scope" => (Whole).scope
set_option hygiene false in
local notation "Joint" => (Request).joined
set_option hygiene false in
local notation "Base" => (Joint).signature
set_option hygiene false in
local notation "Before" => earlier.compiled.headers
set_option hygiene false in
local notation "Fresh" => (Request).header
set_option hygiene false in
local notation "OldRoot" => (Sum.inl : earlier.Root → (Base).Constructor)
set_option hygiene false in
local notation "BranchView(" branch ")" => branchView branches branch
set_option hygiene false in
local notation "Lift(" branch ")" => jointRoot branches branch
set_option hygiene false in
local notation "OldChecked" => earlier.compiled.result
set_option hygiene false in
local notation "OldGuardPolicy" => earlier.policy Before

theorem oldConditions : AdaptiveGuards.Scoped.Conditions (OldChecked).named.directShape C :=
  AdaptiveGuards.Scoped.of_finite_plan ((OldChecked).named.plan OldGuardPolicy) (OldChecked).guards

theorem branchConditions (branch : I) :
    AdaptiveGuards.Scoped.Conditions (branches branch).next.compiled.result.named.directShape C :=
  let source := (branches branch).next.compiled
  AdaptiveGuards.Scoped.of_finite_plan (source.result.named.plan ((branches branch).next.policy source.headers)) source.result.guards

/-- The inherited constructor domains align in the chosen actual scope
    even when there are no branches. -/
theorem adaptive_original_domain (op : earlier.signature.Operation) :
    (Scope).domains.context (OperationReindex.operation Base OldRoot op) =
      OperationReindex.context Base OldRoot ((OldChecked).named.domains.context op) :=
  (AppendCommutation.original_domains Before Fresh sortEq Assembly.classical Assembly.classical_complete
    earlier.body (Request).additions earlier.compiled.bodyRead (Whole).lowered (OldChecked).named (Scope) op).trans
    (AppendCommutation.typedContext_eq_operationReindex Before Fresh _)

private def movedDomains {first target : Signature J} (same : first = target) (doms : Signature.Domains first) :
    Signature.Domains target := same ▸ doms

private theorem prefix_retag {first target : Signature J} (same : first = target) (source : Signature.Domains first)
    (proof : ∀ op, AdaptiveGuards.PrefixReads (C := C) source (source.context op)) :
    ∀ op, AdaptiveGuards.PrefixReads (C := C) (movedDomains same source) ((movedDomains same source).context op) := by
  cases same
  exact proof

/-- Every actual merged dependent prefix obtains its adaptive
    computation proofs from its independently accepted source. -/
theorem adaptive_merged_prefix (op : (Base).Operation) :
    AdaptiveGuards.PrefixReads (C := C) (Scope).domains ((Scope).domains.context op) := by
  rcases op with ⟨root | root, choice⟩
  · let original : earlier.signature.Operation := ⟨root, choice⟩
    have ready := AdaptiveGuards.prefixes_reindex Base OldRoot (OldChecked).named.domains (Scope).domains
      (adaptive_original_domain branches) ((OldChecked).named.domains.context original) ((oldConditions (earlier := earlier)).1 original)
    exact (adaptive_original_domain branches original).symm ▸ ready
  · let fresh : (Fresh).signature.Operation := ⟨root, choice⟩
    obtain ⟨branch, source, image⟩ := added_occurs_on_branch branches (policy := canonicalNewPolicy branches)
      (overlaps := canonicalShared branches) (coverage := .previouslyCompared) fresh
    have prior : AdaptiveGuards.PrefixReads (C := C) (branchDomains branches branch) ((branchDomains branches branch).context source) :=
      prefix_retag (read_branch_signature branches branch) (branches branch).next.compiled.result.named.domains
        (branchConditions branches branch).1 source
    have ready := AdaptiveGuards.prefixes_reindex Base (Lift(branch)) (branchDomains branches branch) (Scope).domains
      (domains_on_scoped_merge branches (Whole) branch) ((branchDomains branches branch).context source) prior
    exact Eq.mp (congrArg (fun current => AdaptiveGuards.PrefixReads (C := C) (Scope).domains
      ((Scope).domains.context current)) image)
      ((domains_on_scoped_merge branches (Whole) branch source).symm ▸ ready)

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

private theorem head_choice :
    Fresh = jointHeaders branches :=
  PointwiseCompiler.headers_exact
    (PointwiseAppend.IndexedBatch.headers_read (blocks branches) (declarations branches)) (jointHeaders branches)

private theorem accepted_header_agreement
    (header : Table.Checked sorts (table branches)) (same : header = jointHeaders branches) (block : I) :
    HeaderInclusion.Agreement (branches block).next.compiled.headers
      (Table.appendChecked earlier.table (table branches) sorts Before header)
      (Lift(block)) (branchLabel branches block) (branches block).next.table.names
      (prepared_name_lookup branches block) (branchInclusion branches block) := by
  cases same
  exact prepared_agreement branches block

private theorem retag_licensed_equation {first target : Signature J} (same : first = target)
    (doms : Signature.Domains first) {i d} (observed : Signature.Equation first i d)
    (licensed : observed.result.Licensed doms C (AdaptiveGuards.Writer (doms.context observed.op))) :
    let moved := cast (congrArg (fun sig => Signature.Equation sig i d) same) observed
    moved.result.Licensed (movedDomains same doms) C
      (AdaptiveGuards.Writer ((movedDomains same doms).context moved.op)) := by
  cases same
  exact licensed

private theorem observation_cast {sig : Signature J} {H : Type m} {heads : Names H sig.Operation}
    {i d} {one next : Named.Equation VarLabel heads i d} (same : one = next) (observation : one.Checked) :
    HeaderInclusion.indexObservation (same ▸ observation : next.Checked) =
      HeaderInclusion.indexObservation observation := by
  cases same
  rfl

private theorem inherited_index_exact
    {Old New OL NL : Type m} {old : Table SortLabel VarLabel Token Old OL} {new : Table SortLabel VarLabel Token New NL}
    {before : Table.Checked sorts old} {after : Table.Checked sorts new}
    {body : Body (J := J) old} {additions : Additions (J := J) old new}
    {first : Named.Source VarLabel before.names}
    {next : Named.Source VarLabel (Table.appendChecked old new sorts before after).names}
    (oldRead : body.lower before sortEq Assembly.classical = some first)
    (newRead : (Body.append old new body additions).lower (Table.appendChecked old new sorts before after)
      sortEq Assembly.classical = some next)
    (oldScope : first.Scoped) (newScope : next.Scoped) {i d} (name : body.IndexLaw i d) :
    indexedObservation newScope (cast (index_address newRead i d).symm (Sum.inl name)) =
      OperationReindex.equation (Table.appendChecked old new sorts before after).signature Sum.inl
        (indexedObservation oldScope (cast (index_address oldRead i d).symm name)) := by
  let joined := Table.appendChecked old new sorts before after
  obtain ⟨_, oldLaws, _, oldEach, oldSource⟩ := body.lower_exact before sortEq Assembly.classical oldRead
  obtain ⟨_, newLaws, _, newEach, newSource⟩ := (Body.append old new body additions).lower_exact joined sortEq Assembly.classical newRead
  subst first next
  let oldLaw := oldLaws ⟨i,d,name⟩
  let newLaw := newLaws ⟨i,d,Sum.inl name⟩
  have equalLaw : newLaw = AppendCommutation.namedEquation before after oldLaw :=
    Option.some.inj ((newEach ⟨i,d,Sum.inl name⟩).symm.trans
      (AppendCommutation.equation_lower_replay before after sortEq (body.index name) oldLaw (oldEach ⟨i,d,name⟩)))
  let oldProof : oldLaw.Checked := oldScope.indices ⟨i,d,name⟩
  let newProof : newLaw.Checked := newScope.indices ⟨i,d,Sum.inl name⟩
  let widened : (AppendCommutation.namedEquation before after oldLaw).Checked := equalLaw ▸ newProof
  have selected := AppendCommutation.scoped_equation_exact before after sortEq Assembly.classical Assembly.classical_complete oldProof widened
  change HeaderInclusion.indexObservation newProof =
    OperationReindex.equation joined.signature Sum.inl (HeaderInclusion.indexObservation oldProof)
  exact (observation_cast equalLaw newProof).symm.trans ((congrArg HeaderInclusion.indexObservation selected).trans
    (AppendCommutation.checkedEquation_eq_operationReindex before after oldProof))

private theorem cast_return {A B : Type m} (same : A = B) (value : A) :
    cast same.symm (cast same value) = value := by
  cases same
  rfl

/-- All actual indexed observations, at both old and freshly
    indexed addresses, inherit their adaptive guard witnesses. -/
theorem adaptive_merged_index (address : (Scope).direct.IndexAddress) :
    let law := (Scope).direct.index address.2.2
    ((Scope).directShape.index address).Licensed (Scope).domains C (AdaptiveGuards.Writer ((Scope).domains.context law.op)) := by
  rcases address with ⟨i, d, name⟩
  let origin := cast (index_address (Whole).lowered i d) name
  have exactName : cast (index_address (Whole).lowered i d).symm origin = name :=
    cast_return (index_address (Whole).lowered i d) name
  cases originEq : origin with
  | inl old =>
    let selected := cast (index_address earlier.compiled.bodyRead i d).symm old
    let previous := indexedObservation (OldChecked).named selected
    have licensed : previous.result.Licensed (OldChecked).named.domains C
        (AdaptiveGuards.Writer ((OldChecked).named.domains.context previous.op)) :=
      (oldConditions (earlier := earlier)).2.1 ⟨i,d,selected⟩
    have carried := AdaptiveGuards.equation_reindex Base OldRoot (OldChecked).named.domains (Scope).domains
      (adaptive_original_domain branches) previous licensed
    have selectedEq : cast (index_address (Whole).lowered i d).symm (Sum.inl old) = name :=
      (congrArg (cast (index_address (Whole).lowered i d).symm) originEq.symm).trans exactName
    have observe : indexedObservation (Scope) name = OperationReindex.equation Base OldRoot previous :=
      (congrArg (indexedObservation (Scope) (i := i) (d := d)) selectedEq.symm).trans
        (inherited_index_exact earlier.compiled.bodyRead (Whole).lowered (OldChecked).named (Scope) old)
    change (indexedObservation (Scope) name).result.Licensed (Scope).domains C
      (AdaptiveGuards.Writer ((Scope).domains.context (indexedObservation (Scope) name).op))
    rw [observe]
    exact carried
  | inr added =>
    obtain ⟨branch, rawName⟩ := added
    let first := (branches branch).next.compiled
    let selected := cast (index_address first.bodyRead i d).symm (Sum.inr rawName)
    let previous := indexedObservation first.result.named selected
    have licensed : previous.result.Licensed first.result.named.domains C
        (AdaptiveGuards.Writer (first.result.named.domains.context previous.op)) :=
      (branchConditions branches branch).2.1 ⟨i,d,selected⟩
    let source := cast (congrArg (fun sig => Signature.Equation sig i d) (read_branch_signature branches branch)) previous
    have now : source.result.Licensed (branchDomains branches branch) C
        (AdaptiveGuards.Writer ((branchDomains branches branch).context source.op)) :=
      retag_licensed_equation (read_branch_signature branches branch) first.result.named.domains previous licensed
    have carried := AdaptiveGuards.equation_reindex Base (Lift(branch))
      (branchDomains branches branch) (Scope).domains (domains_on_scoped_merge branches (Whole) branch) source now
    let jointAddress : (Request).additions.IndexLaw i d := ⟨branch, rawName⟩
    have selectedEq : cast (index_address (Whole).lowered i d).symm (Sum.inr jointAddress) = name :=
      (congrArg (cast (index_address (Whole).lowered i d).symm) originEq.symm).trans exactName
    let checked := accepted_header_agreement branches Fresh (head_choice branches) branch
    have observe : indexedObservation (Scope) name = OperationReindex.equation Base (Lift(branch)) source :=
      (congrArg (indexedObservation (Scope) (i := i) (d := d)) selectedEq.symm).trans
        (scoped_index_exact checked first.bodyRead (Whole).lowered first.result.named (Scope)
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

private def checkedCellBundle {sig : Signature J} {H : Type m} {heads : Names H sig.Operation}
    {d : Nat} {raw : Named.Cell VarLabel heads d} (read : raw.Checked)
    (width : (sig.head read.op.val).cube = d + 1) : HeaderInclusion.CellBundle sig :=
  ⟨d, read.op.val, ⟨width, fun side => (read.ends side).code⟩⟩

private theorem checked_cell_width {sig : Signature J} {H : Type m} {heads : Names H sig.Operation}
    {d : Nat} {old new : Named.Cell VarLabel heads d} (same : old = new) (read : old.Checked) :
    (sig.head (same ▸ read : new.Checked).op.val).cube = (sig.head read.op.val).cube := by
  cases same
  rfl

private theorem checked_cell_cast {sig : Signature J} {H : Type m} {heads : Names H sig.Operation}
    {d : Nat} {old new : Named.Cell VarLabel heads d} (same : old = new) (read : old.Checked)
    (oldWidth : (sig.head read.op.val).cube = d + 1)
    (newWidth : (sig.head (same ▸ read : new.Checked).op.val).cube = d + 1) :
    checkedCellBundle (same ▸ read : new.Checked) newWidth = checkedCellBundle read oldWidth := by
  cases same
  rfl

private theorem checked_bundles_same {sig : Signature J} {H : Type m} {heads : Names H sig.Operation}
    {d : Nat} {raw : Named.Cell VarLabel heads d} {first next : raw.Checked}
    (same : first = next) (before : (sig.head first.op.val).cube = d + 1)
    (after : (sig.head next.op.val).cube = d + 1) :
    checkedCellBundle first before = checkedCellBundle next after := by
  cases same
  rfl

private theorem checked_cell_width_widens
    {Old New OL NL : Type m} {old : Table SortLabel VarLabel Token Old OL} {new : Table SortLabel VarLabel Token New NL}
    (before : Table.Checked sorts old) (after : Table.Checked sorts new)
    {d} {body : Named.Cell VarLabel before.names d}
    (read : body.Checked) (width : (before.signature.head read.op.val).cube = d + 1) :
    checkedCellBundle (AppendCommutation.checkedCell before after read) width =
      HeaderInclusion.reindexCellBundle (Table.appendChecked old new sorts before after).signature Sum.inl
        (checkedCellBundle read width) := by
  apply congrArg (Sigma.mk d)
  apply congrArg (Sigma.mk _)
  refine congrArg (fun endpoints => (⟨width, endpoints⟩ : IdentityConstructor
    (Table.appendChecked old new sorts before after).signature
    (Table.oldTyped old new sorts before after read.op.val) d)) (funext fun side => ?_)
  exact AppendCommutation.typedCode_eq_operationReindex before after (read.ends side).code

set_option maxHeartbeats 1000000 in
private theorem inherited_cell_exact
    {Old New OL NL : Type m} {old : Table SortLabel VarLabel Token Old OL} {new : Table SortLabel VarLabel Token New NL}
    {before : Table.Checked sorts old} {after : Table.Checked sorts new}
    {body : Body (J := J) old} {added : Additions (J := J) old new}
    {first : Named.Source VarLabel before.names}
    {next : Named.Source VarLabel (Table.appendChecked old new sorts before after).names}
    (oldRead : body.lower before sortEq Assembly.classical = some first)
    (newRead : (Body.append old new body added).lower (Table.appendChecked old new sorts before after)
      sortEq Assembly.classical = some next)
    (previous : first.Scoped) (current : next.Scoped) (name : body.Identity)
    (beforeWidth : let oldName := cast (cell_address oldRead).symm name
      (before.signature.head (previous.cells oldName).op.val).cube = first.dimension oldName + 1) :
    let oldName := cast (cell_address oldRead).symm name
    let newName := cast (cell_address newRead).symm (Sum.inl name)
    ∃ width : ((Table.appendChecked old new sorts before after).signature.head (current.cells newName).op.val).cube =
        next.dimension newName + 1,
      scopedCellObservation current newName width =
        HeaderInclusion.reindexCellBundle (Table.appendChecked old new sorts before after).signature Sum.inl
          (scopedCellObservation previous oldName beforeWidth) := by
  let joined := Table.appendChecked old new sorts before after
  obtain ⟨_, _, _, _, oldSource⟩ := body.lower_exact before sortEq Assembly.classical oldRead
  obtain ⟨_, _, _, _, newSource⟩ := (Body.append old new body added).lower_exact joined sortEq Assembly.classical newRead
  subst first next
  let beforeCell : ((body.identity name).lower before).Checked := previous.cells name
  let newCell : (((body.identity name).embed old new).lower joined).Checked := current.cells (Sum.inl name)
  have same := AppendCommutation.cell_lower_commutes before after (body.identity name)
  let moved : (AppendCommutation.namedCell before after ((body.identity name).lower before)).Checked :=
    same ▸ newCell
  have exactCell := AppendCommutation.scoped_cell_exact before after sortEq Assembly.classical Assembly.classical_complete
    beforeCell moved
  have widenedWidth : (joined.signature.head moved.op.val).cube = (body.identity name).dimension + 1 :=
    (congrArg (fun reading : (AppendCommutation.namedCell before after ((body.identity name).lower before)).Checked =>
      (joined.signature.head reading.op.val).cube) exactCell).trans beforeWidth
  have width : (joined.signature.head newCell.op.val).cube = (body.identity name).dimension + 1 :=
    (checked_cell_width same newCell).symm.trans widenedWidth
  refine ⟨width, ?_⟩
  change checkedCellBundle newCell width =
    HeaderInclusion.reindexCellBundle joined.signature Sum.inl (checkedCellBundle beforeCell beforeWidth)
  have movedBundle := checked_cell_cast same newCell width widenedWidth
  have aligned := checked_bundles_same exactCell widenedWidth beforeWidth
  exact movedBundle.symm.trans (aligned.trans (checked_cell_width_widens before after beforeCell beforeWidth))

private theorem retag_cell_licensed {first target : Signature J} (same : first = target)
    (doms : Signature.Domains first) (cell : HeaderInclusion.CellBundle first) (side : Bool)
    (licensed : (cell.2.2.endpoint side).Licensed doms C (AdaptiveGuards.Writer (doms.context cell.2.1))) :
    let moved := cast (congrArg HeaderInclusion.CellBundle same) cell
    (moved.2.2.endpoint side).Licensed (movedDomains same doms) C
      (AdaptiveGuards.Writer ((movedDomains same doms).context moved.2.1)) := by
  cases same
  exact licensed

private def cell_licensed {sig : Signature J} (doms : Signature.Domains sig) (cell : HeaderInclusion.CellBundle sig)
    (side : Bool) : Prop :=
  (cell.2.2.endpoint side).Licensed doms C (AdaptiveGuards.Writer (doms.context cell.2.1))

/-- Every compiled cell has its actual dimension and both adaptive
    endpoint proofs, carried from its exact source address. -/
theorem adaptive_merged_cell (name : (Scope).direct.Cell) :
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
    let sourceName := cast (cell_address earlier.compiled.bodyRead).symm old
    let sourceWidth := (oldConditions (earlier := earlier)).2.2.1 sourceName
    let original := scopedCellObservation (OldChecked).named sourceName sourceWidth
    have exactName : cast (cell_address (Whole).lowered).symm (Sum.inl old) = name :=
      (congrArg (cast (cell_address (Whole).lowered).symm) origin.symm).trans recovered
    refine Eq.mp (congrArg needs exactName) ?_
    obtain ⟨width, observation⟩ := inherited_cell_exact earlier.compiled.bodyRead (Whole).lowered
      (OldChecked).named (Scope) old sourceWidth
    refine ⟨width, ?_⟩
    intro side
    have originalLicense : cell_licensed (C := C) (OldChecked).named.domains original side :=
      (oldConditions (earlier := earlier)).2.2.2 (sourceName, side)
    change cell_licensed (C := C) (Scope).domains
      (scopedCellObservation (Scope) (cast (cell_address (Whole).lowered).symm (Sum.inl old)) width) side
    rw [observation]
    exact AdaptiveGuards.equation_reindex Base OldRoot (OldChecked).named.domains (Scope).domains
      (adaptive_original_domain branches) (original.2.2.equation side) originalLicense
  | inr added =>
    obtain ⟨branch, rawName⟩ := added
    let previous := (branches branch).next.compiled
    let sourceName := cast (cell_address previous.bodyRead).symm (Sum.inr rawName)
    let sourceWidth := (branchConditions branches branch).2.2.1 sourceName
    let original := scopedCellObservation previous.result.named sourceName sourceWidth
    let jointAddress : (Request).additions.Identity := ⟨branch, rawName⟩
    have exactName : cast (cell_address (Whole).lowered).symm (Sum.inr jointAddress) = name :=
      (congrArg (cast (cell_address (Whole).lowered).symm) origin.symm).trans recovered
    refine Eq.mp (congrArg needs exactName) ?_
    let width := assembled_cell_size branches (Whole) jointAddress
    refine ⟨width, ?_⟩
    intro side
    let read := cast (congrArg HeaderInclusion.CellBundle (read_branch_signature branches branch)) original
    have originalLicense : cell_licensed (C := C) previous.result.named.domains original side :=
      (branchConditions branches branch).2.2.2 (sourceName, side)
    have normalized : cell_licensed (C := C) (branchDomains branches branch) read side :=
      retag_cell_licensed (read_branch_signature branches branch) previous.result.named.domains original side originalLicense
    let agreement := accepted_header_agreement branches Fresh (head_choice branches) branch
    have observation : scopedCellObservation (Scope) (cast (cell_address (Whole).lowered).symm (Sum.inr jointAddress)) width =
        HeaderInclusion.reindexCellBundle Base (Lift(branch)) read :=
      scoped_cell_exact agreement previous.bodyRead (Whole).lowered previous.result.named (Scope)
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
theorem adaptive_joint_conditions : AdaptiveGuards.Scoped.Conditions (Scope).directShape C :=
  ⟨adaptive_merged_prefix branches, adaptive_merged_index branches,
    fun name => (adaptive_merged_cell branches name).1,
    fun address => (adaptive_merged_cell branches address.1).2 address.2⟩

noncomputable def adaptiveCertificate : (Scope).direct.Certificate C :=
  AdaptiveGuards.Scoped.certify (Scope).directShape (adaptive_joint_conditions branches)

/-- The actual adaptive checker returns the exact compiled certificate
    from the independent original and branch certificates. -/
theorem adaptive_compiler_replay :
    checkAdaptive branches = some (adaptiveCertificate branches) :=
  checkAdaptive_replay branches (adaptive_joint_conditions branches)

/-- If the fixed-basis compiler also accepts, its certificate is the
    same one, with the original indexed and endpoint codes intact. -/
theorem adaptive_certificate_agrees_with_fixed
    (guards : (Request).Demands (synthesizeReadings branches (policy := canonicalNewPolicy branches)
      (overlaps := canonicalShared branches) (coverage := .previouslyCompared))) :
    adaptiveCertificate branches =
      (accepted branches (synthesizeReadings branches (policy := canonicalNewPolicy branches)
        (overlaps := canonicalShared branches) (coverage := .previouslyCompared)) guards).next.compiled.result.certificate :=
  Option.some.inj ((adaptive_compiler_replay branches).symm.trans (checkAdaptive_agrees branches guards))

section Relative

variable {X Y : Diagram.{m,m,m} J} (seed : earlier.Rows X)

set_option hygiene false in
local notation "Sparse" => Relative.seedRows Before Fresh seed
set_option hygiene false in
local notation "Result" => (adaptiveCertificate branches).lower

noncomputable abbrev adaptiveFree := RelativeModel.Free Result Sparse
noncomputable abbrev adaptiveRows := RelativeModel.rows Result Sparse
noncomputable abbrev adaptiveUnit := RelativeModel.unit Result Sparse

theorem adaptive_canonical_model :
    FullTarget (adaptiveRows branches seed) ((Result).domains.templates C) ∧
      (Result).RowsCompute (adaptiveRows branches seed) :=
  ⟨RelativeModel.full Result Sparse,
    RelativeModel.computes Result Sparse (adaptiveCertificate branches).typed⟩

/-- The adaptive certificate gives the strict relative
    universal property on the assigned original rows. -/
theorem adaptive_free_initial
    (target : DemandInterpretation.{m,m,m,m,m,m,m,m,m} ((Base).profile C) Y)
    (full : FullTarget target ((Result).domains.templates C)) (laws : (Result).RowsCompute target)
    (base : DiagramMap X Y) (keepsSeed : DemandInterpretation.Map seed (Relative.reduct Before Fresh target) base) :
    ∃ chosen : DiagramMap (adaptiveFree branches seed) Y,
      Nonempty (DemandInterpretation.Map (adaptiveRows branches seed) target chosen) ∧
      composeMap (adaptiveUnit branches seed) chosen = base ∧
      ∀ other, DemandInterpretation.Map (adaptiveRows branches seed) target other →
        composeMap (adaptiveUnit branches seed) other = base → other = chosen :=
  adaptive_relative_initial branches seed (adaptiveCertificate branches) target full laws base keepsSeed

end Relative

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction.IndexedRawMerge
