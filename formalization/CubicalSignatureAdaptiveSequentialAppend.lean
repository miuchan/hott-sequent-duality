import CubicalSignatureAdaptiveIndexedMerge

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction.AdaptiveSequential

open Signature LedgerIteration ConstructorCharts ScheduledTarget PresentationEquivalence DeclarativeRaw
open DeclarativeRaw.Named (Names)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}

section Source

variable {Root Label : Type m} {table : Table SortLabel VarLabel Token Root Label}

/-- A reusable accepted source includes its actual named scope and
    adaptive witnesses. It has no single finite guard policy input. -/
structure Compiled (C : DiagramChain.{m,m,m,m} S J) (sorts : Names SortLabel J.Obj)
    (sortEq : DecidableEq J.Obj) (body : Body (J := J) table) where
  headers : Table.Checked sorts table
  named : Named.Source VarLabel headers.names
  read : body.lower headers sortEq Assembly.classical = some named
  scope : named.Scoped
  guards : AdaptiveGuards.Scoped.Conditions scope.directShape C

variable (body : Body (J := J) table)

/-- Check the original raw header and body just once, and run the
    adaptive proof-producing checker on the actual resolved scope. -/
noncomputable def check (C : DiagramChain.{m,m,m,m} S J) (sorts : Names SortLabel J.Obj)
    (sortEq : DecidableEq J.Obj) : Option (Compiled C sorts sortEq body) := do
  let header ← Table.check sorts table Assembly.classical
  let named ← (body.lower header sortEq Assembly.classical).attach
  let scope ← named.val.scope sortEq Assembly.classical
  match AdaptiveGuards.Scoped.run scope.directShape C Assembly.classical with
  | none => none
  | some guards => some ⟨header, named.val, named.property, scope, guards.down⟩

theorem check_replay (compiled : Compiled C sorts sortEq body) :
    check body C sorts sortEq = some compiled := by
  cases compiled with
  | mk headers named read scope guards =>
    unfold check
    rw [Table.check_replay sorts table Assembly.classical Assembly.classical_complete headers]
    change ((body.lower headers sortEq Assembly.classical).attach.bind _) = _
    rw [Option.attach_eq_some _ ⟨named, read⟩]
    change (named.scope sortEq Assembly.classical).bind _ = _
    rw [named.scope_replay sortEq Assembly.classical Assembly.classical_complete scope]
    have valid := (AdaptiveGuards.Scoped.run_iff scope.directShape C Assembly.classical Assembly.classical_complete).mpr guards
    cases outcome : AdaptiveGuards.Scoped.run scope.directShape C Assembly.classical with
    | none => rw [outcome] at valid; cases valid
    | some found => simp only [Option.bind, outcome]

end Source

structure Stage (C : DiagramChain.{m,m,m,m} S J)
    {SortLabel VarLabel Token : Type m} (sorts : Names SortLabel J.Obj) (sortEq : DecidableEq J.Obj) where
  Root : Type m
  Label : Type m
  table : Table SortLabel VarLabel Token Root Label
  body : Body (J := J) table
  compiled : Compiled C sorts sortEq body

set_option hygiene false in
local notation "StageType" => Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq

namespace Stage

variable (accepted : StageType)

abbrev signature := accepted.compiled.headers.signature
abbrev certificate := AdaptiveGuards.Scoped.certify accepted.compiled.scope.directShape accepted.compiled.guards
abbrev written := accepted.certificate.lower

abbrev Rows (X : Diagram.{m,m,m} J) :=
  DemandInterpretation.{m,m,m,m,m,m,m,m,m} (accepted.signature.profile C) X

theorem replays : check accepted.body C sorts sortEq = some accepted.compiled :=
  check_replay accepted.body accepted.compiled

end Stage

variable (earlier : StageType)
  {Root Label : Type m} {table : Table SortLabel VarLabel Token Root Label}
  (header : Table.Checked sorts table) (added : Additions (J := J) earlier.table table)
  (read : NewRead earlier.compiled.headers header added sortEq Assembly.classical)

set_option hygiene false in
local notation "Before" => earlier.compiled.headers
set_option hygiene false in
local notation "Joined" => Table.appendChecked earlier.table table sorts Before header
set_option hygiene false in
local notation "Appended" => Body.append earlier.table table earlier.body added
set_option hygiene false in
local notation "OldRoot" => (Sum.inl : earlier.Root → (Joined).signature.Constructor)

/-- Reuse the accepted source as the old input of the existing raw
    dependent-scope append. Fresh clauses may use the old operations. -/
noncomputable def scopedAppend : ScopedPackage Before header added sortEq Assembly.classical earlier.body :=
  Classical.choice (build_scope Before header added sortEq Assembly.classical earlier.body Assembly.classical_complete
    earlier.compiled.read earlier.compiled.scope read)

set_option hygiene false in
local notation "Whole" => scopedAppend earlier header added read
set_option hygiene false in
local notation "OldScope" => earlier.compiled.scope
set_option hygiene false in
local notation "NewScope" => (Whole).scope

theorem original_domains_exact (op : earlier.signature.Operation) :
    (NewScope).domains.context (OperationReindex.operation (Joined).signature OldRoot op) =
      OperationReindex.context (Joined).signature OldRoot ((OldScope).domains.context op) :=
  (AppendCommutation.original_domains Before header sortEq Assembly.classical Assembly.classical_complete
    earlier.body added earlier.compiled.read (Whole).lowered (OldScope) (NewScope) op).trans
      (AppendCommutation.typedContext_eq_operationReindex Before header _)

theorem inherited_prefix (op : earlier.signature.Operation) :
    AdaptiveGuards.PrefixReads (C := C) (NewScope).domains
      ((NewScope).domains.context (OperationReindex.operation (Joined).signature OldRoot op)) :=
  (original_domains_exact earlier header added read op).symm ▸
    AdaptiveGuards.prefixes_reindex (Joined).signature OldRoot (OldScope).domains (NewScope).domains
      (original_domains_exact earlier header added read) ((OldScope).domains.context op) (earlier.compiled.guards.1 op)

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

private def cell_licensed {sig : Signature J} (doms : Signature.Domains sig) (cell : HeaderInclusion.CellBundle sig)
    (side : Bool) : Prop :=
  (cell.2.2.endpoint side).Licensed doms C (AdaptiveGuards.Writer (doms.context cell.2.1))

private def IndexCheck {sig : Signature J} {H : Type m} {names : Names H sig.Operation}
    {named : Named.Source VarLabel names} (scope : named.Scoped) {i d}
    (address : named.IndexLaw i d) : Prop :=
  let equation := indexedObservation scope address
  equation.result.Licensed scope.domains C (AdaptiveGuards.Writer (scope.domains.context equation.op))

private def CellChecks {sig : Signature J} {H : Type m} {names : Names H sig.Operation}
    {named : Named.Source VarLabel names} (scope : named.Scoped) (address : named.Identity) : Prop :=
  (sig.head (scope.direct.cell address)).cube = scope.direct.dimension address + 1 ∧
    ∀ side, (scope.directShape.endpoint address side).Licensed scope.domains C
      (AdaptiveGuards.Writer (scope.domains.context (scope.direct.cell address)))

theorem inherited_index {i d} (name : earlier.body.IndexLaw i d) :
    IndexCheck (C := C) (NewScope) (cast (index_address (Whole).lowered i d).symm (Sum.inl name)) := by
  let sourceName := cast (index_address earlier.compiled.read i d).symm name
  let observed := indexedObservation (OldScope) sourceName
  have licensed : IndexCheck (C := C) (OldScope) sourceName := earlier.compiled.guards.2.1 ⟨i,d,sourceName⟩
  have readback := inherited_index_exact earlier.compiled.read (Whole).lowered (OldScope) (NewScope) name
  unfold IndexCheck
  rw [readback]
  exact AdaptiveGuards.equation_reindex (Joined).signature OldRoot (OldScope).domains (NewScope).domains
    (original_domains_exact earlier header added read) observed licensed

theorem inherited_cell (name : earlier.body.Identity) :
    CellChecks (C := C) (NewScope) (cast (cell_address (Whole).lowered).symm (Sum.inl name)) := by
  let sourceName := cast (cell_address earlier.compiled.read).symm name
  let beforeWidth := earlier.compiled.guards.2.2.1 sourceName
  let original := scopedCellObservation (OldScope) sourceName beforeWidth
  obtain ⟨width, readback⟩ := inherited_cell_exact earlier.compiled.read (Whole).lowered (OldScope) (NewScope) name beforeWidth
  refine ⟨width, ?_⟩
  intro side
  have accepted : cell_licensed (C := C) (OldScope).domains original side :=
    earlier.compiled.guards.2.2.2 (sourceName, side)
  change cell_licensed (C := C) (NewScope).domains
    (scopedCellObservation (NewScope) (cast (cell_address (Whole).lowered).symm (Sum.inl name)) width) side
  rw [readback]
  exact AdaptiveGuards.equation_reindex (Joined).signature OldRoot (OldScope).domains (NewScope).domains
    (original_domains_exact earlier header added read) (original.2.2.equation side) accepted

/-- At the actual widened scope, only the newly written dependent
    prefixes, index equations and cell sides are separate inputs. -/
structure AddedChecks : Prop where
  prefixes : ∀ op : header.signature.Operation,
    AdaptiveGuards.PrefixReads (C := C) (NewScope).domains ((NewScope).domains.context (newTyped Before header op))
  indices : ∀ {i d} (name : added.IndexLaw i d),
    IndexCheck (C := C) (NewScope) (cast (index_address (Whole).lowered i d).symm (Sum.inr name))
  cells : ∀ name : added.Identity,
    CellChecks (C := C) (NewScope) (cast (cell_address (Whole).lowered).symm (Sum.inr name))

private theorem recover_old_or_fresh {A Old New : Type m} (same : A = (Old ⊕ New)) (name : A) :
    (∃ old, cast same.symm (Sum.inl old) = name) ∨ (∃ new, cast same.symm (Sum.inr new) = name) := by
  have exact := cast_return same name
  cases chosen : cast same name with
  | inl address => exact Or.inl ⟨address, (congrArg (cast same.symm) chosen.symm).trans exact⟩
  | inr address => exact Or.inr ⟨address, (congrArg (cast same.symm) chosen.symm).trans exact⟩

/-- All old tests are supplied by the accepted adaptive source. The
    whole checker therefore asks precisely for the added clauses. -/
theorem scope_conditions_iff :
    AdaptiveGuards.Scoped.Conditions (NewScope).directShape C ↔ AddedChecks earlier header added read := by
  constructor
  · intro all
    exact ⟨fun op => all.1 (newTyped Before header op),
      fun {i d} name => all.2.1 ⟨i,d,cast (index_address (Whole).lowered i d).symm (Sum.inr name)⟩,
      fun name => ⟨all.2.2.1 _, fun side => all.2.2.2 (cast (cell_address (Whole).lowered).symm (Sum.inr name), side)⟩⟩
  · intro addedChecks
    have contexts : ∀ op, AdaptiveGuards.PrefixReads (C := C) (NewScope).domains ((NewScope).domains.context op) := by
      rintro ⟨root | root, choice⟩
      · exact inherited_prefix earlier header added read ⟨root, choice⟩
      · exact addedChecks.prefixes ⟨root, choice⟩
    have indices : ∀ {i d} (name : (Whole).named.IndexLaw i d), IndexCheck (C := C) (NewScope) name := by
      intro i d name
      rcases recover_old_or_fresh (index_address (Whole).lowered i d) name with ⟨old, rfl⟩ | ⟨fresh, rfl⟩
      · exact inherited_index earlier header added read old
      · exact addedChecks.indices fresh
    have cells : ∀ (name : (Whole).named.Identity), CellChecks (C := C) (NewScope) name := by
      intro name
      rcases recover_old_or_fresh (cell_address (Whole).lowered) name with ⟨old, rfl⟩ | ⟨fresh, rfl⟩
      · exact inherited_cell earlier header added read old
      · exact addedChecks.cells fresh
    exact ⟨contexts, fun address => indices address.2.2, fun name => (cells name).1,
      fun address => (cells address.1).2 address.2⟩

/-- Local adaptive evidence yields a reusable actual accepted upper
    source, with unchanged old readings and exact widened observations. -/
noncomputable def append (fresh : AddedChecks earlier header added read) : StageType where
  Root := earlier.Root ⊕ Root
  Label := earlier.Label ⊕ Label
  table := Table.append earlier.table table
  body := Appended
  compiled := ⟨Joined, (Whole).named, (Whole).lowered, (NewScope), (scope_conditions_iff earlier header added read).mpr fresh⟩

theorem replay_append (fresh : AddedChecks earlier header added read) :
    check Appended C sorts sortEq = some (append earlier header added read fresh).compiled :=
  (append earlier header added read fresh).replays

private theorem checker_scope_exact :
    (check Appended C sorts sortEq).isSome = (AdaptiveGuards.Scoped.run (NewScope).directShape C Assembly.classical).isSome := by
  unfold check
  rw [Table.check_replay sorts (Table.append earlier.table table) Assembly.classical Assembly.classical_complete Joined]
  change (((Appended).lower Joined sortEq Assembly.classical).attach.bind _).isSome = _
  rw [Option.attach_eq_some _ ⟨(Whole).named, (Whole).lowered⟩]
  change (((Whole).named.scope sortEq Assembly.classical).bind _).isSome = _
  rw [(Whole).named.scope_replay sortEq Assembly.classical Assembly.classical_complete (NewScope)]
  simp only [Option.bind]
  cases AdaptiveGuards.Scoped.run (NewScope).directShape C Assembly.classical <;> rfl

/-- The actual raw adaptive compiler accepts exactly the added checks
    once its independent new-clause scope reading is supplied. -/
theorem check_iff_added :
    (check Appended C sorts sortEq).isSome ↔ AddedChecks earlier header added read := by
  rw [checker_scope_exact earlier header added read]
  exact (AdaptiveGuards.Scoped.run_iff (NewScope).directShape C Assembly.classical Assembly.classical_complete).trans
    (scope_conditions_iff earlier header added read)

omit read in
/-- Exact reflection exposes the new-clause readings and the added
    adaptive proof obligations of an ordinary successful append. -/
theorem check_iff_reads_and_added :
    (check Appended C sorts sortEq).isSome ↔
      ∃ newRead : NewRead Before header added sortEq Assembly.classical, AddedChecks earlier header added newRead := by
  constructor
  · intro success
    let selected := (check Appended C sorts sortEq).get success
    have headerEq : selected.headers = Joined :=
      Option.some.inj ((Table.check_replay sorts (Table.append earlier.table table) Assembly.classical
        Assembly.classical_complete selected.headers).symm.trans
        (Table.check_replay sorts (Table.append earlier.table table) Assembly.classical Assembly.classical_complete Joined))
    obtain ⟨candidate, named, lowered, typed, _⟩ := selected
    change candidate = Joined at headerEq
    subst candidate
    let exactScope : ScopedPackage Before header added sortEq Assembly.classical earlier.body := ⟨named, lowered, typed⟩
    obtain ⟨newRead⟩ := new_reads_of_scope Before header added sortEq Assembly.classical earlier.body exactScope
    exact ⟨newRead, (check_iff_added earlier header added newRead).mp success⟩
  · rintro ⟨newRead, checked⟩
    exact (check_iff_added earlier header added newRead).mpr checked

section RelativeModels

variable (fresh : AddedChecks earlier header added read)
  {X Y : Diagram.{m,m,m} J} (seed : earlier.Rows X)

set_option hygiene false in
local notation "Upper" => append earlier header added read fresh
set_option hygiene false in
local notation "Sparse" => Relative.seedRows Before header seed

noncomputable abbrev relativeFree := RelativeModel.Free (Upper).written Sparse
noncomputable abbrev relativeRows := RelativeModel.rows (Upper).written Sparse
noncomputable abbrev relativeUnit := RelativeModel.unit (Upper).written Sparse

private def extend_seed_map {target : (Upper).Rows Y} {map : DiagramMap X Y}
    (carries : DemandInterpretation.Map seed (Relative.reduct Before header target) map) :
    DemandInterpretation.Map Sparse target map where
  row {op} entry := by
    rcases op with ⟨root | root, choice⟩
    · exact carries.row (op := ⟨root, choice⟩) entry
    · exact entry.elim
  input {op} entry slot := by
    rcases op with ⟨root | root, choice⟩
    · exact carries.input (op := ⟨root, choice⟩) entry slot
    · exact entry.elim
  output {op} entry := by
    rcases op with ⟨root | root, choice⟩
    · exact carries.output (op := ⟨root, choice⟩) entry
    · exact entry.elim

noncomputable def relativeUnitRows :
    DemandInterpretation.Map seed (Relative.reduct Before header (relativeRows earlier header added read fresh seed))
      (relativeUnit earlier header added read fresh seed) where
  row {op} entry := (RelativeModel.unitRows (Upper).written Sparse).row
    (op := OperationReindex.operation (Joined).signature OldRoot op) entry
  input {op} entry slot := (RelativeModel.unitRows (Upper).written Sparse).input
    (op := OperationReindex.operation (Joined).signature OldRoot op) entry slot
  output {op} entry := (RelativeModel.unitRows (Upper).written Sparse).output
    (op := OperationReindex.operation (Joined).signature OldRoot op) entry

theorem relative_model :
    FullTarget (relativeRows earlier header added read fresh seed) ((Upper).written.domains.templates C) ∧
      (Upper).written.RowsCompute (relativeRows earlier header added read fresh seed) :=
  ⟨RelativeModel.full (Upper).written Sparse, RelativeModel.computes (Upper).written Sparse (Upper).certificate.typed⟩

/-- The actual adaptive upper certificate has the strict universal
    property relative to the original assigned rows. -/
theorem relative_initial (target : (Upper).Rows Y) (full : FullTarget target ((Upper).written.domains.templates C))
    (laws : (Upper).written.RowsCompute target) (given : DiagramMap X Y)
    (carries : DemandInterpretation.Map seed (Relative.reduct Before header target) given) :
    ∃ map : DiagramMap (relativeFree earlier header added read fresh seed) Y,
      Nonempty (DemandInterpretation.Map (relativeRows earlier header added read fresh seed) target map) ∧
      composeMap (relativeUnit earlier header added read fresh seed) map = given ∧
      ∀ other, DemandInterpretation.Map (relativeRows earlier header added read fresh seed) target other →
      composeMap (relativeUnit earlier header added read fresh seed) other = given → other = map :=
  RelativeModel.initial (Upper).written Sparse (Upper).certificate.typed target full laws given
    (extend_seed_map earlier header added read fresh seed carries)

end RelativeModels

namespace FromIndexed

variable {start : FiniteAppendTower.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq Assembly.classical}
  {Index : Type m} (branches : Index → FiniteAppendTower.Step start)

set_option hygiene false in
local notation "MergeRequest" => IndexedRawMerge.canonicalRequest branches
set_option hygiene false in
local notation "MergeScope" => IndexedRawMerge.adaptiveScope branches

/-- The actual adaptive indexed merge is a reusable old source for
    further dependent appends, with its entire raw scope preserved. -/
noncomputable def realized : StageType where
  Root := start.Root ⊕ (MergeRequest).Root
  Label := start.Label ⊕ (MergeRequest).Label
  table := Table.append start.table (MergeRequest).table
  body := (MergeRequest).written
  compiled := ⟨(MergeRequest).joined, (MergeScope).named, (MergeScope).lowered,
    (MergeScope).scope, IndexedRawMerge.adaptive_joint_conditions branches⟩

theorem realized_certificate : (realized branches).certificate = IndexedRawMerge.adaptiveCertificate branches :=
  rfl

theorem realized_replay :
    check (MergeRequest).written C sorts sortEq = some (realized branches).compiled :=
  (realized branches).replays

end FromIndexed

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction.AdaptiveSequential
