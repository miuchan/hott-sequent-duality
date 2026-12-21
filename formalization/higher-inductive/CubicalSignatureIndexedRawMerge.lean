import CubicalSignatureIndependentRawMergeCoverage

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction.IndexedRawMerge

open Signature LedgerIteration ConstructorCharts
open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)
open FiniteAppendTower (Stage Step)
open PointwiseCompiler (HeaderReads headers headers_read headers_exact)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}

set_option hygiene false in
local notation "StageType" => Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq Assembly.classical

variable {earlier : StageType} {I : Type m} (branches : I → Step earlier)

abbrev blocks (i : I) := (branches i).table

/-- Each independently accepted fresh table is included at its actual
    block index, retaining external name trails and all slot profiles. -/
def freshInclusion (i : I) : RawInclusion (blocks branches i) (PointwiseAppend.IndexedBatch.table (blocks branches)) where
  name label := (⟨i, label.1⟩, label.2)
  apply := PointwiseAppend.IndexedBatch.rawOperation (blocks branches) i
  layout := PointwiseAppend.IndexedBatch.raw_layout (blocks branches) i
  lookup := PointwiseAppend.IndexedBatch.raw_lookup (blocks branches) i

def branchInclusion (i : I) :
    RawInclusion (Table.append earlier.table (blocks branches i))
      (Table.append earlier.table (PointwiseAppend.IndexedBatch.table (blocks branches))) :=
  (freshInclusion branches i).underOriginal earlier.table

/-- Build the joint raw bodies directly from the separately authored
    additions. Calls are translated within each branch's actual scope. -/
def bodies : PointwiseAppend.IndexedBatch.Bodies (earlier := earlier) (blocks branches) where
  arguments block op := (branchInclusion branches block).domains ((branches block).addition.arguments op)
  IndexLaw block := (branches block).addition.IndexLaw
  index {block _sort _dim} name := (branchInclusion branches block).equation ((branches block).addition.index name)
  Identity block := (branches block).addition.Identity
  identity block name := (branchInclusion branches block).cell ((branches block).addition.identity name)

abbrev table := PointwiseAppend.IndexedBatch.table (blocks branches)

def jointHeaders : Table.Checked sorts (table branches) :=
  ⟨fun root => (branches root.1).headers.declarations root.2⟩

theorem declarations (i : I) : HeaderReads sorts (blocks branches i) := headers_read (branches i).headers

set_option hygiene false in
local notation "Fresh" => headers (PointwiseAppend.IndexedBatch.headers_read (blocks branches) (declarations branches))
set_option hygiene false in
local notation "Joined" => Table.appendChecked earlier.table (table branches) sorts earlier.compiled.headers Fresh

noncomputable def request
    (policy : DeclarativeRaw.Named.Source.GuardPolicy (sig := (Joined).signature) C)
    (overlaps : SharedPolicy.SharedSupport earlier.compiled.headers Fresh Assembly.classical Assembly.classical_complete
      (earlier.policy earlier.compiled.headers)) (coverage : SharedPolicy.Coverage) : PointwiseAppend.Request earlier :=
  PointwiseAppend.IndexedBatch.request (blocks branches) (bodies branches) (declarations branches) policy overlaps coverage

section Accepted

variable {policy : DeclarativeRaw.Named.Source.GuardPolicy (sig := (Joined).signature) C}
  {overlaps : SharedPolicy.SharedSupport earlier.compiled.headers Fresh Assembly.classical Assembly.classical_complete
    (earlier.policy earlier.compiled.headers)} {coverage : SharedPolicy.Coverage}

set_option hygiene false in
local notation "Request" => request branches policy overlaps coverage

/-- The actual compiler needs precisely pointwise reads and declared
    guard conditions on the generated joint additions. -/
theorem check_iff :
    (ProfileCompiler.Independent.check (Request).written sortEq Assembly.classical (Request).joinedPolicy).isSome ↔
      ∃ reads : (Request).NewReadings, (Request).Demands reads :=
  (Request).check_iff

variable (reads : (Request).NewReadings) (guards : (Request).Demands reads)

noncomputable def accepted : Step earlier := (Request).step reads guards

set_option hygiene false in
local notation "Merged" => accepted branches reads guards

theorem compiler_replay :
    ProfileCompiler.Independent.check (Request).written sortEq Assembly.classical (Request).joinedPolicy =
      some (Merged).next.compiled :=
  (Request).step_replays reads guards

theorem actual_headers : (Merged).headers = jointHeaders branches :=
  headers_exact (PointwiseAppend.IndexedBatch.headers_read (blocks branches) (declarations branches)) (jointHeaders branches)

/-- Exact raw lookup/slot transport for each actual branch, including
    raw terms embedded in the readback of its new clauses. -/
theorem branch_lookup (i : I) (name : Table.HeadName
    (RootLabel := earlier.Label ⊕ (branches i).Label) (Token := Token)) :
    (Merged).next.table.rawLookup ((branchInclusion branches i).name name) =
      ((branches i).next.table.rawLookup name).map (branchInclusion branches i).apply :=
  (branchInclusion branches i).lookup name

theorem raw_argument (i : I) (op : (blocks branches i).RawOperation) :
    (Merged).next.body.arguments
      (Table.newRaw earlier.table (table branches) (PointwiseAppend.IndexedBatch.rawOperation (blocks branches) i op)) =
      (branchInclusion branches i).domains ((branches i).addition.arguments op) :=
  rfl

theorem raw_index (i : I) {sort dim} (name : (branches i).addition.IndexLaw sort dim) :
    (Merged).next.body.index (Sum.inr ⟨i, name⟩) =
      (branchInclusion branches i).equation ((branches i).addition.index name) :=
  rfl

theorem raw_cell (i : I) (name : (branches i).addition.Identity) :
    (Merged).next.body.identity (Sum.inr ⟨i, name⟩) =
      (branchInclusion branches i).cell ((branches i).addition.identity name) :=
  rfl

def branchRoot (i : I) :
    (branches i).next.signature.Constructor → (Merged).next.signature.Constructor
  | .inl old => .inl old
  | .inr root => .inr ⟨i, root⟩

theorem branch_signature (i : I) :
    OperationReindex.indexed (Merged).next.signature (branchRoot branches reads guards i) =
      (branches i).next.signature := by
  change OperationReindex.indexed (Table.appendChecked earlier.table (table branches) sorts earlier.compiled.headers
    (Merged).headers).signature _ = (branches i).next.signature
  rw [actual_headers branches reads guards]
  apply congrArg (Signature.mk (earlier.Root ⊕ (branches i).Root))
  funext name
  cases name <;> rfl

def branchLabel (i : I) : earlier.Label ⊕ (branches i).Label →
    earlier.Label ⊕ ((branch : I) × (branches branch).Label)
  | .inl old => .inl old
  | .inr label => .inr ⟨i, label⟩

theorem branch_name_lookup (i : I) (name : earlier.Label ⊕ (branches i).Label) :
    (Merged).next.table.names.lookup (branchLabel branches i name) =
      ((branches i).next.table.names.lookup name).map (branchRoot branches reads guards i) := by
  cases name with
  | inl name =>
    change (earlier.table.names.lookup name).map Sum.inl =
      ((earlier.table.names.lookup name).map Sum.inl).map (branchRoot branches reads guards i)
    cases earlier.table.names.lookup name <;> rfl
  | inr name =>
    change (((branches i).table.names.lookup name).map (Sigma.mk i)).map Sum.inr =
      (((branches i).table.names.lookup name).map Sum.inr).map (branchRoot branches reads guards i)
    cases (branches i).table.names.lookup name <;> rfl

theorem branch_table_restriction (i : I) :
    (branches i).next.table =
      HeaderInclusion.table (target := (Merged).next.table) (branches i).next.table.names
        (branchRoot branches reads guards i) := by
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

theorem accepted_header_exact :
    (Merged).next.compiled.headers =
      Table.appendChecked earlier.table (table branches) sorts earlier.compiled.headers (jointHeaders branches) :=
  congrArg (Table.appendChecked earlier.table (table branches) sorts earlier.compiled.headers)
    (actual_headers branches reads guards)

theorem branch_header_restriction (i : I) :
    cast (congrArg (Table.Checked sorts) (branch_table_restriction branches reads guards i))
      (branches i).next.compiled.headers =
      HeaderInclusion.checked (Merged).next.compiled.headers (branches i).next.table.names
        (branchRoot branches reads guards i) := by
  let same := branch_table_restriction branches reads guards i
  apply checked_ext
  intro root
  apply eq_of_heq
  refine (checked_cast same (branches i).next.compiled.headers root).trans ?_
  rw [accepted_header_exact branches reads guards]
  cases root <;> rfl

theorem branch_raw_restriction (i : I) :
    RawInclusion.retagSource (branch_table_restriction branches reads guards i) (branchInclusion branches i) =
      HeaderInclusion.rawInclusion (target := (Merged).next.table) (branches i).next.table.names
        (branchRoot branches reads guards i) (branchLabel branches i) (branch_name_lookup branches reads guards i) := by
  apply RawInclusion.retag_extensional
  · funext name
    rcases name with ⟨root | root, tokens⟩ <;> rfl
  · intro op
    let same := branch_table_restriction branches reads guards i
    have roots := RawInclusion.rawOperation_cast_root same op
    have choices := RawInclusion.rawOperation_cast_choice same op
    apply Sigma.ext
    · rcases op with ⟨root | root, choice⟩
      all_goals exact congrArg (branchRoot branches reads guards i) roots.symm
    · rcases op with ⟨root | root, choice⟩
      all_goals exact choices.symm

/-- Each branch is a literal restriction of the actual combined
    checked header, with the same raw inclusion used to build the batch. -/
theorem branchAgreement (i : I) :
    HeaderInclusion.Agreement (branches i).next.compiled.headers (Merged).next.compiled.headers
      (branchRoot branches reads guards i) (branchLabel branches i) (branches i).next.table.names
      (branch_name_lookup branches reads guards i) (branchInclusion branches i) :=
  ⟨branch_table_restriction branches reads guards i, branch_header_restriction branches reads guards i,
    branch_raw_restriction branches reads guards i⟩

abbrev IndexOrigin (sort : J.Obj) (dim : Nat) :=
  earlier.written.IndexLaw sort dim ⊕ ((i : I) × (branches i).addition.IndexLaw sort dim)

abbrev CellOrigin := earlier.written.Identity ⊕ ((i : I) × (branches i).addition.Identity)

private theorem cast_cancel {A B : Type m} (same : A = B) (input : A) : cast same.symm (cast same input) = input := by
  cases same
  rfl

/-- A compiled merged name is exactly one old law or a law with its
    actual branch index. Interpretations preserve the full address. -/
noncomputable def indexAt {sort dim} : IndexOrigin branches sort dim → (Merged).next.written.IndexLaw sort dim
  | .inl old => (Merged).originalIndex old
  | .inr added => (Merged).appendedIndex added

noncomputable def cellAt : CellOrigin branches → (Merged).next.written.Identity
  | .inl old => (Merged).originalCell old
  | .inr added => (Merged).appendedCell added

noncomputable def indexOrigin {sort dim} (name : (Merged).next.written.IndexLaw sort dim) : IndexOrigin branches sort dim :=
  match cast (Merged).next.indexType name with
  | .inl old => .inl (cast earlier.indexType.symm old)
  | .inr added => .inr added

noncomputable def cellOrigin (name : (Merged).next.written.Identity) : CellOrigin branches :=
  match cast (Merged).next.cellType name with
  | .inl old => .inl (cast earlier.cellType.symm old)
  | .inr added => .inr added

theorem raw_index_at {sort dim} (origin : IndexOrigin branches sort dim) :
    cast ((Merged).next.indexType (i := sort) (d := dim)) (indexAt branches reads guards origin) =
      origin.map (cast earlier.indexType) id := by
  rcases origin with old | added <;> exact cast_cancel ((Merged).next.indexType (i := sort) (d := dim)).symm _

theorem raw_cell_at (origin : CellOrigin branches) :
    cast (Merged).next.cellType (cellAt branches reads guards origin) =
      origin.map (cast earlier.cellType) id := by
  rcases origin with old | added <;> exact cast_cancel (Merged).next.cellType.symm _

theorem indexOrigin_at {sort dim} (origin : IndexOrigin branches sort dim) :
    indexOrigin branches reads guards (indexAt branches reads guards origin) = origin := by
  unfold indexOrigin
  rw [raw_index_at]
  rcases origin with old | added
  · exact congrArg Sum.inl (cast_cancel earlier.indexType old)
  · rfl

theorem cellOrigin_at (origin : CellOrigin branches) :
    cellOrigin branches reads guards (cellAt branches reads guards origin) = origin := by
  unfold cellOrigin
  rw [raw_cell_at]
  rcases origin with old | added
  · exact congrArg Sum.inl (cast_cancel earlier.cellType old)
  · rfl

theorem indexAt_origin {sort dim} (name : (Merged).next.written.IndexLaw sort dim) :
    indexAt branches reads guards (indexOrigin branches reads guards name) = name := by
  rcases (Merged).index_partition name with ⟨old, rfl⟩ | ⟨added, rfl⟩
  · exact congrArg (indexAt branches reads guards) (indexOrigin_at branches reads guards (.inl old))
  · exact congrArg (indexAt branches reads guards) (indexOrigin_at branches reads guards (.inr added))

theorem cellAt_origin (name : (Merged).next.written.Identity) :
    cellAt branches reads guards (cellOrigin branches reads guards name) = name := by
  rcases (Merged).cell_partition name with ⟨old, rfl⟩ | ⟨added, rfl⟩
  · exact congrArg (cellAt branches reads guards) (cellOrigin_at branches reads guards (.inl old))
  · exact congrArg (cellAt branches reads guards) (cellOrigin_at branches reads guards (.inr added))

/-- The full law address additionally retains the selected side of a cell. -/
abbrev LawOrigin :=
  (Σ sort : J.Obj, Σ dim : Nat, IndexOrigin branches sort dim) ⊕ (CellOrigin branches × Bool)

abbrev CompiledLaw := Σ sort : J.Obj, Σ dim : Nat, (Merged).next.written.Law sort dim

noncomputable def lawAt : LawOrigin branches → CompiledLaw branches reads guards
  | .inl ⟨sort, dim, name⟩ => ⟨sort, dim, .index (indexAt branches reads guards name)⟩
  | .inr ⟨cell, side⟩ => ⟨_, _, .endpoint (cellAt branches reads guards cell) side⟩

noncomputable def lawOrigin : CompiledLaw branches reads guards → LawOrigin branches
  | ⟨sort, dim, .index name⟩ => .inl ⟨sort, dim, indexOrigin branches reads guards name⟩
  | ⟨_, _, .endpoint name side⟩ => .inr ⟨cellOrigin branches reads guards name, side⟩

theorem lawOrigin_at (entry : LawOrigin branches) :
    lawOrigin branches reads guards (lawAt branches reads guards entry) = entry := by
  rcases entry with ⟨sort, dim, name⟩ | ⟨cell, side⟩
  · exact congrArg (fun key => (Sum.inl ⟨sort, dim, key⟩ : LawOrigin branches)) (indexOrigin_at branches reads guards name)
  · exact congrArg (fun key => (Sum.inr ⟨key, side⟩ : LawOrigin branches)) (cellOrigin_at branches reads guards cell)

theorem lawAt_origin (entry : CompiledLaw branches reads guards) :
    lawAt branches reads guards (lawOrigin branches reads guards entry) = entry := by
  rcases entry with ⟨sort, dim, name⟩
  cases name with
  | index name =>
    exact congrArg (fun key => (⟨sort, dim, .index key⟩ : CompiledLaw branches reads guards))
      (indexAt_origin branches reads guards name)
  | endpoint name side =>
    exact congrArg (fun key => (⟨_, _, .endpoint key side⟩ : CompiledLaw branches reads guards))
      (cellAt_origin branches reads guards name)

section CompiledObservations

private theorem index_replay
    {Old New OL NL : Type m} {before : Table SortLabel VarLabel Token Old OL} {target : Table SortLabel VarLabel Token New NL}
    {hBefore : Table.Checked sorts before} {hTarget : Table.Checked sorts target}
    {root : Old → New} {label : OL → NL} {heads : Names OL Old}
    {lookup : ∀ name, target.names.lookup (label name) = (heads.lookup name).map root}
    {included : RawInclusion before target}
    (alignment : HeaderInclusion.Agreement hBefore hTarget root label heads lookup included)
    {oldBody : Body (J := J) before} {newBody : Body (J := J) target}
    {oldSource : DeclarativeRaw.Named.Source VarLabel hBefore.names} {newSource : DeclarativeRaw.Named.Source VarLabel hTarget.names}
    {oldPolicy : DeclarativeRaw.Named.Source.GuardPolicy (sig := hBefore.signature) C}
    {newPolicy : DeclarativeRaw.Named.Source.GuardPolicy (sig := hTarget.signature) C}
    (oldRead : oldBody.lower hBefore sortEq Assembly.classical = some oldSource)
    (newRead : newBody.lower hTarget sortEq Assembly.classical = some newSource)
    (oldAccepted : oldSource.Accepted oldPolicy) (newAccepted : newSource.Accepted newPolicy)
    {i d} (oldName : oldBody.IndexLaw i d) (newName : newBody.IndexLaw i d)
    (rawEq : newBody.index newName = included.equation (oldBody.index oldName)) :
    let oldAddress := cast (acceptedIndexType oldRead oldAccepted).symm oldName
    let newAddress := cast (acceptedIndexType newRead newAccepted).symm newName
    newAccepted.certificate.lower.indexEquation newAddress =
      OperationReindex.equation hTarget.signature root
        (cast (congrArg (fun signature => Signature.Equation signature i d) alignment.signature_eq)
          (oldAccepted.certificate.lower.indexEquation oldAddress)) := by
  obtain ⟨oldArguments, oldLaws, _, oldReadAt, oldExact⟩ := oldBody.lower_exact hBefore sortEq Assembly.classical oldRead
  obtain ⟨newArguments, newLaws, _, newReadAt, newExact⟩ := newBody.lower_exact hTarget sortEq Assembly.classical newRead
  subst oldSource newSource
  have newReadAtActual := newReadAt ⟨i, d, newName⟩
  erw [rawEq] at newReadAtActual
  let oldChecked : (oldLaws ⟨i, d, oldName⟩).Checked := oldAccepted.named.indices ⟨i, d, oldName⟩
  let newChecked : (newLaws ⟨i, d, newName⟩).Checked := newAccepted.named.indices ⟨i, d, newName⟩
  exact alignment.index_eq sortEq Assembly.classical Assembly.classical_complete (oldBody.index oldName)
    (oldReadAt ⟨i, d, oldName⟩) newReadAtActual oldChecked newChecked

private theorem cell_replay
    {Old New OL NL : Type m} {before : Table SortLabel VarLabel Token Old OL} {target : Table SortLabel VarLabel Token New NL}
    {hBefore : Table.Checked sorts before} {hTarget : Table.Checked sorts target}
    {root : Old → New} {label : OL → NL} {heads : Names OL Old}
    {lookup : ∀ name, target.names.lookup (label name) = (heads.lookup name).map root}
    {included : RawInclusion before target}
    (alignment : HeaderInclusion.Agreement hBefore hTarget root label heads lookup included)
    {oldBody : Body (J := J) before} {newBody : Body (J := J) target}
    {oldSource : DeclarativeRaw.Named.Source VarLabel hBefore.names} {newSource : DeclarativeRaw.Named.Source VarLabel hTarget.names}
    {oldPolicy : DeclarativeRaw.Named.Source.GuardPolicy (sig := hBefore.signature) C}
    {newPolicy : DeclarativeRaw.Named.Source.GuardPolicy (sig := hTarget.signature) C}
    (oldRead : oldBody.lower hBefore sortEq Assembly.classical = some oldSource)
    (newRead : newBody.lower hTarget sortEq Assembly.classical = some newSource)
    (oldAccepted : oldSource.Accepted oldPolicy) (newAccepted : newSource.Accepted newPolicy)
    (oldName : oldBody.Identity) (newName : newBody.Identity)
    (rawEq : newBody.identity newName = included.cell (oldBody.identity oldName)) :
    let oldAddress := cast (acceptedCellType oldRead oldAccepted).symm oldName
    let newAddress := cast (acceptedCellType newRead newAccepted).symm newName
    (⟨newAccepted.certificate.lower.dimension newAddress, newAccepted.certificate.lower.cell newAddress,
      newAccepted.certificate.lower.identity newAddress⟩ : HeaderInclusion.CellBundle hTarget.signature) =
        HeaderInclusion.reindexCellBundle hTarget.signature root
          (cast (congrArg HeaderInclusion.CellBundle alignment.signature_eq)
            ⟨oldAccepted.certificate.lower.dimension oldAddress, oldAccepted.certificate.lower.cell oldAddress,
              oldAccepted.certificate.lower.identity oldAddress⟩) := by
  obtain ⟨oldArguments, oldLaws, _, _, oldExact⟩ := oldBody.lower_exact hBefore sortEq Assembly.classical oldRead
  obtain ⟨newArguments, newLaws, _, _, newExact⟩ := newBody.lower_exact hTarget sortEq Assembly.classical newRead
  subst oldSource newSource
  let oldChecked : ((oldBody.identity oldName).lower hBefore).Checked := oldAccepted.named.cells oldName
  let newChecked : ((newBody.identity newName).lower hTarget).Checked := newAccepted.named.cells newName
  exact alignment.cell_bundle_eq sortEq Assembly.classical Assembly.classical_complete rawEq oldChecked newChecked
    (oldAccepted.guards.2.2.1 oldName) (newAccepted.guards.2.2.1 newName)

/-- Both accepted scoped readings produce the exact widened equation at
    the fresh address, including the original observation and code. -/
theorem freshIndex_exact (block : I) {sort dim} (name : (branches block).addition.IndexLaw sort dim) :
    (Merged).next.written.indexEquation (indexAt branches reads guards (.inr ⟨block, name⟩)) =
      OperationReindex.equation (Merged).next.signature (branchRoot branches reads guards block)
        (cast (congrArg (fun signature => Signature.Equation signature sort dim)
          (branch_signature branches reads guards block).symm)
          ((branches block).next.written.indexEquation ((branches block).appendedIndex name))) :=
  index_replay (branchAgreement branches reads guards block) (branches block).next.compiled.bodyRead
    (Merged).next.compiled.bodyRead (branches block).next.compiled.result (Merged).next.compiled.result
    (Sum.inr name) (Sum.inr ⟨block, name⟩) rfl

/-- The fresh cell retains its exact sort, dimension, selected subject,
    and both widened endpoint codes in the actual merged certificate. -/
theorem freshCell_exact (block : I) (name : (branches block).addition.Identity) :
    let branch := (branches block).next.written
    let raw := (branches block).appendedCell name
    let selected := cellAt branches reads guards (.inr ⟨block, name⟩)
    (⟨(Merged).next.written.dimension selected, (Merged).next.written.cell selected,
      (Merged).next.written.identity selected⟩ : HeaderInclusion.CellBundle (Merged).next.signature) =
      HeaderInclusion.reindexCellBundle (Merged).next.signature (branchRoot branches reads guards block)
        (cast (congrArg HeaderInclusion.CellBundle (branch_signature branches reads guards block).symm)
          ⟨branch.dimension raw, branch.cell raw, branch.identity raw⟩) :=
  cell_replay (branchAgreement branches reads guards block) (branches block).next.compiled.bodyRead
    (Merged).next.compiled.bodyRead (branches block).next.compiled.result (Merged).next.compiled.result
    (Sum.inr name) (Sum.inr ⟨block, name⟩) rfl

private theorem fresh_raw_domain (block : I) (op : (branches block).next.table.RawOperation)
    (fresh : ∃ root, op.1 = Sum.inr root) :
    HEq ((Merged).next.body.arguments ((branchInclusion branches block).apply op))
      ((branchInclusion branches block).domains ((branches block).next.body.arguments op)) := by
  rcases op with ⟨root | root, choice⟩
  · obtain ⟨_, impossible⟩ := fresh
    cases impossible
  · rfl

noncomputable def branchPresentation (block : I) :
    Presentation (OperationReindex.indexed (Merged).next.signature (branchRoot branches reads guards block)) :=
  cast (congrArg Presentation (branch_signature branches reads guards block).symm) (branches block).next.written

theorem freshContext_exact (block : I)
    (op : (OperationReindex.indexed (Merged).next.signature (branchRoot branches reads guards block)).Operation)
    (fresh : ∃ root, op.1 = Sum.inr root) :
    (Merged).next.written.domains.context
      (OperationReindex.operation (Merged).next.signature (branchRoot branches reads guards block) op) =
      OperationReindex.context (Merged).next.signature (branchRoot branches reads guards block)
        ((branchPresentation branches reads guards block).domains.context op) := by
  let alignment := branchAgreement branches reads guards block
  let sourceOp := cast (congrArg Signature.Operation (branch_signature branches reads guards block)) op
  let raw := (branches block).next.compiled.headers.rawOperation sourceOp
  have sameRoot : raw.1 = op.1 :=
    (HeaderInclusion.rawOperation_root (branches block).next.compiled.headers sourceOp).trans
      (HeaderInclusion.castOperation_root_of_signature (branch_signature branches reads guards block) op)
  obtain ⟨root, isFresh⟩ := fresh
  have exactAddress := alignment.raw_operation_of_view op
  have replays := (HeaderInclusion.body_arguments_heq (Merged).next.body exactAddress).trans
    (fresh_raw_domain branches reads guards block raw ⟨root, sameRoot.trans isFresh⟩)
  exact alignment.compiled_domain_eq sortEq Assembly.classical Assembly.classical_complete
    (branches block).next.compiled.bodyRead (Merged).next.compiled.bodyRead
    (branches block).next.compiled.result (Merged).next.compiled.result op replays

end CompiledObservations

end Accepted

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction.IndexedRawMerge
