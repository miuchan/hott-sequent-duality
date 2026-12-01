import CubicalSignatureIndexedRawMerge

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction.IndexedRawMerge

open Signature LedgerIteration ConstructorCharts
open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)
open FiniteAppendTower (Stage Step)
open PointwiseCompiler (headers)
open OrderedUnion.CoherentRows (rowData ofData data_ext)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}

set_option hygiene false in
local notation "StageType" => Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq Assembly.classical

variable {earlier : StageType} {I : Type m} (branches : I → Step earlier)

set_option hygiene false in
local notation "Fresh" => headers (PointwiseAppend.IndexedBatch.headers_read (blocks branches) (declarations branches))
set_option hygiene false in
local notation "Joint" => (Table.appendChecked earlier.table (table branches) sorts earlier.compiled.headers Fresh).signature

variable {policy : DeclarativeRaw.Named.Source.GuardPolicy (sig := Joint) C}
  {overlaps : SharedPolicy.SharedSupport earlier.compiled.headers Fresh Assembly.classical Assembly.classical_complete
    (earlier.policy earlier.compiled.headers)} {coverage : SharedPolicy.Coverage}
  (reads : (request branches policy overlaps coverage).NewReadings)
  (guards : (request branches policy overlaps coverage).Demands reads)

set_option hygiene false in
local notation "Merged" => accepted branches reads guards
set_option hygiene false in
local notation "View(" block ")" => OperationReindex.indexed (Merged).next.signature (branchRoot branches reads guards block)

variable {X : Diagram.{m,m,m} J}

private abbrev Rows (sig : Signature J) (X : Diagram.{m,m,m} J) :=
  DemandInterpretation.{m,m,m,m,m,m,m,m,m} (sig.profile C) X

noncomputable def branchRows (block : I) (model : (Merged).next.Rows X) : (branches block).next.Rows X :=
  cast (congrArg (fun sig => Rows (C := C) sig X) (branch_signature branches reads guards block))
    (OperationReindex.records (Merged).next.signature (branchRoot branches reads guards block) model)

private def branchRowsView (block : I) (model : (branches block).next.Rows X) :
    Rows (C := C) (View(block)) X :=
  cast (congrArg (fun sig => Rows (C := C) sig X) (branch_signature branches reads guards block).symm) model

private theorem cast_cancel {A : Type (m+1)} (family : A → Type (m+1)) {a b : A}
    (same : a = b) (value : family a) :
    cast (congrArg family same.symm) (cast (congrArg family same) value) = value := by
  cases same
  rfl

private theorem restrict_cast {L M : Type m} {before after : L → Declaration J} (same : before = after)
    (lookup : M → L) (rows : Rows (C := C) (Signature.mk L before) X) :
    OperationReindex.records (Signature.mk L after) lookup
        (cast (congrArg (fun declare => Rows (C := C) (Signature.mk L declare) X) same) rows) =
      cast (congrArg (fun declare => Rows (C := C) (OperationReindex.indexed (Signature.mk L declare) lookup) X) same)
        (OperationReindex.records (Signature.mk L before) lookup rows) := by
  cases same
  rfl

private theorem branch_declare (block : I) : (View(block)).declare = (branches block).next.signature.declare :=
  eq_of_heq (Signature.mk.inj (branch_signature branches reads guards block)).2

theorem branchRows_reduct (block : I) (model : (Merged).next.Rows X) :
    (branches block).reduct (branchRows branches reads guards block model) = (Merged).reduct model :=
  restrict_cast (branch_declare branches reads guards block) (Sum.inl : earlier.Root → earlier.Root ⊕ (branches block).Root)
    (OperationReindex.records (Merged).next.signature (branchRoot branches reads guards block) model)

private theorem view_reduct (block : I) (model : (branches block).next.Rows X) :
    OperationReindex.records (View(block)) (Sum.inl : earlier.Root → earlier.Root ⊕ (branches block).Root)
        (branchRowsView branches reads guards block model) = (branches block).reduct model :=
  restrict_cast (branch_declare branches reads guards block).symm (Sum.inl : earlier.Root → earlier.Root ⊕ (branches block).Root) model

/-- Rows over the original roots come from the specified common model.
    Each new root uses its own indexed branch's exact rows. -/
noncomputable def glueRows (old : earlier.Rows X) (family : ∀ block, (branches block).next.Rows X) :
    (Merged).next.Rows X :=
  ofData (D := C) fun
    | ⟨.inl root, choice⟩ => rowData old ⟨root, choice⟩
    | ⟨.inr ⟨block, root⟩, choice⟩ => rowData (branchRowsView branches reads guards block (family block)) ⟨.inr root, choice⟩

theorem glueRows_reduct (old : earlier.Rows X) (family : ∀ block, (branches block).next.Rows X) :
    (Merged).reduct (glueRows branches reads guards old family) = old := by
  apply data_ext
  intro op
  rcases op with ⟨root, choice⟩
  rfl

theorem glueRows_branch (old : earlier.Rows X) (family : ∀ block, (branches block).next.Rows X)
    (block : I) (same : (branches block).reduct (family block) = old) :
    branchRows branches reads guards block (glueRows branches reads guards old family) = family block := by
  have view : OperationReindex.records (Merged).next.signature (branchRoot branches reads guards block)
      (glueRows branches reads guards old family) = branchRowsView branches reads guards block (family block) := by
    apply data_ext
    rintro ⟨root | root, choice⟩
    · have common := (view_reduct branches reads guards block (family block)).trans same
      exact (congrArg (fun inherited => rowData inherited ⟨root, choice⟩) common).symm
    · rfl
  unfold branchRows
  rw [view]
  exact cast_cancel (fun sig => Rows (C := C) sig X) (branch_signature branches reads guards block).symm _

theorem glueRows_restrict (model : (Merged).next.Rows X) :
    glueRows branches reads guards ((Merged).reduct model) (fun block => branchRows branches reads guards block model) = model := by
  apply data_ext
  rintro ⟨root | ⟨block, root⟩, choice⟩
  · rfl
  · have view : branchRowsView branches reads guards block (branchRows branches reads guards block model) =
        OperationReindex.records (Merged).next.signature (branchRoot branches reads guards block) model :=
      cast_cancel (fun sig => Rows (C := C) sig X) (branch_signature branches reads guards block) _
    exact congrArg (fun rows : Rows (C := C) (View(block)) X => rowData rows ⟨Sum.inr root, choice⟩) view

theorem rows_ext (first next : (Merged).next.Rows X)
    (old : (Merged).reduct first = (Merged).reduct next)
    (parts : ∀ block, branchRows branches reads guards block first = branchRows branches reads guards block next) :
    first = next := by
  have same := funext parts
  calc
    first = glueRows branches reads guards ((Merged).reduct first) (fun block => branchRows branches reads guards block first) :=
      (glueRows_restrict branches reads guards first).symm
    _ = glueRows branches reads guards ((Merged).reduct next) (fun block => branchRows branches reads guards block next) := by
      rw [old, same]
    _ = next := glueRows_restrict branches reads guards next

private abbrev DomainData (sig : Signature J) := Σ arity : Arity J, Context sig arity

private def domainData {sig : Signature J} (p : Presentation sig) (op : sig.Operation) : DomainData sig :=
  ⟨(sig.head op).inputs, p.domains.context op⟩

private def castOperation {L : Type m} {before after : L → Declaration J} (same : before = after)
    (op : (Signature.mk L before).Operation) : (Signature.mk L after).Operation :=
  ⟨op.1, cast (congrArg Declaration.Instance (congrFun same op.1)) op.2⟩

private theorem cast_domain_data {L : Type m} {before after : L → Declaration J} (same : before = after)
    (presentation : Presentation (Signature.mk L before)) (op : (Signature.mk L before).Operation) :
    domainData (cast (congrArg (fun declare => Presentation (Signature.mk L declare)) same) presentation)
        (castOperation same op) =
      cast (congrArg (fun declare => DomainData (Signature.mk L declare)) same) (domainData presentation op) := by
  cases same
  rfl

private theorem cast_domain_at_arity {L : Type m} {before after : L → Declaration J}
    (same : before = after) {arity : Arity J} (typed : Context (Signature.mk L before) arity) :
    (cast (congrArg (fun declare => DomainData (Signature.mk L declare)) same) ⟨arity, typed⟩) =
      ⟨arity, cast (congrArg (fun declare => Context (Signature.mk L declare) arity) same) typed⟩ := by
  cases same
  rfl

private theorem cast_context_reindex {L M : Type m} {before after : L → Declaration J} (same : before = after)
    (lookup : M → L) {arity : Arity J}
    (typed : Context (OperationReindex.indexed (Signature.mk L before) lookup) arity) :
    cast (congrArg (fun declare => Context (Signature.mk L declare) arity) same)
        (OperationReindex.context (Signature.mk L before) lookup typed) =
      OperationReindex.context (Signature.mk L after) lookup
        (cast (congrArg (fun declare => Context (OperationReindex.indexed (Signature.mk L declare) lookup) arity)
          same) typed) := by
  cases same
  rfl

theorem branch_original_domain (block : I) (op : earlier.signature.Operation) :
    (branchPresentation branches reads guards block).domains.context (⟨Sum.inl op.1, op.2⟩ : (View(block)).Operation) =
      OperationReindex.context (View(block)) (Sum.inl : earlier.Root → earlier.Root ⊕ (branches block).Root)
        (earlier.written.domains.context op) := by
  let actualOp : (branches block).next.signature.Operation := ⟨Sum.inl op.1, op.2⟩
  let same := (branch_declare branches reads guards block).symm
  have field := cast_domain_data same (branches block).next.written actualOp
  let arity := (earlier.signature.head op).inputs
  change (⟨arity, (branchPresentation branches reads guards block).domains.context ⟨Sum.inl op.1, op.2⟩⟩ :
    DomainData (View(block))) =
      cast (congrArg (fun declare => DomainData (Signature.mk (earlier.Root ⊕ (branches block).Root) declare)) same)
        ⟨arity, (branches block).next.written.domains.context actualOp⟩ at field
  let lookup : earlier.Root → earlier.Root ⊕ (branches block).Root := Sum.inl
  let oldType := earlier.written.domains.context op
  let expanded := OperationReindex.context (branches block).next.signature lookup oldType
  have replaced : (branches block).next.written.domains.context actualOp = expanded := (branches block).original_domain_reindexed op
  have matched := field.trans
    ((congrArg (fun typed : Context (branches block).next.signature arity =>
      cast (congrArg (fun declare => DomainData (Signature.mk (earlier.Root ⊕ (branches block).Root) declare)) same)
        ⟨arity, typed⟩) replaced).trans (cast_domain_at_arity same expanded))
  have observed := matched.trans (congrArg (Sigma.mk arity) (cast_context_reindex same lookup oldType))
  exact eq_of_heq (Sigma.mk.inj observed).2


set_option hygiene false in
local notation "ViewP(" block ")" => branchPresentation branches reads guards block
set_option hygiene false in
local notation "Lift(" block ")" => branchRoot branches reads guards block
set_option hygiene false in
local notation "OldRoot" => (Sum.inl : earlier.Root → (Merged).next.signature.Constructor)

theorem branchContext_exact (block : I) (op : (View(block)).Operation) :
    (Merged).next.written.domains.context (OperationReindex.operation (Merged).next.signature (Lift(block)) op) =
      OperationReindex.context (Merged).next.signature (Lift(block)) ((ViewP(block)).domains.context op) := by
  rcases op with ⟨root | root, choice⟩
  · let old := (⟨root, choice⟩ : earlier.signature.Operation)
    let oldLookup : earlier.Root → earlier.Root ⊕ (branches block).Root := Sum.inl
    let direct := OperationReindex.context_compose (Merged).next.signature (Lift(block)) oldLookup
      (earlier.written.domains.context old)
    exact ((Merged).original_domain_reindexed old).trans
      (direct.symm.trans (congrArg (OperationReindex.context (Merged).next.signature (Lift(block)))
        (branch_original_domain branches reads guards block old).symm))
  · exact freshContext_exact branches reads guards block ⟨.inr root, choice⟩ ⟨root, rfl⟩

open BinaryRawMerge (moveIndex moveCell moveIndex_observation moveCell_observation mapCell cellObservation CellObservation)

private theorem mapCell_compose (base : Signature J) {Mid Leaf : Type m}
    (first : Mid → base.Constructor) (next : Leaf → Mid)
    (cell : CellObservation (OperationReindex.indexed base (first ∘ next))) :
    mapCell base first (mapCell (OperationReindex.indexed base first) next cell) =
      mapCell base (first ∘ next) cell := by
  rcases cell with ⟨dim, op, faces⟩
  apply congrArg (Sigma.mk dim)
  apply congrArg (Sigma.mk (OperationReindex.operation base (first ∘ next) op))
  apply congrArg (fun endpoints => (⟨faces.dimension, endpoints⟩ :
    IdentityConstructor base (OperationReindex.operation base (first ∘ next) op) dim))
  funext side
  exact OperationReindex.code_compose base first next (faces.endpoint side)
private theorem moveIndex_surj {before after : Signature J} (same : before = after) (p : Presentation before) {i d}
    (name : (cast (congrArg Presentation same) p).IndexLaw i d) : ∃ raw, moveIndex same p raw = name := by
  cases same
  exact ⟨name, rfl⟩

private theorem moveCell_surj {before after : Signature J} (same : before = after) (p : Presentation before)
    (name : (cast (congrArg Presentation same) p).Identity) : ∃ raw, moveCell same p raw = name := by
  cases same
  exact ⟨name, rfl⟩
private theorem cast_mapIndex {L M : Type m} {before after : L → Declaration J}
    (same : before = after) (lookup : M → L) {i d}
    (observed : Signature.Equation (OperationReindex.indexed (Signature.mk L before) lookup) i d) :
    cast (congrArg (fun declare => Signature.Equation (Signature.mk L declare) i d) same)
        (OperationReindex.equation (Signature.mk L before) lookup observed) =
      OperationReindex.equation (Signature.mk L after) lookup
        (cast (congrArg (fun declare =>
          Signature.Equation (OperationReindex.indexed (Signature.mk L declare) lookup) i d) same) observed) := by
  cases same
  rfl

private theorem cast_mapCell {L M : Type m} {before after : L → Declaration J}
    (same : before = after) (lookup : M → L)
    (observed : CellObservation (OperationReindex.indexed (Signature.mk L before) lookup)) :
    cast (congrArg (fun declare => CellObservation (Signature.mk L declare)) same)
        (mapCell (Signature.mk L before) lookup observed) =
      mapCell (Signature.mk L after) lookup
        (cast (congrArg (fun declare => CellObservation (OperationReindex.indexed (Signature.mk L declare) lookup)) same)
          observed) := by
  cases same
  rfl
private abbrev PackedEquation (signature : Signature J) := Σ sort : J.Obj, Σ dim : Nat, Signature.Equation signature sort dim

private def pack {signature : Signature J} {i d} (equation : Signature.Equation signature i d) : PackedEquation signature :=
  ⟨i, d, equation⟩

private theorem unpack {source view : Signature J} {presentation : Presentation source}
    (observe : ∀ {i d}, presentation.Law i d → Signature.Equation view i d)
    {i k d e} (selected : presentation.Law i d) (target : Signature.Equation view k e)
    (same : pack (observe selected) = pack target) :
    ∃ exactAddress : presentation.Law k e, observe exactAddress = target := by
  obtain ⟨sortEq, fields⟩ := Sigma.mk.inj same
  cases sortEq
  obtain ⟨dimEq, observed⟩ := Sigma.mk.inj (eq_of_heq fields)
  cases dimEq
  exact ⟨selected, eq_of_heq observed⟩

private theorem endpoint_packed (base : Signature J) {Names : Type m} (lookup : Names → base.Constructor)
    (source : Presentation (OperationReindex.indexed base lookup)) (target : Presentation base)
    (sourceName : source.Identity) (targetName : target.Identity)
    (same : cellObservation target targetName = mapCell base lookup (cellObservation source sourceName))
    (side : Bool) :
    pack (target.equation (.endpoint targetName side)) =
      pack (OperationReindex.equation base lookup (source.equation (.endpoint sourceName side))) :=
  (congrArg (fun data : CellObservation base => pack (data.2.2.equation side)) same).trans rfl

private theorem endpoint_forward (base : Signature J) {Names : Type m} (lookup : Names → base.Constructor)
    (source : Presentation (OperationReindex.indexed base lookup)) (target : Presentation base)
    (sourceName : source.Identity) (targetName : target.Identity)
    (same : cellObservation target targetName = mapCell base lookup (cellObservation source sourceName))
    (side : Bool) :
    let sourceLaw := Presentation.Law.endpoint (written := source) sourceName side
    ∃ law : target.Law _ _, target.equation law = OperationReindex.equation base lookup (source.equation sourceLaw) :=
  unpack target.equation (.endpoint targetName side) _
    (endpoint_packed base lookup source target sourceName targetName same side)

private theorem endpoint_backward (base : Signature J) {Names : Type m} (lookup : Names → base.Constructor)
    (source : Presentation (OperationReindex.indexed base lookup)) (target : Presentation base)
    (sourceName : source.Identity) (targetName : target.Identity)
    (same : cellObservation target targetName = mapCell base lookup (cellObservation source sourceName))
    (side : Bool) :
    let targetLaw := Presentation.Law.endpoint (written := target) targetName side
    ∃ law : source.Law _ _, target.equation targetLaw = OperationReindex.equation base lookup (source.equation law) := by
  obtain ⟨name, equals⟩ := unpack (fun look => OperationReindex.equation base lookup (source.equation look))
    (.endpoint sourceName side) (target.equation (.endpoint targetName side))
    (endpoint_packed base lookup source target sourceName targetName same side).symm
  exact ⟨name, equals.symm⟩

noncomputable def viewIndex (block : I) {i d} (name : (branches block).next.written.IndexLaw i d) :
    (ViewP(block)).IndexLaw i d :=
  moveIndex (branch_signature branches reads guards block).symm (branches block).next.written name

noncomputable def viewCell (block : I) (name : (branches block).next.written.Identity) :
    (ViewP(block)).Identity :=
  moveCell (branch_signature branches reads guards block).symm (branches block).next.written name

theorem fresh_index_view (block : I) {i d} (name : (branches block).addition.IndexLaw i d) :
    (Merged).next.written.indexEquation (indexAt branches reads guards (.inr ⟨block, name⟩)) =
      OperationReindex.equation (Merged).next.signature (Lift(block))
        ((ViewP(block)).indexEquation (viewIndex branches reads guards block ((branches block).appendedIndex name))) :=
  (freshIndex_exact branches reads guards block name).trans
    (congrArg (OperationReindex.equation (Merged).next.signature (Lift(block)))
      (moveIndex_observation (branch_signature branches reads guards block).symm (branches block).next.written
        ((branches block).appendedIndex name)).symm)

theorem fresh_cell_view (block : I) (name : (branches block).addition.Identity) :
    cellObservation (Merged).next.written (cellAt branches reads guards (.inr ⟨block, name⟩)) =
      mapCell (Merged).next.signature (Lift(block))
        (cellObservation (ViewP(block)) (viewCell branches reads guards block ((branches block).appendedCell name))) :=
  (freshCell_exact branches reads guards block name).trans
    (congrArg (mapCell (Merged).next.signature (Lift(block)))
      (moveCell_observation (branch_signature branches reads guards block).symm (branches block).next.written
        ((branches block).appendedCell name)).symm)

theorem old_index_view (block : I) {i d} (name : earlier.written.IndexLaw i d) :
    (ViewP(block)).indexEquation (viewIndex branches reads guards block ((branches block).originalIndex name)) =
      OperationReindex.equation (View(block)) (Sum.inl : earlier.Root → earlier.Root ⊕ (branches block).Root)
        (earlier.written.indexEquation name) :=
  (moveIndex_observation (branch_signature branches reads guards block).symm (branches block).next.written
      ((branches block).originalIndex name)).trans
    ((congrArg (cast (congrArg (fun sig => Signature.Equation sig i d) (branch_signature branches reads guards block).symm))
      ((branches block).original_index_exact name)).trans
      (cast_mapIndex (branch_declare branches reads guards block).symm Sum.inl _))

theorem old_cell_view (block : I) (name : earlier.written.Identity) :
    cellObservation (ViewP(block)) (viewCell branches reads guards block ((branches block).originalCell name)) =
      mapCell (View(block)) (Sum.inl : earlier.Root → earlier.Root ⊕ (branches block).Root)
        (cellObservation earlier.written name) :=
  (moveCell_observation (branch_signature branches reads guards block).symm (branches block).next.written
      ((branches block).originalCell name)).trans
    ((congrArg (cast (congrArg CellObservation (branch_signature branches reads guards block).symm))
      ((branches block).original_cell_exact name)).trans
      (cast_mapCell (branch_declare branches reads guards block).symm Sum.inl (cellObservation earlier.written name)))

theorem original_index_view (block : I) {i d} (name : earlier.written.IndexLaw i d) :
    (Merged).next.written.indexEquation ((Merged).originalIndex name) =
      OperationReindex.equation (Merged).next.signature (Lift(block))
        ((ViewP(block)).indexEquation (viewIndex branches reads guards block ((branches block).originalIndex name))) :=
  ((Merged).original_index_exact name).trans
    ((OperationReindex.equation_compose (Merged).next.signature (Lift(block))
      (Sum.inl : earlier.Root → earlier.Root ⊕ (branches block).Root) (earlier.written.indexEquation name)).symm.trans
      (congrArg (OperationReindex.equation (Merged).next.signature (Lift(block)))
        (old_index_view branches reads guards block name).symm))

theorem original_cell_view (block : I) (name : earlier.written.Identity) :
    cellObservation (Merged).next.written ((Merged).originalCell name) =
      mapCell (Merged).next.signature (Lift(block))
        (cellObservation (ViewP(block)) (viewCell branches reads guards block ((branches block).originalCell name))) :=
  ((Merged).original_cell_exact name).trans
    ((mapCell_compose (Merged).next.signature (Lift(block))
      (Sum.inl : earlier.Root → earlier.Root ⊕ (branches block).Root) (cellObservation earlier.written name)).symm.trans
      (congrArg (mapCell (Merged).next.signature (Lift(block)))
        (old_cell_view branches reads guards block name).symm))

theorem branchLaw_exact (block : I) {i d} (law : (ViewP(block)).Law i d) :
    ∃ actual : (Merged).next.written.Law i d, (Merged).next.written.equation actual =
      OperationReindex.equation (Merged).next.signature (Lift(block)) ((ViewP(block)).equation law) := by
  cases law with
  | index name =>
    obtain ⟨source, rfl⟩ := moveIndex_surj (branch_signature branches reads guards block).symm (branches block).next.written name
    rcases (branches block).index_partition source with ⟨original, rfl⟩ | ⟨fresh, rfl⟩
    · exact ⟨.index ((Merged).originalIndex original), original_index_view branches reads guards block original⟩
    · exact ⟨.index (indexAt branches reads guards (.inr ⟨block, fresh⟩)), fresh_index_view branches reads guards block fresh⟩
  | endpoint name side =>
    obtain ⟨source, rfl⟩ := moveCell_surj (branch_signature branches reads guards block).symm (branches block).next.written name
    rcases (branches block).cell_partition source with ⟨original, rfl⟩ | ⟨fresh, rfl⟩
    · exact endpoint_forward (Merged).next.signature (Lift(block)) (ViewP(block)) (Merged).next.written
        (viewCell branches reads guards block ((branches block).originalCell original)) ((Merged).originalCell original)
        (original_cell_view branches reads guards block original) side
    · exact endpoint_forward (Merged).next.signature (Lift(block)) (ViewP(block)) (Merged).next.written
        (viewCell branches reads guards block ((branches block).appendedCell fresh)) (cellAt branches reads guards (.inr ⟨block, fresh⟩))
        (fresh_cell_view branches reads guards block fresh) side

/-- Every actual merged law comes from the original presentation or
    from some actual branch. The original case remains for an empty index. -/
theorem mergedLaw_cover {i d} (law : (Merged).next.written.Law i d) :
    (∃ old : earlier.written.Law i d,
      (Merged).next.written.equation law = OperationReindex.equation (Merged).next.signature OldRoot (earlier.written.equation old)) ∨
    (∃ (block : I) (selected : (ViewP(block)).Law i d),
      (Merged).next.written.equation law =
        OperationReindex.equation (Merged).next.signature (Lift(block)) ((ViewP(block)).equation selected)) := by
  cases law with
  | index name =>
    generalize read : indexOrigin branches reads guards name = origin
    have exact : indexAt branches reads guards origin = name :=
      read ▸ indexAt_origin branches reads guards name
    subst name
    rcases origin with old | ⟨block, fresh⟩
    · exact .inl ⟨.index old, (Merged).original_index_exact old⟩
    · exact .inr ⟨block, .index (viewIndex branches reads guards block ((branches block).appendedIndex fresh)),
        fresh_index_view branches reads guards block fresh⟩
  | endpoint name side =>
    generalize read : cellOrigin branches reads guards name = origin
    have exact : cellAt branches reads guards origin = name :=
      read ▸ cellAt_origin branches reads guards name
    subst name
    rcases origin with old | ⟨block, fresh⟩
    · exact .inl (endpoint_backward (Merged).next.signature OldRoot earlier.written (Merged).next.written
        old ((Merged).originalCell old) ((Merged).original_cell_exact old) side)
    · obtain ⟨source, exact⟩ := endpoint_backward (Merged).next.signature (Lift(block)) (ViewP(block)) (Merged).next.written
        (viewCell branches reads guards block ((branches block).appendedCell fresh)) (cellAt branches reads guards (.inr ⟨block, fresh⟩))
        (fresh_cell_view branches reads guards block fresh) side
      exact .inr ⟨block, source, exact⟩
section ReindexModels

variable {base : Signature J} {Label : Type m} (lookup : Label → base.Constructor)
  {combined : Presentation base} {part : Presentation (OperationReindex.indexed base lookup)}
  {records : Rows (C := C) base X}

private theorem valid_on_branch
    (domain : ∀ op, combined.domains.context (OperationReindex.operation base lookup op) =
      OperationReindex.context base lookup (part.domains.context op))
    (op : (OperationReindex.indexed base lookup).Operation)
    (env : (base.head (OperationReindex.operation base lookup op)).inputs.scope.Env X) :
    (part.domains.context op).Valid (OperationReindex.records base lookup records) env ↔
      (combined.domains.context (OperationReindex.operation base lookup op)).Valid records env :=
  (OperationReindex.context_iff base lookup records (part.domains.context op) env).trans
    (Iff.of_eq (congrArg (fun context => context.Valid records env) (domain op).symm))

private theorem full_on_branch
    (domain : ∀ op, combined.domains.context (OperationReindex.operation base lookup op) =
      OperationReindex.context base lookup (part.domains.context op))
    (all : FullTarget records (combined.domains.templates C)) :
    FullTarget (OperationReindex.records base lookup records) (part.domains.templates C) := by
  let view := OperationReindex.records base lookup records
  let functional : TargetEvaluation.Functional view := fun first next => all.functional first next
  refine ⟨functional, ?_, ?_⟩
  · intro op env reads
    have source := ((part.domains.context op).valid_iff_checks view functional env).mpr reads
    have actual := (valid_on_branch lookup domain op env).mp source
    exact all.eligible (op := OperationReindex.operation base lookup op) env
      (((combined.domains.context (OperationReindex.operation base lookup op)).valid_iff_checks records all.functional env).mp actual)
  · intro op row
    let env := fun slot => view.input row slot
    have actual := (((combined.domains.context (OperationReindex.operation base lookup op)).valid_iff_checks
      records all.functional env).mpr (all.reverse (op := OperationReindex.operation base lookup op) row))
    exact ((part.domains.context op).valid_iff_checks view functional env).mp
      ((valid_on_branch lookup domain op env).mpr actual)

private theorem computes_on_branch
    (matchLaws : ∀ {i d} (law : part.Law i d), ∃ merged : combined.Law i d,
      combined.equation merged = OperationReindex.equation base lookup (part.equation law))
    (all : combined.RowsCompute records) :
    part.RowsCompute (OperationReindex.records base lookup records) := by
  intro i d law
  obtain ⟨merged, exact⟩ := matchLaws law
  apply (OperationReindex.equation_iff base lookup records (part.equation law)).mpr
  exact exact ▸ all merged

private theorem full_retag {old next : Signature J} (same : old = next)
    (presentation : Presentation old) (model : Rows (C := C) old X) :
    let target := cast (congrArg Presentation same) presentation
    let rows := cast (congrArg (fun signature => Rows (C := C) signature X) same) model
    (FullTarget model (presentation.domains.templates C) ∧ presentation.RowsCompute model) ↔
      (FullTarget rows (target.domains.templates C) ∧ target.RowsCompute rows) := by
  cases same
  exact Iff.rfl

end ReindexModels

section DomainCover

variable {base : Signature J} (whole : Presentation base)

private structure DomainPiece where
  Label : Type m
  lookup : Label → base.Constructor
  presentation : Presentation (OperationReindex.indexed base lookup)
  domains : ∀ op, whole.domains.context (OperationReindex.operation base lookup op) =
    OperationReindex.context base lookup (presentation.domains.context op)

private theorem fullTarget_from_cover {Index : Type m} (pieces : Index → DomainPiece whole)
    (records : Rows (C := C) base X)
    (parts : ∀ tag, FullTarget (OperationReindex.records base (pieces tag).lookup records)
      ((pieces tag).presentation.domains.templates C))
    (covers : ∀ op, ∃ tag, ∃ localOp : (OperationReindex.indexed base (pieces tag).lookup).Operation,
      OperationReindex.operation base (pieces tag).lookup localOp = op) :
    FullTarget records (whole.domains.templates C) := by
  let functional : TargetEvaluation.Functional records := fun {op} first next compatible => by
    obtain ⟨tag, localOp, rfl⟩ := covers op
    exact (parts tag).functional (op := localOp) first next compatible
  refine ⟨functional, ?_, ?_⟩
  · intro op env checks
    have valid := (whole.domains.context op).valid_iff_checks records functional env |>.mpr checks
    obtain ⟨tag, localOp, rfl⟩ := covers op
    let piece := pieces tag
    let model := OperationReindex.records base piece.lookup records
    have atSource := (valid_on_branch piece.lookup piece.domains localOp env).mpr valid
    exact (parts tag).eligible (op := localOp) env
      ((piece.presentation.domains.context localOp).valid_iff_checks model (parts tag).functional env |>.mp atSource)
  · intro op row
    let env := fun slot => records.input row slot
    apply (whole.domains.context op).valid_iff_checks records functional env |>.mp
    obtain ⟨tag, localOp, rfl⟩ := covers op
    let piece := pieces tag
    let model := OperationReindex.records base piece.lookup records
    have atSource := (piece.presentation.domains.context localOp).valid_iff_checks model (parts tag).functional env |>.mpr
      ((parts tag).reverse (op := localOp) row)
    exact (valid_on_branch piece.lookup piece.domains localOp env).mp atSource

end DomainCover

private noncomputable def actualPiece : Option I → DomainPiece (Merged).next.written
  | none => ⟨earlier.Root, OldRoot, earlier.written, (Merged).original_domain_reindexed⟩
  | some block => ⟨earlier.Root ⊕ (branches block).Root, Lift(block), ViewP(block), branchContext_exact branches reads guards block⟩

private theorem pieces_cover (op : (Merged).next.signature.Operation) :
    ∃ tag : Option I,
      ∃ localOp : (OperationReindex.indexed (Merged).next.signature (actualPiece branches reads guards tag).lookup).Operation,
        OperationReindex.operation (Merged).next.signature (actualPiece branches reads guards tag).lookup localOp = op := by
  rcases op with ⟨root | ⟨block, root⟩, choice⟩
  · exact ⟨none, ⟨root, choice⟩, rfl⟩
  · exact ⟨some block, ⟨.inr root, choice⟩, rfl⟩

private theorem branch_full_view (block : I) (model : (Merged).next.Rows X) :
    (branches block).next.Full (branchRows branches reads guards block model) ↔
      FullTarget (OperationReindex.records (Merged).next.signature (Lift(block)) model)
        ((ViewP(block)).domains.templates C) ∧
      (ViewP(block)).RowsCompute (OperationReindex.records (Merged).next.signature (Lift(block)) model) := by
  let same := branch_signature branches reads guards block
  have exact := full_retag same.symm (branches block).next.written (branchRows branches reads guards block model)
  have rows : branchRowsView branches reads guards block (branchRows branches reads guards block model) =
      OperationReindex.records (Merged).next.signature (Lift(block)) model :=
    cast_cancel (fun signature => Rows (C := C) signature X) same _
  change _ ↔ FullTarget (branchRowsView branches reads guards block (branchRows branches reads guards block model))
    ((ViewP(block)).domains.templates C) ∧ (ViewP(block)).RowsCompute
      (branchRowsView branches reads guards block (branchRows branches reads guards block model)) at exact
  rw [rows] at exact
  exact exact

theorem branch_full (block : I) (model : (Merged).next.Rows X) (full : (Merged).next.Full model) :
    (branches block).next.Full (branchRows branches reads guards block model) :=
  (branch_full_view branches reads guards block model).mpr
    ⟨full_on_branch (Lift(block)) (branchContext_exact branches reads guards block) full.1,
      computes_on_branch (Lift(block)) (branchLaw_exact branches reads guards block) full.2⟩

/-- The original component remains explicit, including when there are
    no new branches. Every operation and law uses its actual checked piece. -/
theorem actual_full_iff (model : (Merged).next.Rows X) :
    (Merged).next.Full model ↔ earlier.Full ((Merged).reduct model) ∧
      ∀ block, (branches block).next.Full (branchRows branches reads guards block model) := by
  constructor
  · intro full
    exact ⟨(Merged).reduct_full model full, fun block => branch_full branches reads guards block model full⟩
  · rintro ⟨original, all⟩
    have views := fun block => (branch_full_view branches reads guards block model).mp (all block)
    have pieces : ∀ tag : Option I,
        FullTarget (OperationReindex.records (Merged).next.signature (actualPiece branches reads guards tag).lookup model)
          ((actualPiece branches reads guards tag).presentation.domains.templates C) := by
      intro tag
      cases tag with
      | none => exact original.1
      | some block => exact (views block).1
    refine ⟨fullTarget_from_cover (Merged).next.written (actualPiece branches reads guards) model pieces
      (pieces_cover branches reads guards), ?_⟩
    intro i d law
    rcases mergedLaw_cover branches reads guards law with ⟨source, exact⟩ | ⟨block, source, exact⟩
    · rw [exact]
      exact (OperationReindex.equation_iff (Merged).next.signature OldRoot model
        (earlier.written.equation source)).mp (original.2 source)
    · rw [exact]
      exact (OperationReindex.equation_iff (Merged).next.signature (Lift(block)) model
        ((ViewP(block)).equation source)).mp ((views block).2 source)

theorem actual_full_iff_with_branch (block : I) (model : (Merged).next.Rows X) :
    (Merged).next.Full model ↔
      ∀ i, (branches i).next.Full (branchRows branches reads guards i model) := by
  constructor
  · exact fun full => (actual_full_iff branches reads guards model).mp full |>.2
  · intro all
    have old := (branches block).reduct_full (branchRows branches reads guards block model) (all block)
    exact (actual_full_iff branches reads guards model).mpr
      ⟨(branchRows_reduct branches reads guards block model) ▸ old, all⟩

theorem actual_full_iff_without_branches (empty : I → False) (model : (Merged).next.Rows X) :
    (Merged).next.Full model ↔ earlier.Full ((Merged).reduct model) := by
  constructor
  · exact fun full => (actual_full_iff branches reads guards model).mp full |>.1
  · exact fun old => (actual_full_iff branches reads guards model).mpr ⟨old, fun block => (empty block).elim⟩

/-- Compatible full indexed branch models glue uniquely on their
    actual carrier, with the specified original as empty-family base. -/
theorem actual_full_glue (old : earlier.Rows X) (family : ∀ block, (branches block).next.Rows X)
    (oldFull : earlier.Full old) (full : ∀ block, (branches block).next.Full (family block))
    (same : ∀ block, (branches block).reduct (family block) = old) :
    ∃ model : (Merged).next.Rows X, (Merged).next.Full model ∧ (Merged).reduct model = old ∧
      (∀ block, branchRows branches reads guards block model = family block) ∧
      ∀ other, (Merged).reduct other = old → (∀ block, branchRows branches reads guards block other = family block) →
        other = model := by
  let model := glueRows branches reads guards old family
  have reduct : (Merged).reduct model = old := glueRows_reduct branches reads guards old family
  have parts : ∀ block, branchRows branches reads guards block model = family block :=
    fun block => glueRows_branch branches reads guards old family block (same block)
  refine ⟨model, (actual_full_iff branches reads guards model).mpr
    ⟨reduct.symm ▸ oldFull, fun block => (parts block).symm ▸ full block⟩, reduct, parts, ?_⟩
  intro other oldEq branchEq
  exact rows_ext branches reads guards other model (oldEq.trans reduct.symm)
    (fun block => (branchEq block).trans (parts block).symm)

theorem actual_full_glue_iff (old : earlier.Rows X) (family : ∀ block, (branches block).next.Rows X) :
    (earlier.Full old ∧ ∀ block, (branches block).next.Full (family block) ∧ (branches block).reduct (family block) = old) ↔
      ∃ model : (Merged).next.Rows X, (Merged).next.Full model ∧ (Merged).reduct model = old ∧
        ∀ block, branchRows branches reads guards block model = family block := by
  constructor
  · rintro ⟨oldFull, total⟩
    obtain ⟨model, full, reduct, parts, _⟩ := actual_full_glue branches reads guards old family oldFull
      (fun block => (total block).1) (fun block => (total block).2)
    exact ⟨model, full, reduct, parts⟩
  · rintro ⟨model, full, reduct, parts⟩
    have exact := (actual_full_iff branches reads guards model).mp full
    refine ⟨reduct ▸ exact.1, fun block => ⟨(parts block) ▸ exact.2 block, ?_⟩⟩
    exact (congrArg (branches block).reduct (parts block)).symm.trans
      ((branchRows_reduct branches reads guards block model).trans reduct)

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction.IndexedRawMerge
