import CubicalSignatureIndependentRawMergeClauses

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction.BinaryRawMerge

open Signature LedgerIteration ConstructorCharts
open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)
open FiniteAppendTower (Stage Step)
open PointwiseCompiler (headers)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}

set_option hygiene false in
local notation "StageType" => Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq Assembly.classical

variable {earlier : StageType} (left right : Step earlier)

set_option hygiene false in
local notation "Fresh" => headers (jointHeaderReads left right)
set_option hygiene false in
local notation "Joint" => (Table.appendChecked earlier.table (Table.append left.table right.table) sorts earlier.compiled.headers Fresh).signature

variable {policy : DeclarativeRaw.Named.Source.GuardPolicy (sig := Joint) C}
  {overlaps : SharedPolicy.SharedSupport earlier.compiled.headers Fresh Assembly.classical Assembly.classical_complete
    (earlier.policy earlier.compiled.headers)} {coverage : SharedPolicy.Coverage}
  (reads : (request left right policy overlaps coverage).NewReadings)
  (guards : (request left right policy overlaps coverage).Demands reads)

set_option hygiene false in
local notation "Merged" => accepted left right reads guards
set_option hygiene false in
local notation "LeftView" => OperationReindex.indexed (Merged).next.signature (leftRoot left right reads guards)
set_option hygiene false in
local notation "RightView" => OperationReindex.indexed (Merged).next.signature (rightRoot left right reads guards)
set_option hygiene false in
local notation "Laws" => (Merged).next.written

abbrev IndexOrigins (i : J.Obj) (d : Nat) :=
  earlier.written.IndexLaw i d ⊕ (left.addition.IndexLaw i d ⊕ right.addition.IndexLaw i d)

abbrev CellOrigins := earlier.written.Identity ⊕ (left.addition.Identity ⊕ right.addition.Identity)

noncomputable def indexAt {i d} : IndexOrigins left right i d → (Laws).IndexLaw i d
  | .inl legacy => (Merged).originalIndex legacy
  | .inr (.inl added) => leftIndex left right reads guards added
  | .inr (.inr added) => rightIndex left right reads guards added

noncomputable def cellAt : CellOrigins left right → (Laws).Identity
  | .inl legacy => (Merged).originalCell legacy
  | .inr (.inl added) => leftCell left right reads guards added
  | .inr (.inr added) => rightCell left right reads guards added

noncomputable def indexOrigin {i d} (name : (Laws).IndexLaw i d) : IndexOrigins left right i d :=
  match cast (Merged).next.indexType name with
  | .inl old => .inl (cast (earlier.indexType (i := i) (d := d)).symm old)
  | .inr added => .inr added

noncomputable def cellOrigin (name : (Laws).Identity) : CellOrigins left right :=
  match cast (Merged).next.cellType name with
  | .inl old => .inl (cast earlier.cellType.symm old)
  | .inr added => .inr added

private theorem cast_cancel {A B : Type m} (same : A = B) (value : A) : cast same.symm (cast same value) = value := by
  cases same
  rfl

private theorem raw_oldIndex {i d} (name : earlier.written.IndexLaw i d) :
    cast ((Merged).next.indexType (i := i) (d := d)) ((Merged).originalIndex name) =
      Sum.inl (cast earlier.indexType name) :=
  cast_cancel ((Merged).next.indexType (i := i) (d := d)).symm _

private theorem raw_oldCell (name : earlier.written.Identity) :
    cast (Merged).next.cellType ((Merged).originalCell name) = Sum.inl (cast earlier.cellType name) :=
  cast_cancel (Merged).next.cellType.symm _

theorem indexOrigin_at {i d} (origin : IndexOrigins left right i d) :
    indexOrigin left right reads guards (indexAt left right reads guards origin) = origin := by
  rcases origin with old | one | two
  · unfold indexOrigin indexAt
    rw [raw_oldIndex]
    exact congrArg Sum.inl (cast_cancel earlier.indexType old)
  · unfold indexOrigin indexAt
    rw [raw_leftIndex]
  · unfold indexOrigin indexAt
    rw [raw_rightIndex]

theorem cellOrigin_at (origin : CellOrigins left right) :
    cellOrigin left right reads guards (cellAt left right reads guards origin) = origin := by
  rcases origin with old | one | two
  · unfold cellOrigin cellAt
    rw [raw_oldCell]
    exact congrArg Sum.inl (cast_cancel earlier.cellType old)
  · unfold cellOrigin cellAt
    rw [raw_leftCell]
  · unfold cellOrigin cellAt
    rw [raw_rightCell]

theorem indexAt_origin {i d} (name : (Laws).IndexLaw i d) :
    indexAt left right reads guards (indexOrigin left right reads guards name) = name := by
  rcases (Merged).index_partition name with ⟨inherited, rfl⟩ | ⟨added, rfl⟩
  · exact congrArg (indexAt left right reads guards) (indexOrigin_at left right reads guards (.inl inherited))
  · rcases added with one | two
    · exact congrArg (indexAt left right reads guards) (indexOrigin_at left right reads guards (.inr (.inl one)))
    · exact congrArg (indexAt left right reads guards) (indexOrigin_at left right reads guards (.inr (.inr two)))

theorem cellAt_origin (name : (Laws).Identity) :
    cellAt left right reads guards (cellOrigin left right reads guards name) = name := by
  rcases (Merged).cell_partition name with ⟨inherited, rfl⟩ | ⟨added, rfl⟩
  · exact congrArg (cellAt left right reads guards) (cellOrigin_at left right reads guards (.inl inherited))
  · rcases added with one | two
    · exact congrArg (cellAt left right reads guards) (cellOrigin_at left right reads guards (.inr (.inl one)))
    · exact congrArg (cellAt left right reads guards) (cellOrigin_at left right reads guards (.inr (.inr two)))

/-- Written law provenance retains the Boolean side of a cell.
    Index equations retain their original sort and dimension indices. -/
abbrev LawOrigins :=
  (Σ i : J.Obj, Σ d : Nat, IndexOrigins left right i d) ⊕ (CellOrigins left right × Bool)

abbrev CompiledLaws := Σ i : J.Obj, Σ d : Nat, (Laws).Law i d

noncomputable def lawAt : LawOrigins left right → CompiledLaws left right reads guards
  | .inl ⟨i, d, item⟩ => ⟨i, d, .index (indexAt left right reads guards item)⟩
  | .inr ⟨item, side⟩ => ⟨_, _, .endpoint (cellAt left right reads guards item) side⟩

noncomputable def lawOrigin : CompiledLaws left right reads guards → LawOrigins left right
  | ⟨i, d, .index name⟩ => .inl ⟨i, d, indexOrigin left right reads guards name⟩
  | ⟨_, _, .endpoint name side⟩ => .inr ⟨cellOrigin left right reads guards name, side⟩

theorem lawOrigin_at (item : LawOrigins left right) :
    lawOrigin left right reads guards (lawAt left right reads guards item) = item := by
  rcases item with ⟨i, d, name⟩ | ⟨name, side⟩
  · exact congrArg (fun key => (Sum.inl ⟨i, d, key⟩ : LawOrigins left right)) (indexOrigin_at left right reads guards name)
  · exact congrArg (fun key => (Sum.inr ⟨key, side⟩ : LawOrigins left right)) (cellOrigin_at left right reads guards name)

theorem lawAt_origin (compiled : CompiledLaws left right reads guards) :
    lawAt left right reads guards (lawOrigin left right reads guards compiled) = compiled := by
  rcases compiled with ⟨i, d, address⟩
  cases address with
  | index name =>
    exact congrArg (fun key => (⟨i, d, .index key⟩ : CompiledLaws left right reads guards))
      (indexAt_origin left right reads guards name)
  | endpoint name side =>
    exact congrArg (fun key => (⟨_, _, .endpoint key side⟩ : CompiledLaws left right reads guards))
      (cellAt_origin left right reads guards name)

/-- A single packed cell carries its dimension, selected constructor
    and typed codes of both endpoints. -/
abbrev CellObservation (signature : Signature J) :=
  Σ dim : Nat, Σ op, IdentityConstructor signature op dim

def cellObservation {signature : Signature J} (presentation : Presentation signature)
    (name : presentation.Identity) : CellObservation signature :=
  ⟨presentation.dimension name, presentation.cell name, presentation.identity name⟩

def mapCell (base : Signature J) {Label : Type m} (lookup : Label → base.Constructor) :
    CellObservation (OperationReindex.indexed base lookup) → CellObservation base :=
  fun cell => ⟨cell.1, OperationReindex.cellData base lookup cell.2⟩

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

def moveIndex {before after : Signature J} (same : before = after) (p : Presentation before) {i d}
    (name : p.IndexLaw i d) : (cast (congrArg Presentation same) p).IndexLaw i d := by
  cases same
  exact name

def moveCell {before after : Signature J} (same : before = after) (p : Presentation before)
    (name : p.Identity) : (cast (congrArg Presentation same) p).Identity := by
  cases same
  exact name

private theorem moveIndex_surj {before after : Signature J} (same : before = after) (p : Presentation before) {i d}
    (name : (cast (congrArg Presentation same) p).IndexLaw i d) : ∃ raw, moveIndex same p raw = name := by
  cases same
  exact ⟨name, rfl⟩

private theorem moveCell_surj {before after : Signature J} (same : before = after) (p : Presentation before)
    (name : (cast (congrArg Presentation same) p).Identity) : ∃ raw, moveCell same p raw = name := by
  cases same
  exact ⟨name, rfl⟩

theorem moveIndex_observation {before after : Signature J} (same : before = after) (p : Presentation before) {i d}
    (name : p.IndexLaw i d) : (cast (congrArg Presentation same) p).indexEquation (moveIndex same p name) =
      cast (congrArg (fun signature => Signature.Equation signature i d) same) (p.indexEquation name) := by
  cases same
  rfl

theorem moveCell_observation {before after : Signature J} (same : before = after) (p : Presentation before)
    (name : p.Identity) : cellObservation (cast (congrArg Presentation same) p) (moveCell same p name) =
      cast (congrArg CellObservation same) (cellObservation p name) := by
  cases same
  rfl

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

private theorem left_fields :
    left.next.signature.declare = (LeftView).declare :=
  eq_of_heq (Signature.mk.inj (left_signature left right reads guards).symm).2

private theorem right_fields :
    right.next.signature.declare = (RightView).declare :=
  eq_of_heq (Signature.mk.inj (right_signature left right reads guards).symm).2

set_option hygiene false in
local notation "LeftPresentation" => leftPresentation left right reads guards
set_option hygiene false in
local notation "RightPresentation" => rightPresentation left right reads guards
set_option hygiene false in
local notation "LiftLeft" => leftRoot left right reads guards
set_option hygiene false in
local notation "LiftRight" => rightRoot left right reads guards

theorem left_index_view_old {i d} (name : earlier.written.IndexLaw i d) :
    (LeftPresentation).indexEquation (moveIndex (left_signature left right reads guards).symm
      left.next.written (left.originalIndex name)) =
      OperationReindex.equation LeftView (Sum.inl : earlier.Root → earlier.Root ⊕ left.Root)
        (earlier.written.indexEquation name) :=
  (moveIndex_observation (left_signature left right reads guards).symm left.next.written (left.originalIndex name)).trans
    ((congrArg (cast (congrArg (fun sig => Signature.Equation sig i d) (left_signature left right reads guards).symm))
      (left.original_index_exact name)).trans (cast_mapIndex (left_fields left right reads guards) Sum.inl _))

theorem right_index_view_old {i d} (name : earlier.written.IndexLaw i d) :
    (RightPresentation).indexEquation (moveIndex (right_signature left right reads guards).symm
      right.next.written (right.originalIndex name)) =
      OperationReindex.equation RightView (Sum.inl : earlier.Root → earlier.Root ⊕ right.Root)
        (earlier.written.indexEquation name) :=
  (moveIndex_observation (right_signature left right reads guards).symm right.next.written (right.originalIndex name)).trans
    ((congrArg (cast (congrArg (fun sig => Signature.Equation sig i d) (right_signature left right reads guards).symm))
      (right.original_index_exact name)).trans (cast_mapIndex (right_fields left right reads guards) Sum.inl _))

theorem left_cell_view_old (name : earlier.written.Identity) :
    cellObservation LeftPresentation (moveCell (left_signature left right reads guards).symm
      left.next.written (left.originalCell name)) =
      mapCell LeftView (Sum.inl : earlier.Root → earlier.Root ⊕ left.Root) (cellObservation earlier.written name) :=
  (moveCell_observation (left_signature left right reads guards).symm left.next.written (left.originalCell name)).trans
    ((congrArg (cast (congrArg CellObservation (left_signature left right reads guards).symm))
      (left.original_cell_exact name)).trans (cast_mapCell (left_fields left right reads guards)
        (Sum.inl : earlier.Root → earlier.Root ⊕ left.Root) (cellObservation earlier.written name)))

theorem right_cell_view_old (name : earlier.written.Identity) :
    cellObservation RightPresentation (moveCell (right_signature left right reads guards).symm
      right.next.written (right.originalCell name)) =
      mapCell RightView (Sum.inl : earlier.Root → earlier.Root ⊕ right.Root) (cellObservation earlier.written name) :=
  (moveCell_observation (right_signature left right reads guards).symm right.next.written (right.originalCell name)).trans
    ((congrArg (cast (congrArg CellObservation (right_signature left right reads guards).symm))
      (right.original_cell_exact name)).trans (cast_mapCell (right_fields left right reads guards)
        (Sum.inl : earlier.Root → earlier.Root ⊕ right.Root) (cellObservation earlier.written name)))

noncomputable def leftViewedIndex {i d} (name : left.next.written.IndexLaw i d) : (LeftPresentation).IndexLaw i d :=
  moveIndex (left_signature left right reads guards).symm left.next.written name

noncomputable def leftViewedCell (name : left.next.written.Identity) : (LeftPresentation).Identity :=
  moveCell (left_signature left right reads guards).symm left.next.written name

theorem left_merged_original_index {i d} (name : earlier.written.IndexLaw i d) :
    (Laws).indexEquation ((Merged).originalIndex name) =
      OperationReindex.equation (Merged).next.signature LiftLeft
        ((LeftPresentation).indexEquation (leftViewedIndex left right reads guards (left.originalIndex name))) :=
  ((Merged).original_index_exact name).trans
    ((OperationReindex.equation_compose (Merged).next.signature LiftLeft
      (Sum.inl : earlier.Root → earlier.Root ⊕ left.Root) (earlier.written.indexEquation name)).symm.trans
      (congrArg (OperationReindex.equation (Merged).next.signature LiftLeft)
        (left_index_view_old left right reads guards name).symm))

theorem left_merged_original_cell (name : earlier.written.Identity) :
    cellObservation Laws ((Merged).originalCell name) =
      mapCell (Merged).next.signature LiftLeft
        (cellObservation LeftPresentation (leftViewedCell left right reads guards (left.originalCell name))) :=
  ((Merged).original_cell_exact name).trans
    ((mapCell_compose (Merged).next.signature LiftLeft
      (Sum.inl : earlier.Root → earlier.Root ⊕ left.Root) (cellObservation earlier.written name)).symm.trans
      (congrArg (mapCell (Merged).next.signature LiftLeft) (left_cell_view_old left right reads guards name).symm))

noncomputable def rightViewedIndex {i d} (name : right.next.written.IndexLaw i d) : (RightPresentation).IndexLaw i d :=
  moveIndex (right_signature left right reads guards).symm right.next.written name

noncomputable def rightViewedCell (name : right.next.written.Identity) : (RightPresentation).Identity :=
  moveCell (right_signature left right reads guards).symm right.next.written name

theorem right_merged_original_index {i d} (name : earlier.written.IndexLaw i d) :
    (Laws).indexEquation ((Merged).originalIndex name) =
      OperationReindex.equation (Merged).next.signature LiftRight
        ((RightPresentation).indexEquation (rightViewedIndex left right reads guards (right.originalIndex name))) :=
  ((Merged).original_index_exact name).trans
    ((OperationReindex.equation_compose (Merged).next.signature LiftRight
      (Sum.inl : earlier.Root → earlier.Root ⊕ right.Root) (earlier.written.indexEquation name)).symm.trans
      (congrArg (OperationReindex.equation (Merged).next.signature LiftRight)
        (right_index_view_old left right reads guards name).symm))

theorem right_merged_original_cell (name : earlier.written.Identity) :
    cellObservation Laws ((Merged).originalCell name) =
      mapCell (Merged).next.signature LiftRight
        (cellObservation RightPresentation (rightViewedCell left right reads guards (right.originalCell name))) :=
  ((Merged).original_cell_exact name).trans
    ((mapCell_compose (Merged).next.signature LiftRight
      (Sum.inl : earlier.Root → earlier.Root ⊕ right.Root) (cellObservation earlier.written name)).symm.trans
      (congrArg (mapCell (Merged).next.signature LiftRight) (right_cell_view_old left right reads guards name).symm))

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

/-- Only the actual freshly written items are assumed to agree. The old
    context and law comparisons and exhaustiveness are then derived. -/
structure FreshAlignment : Prop where
  leftContexts : ∀ (root : left.Root) (slot : ((LeftView).declare (.inr root)).Instance),
    let op : (LeftView).Operation := ⟨.inr root, slot⟩
    (Laws).domains.context (OperationReindex.operation (Merged).next.signature LiftLeft op) =
      OperationReindex.context (Merged).next.signature LiftLeft ((LeftPresentation).domains.context op)
  rightContexts : ∀ (root : right.Root) (slot : ((RightView).declare (.inr root)).Instance),
    let op : (RightView).Operation := ⟨.inr root, slot⟩
    (Laws).domains.context (OperationReindex.operation (Merged).next.signature LiftRight op) =
      OperationReindex.context (Merged).next.signature LiftRight ((RightPresentation).domains.context op)
  leftIndices : ∀ {i d} (name : left.addition.IndexLaw i d),
    (Laws).indexEquation (leftIndex left right reads guards name) =
      OperationReindex.equation (Merged).next.signature LiftLeft
        ((LeftPresentation).indexEquation (leftViewedIndex left right reads guards (left.appendedIndex name)))
  rightIndices : ∀ {i d} (name : right.addition.IndexLaw i d),
    (Laws).indexEquation (rightIndex left right reads guards name) =
      OperationReindex.equation (Merged).next.signature LiftRight
        ((RightPresentation).indexEquation (rightViewedIndex left right reads guards (right.appendedIndex name)))
  leftCells : ∀ name : left.addition.Identity,
    cellObservation Laws (leftCell left right reads guards name) =
      mapCell (Merged).next.signature LiftLeft
        (cellObservation LeftPresentation (leftViewedCell left right reads guards (left.appendedCell name)))
  rightCells : ∀ name : right.addition.Identity,
    cellObservation Laws (rightCell left right reads guards name) =
      mapCell (Merged).next.signature LiftRight
        (cellObservation RightPresentation (rightViewedCell left right reads guards (right.appendedCell name)))

namespace FreshAlignment

variable {left right reads guards}
  (fresh : FreshAlignment left right reads guards)

include fresh

theorem left_domains (op : (LeftView).Operation) :
    (Laws).domains.context (OperationReindex.operation (Merged).next.signature LiftLeft op) =
      OperationReindex.context (Merged).next.signature LiftLeft ((LeftPresentation).domains.context op) := by
  rcases op with ⟨root | root, choice⟩
  · exact left_original_alignment left right reads guards ⟨root, choice⟩
  · exact fresh.leftContexts root choice

theorem left_laws {i d} (law : (LeftPresentation).Law i d) :
    ∃ actual : (Laws).Law i d, (Laws).equation actual =
      OperationReindex.equation (Merged).next.signature LiftLeft ((LeftPresentation).equation law) := by
  cases law with
  | index name =>
    obtain ⟨raw, rfl⟩ := moveIndex_surj (left_signature left right reads guards).symm left.next.written name
    rcases left.index_partition raw with ⟨old, rfl⟩ | ⟨added, rfl⟩
    · exact ⟨.index ((Merged).originalIndex old), left_merged_original_index left right reads guards old⟩
    · exact ⟨.index (leftIndex left right reads guards added), fresh.leftIndices added⟩
  | endpoint name direction =>
    obtain ⟨raw, rfl⟩ := moveCell_surj (left_signature left right reads guards).symm left.next.written name
    rcases left.cell_partition raw with ⟨old, rfl⟩ | ⟨added, rfl⟩
    · exact endpoint_forward (Merged).next.signature LiftLeft LeftPresentation Laws
        (leftViewedCell left right reads guards (left.originalCell old)) ((Merged).originalCell old)
        (left_merged_original_cell left right reads guards old) direction
    · exact endpoint_forward (Merged).next.signature LiftLeft LeftPresentation Laws
        (leftViewedCell left right reads guards (left.appendedCell added)) (leftCell left right reads guards added)
        (fresh.leftCells added) direction

theorem right_domains (op : (RightView).Operation) :
    (Laws).domains.context (OperationReindex.operation (Merged).next.signature LiftRight op) =
      OperationReindex.context (Merged).next.signature LiftRight ((RightPresentation).domains.context op) := by
  rcases op with ⟨root | root, choice⟩
  · exact right_original_alignment left right reads guards ⟨root, choice⟩
  · exact fresh.rightContexts root choice

theorem right_laws {i d} (law : (RightPresentation).Law i d) :
    ∃ actual : (Laws).Law i d, (Laws).equation actual =
      OperationReindex.equation (Merged).next.signature LiftRight ((RightPresentation).equation law) := by
  cases law with
  | index name =>
    obtain ⟨raw, rfl⟩ := moveIndex_surj (right_signature left right reads guards).symm right.next.written name
    rcases right.index_partition raw with ⟨old, rfl⟩ | ⟨added, rfl⟩
    · exact ⟨.index ((Merged).originalIndex old), right_merged_original_index left right reads guards old⟩
    · exact ⟨.index (rightIndex left right reads guards added), fresh.rightIndices added⟩
  | endpoint name direction =>
    obtain ⟨raw, rfl⟩ := moveCell_surj (right_signature left right reads guards).symm right.next.written name
    rcases right.cell_partition raw with ⟨old, rfl⟩ | ⟨added, rfl⟩
    · exact endpoint_forward (Merged).next.signature LiftRight RightPresentation Laws
        (rightViewedCell left right reads guards (right.originalCell old)) ((Merged).originalCell old)
        (right_merged_original_cell left right reads guards old) direction
    · exact endpoint_forward (Merged).next.signature LiftRight RightPresentation Laws
        (rightViewedCell left right reads guards (right.appendedCell added)) (rightCell left right reads guards added)
        (fresh.rightCells added) direction

/-- Every indexed law and every endpoint at an actual merged address
    comes from one of the original checked branch presentations. -/
theorem law_cover {i d} (actual : (Laws).Law i d) :
    (∃ law : (LeftPresentation).Law i d, (Laws).equation actual =
      OperationReindex.equation (Merged).next.signature LiftLeft ((LeftPresentation).equation law)) ∨
    (∃ law : (RightPresentation).Law i d, (Laws).equation actual =
      OperationReindex.equation (Merged).next.signature LiftRight ((RightPresentation).equation law)) := by
  cases actual with
  | index name =>
    have found : ∃ owner, indexAt left right reads guards owner = name :=
      ⟨indexOrigin left right reads guards name, indexAt_origin left right reads guards name⟩
    obtain ⟨owner, rfl⟩ := found
    rcases owner with old | one | two
    · exact Or.inl ⟨.index (leftViewedIndex left right reads guards (left.originalIndex old)),
        left_merged_original_index left right reads guards old⟩
    · exact Or.inl ⟨.index (leftViewedIndex left right reads guards (left.appendedIndex one)), fresh.leftIndices one⟩
    · exact Or.inr ⟨.index (rightViewedIndex left right reads guards (right.appendedIndex two)), fresh.rightIndices two⟩
  | endpoint name direction =>
    have found : ∃ owner, cellAt left right reads guards owner = name :=
      ⟨cellOrigin left right reads guards name, cellAt_origin left right reads guards name⟩
    obtain ⟨owner, rfl⟩ := found
    rcases owner with old | one | two
    · exact Or.inl (endpoint_backward (Merged).next.signature LiftLeft LeftPresentation Laws
        (leftViewedCell left right reads guards (left.originalCell old)) ((Merged).originalCell old)
        (left_merged_original_cell left right reads guards old) direction)
    · exact Or.inl (endpoint_backward (Merged).next.signature LiftLeft LeftPresentation Laws
        (leftViewedCell left right reads guards (left.appendedCell one)) (leftCell left right reads guards one)
        (fresh.leftCells one) direction)
    · exact Or.inr (endpoint_backward (Merged).next.signature LiftRight RightPresentation Laws
        (rightViewedCell left right reads guards (right.appendedCell two)) (rightCell left right reads guards two)
        (fresh.rightCells two) direction)

theorem assemble : BranchAlignment left right reads guards :=
  ⟨fresh.left_domains, fresh.right_domains, fresh.left_laws, fresh.right_laws, fresh.law_cover⟩

theorem full_iff {X : Diagram.{m,m,m} J} (model : (Merged).next.Rows X) :
    (Merged).next.Full model ↔
      left.next.Full (leftRows left right reads guards model) ∧
      right.next.Full (rightRows left right reads guards model) :=
  full_iff_branches left right reads guards fresh.assemble model

end FreshAlignment

/-- The fresh constraints follow from the actual successful raw clause
    replays at both branch scopes. -/
theorem actualFreshAlignment : FreshAlignment left right reads guards := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro root slot
    exact left_fresh_context left right reads guards ⟨Sum.inr root, slot⟩ ⟨root, rfl⟩
  · intro root slot
    exact right_fresh_context left right reads guards ⟨Sum.inr root, slot⟩ ⟨root, rfl⟩
  · intro i d name
    exact (left_fresh_index left right reads guards name).trans
      (congrArg (OperationReindex.equation (Merged).next.signature LiftLeft)
        (moveIndex_observation (left_signature left right reads guards).symm left.next.written
          (left.appendedIndex name)).symm)
  · intro i d name
    exact (right_fresh_index left right reads guards name).trans
      (congrArg (OperationReindex.equation (Merged).next.signature LiftRight)
        (moveIndex_observation (right_signature left right reads guards).symm right.next.written
          (right.appendedIndex name)).symm)
  · intro name
    exact (left_fresh_cell left right reads guards name).trans
      (congrArg (mapCell (Merged).next.signature LiftLeft)
        (moveCell_observation (left_signature left right reads guards).symm left.next.written
          (left.appendedCell name)).symm)
  · intro name
    exact (right_fresh_cell left right reads guards name).trans
      (congrArg (mapCell (Merged).next.signature LiftRight)
        (moveCell_observation (right_signature left right reads guards).symm right.next.written
          (right.appendedCell name)).symm)

theorem actualBranchAlignment : BranchAlignment left right reads guards :=
  (actualFreshAlignment left right reads guards).assemble

/-- Full model satisfaction for the actual accepted combined source
    is exactly full satisfaction in its two accepted branch readings. -/
theorem actual_full_iff {X : Diagram.{m,m,m} J} (model : (Merged).next.Rows X) :
    (Merged).next.Full model ↔
      left.next.Full (leftRows left right reads guards model) ∧
      right.next.Full (rightRows left right reads guards model) :=
  full_iff_branches left right reads guards (actualBranchAlignment left right reads guards) model

/-- Compatible full branch models glue on the same carrier to a unique
    full model of the actual accepted batch, with the exact old reduct. -/
theorem actual_full_glue {X : Diagram.{m,m,m} J}
    (one : left.next.Rows X) (two : right.next.Rows X)
    (oneFull : left.next.Full one) (twoFull : right.next.Full two) (agrees : left.reduct one = right.reduct two) :
    ∃ joint : (Merged).next.Rows X, (Merged).next.Full joint ∧
      leftRows left right reads guards joint = one ∧ rightRows left right reads guards joint = two ∧
      (Merged).reduct joint = left.reduct one ∧
      ∀ other : (Merged).next.Rows X, leftRows left right reads guards other = one →
        rightRows left right reads guards other = two → other = joint :=
  compatible_full_glue left right reads guards (actualBranchAlignment left right reads guards) one two oneFull twoFull agrees

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction.BinaryRawMerge
