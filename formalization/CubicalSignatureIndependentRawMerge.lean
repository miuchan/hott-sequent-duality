import CubicalSignaturePointwiseAppend
import CubicalSignatureOrderedAppendReflection

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent

open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)

universe m

variable {SortLabel VarLabel Token A B AL BL : Type m}
  {old : Table SortLabel VarLabel Token A AL} {new : Table SortLabel VarLabel Token B BL}

/-- Inject written addresses, with inverse recovery required only for
references at those addresses. Additional roots may have unrelated
layouts or may be the only roots in the enlarged table. -/
structure RawInclusion (old : Table SortLabel VarLabel Token A AL)
    (new : Table SortLabel VarLabel Token B BL) where
  name : Table.HeadName (RootLabel := AL) (Token := Token) → Table.HeadName (RootLabel := BL) (Token := Token)
  apply : old.RawOperation → new.RawOperation
  layout : ∀ operation, new.rawLayout (apply operation) = old.rawLayout operation
  lookup : ∀ label, new.rawLookup (name label) = (old.rawLookup label).map apply

namespace RawInclusion

variable (inclusion : RawInclusion old new)

def includeReference {label : Table.HeadName (RootLabel := AL) (Token := Token)}
    (reference : old.RawReference label) : new.RawReference (inclusion.name label) :=
  ⟨inclusion.apply reference.val, (inclusion.lookup label).trans
    (congrArg (fun read => read.map inclusion.apply) reference.property)⟩

private theorem beforeLookup {label : Table.HeadName (RootLabel := AL) (Token := Token)}
    (reference : new.RawReference (inclusion.name label)) : (old.rawLookup label).isSome := by
  have read := (inclusion.lookup label).symm.trans reference.property
  simpa only [Option.isSome_map] using Option.isSome_of_eq_some read

/-- Recover the actual selected old operation and its already
checked external argument from the included name. -/
def pull {label : Table.HeadName (RootLabel := AL) (Token := Token)}
    (reference : new.RawReference (inclusion.name label)) : old.RawReference label :=
  ⟨(old.rawLookup label).get (inclusion.beforeLookup reference),
    (Option.some_get (inclusion.beforeLookup reference)).symm⟩

theorem pull_exact {label : Table.HeadName (RootLabel := AL) (Token := Token)}
    (reference : new.RawReference (inclusion.name label)) :
    inclusion.apply (inclusion.pull reference).val = reference.val := by
  have read := congrArg (fun value => value.map inclusion.apply) (inclusion.pull reference).property
  exact Option.some.inj (read.symm.trans ((inclusion.lookup label).symm.trans reference.property))

theorem pull_include {label : Table.HeadName (RootLabel := AL) (Token := Token)}
    (reference : old.RawReference label) : inclusion.pull (inclusion.includeReference reference) = reference :=
  Subtype.ext (Option.some.inj ((inclusion.pull (inclusion.includeReference reference)).property.symm.trans reference.property))

theorem pulledLayout {label : Table.HeadName (RootLabel := AL) (Token := Token)}
    (reference : new.RawReference (inclusion.name label)) :
    (new.rawLayout reference.val) = old.rawLayout (inclusion.pull reference).val :=
  (congrArg new.rawLayout (inclusion.pull_exact reference)).symm.trans (inclusion.layout (inclusion.pull reference).val)

def slot {label : Table.HeadName (RootLabel := AL) (Token := Token)}
    (reference : new.RawReference (inclusion.name label)) (place : (new.rawLayout reference.val).Slot) :
    (old.rawLayout (inclusion.pull reference).val).Slot :=
  cast (congrArg Layout.Slot (inclusion.pulledLayout reference)) place

def bindings {label : Table.HeadName (RootLabel := AL) (Token := Token)}
    (names : ∀ reference : old.RawReference label, Names VarLabel (old.rawLayout reference.val).Slot)
    (reference : new.RawReference (inclusion.name label)) : Names VarLabel (new.rawLayout reference.val).Slot :=
  cast (congrArg (fun layout => Names VarLabel layout.Slot) (inclusion.pulledLayout reference).symm)
    (names (inclusion.pull reference))

variable {J : SortCategory.{m,m}}

def term : Term (J := J) old → Term (J := J) new
  | .var name => .var name
  | .restrict fromCube toCube sub current => .restrict fromCube toCube sub (term current)
  | .project fromSort toSort arrow current => .project fromSort toSort arrow (term current)
  | .call name children => .call (inclusion.name name) fun reference place =>
    term (children (inclusion.pull reference) (inclusion.slot reference place))
termination_by structural written => written

def index (written : Index (J := J) old) : Index (J := J) new :=
  ⟨written.parent, written.dimension, written.observe, inclusion.term written.expected⟩

def domains : ∀ {layout : Layout.{m}}, Domains (J := J) old layout → Domains (J := J) new layout
  | _, .empty => .empty
  | _, .extend earlier names fields => .extend (domains earlier) names (fun place => (fields place).map inclusion.index)

def equation {i d} (written : Equation (J := J) old i d) : Equation (J := J) new i d where
  subject := inclusion.name written.subject
  observe := written.observe
  names := inclusion.bindings written.names
  rhs reference := inclusion.term (written.rhs (inclusion.pull reference))

def cell (written : Cell (J := J) old) : Cell (J := J) new where
  subject := inclusion.name written.subject
  dimension := written.dimension
  names := inclusion.bindings written.names
  endpoint reference side := inclusion.term (written.endpoint (inclusion.pull reference) side)

theorem equation_rhs {i d} (written : Equation (J := J) old i d) (reference : old.RawReference written.subject) :
    (inclusion.equation written).rhs (inclusion.includeReference reference) = inclusion.term (written.rhs reference) :=
  congrArg (fun selected => inclusion.term (written.rhs selected)) (inclusion.pull_include reference)

theorem cell_endpoint (written : Cell (J := J) old) (reference : old.RawReference written.subject) (side : Bool) :
    (inclusion.cell written).endpoint (inclusion.includeReference reference) side = inclusion.term (written.endpoint reference side) :=
  congrArg (fun selected => inclusion.term (written.endpoint selected side)) (inclusion.pull_include reference)

def left (old : Table SortLabel VarLabel Token A AL) (new : Table SortLabel VarLabel Token B BL) :
    RawInclusion old (Table.append old new) :=
  ⟨Table.oldName, Table.oldRaw old new, Table.old_layout old new, Table.lookup_old_raw old new⟩

def right (old : Table SortLabel VarLabel Token A AL) (new : Table SortLabel VarLabel Token B BL) :
    RawInclusion new (Table.append old new) :=
  ⟨Table.newName, Table.newRaw old new, Table.new_layout old new, Table.lookup_new_raw old new⟩

section Original

variable {O OL : Type m} (original : Table SortLabel VarLabel Token O OL)

def underOriginalName : Table.HeadName (RootLabel := OL ⊕ AL) (Token := Token) →
    Table.HeadName (RootLabel := OL ⊕ BL) (Token := Token)
  | (.inl name, tokens) => Table.oldName (name, tokens)
  | (.inr name, tokens) => Table.newName (inclusion.name (name, tokens))

def underOriginalOperation : (Table.append original old).RawOperation → (Table.append original new).RawOperation
  | ⟨.inl operation, choice⟩ => ⟨.inl operation, choice⟩
  | ⟨.inr operation, choice⟩ => Table.newRaw original new (inclusion.apply ⟨operation, choice⟩)

def underOriginal : RawInclusion (Table.append original old) (Table.append original new) where
  name := inclusion.underOriginalName
  apply := underOriginalOperation inclusion original
  layout operation := by
    rcases operation with ⟨branch | branch, choice⟩
    · rfl
    · exact inclusion.layout ⟨branch, choice⟩
  lookup name := by
    rcases name with ⟨name | name, tokens⟩
    · change (Table.append original new).rawLookup (Table.oldName (name,tokens)) =
        ((Table.append original old).rawLookup (Table.oldName (name,tokens))).map (underOriginalOperation inclusion original)
      rw [Table.lookup_old_raw, Table.lookup_old_raw, Option.map_map]
      rfl
    · change (Table.append original new).rawLookup (Table.newName (inclusion.name (name,tokens))) =
        ((Table.append original old).rawLookup (Table.newName (name,tokens))).map (underOriginalOperation inclusion original)
      rw [Table.lookup_new_raw, Table.lookup_new_raw, inclusion.lookup, Option.map_map, Option.map_map]
      rfl

end Original
end RawInclusion

namespace AppendConstruction.BinaryRawMerge

open FiniteAppendTower (Stage Step)
open PointwiseCompiler (HeaderReads headers headers_read headers_exact)
open PointwiseAppend (Request)

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}

set_option hygiene false in
local notation "StageType" => Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq Assembly.classical

variable {earlier : StageType} (left right : Step earlier)

def leftInclusion :
    RawInclusion (Table.append earlier.table left.table) (Table.append earlier.table (Table.append left.table right.table)) :=
  (RawInclusion.left left.table right.table).underOriginal earlier.table

def rightInclusion :
    RawInclusion (Table.append earlier.table right.table) (Table.append earlier.table (Table.append left.table right.table)) :=
  (RawInclusion.right left.table right.table).underOriginal earlier.table

/-- Both branch bodies are translated from their actual written
clauses. Neither branch references roots in the other branch. -/
def additions : Additions (J := J) earlier.table (Table.append left.table right.table) where
  arguments
    | ⟨.inl root, choice⟩ => (leftInclusion left right).domains (left.addition.arguments ⟨root, choice⟩)
    | ⟨.inr root, choice⟩ => (rightInclusion left right).domains (right.addition.arguments ⟨root, choice⟩)
  IndexLaw i d := left.addition.IndexLaw i d ⊕ right.addition.IndexLaw i d
  index
    | .inl name => (leftInclusion left right).equation (left.addition.index name)
    | .inr name => (rightInclusion left right).equation (right.addition.index name)
  Identity := left.addition.Identity ⊕ right.addition.Identity
  identity
    | .inl cell => (leftInclusion left right).cell (left.addition.identity cell)
    | .inr cell => (rightInclusion left right).cell (right.addition.identity cell)

theorem left_arguments (op : left.table.RawOperation) :
    (additions left right).arguments (Table.oldRaw left.table right.table op) =
      (leftInclusion left right).domains (left.addition.arguments op) :=
  rfl

theorem right_arguments (op : right.table.RawOperation) :
    (additions left right).arguments (Table.newRaw left.table right.table op) =
      (rightInclusion left right).domains (right.addition.arguments op) :=
  rfl

def jointHeaders : Table.Checked sorts (Table.append left.table right.table) :=
  Table.appendChecked left.table right.table sorts left.headers right.headers

theorem jointHeaderReads : HeaderReads sorts (Table.append left.table right.table) :=
  headers_read (jointHeaders left right)

set_option hygiene false in
local notation "Fresh" => headers (jointHeaderReads left right)
set_option hygiene false in
local notation "Joined" => Table.appendChecked earlier.table (Table.append left.table right.table) sorts earlier.compiled.headers Fresh

/-- Only pointwise scope and guard data for the actual reindexed new
clauses is required to run the combined compiler. Its prefix is the
one old accepted source shared by both branches. -/
noncomputable def request
    (policy : DeclarativeRaw.Named.Source.GuardPolicy (sig := (Joined).signature) C)
    (overlaps : SharedPolicy.SharedSupport earlier.compiled.headers Fresh Assembly.classical Assembly.classical_complete
      (earlier.policy earlier.compiled.headers))
    (coverage : SharedPolicy.Coverage) : Request earlier :=
  ⟨left.Root ⊕ right.Root, left.Label ⊕ right.Label, Table.append left.table right.table,
    jointHeaderReads left right, additions left right, policy, overlaps, coverage⟩

/-- The actual merged compiler reflects precisely the new-clause
reading and guard evidence used to build its acceptance. -/
theorem check_iff
    (policy : DeclarativeRaw.Named.Source.GuardPolicy (sig := (Joined).signature) C)
    (overlaps : SharedPolicy.SharedSupport earlier.compiled.headers Fresh Assembly.classical Assembly.classical_complete
      (earlier.policy earlier.compiled.headers))
    (coverage : SharedPolicy.Coverage) :
    (Independent.check (request left right policy overlaps coverage).written sortEq Assembly.classical
      (request left right policy overlaps coverage).joinedPolicy).isSome ↔
      ∃ reads : (request left right policy overlaps coverage).NewReadings,
        (request left right policy overlaps coverage).Demands reads :=
  (request left right policy overlaps coverage).check_iff

section Accepted

variable
  {policy : DeclarativeRaw.Named.Source.GuardPolicy (sig := (Joined).signature) C}
  {overlaps : SharedPolicy.SharedSupport earlier.compiled.headers Fresh Assembly.classical Assembly.classical_complete
    (earlier.policy earlier.compiled.headers)}
  {coverage : SharedPolicy.Coverage}
  (reads : (request left right policy overlaps coverage).NewReadings)
  (guards : (request left right policy overlaps coverage).Demands reads)

noncomputable def accepted : Step earlier :=
  (request left right policy overlaps coverage).step reads guards

theorem compiler_exact :
    Independent.check (request left right policy overlaps coverage).written sortEq Assembly.classical
      (request left right policy overlaps coverage).joinedPolicy =
      some (accepted left right reads guards).next.compiled :=
  (request left right policy overlaps coverage).step_replays reads guards

/-- At the merged compiler's raw left-branch address, the complete
index clause is the translated original clause of that branch. -/
theorem left_index_raw {i d} (name : left.addition.IndexLaw i d) :
    (accepted left right reads guards).next.body.index (Sum.inr (Sum.inl name)) =
      (leftInclusion left right).equation (left.addition.index name) :=
  rfl

theorem right_index_raw {i d} (name : right.addition.IndexLaw i d) :
    (accepted left right reads guards).next.body.index (Sum.inr (Sum.inr name)) =
      (rightInclusion left right).equation (right.addition.index name) :=
  rfl

theorem left_cell_raw (name : left.addition.Identity) :
    (accepted left right reads guards).next.body.identity (Sum.inr (Sum.inl name)) =
      (leftInclusion left right).cell (left.addition.identity name) :=
  rfl

theorem right_cell_raw (name : right.addition.Identity) :
    (accepted left right reads guards).next.body.identity (Sum.inr (Sum.inr name)) =
      (rightInclusion left right).cell (right.addition.identity name) :=
  rfl

theorem actual_fresh_headers :
    (accepted left right reads guards).headers = jointHeaders left right :=
  headers_exact (jointHeaderReads left right) (jointHeaders left right)

def leftRoot : left.next.signature.Constructor → (accepted left right reads guards).next.signature.Constructor
  | .inl root => .inl root
  | .inr root => .inr (.inl root)

def rightRoot : right.next.signature.Constructor → (accepted left right reads guards).next.signature.Constructor
  | .inl root => .inl root
  | .inr root => .inr (.inr root)

theorem left_signature :
    OperationReindex.indexed (accepted left right reads guards).next.signature (leftRoot left right reads guards) =
      left.next.signature := by
  change OperationReindex.indexed
    (Table.appendChecked earlier.table (Table.append left.table right.table) sorts earlier.compiled.headers
      (accepted left right reads guards).headers).signature _ = left.next.signature
  rw [actual_fresh_headers left right reads guards]
  apply congrArg (Signature.mk (earlier.Root ⊕ left.Root))
  funext root
  cases root <;> rfl

theorem right_signature :
    OperationReindex.indexed (accepted left right reads guards).next.signature (rightRoot left right reads guards) =
      right.next.signature := by
  change OperationReindex.indexed
    (Table.appendChecked earlier.table (Table.append left.table right.table) sorts earlier.compiled.headers
      (accepted left right reads guards).headers).signature _ = right.next.signature
  rw [actual_fresh_headers left right reads guards]
  apply congrArg (Signature.mk (earlier.Root ⊕ right.Root))
  funext root
  cases root <;> rfl

theorem common_original_root (root : earlier.signature.Constructor) :
    leftRoot left right reads guards (.inl root) = rightRoot left right reads guards (.inl root) :=
  rfl

set_option hygiene false in
local notation "Merged" => accepted left right reads guards

noncomputable def leftIndex {i d} (name : left.addition.IndexLaw i d) : (Merged).next.written.IndexLaw i d :=
  (Merged).appendedIndex (Sum.inl name)

noncomputable def rightIndex {i d} (name : right.addition.IndexLaw i d) : (Merged).next.written.IndexLaw i d :=
  (Merged).appendedIndex (Sum.inr name)

noncomputable def leftCell (name : left.addition.Identity) : (Merged).next.written.Identity :=
  (Merged).appendedCell (Sum.inl name)

noncomputable def rightCell (name : right.addition.Identity) : (Merged).next.written.Identity :=
  (Merged).appendedCell (Sum.inr name)

private theorem cast_back {First Next : Type m} (same : First = Next) (address : Next) :
    cast same (cast same.symm address) = address := by
  cases same
  rfl

theorem raw_leftIndex {i d} (name : left.addition.IndexLaw i d) :
    cast (Merged).next.indexType (leftIndex left right reads guards name) = Sum.inr (Sum.inl name) :=
  cast_back (Merged).next.indexType _

theorem raw_rightIndex {i d} (name : right.addition.IndexLaw i d) :
    cast (Merged).next.indexType (rightIndex left right reads guards name) = Sum.inr (Sum.inr name) :=
  cast_back (Merged).next.indexType _

theorem raw_leftCell (name : left.addition.Identity) :
    cast (Merged).next.cellType (leftCell left right reads guards name) = Sum.inr (Sum.inl name) :=
  cast_back (Merged).next.cellType _

theorem raw_rightCell (name : right.addition.Identity) :
    cast (Merged).next.cellType (rightCell left right reads guards name) = Sum.inr (Sum.inr name) :=
  cast_back (Merged).next.cellType _

theorem distinct_indices {i d} (one : left.addition.IndexLaw i d) (two : right.addition.IndexLaw i d) :
    leftIndex left right reads guards one ≠ rightIndex left right reads guards two := by
  intro equal
  have raw := congrArg (cast ((Merged).next.indexType (i := i) (d := d))) equal
  rw [raw_leftIndex, raw_rightIndex] at raw
  cases raw

theorem distinct_cells (one : left.addition.Identity) (two : right.addition.Identity) :
    leftCell left right reads guards one ≠ rightCell left right reads guards two := by
  intro equal
  have raw := congrArg (cast (Merged).next.cellType) equal
  rw [raw_leftCell, raw_rightCell] at raw
  cases raw

private theorem lowered_index_at {Root Label : Type m} {table : Table SortLabel VarLabel Token Root Label}
    {headers : Table.Checked sorts table} {body : Body (J := J) table}
    {source : DeclarativeRaw.Named.Source VarLabel headers.names}
    {guardPolicy : DeclarativeRaw.Named.Source.GuardPolicy (sig := headers.signature) C}
    (read : body.lower headers sortEq Assembly.classical = some source) (found : source.Accepted guardPolicy)
    {i d} (name : body.IndexLaw i d) :
    (body.index name).lower headers sortEq =
      some (source.index (cast (acceptedIndexType (i := i) (d := d) read found).symm name)) := by
  obtain ⟨_, _, _, reads, reading⟩ := body.lower_exact headers sortEq Assembly.classical read
  subst source
  exact reads ⟨i, d, name⟩

private theorem lowered_cell_at {Root Label : Type m} {table : Table SortLabel VarLabel Token Root Label}
    {headers : Table.Checked sorts table} {body : Body (J := J) table}
    {source : DeclarativeRaw.Named.Source VarLabel headers.names}
    {guardPolicy : DeclarativeRaw.Named.Source.GuardPolicy (sig := headers.signature) C}
    (read : body.lower headers sortEq Assembly.classical = some source) (found : source.Accepted guardPolicy)
    (name : body.Identity) :
    let checked := cast (acceptedCellType read found).symm name
    source.dimension checked = (body.identity name).dimension ∧
      HEq (source.identity checked) ((body.identity name).lower headers) := by
  obtain ⟨_, _, _, _, reading⟩ := body.lower_exact headers sortEq Assembly.classical read
  subst source
  exact ⟨rfl, HEq.rfl⟩

/-- These are the actual scoped readings at the addresses of the
accepted merged body, not merely labels in its header table. -/
theorem left_index_read {i d} (name : left.addition.IndexLaw i d) :
    ((leftInclusion left right).equation (left.addition.index name)).lower (Merged).next.compiled.headers sortEq =
      some ((Merged).next.compiled.named.index (leftIndex left right reads guards name)) :=
  lowered_index_at (Merged).next.compiled.bodyRead (Merged).next.compiled.result (Sum.inr (Sum.inl name))

theorem right_index_read {i d} (name : right.addition.IndexLaw i d) :
    ((rightInclusion left right).equation (right.addition.index name)).lower (Merged).next.compiled.headers sortEq =
      some ((Merged).next.compiled.named.index (rightIndex left right reads guards name)) :=
  lowered_index_at (Merged).next.compiled.bodyRead (Merged).next.compiled.result (Sum.inr (Sum.inr name))

theorem left_cell_read (name : left.addition.Identity) :
    (Merged).next.compiled.named.dimension (leftCell left right reads guards name) = (left.addition.identity name).dimension ∧
      HEq ((Merged).next.compiled.named.identity (leftCell left right reads guards name))
        (((leftInclusion left right).cell (left.addition.identity name)).lower (Merged).next.compiled.headers) :=
  lowered_cell_at (Merged).next.compiled.bodyRead (Merged).next.compiled.result (Sum.inr (Sum.inl name))

theorem right_cell_read (name : right.addition.Identity) :
    (Merged).next.compiled.named.dimension (rightCell left right reads guards name) = (right.addition.identity name).dimension ∧
      HEq ((Merged).next.compiled.named.identity (rightCell left right reads guards name))
        (((rightInclusion left right).cell (right.addition.identity name)).lower (Merged).next.compiled.headers) :=
  lowered_cell_at (Merged).next.compiled.bodyRead (Merged).next.compiled.result (Sum.inr (Sum.inr name))

/-- The shared source is recovered as a full model on the same diagram,
including all its original typed domain and law obligations. -/
theorem original_reduct_full {X : Diagram.{m,m,m} J}
    (model : (Merged).next.Rows X) (full : (Merged).next.Full model) : earlier.Full ((Merged).reduct model) :=
  (Merged).reduct_full model full

end Accepted
end AppendConstruction.BinaryRawMerge

namespace RawMergeExample

private def names : Names Unit Unit :=
  ⟨fun _ _ => True, fun _ => some (), fun _ _ => by simp⟩
private def choices : Names Bool Bool :=
  ⟨Eq, some, fun _ _ => ⟨Option.some.inj, congrArg some⟩⟩
private def emptyNames : Names Unit PEmpty :=
  ⟨fun _ _ => False, fun _ => none, fun _ root => root.elim⟩

private def block : Table Unit Unit Bool Unit Unit where
  names := names
  declare _ := .external Bool choices fun choice =>
    .result emptyNames (.literal () (if choice then 1 else 0))

private def includeLeft := (RawInclusion.left block block).underOriginal block
private def includeRight := (RawInclusion.right block block).underOriginal block
private abbrev mergedTable := Table.append block (Table.append block block)

private def newAddress (operation : mergedTable.RawOperation) : Option Bool :=
  match operation.1 with
  | .inl _ => none
  | .inr (.inl _) => some false
  | .inr (.inr _) => some true

-- Both branches offer the same written name and choose a real external
-- token. Their selected roots nevertheless occupy distinct addresses.
#guard ((mergedTable.rawLookup (includeLeft.name (.inr (), [true]))).bind newAddress) == some false
#guard ((mergedTable.rawLookup (includeRight.name (.inr (), [true]))).bind newAddress) == some true

end RawMergeExample

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent
