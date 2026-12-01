import CubicalSignatureOrderedAcceptedAppend

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors

open Signature LedgerIteration ConstructorCharts
open ProfileCompiler (Table)
open ProfileCompiler.Independent
open ProfileCompiler.Independent.AppendConstruction
open ProfileCompiler.Independent.AppendCommutation
open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)

universe m

namespace OperationReindex

variable {J : SortCategory.{m,m}} (base : Signature J) {Label : Type m} (lookup : Label → base.Constructor)

/-- Transport the selected native cell operation with both of its
checked endpoint codes, retaining its actual dimension proof. -/
def cellData {d : Nat} (cell : Σ op, IdentityConstructor (indexed base lookup) op d) :
    Σ op, IdentityConstructor base op d :=
  ⟨operation base lookup cell.1, ⟨cell.2.dimension, fun side => code base lookup (cell.2.endpoint side)⟩⟩

theorem cellData_equation {d : Nat} (cell : Σ op, IdentityConstructor (indexed base lookup) op d) (side : Bool) :
    (cellData base lookup cell).2.equation side = equation base lookup (cell.2.equation side) :=
  rfl

end OperationReindex

namespace ProfileCompiler.Independent.AppendConstruction

section NamedAddresses

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m}
  {table : Table SortLabel VarLabel Token Root Label} {sorts : Names SortLabel J.Obj}
  {sortEq : DecidableEq J.Obj} {solver : Assembly.{m}} {header : Table.Checked sorts table}
  {raw : Body (J := J) table} {source : DeclarativeRaw.Named.Source VarLabel header.names}
  {policy : DeclarativeRaw.Named.Source.GuardPolicy (sig := header.signature) C}
  (read : raw.lower header sortEq solver = some source) (accepted : source.Accepted policy)

include read in
theorem acceptedIndexType {i d} : accepted.certificate.lower.IndexLaw i d = raw.IndexLaw i d := by
  obtain ⟨_, _, _, _, same⟩ := raw.lower_exact header sortEq solver read
  exact congrArg (fun written => written.IndexLaw i d) same

include read in
theorem acceptedCellType : accepted.certificate.lower.Identity = raw.Identity := by
  obtain ⟨_, _, _, _, same⟩ := raw.lower_exact header sortEq solver read
  exact congrArg (fun written => written.Identity) same

end NamedAddresses

namespace ExactLeftAppend

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Old New OldLabel NewLabel : Type m}
  {old : Table SortLabel VarLabel Token Old OldLabel} {new : Table SortLabel VarLabel Token New NewLabel}
  {sorts : Names SortLabel J.Obj} (before : Table.Checked sorts old) (after : Table.Checked sorts new)
  {sortEq : DecidableEq J.Obj} {solver : Assembly.{m}} (complete : solver.Complete)

set_option hygiene false in
local notation "Joined" => Table.appendChecked old new sorts before after

variable {raw : Body (J := J) old} {added : Additions (J := J) old new}
  {first : DeclarativeRaw.Named.Source VarLabel before.names}
  {next : DeclarativeRaw.Named.Source VarLabel (Joined).names}
  {oldPolicy : DeclarativeRaw.Named.Source.GuardPolicy (sig := before.signature) C}
  {newPolicy : DeclarativeRaw.Named.Source.GuardPolicy (sig := (Joined).signature) C}
  (early : first.Accepted oldPolicy) (later : next.Accepted newPolicy)
  (oldRead : raw.lower before sortEq solver = some first)
  (newRead : (Body.append old new raw added).lower (Joined) sortEq solver = some next)

private theorem checkedIndex_retag {sig : Signature J} {Variable Head : Type m} {heads : Names Head sig.Operation}
    {i d} {first next : DeclarativeRaw.Named.Equation Variable heads i d} (same : first = next)
    (checked : first.Checked) :
    checkedIndexEquation (same ▸ checked : next.Checked) = checkedIndexEquation checked := by
  cases same
  rfl

include complete in
set_option maxHeartbeats 3000000 in
/-- The exact typed inherited law is found at the prescribed left raw
address in the actual accepted joined scope. -/
theorem indexEquationLeft {i d}
    (oldRead : raw.lower before sortEq solver = some first)
    (newRead : (Body.append old new raw added).lower (Joined) sortEq solver = some next)
    (name : raw.IndexLaw i d) :
    later.certificate.lower.indexEquation
        (cast (acceptedIndexType (i := i) (d := d)
          (header := Joined) (raw := Body.append old new raw added) (source := next)
          (sortEq := sortEq) (solver := solver) newRead later).symm
          (Sum.inl name : (Body.append old new raw added).IndexLaw i d)) =
      OperationReindex.equation (Joined).signature (Sum.inl : Old → Old ⊕ New)
        (early.certificate.lower.indexEquation (cast (acceptedIndexType (i := i) (d := d) (header := before) (raw := raw) (source := first)
          (sortEq := sortEq) (solver := solver) oldRead early).symm name)) := by
  obtain ⟨oldArgs, oldLaws, _, eachOld, oldEq⟩ := raw.lower_exact before sortEq solver oldRead
  obtain ⟨joinedArgs, joinedLaws, _, eachJoined, joinedEq⟩ :=
    (Body.append old new raw added).lower_exact (Joined) sortEq solver newRead
  subst first
  subst next
  let oldLaw := oldLaws ⟨i, d, name⟩
  let newLaw := joinedLaws ⟨i, d, Sum.inl name⟩
  have same : newLaw = namedEquation before after oldLaw :=
    Option.some.inj ((eachJoined ⟨i, d, Sum.inl name⟩).symm.trans
      (equation_lower_replay before after sortEq (raw.index name) oldLaw (eachOld ⟨i, d, name⟩)))
  let oldChecked : oldLaw.Checked := early.named.indices ⟨i, d, name⟩
  let newChecked : newLaw.Checked := later.named.indices ⟨i, d, Sum.inl name⟩
  let renamed : (namedEquation before after oldLaw).Checked := same ▸ newChecked
  have widened := scoped_equation_exact before after sortEq solver complete oldChecked renamed
  change checkedIndexEquation newChecked =
    OperationReindex.equation (Joined).signature (Sum.inl : Old → Old ⊕ New) (checkedIndexEquation oldChecked)
  exact (checkedIndex_retag same newChecked).symm.trans
    ((congrArg checkedIndexEquation widened).trans (checkedEquation_eq_operationReindex before after oldChecked))

private def checkedCellData {sig : Signature J} {Variable Head : Type m} {heads : Names Head sig.Operation}
    {d} {written : DeclarativeRaw.Named.Cell Variable heads d} (checked : written.Checked)
    (size : (sig.head checked.op.val).cube = d + 1) :
    Σ op, IdentityConstructor sig op d :=
  ⟨checked.op.val, ⟨size, fun side => (checked.ends side).code⟩⟩

private theorem checkedCellData_retag {sig : Signature J} {Variable Head : Type m} {heads : Names Head sig.Operation}
    {d} {first next : DeclarativeRaw.Named.Cell Variable heads d} (same : first = next)
    (checked : first.Checked) (size : (sig.head checked.op.val).cube = d + 1)
    (newSize : (sig.head (same ▸ checked : next.Checked).op.val).cube = d + 1) :
    checkedCellData (same ▸ checked : next.Checked) newSize = checkedCellData checked size := by
  cases same
  rfl

private theorem widenedCheckedCell_exact {d} {written : DeclarativeRaw.Named.Cell VarLabel before.names d}
    (checked : written.Checked) (size : (before.signature.head checked.op.val).cube = d + 1) :
    checkedCellData (checkedCell before after checked) size =
      OperationReindex.cellData (Joined).signature (Sum.inl : Old → Old ⊕ New) (checkedCellData checked size) := by
  apply congrArg (Sigma.mk _)
  apply congrArg (fun ends => (⟨size, ends⟩ :
    IdentityConstructor (Joined).signature (Table.oldTyped old new sorts before after checked.op.val) d))
  funext side
  exact typedCode_eq_operationReindex before after (checked.ends side).code

include complete in
set_option maxHeartbeats 3000000 in
/-- The prescribed left cell keeps its actual operation and the
literal typed endpoint pair on that same operation. -/
theorem cellDataLeft
    (oldRead : raw.lower before sortEq solver = some first)
    (newRead : (Body.append old new raw added).lower (Joined) sortEq solver = some next)
    (name : raw.Identity) :
    let oldName : early.certificate.lower.Identity := cast (acceptedCellType (header := before) (raw := raw) (source := first)
          (sortEq := sortEq) (solver := solver) oldRead early).symm name
    let newName : later.certificate.lower.Identity := cast (acceptedCellType (header := Joined) (raw := Body.append old new raw added) (source := next)
          (sortEq := sortEq) (solver := solver) newRead later).symm
      (Sum.inl name : (Body.append old new raw added).Identity)
    (⟨later.certificate.lower.dimension newName, later.certificate.lower.cell newName,
      later.certificate.lower.identity newName⟩ : Σ d, Σ op, IdentityConstructor (Joined).signature op d) =
      ⟨early.certificate.lower.dimension oldName, OperationReindex.cellData (Joined).signature (Sum.inl : Old → Old ⊕ New)
        ⟨early.certificate.lower.cell oldName, early.certificate.lower.identity oldName⟩⟩ := by
  obtain ⟨oldArgs, oldLaws, _, _, oldEq⟩ := raw.lower_exact before sortEq solver oldRead
  obtain ⟨joinedArgs, joinedLaws, _, _, joinedEq⟩ :=
    (Body.append old new raw added).lower_exact (Joined) sortEq solver newRead
  subst first
  subst next
  let oldChecked : ((raw.identity name).lower before).Checked := early.named.cells name
  let newChecked : (((raw.identity name).embed old new).lower (Joined)).Checked := later.named.cells (.inl name)
  let size := early.guards.2.2.1 name
  let newSize := later.guards.2.2.1 (.inl name)
  have same := cell_lower_commutes before after (raw.identity name)
  let renamed : (namedCell before after ((raw.identity name).lower before)).Checked :=
    same ▸ newChecked
  have widened := scoped_cell_exact before after sortEq solver complete oldChecked renamed
  change (⟨(raw.identity name).dimension, checkedCellData newChecked newSize⟩ :
    Σ d, Σ op, IdentityConstructor (Joined).signature op d) =
      ⟨(raw.identity name).dimension,
        OperationReindex.cellData (Joined).signature (Sum.inl : Old → Old ⊕ New) (checkedCellData oldChecked size)⟩
  apply congrArg (Sigma.mk (raw.identity name).dimension)
  let namedSize : ((Joined).signature.head renamed.op.val).cube = (raw.identity name).dimension + 1 :=
    (congrArg (fun read => ((Joined).signature.head read.op.val).cube) widened).symm ▸ size
  have oldShape : checkedCellData renamed namedSize = checkedCellData newChecked newSize :=
    checkedCellData_retag same newChecked newSize namedSize
  have compare {d : Nat} {law : DeclarativeRaw.Named.Cell VarLabel (Joined).names d}
      {a b : law.Checked} (equal : a = b) (da : ((Joined).signature.head a.op.val).cube = d + 1)
      (db : ((Joined).signature.head b.op.val).cube = d + 1) :
      checkedCellData a da = checkedCellData b db := by
    cases equal
    rfl
  exact oldShape.symm.trans ((compare widened namedSize size).trans
    (widenedCheckedCell_exact before after oldChecked size))

end ExactLeftAppend

end ProfileCompiler.Independent.AppendConstruction

namespace ProfileCompiler.Independent.AppendConstruction.FiniteAppendTower

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj}
  {sortEq : DecidableEq J.Obj} {solver : Assembly.{m}}

set_option hygiene false in
local notation "Block" => Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq solver

theorem Stage.indexType (stage : Block) {i d} : stage.written.IndexLaw i d = stage.body.IndexLaw i d :=
  acceptedIndexType stage.compiled.bodyRead stage.compiled.result

theorem Stage.cellType (stage : Block) : stage.written.Identity = stage.body.Identity :=
  acceptedCellType stage.compiled.bodyRead stage.compiled.result

namespace Step

variable {earlier : Block} (step : Step earlier)

def originalIndex {i d} (name : earlier.written.IndexLaw i d) : step.next.written.IndexLaw i d :=
  cast step.next.indexType.symm (Sum.inl (cast earlier.indexType name))

def appendedIndex {i d} (name : step.addition.IndexLaw i d) : step.next.written.IndexLaw i d :=
  cast step.next.indexType.symm (Sum.inr name)

def originalCell (name : earlier.written.Identity) : step.next.written.Identity :=
  cast step.next.cellType.symm (Sum.inl (cast earlier.cellType name))

def appendedCell (name : step.addition.Identity) : step.next.written.Identity :=
  cast step.next.cellType.symm (Sum.inr name)

private theorem cast_cancel {A B : Type m} (same : A = B) (value : A) : cast same.symm (cast same value) = value := by
  cases same
  rfl

theorem index_partition {i d} (name : step.next.written.IndexLaw i d) :
    (∃ old, step.originalIndex old = name) ∨ (∃ new, step.appendedIndex new = name) := by
  cases observed : cast (step.next.indexType (i := i) (d := d)) name with
  | inl old =>
    refine .inl ⟨cast (earlier.indexType (i := i) (d := d)).symm old, ?_⟩
    unfold originalIndex
    rw [cast_cancel (earlier.indexType (i := i) (d := d)).symm, ← observed, cast_cancel]
  | inr new =>
    refine .inr ⟨new, ?_⟩
    unfold appendedIndex
    rw [← observed, cast_cancel]

theorem cell_partition (name : step.next.written.Identity) :
    (∃ old, step.originalCell old = name) ∨ (∃ new, step.appendedCell new = name) := by
  cases observed : cast step.next.cellType name with
  | inl old =>
    refine .inl ⟨cast earlier.cellType.symm old, ?_⟩
    unfold originalCell
    rw [cast_cancel earlier.cellType.symm, ← observed, cast_cancel]
  | inr new =>
    refine .inr ⟨new, ?_⟩
    unfold appendedCell
    rw [← observed, cast_cancel]

theorem original_index_exact {i d} (name : earlier.written.IndexLaw i d) :
    step.next.written.indexEquation (step.originalIndex name) =
      OperationReindex.equation step.next.signature (Sum.inl : earlier.Root → earlier.Root ⊕ step.Root)
        (earlier.written.indexEquation name) := by
  have literal := ProfileCompiler.Independent.AppendConstruction.ExactLeftAppend.indexEquationLeft earlier.compiled.headers step.headers step.complete
    earlier.compiled.result (AcceptedModel.compiled step.accepted).result
    earlier.compiled.bodyRead step.accepted.scope.lowered (cast earlier.indexType name)
  exact literal.trans (congrArg (fun index => OperationReindex.equation step.next.signature
    (Sum.inl : earlier.Root → earlier.Root ⊕ step.Root) (earlier.written.indexEquation index))
    (cast_cancel earlier.indexType name))

theorem original_cell_exact (name : earlier.written.Identity) :
    (⟨step.next.written.dimension (step.originalCell name), step.next.written.cell (step.originalCell name),
      step.next.written.identity (step.originalCell name)⟩ : Σ d, Σ op, IdentityConstructor step.next.signature op d) =
      ⟨earlier.written.dimension name, OperationReindex.cellData step.next.signature
        (Sum.inl : earlier.Root → earlier.Root ⊕ step.Root) ⟨earlier.written.cell name, earlier.written.identity name⟩⟩ := by
  have literal := ProfileCompiler.Independent.AppendConstruction.ExactLeftAppend.cellDataLeft earlier.compiled.headers step.headers step.complete
    earlier.compiled.result (AcceptedModel.compiled step.accepted).result
    earlier.compiled.bodyRead step.accepted.scope.lowered (cast earlier.cellType name)
  exact literal.trans (congrArg (fun index =>
    (⟨earlier.written.dimension index, OperationReindex.cellData step.next.signature
      (Sum.inl : earlier.Root → earlier.Root ⊕ step.Root) ⟨earlier.written.cell index, earlier.written.identity index⟩⟩ :
      Σ d, Σ op, IdentityConstructor step.next.signature op d))
    (cast_cancel earlier.cellType name))

end Step
end ProfileCompiler.Independent.AppendConstruction.FiniteAppendTower

namespace OrderedAcceptedAppend

open OrderedUnion
open FiniteAppendTower (Stage Step)

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {solver : Assembly.{m}}

set_option hygiene false in
local notation "Block" => Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq solver

variable {earlier : Block} (step : Step earlier)

set_option hygiene false in
local notation "Top" => signatureAt step Index.appended

set_option hygiene false in
local notation "TopView" => OperationReindex.indexed Top (jointRoot step)

private theorem same_index_observation {sig : Signature J} {first next : Presentation sig} (same : first = next)
    {i d} (name : first.IndexLaw i d) :
    next.indexEquation (cast (congrArg (fun p : Presentation sig => p.IndexLaw i d) same) name) =
      first.indexEquation name := by
  cases same
  rfl

private theorem cast_index_observation {old next : Signature J} (same : old = next)
    (presentation : Presentation old) {i d} (name : presentation.IndexLaw i d)
    (names : presentation.IndexLaw i d = (cast (congrArg Presentation same) presentation).IndexLaw i d) :
    (cast (congrArg Presentation same) presentation).indexEquation (cast names name) =
      cast (congrArg (fun sig => Signature.Equation sig i d) same) (presentation.indexEquation name) := by
  cases same
  rfl

private theorem joinedView_index_cast {i d} (name : step.next.written.IndexLaw i d) :
    (joinedView step).indexEquation name =
      cast (congrArg (fun sig => Signature.Equation sig i d) (joint_signature step).symm)
        (step.next.written.indexEquation name) := by
  have exactName := same_index_observation (joinedView_eq_cast step) name
  exact exactName.symm.trans (cast_index_observation (joint_signature step).symm step.next.written name _)

private abbrev CellData (sig : Signature J) := Σ dim : Nat, Σ op, IdentityConstructor sig op dim

private def presentationCell {sig : Signature J} (p : Presentation sig) (name : p.Identity) : CellData sig :=
  ⟨p.dimension name, p.cell name, p.identity name⟩

private theorem same_cell_observation {sig : Signature J} {first next : Presentation sig} (same : first = next)
    (name : first.Identity) :
    presentationCell next (cast (congrArg (fun p : Presentation sig => p.Identity) same) name) =
      presentationCell first name := by
  cases same
  rfl

private theorem cast_cell_observation {old next : Signature J} (same : old = next) (p : Presentation old)
    (name : p.Identity) (names : p.Identity = (cast (congrArg Presentation same) p).Identity) :
    presentationCell (cast (congrArg Presentation same) p) (cast names name) =
      cast (congrArg CellData same) (presentationCell p name) := by
  cases same
  rfl

private theorem joinedView_cell_cast (name : step.next.written.Identity) :
    presentationCell (joinedView step) name =
      cast (congrArg CellData (joint_signature step).symm) (presentationCell step.next.written name) := by
  have exactName := same_cell_observation (joinedView_eq_cast step) name
  exact exactName.symm.trans (cast_cell_observation (joint_signature step).symm step.next.written name _)

private theorem signature_declarations :
    step.next.signature.declare = (TopView).declare :=
  funext fun root => by cases root <;> rfl

private theorem cast_equation_reindex {L M : Type m} {before after : L → Declaration J}
    (same : before = after) (lookup : M → L) {i d}
    (observed : Signature.Equation (OperationReindex.indexed (Signature.mk L before) lookup) i d) :
    cast (congrArg (fun declare => Signature.Equation (Signature.mk L declare) i d) same)
        (OperationReindex.equation (Signature.mk L before) lookup observed) =
      OperationReindex.equation (Signature.mk L after) lookup
        (cast (congrArg (fun declare =>
          Signature.Equation (OperationReindex.indexed (Signature.mk L declare) lookup) i d) same) observed) := by
  cases same
  rfl

private def reindexCell (sig : Signature J) {Label : Type m} (lookup : Label → sig.Constructor) :
    CellData (OperationReindex.indexed sig lookup) → CellData sig :=
  fun data => ⟨data.1, OperationReindex.cellData sig lookup data.2⟩

private theorem cast_cell_reindex {L M : Type m} {before after : L → Declaration J}
    (same : before = after) (lookup : M → L)
    (observed : CellData (OperationReindex.indexed (Signature.mk L before) lookup)) :
    cast (congrArg (fun declare => CellData (Signature.mk L declare)) same)
        (reindexCell (Signature.mk L before) lookup observed) =
      reindexCell (Signature.mk L after) lookup
        (cast (congrArg (fun declare => CellData (OperationReindex.indexed (Signature.mk L declare) lookup)) same)
          observed) := by
  cases same
  rfl

private theorem joinedView_left_index {i d} (name : earlier.written.IndexLaw i d) :
    (joinedView step).indexEquation (step.originalIndex name) =
      OperationReindex.equation TopView (Sum.inl : earlier.Root → earlier.Root ⊕ step.Root)
        (earlier.written.indexEquation name) := by
  rw [joinedView_index_cast, step.original_index_exact]
  exact cast_equation_reindex (signature_declarations step) (Sum.inl : earlier.Root → earlier.Root ⊕ step.Root)
    (earlier.written.indexEquation name)

private theorem joinedView_left_cell (name : earlier.written.Identity) :
    presentationCell (joinedView step) (step.originalCell name) =
      reindexCell TopView (Sum.inl : earlier.Root → earlier.Root ⊕ step.Root)
        (presentationCell earlier.written name) := by
  rw [joinedView_cell_cast]
  have inherited := step.original_cell_exact name
  change presentationCell step.next.written (step.originalCell name) =
    reindexCell step.next.signature (Sum.inl : earlier.Root → earlier.Root ⊕ step.Root)
      (presentationCell earlier.written name) at inherited
  rw [inherited]
  exact cast_cell_reindex (signature_declarations step) (Sum.inl : earlier.Root → earlier.Root ⊕ step.Root)
    (presentationCell earlier.written name)

private abbrev PackedEquation (sig : Signature J) := Σ sort : J.Obj, Σ dim : Nat, Signature.Equation sig sort dim

private def packed {sig : Signature J} {i d} (equation : Signature.Equation sig i d) : PackedEquation sig :=
  ⟨i, d, equation⟩

private theorem law_of_packed_observation {sig : Signature J} {presentation : Presentation sig}
    {firstSort nextSort : J.Obj} {firstDim nextDim : Nat}
    (law : presentation.Law firstSort firstDim) (wanted : Signature.Equation sig nextSort nextDim)
    (same : packed (presentation.equation law) = packed wanted) :
    ∃ exactLaw : presentation.Law nextSort nextDim, presentation.equation exactLaw = wanted := by
  obtain ⟨sortEq, fields⟩ := Sigma.mk.inj same
  cases sortEq
  obtain ⟨dimEq, result⟩ := Sigma.mk.inj (eq_of_heq fields)
  cases dimEq
  exact ⟨law, eq_of_heq result⟩

private def packedReindexedEndpoint (sig : Signature J) {Label : Type m}
    (lookup : Label → sig.Constructor) (data : CellData (OperationReindex.indexed sig lookup))
    (side : Bool) : PackedEquation sig :=
  packed (OperationReindex.equation sig lookup (data.2.2.equation side))

/-- Each actual accepted joined law, including either endpoint of an
inherited cell, has exactly its typed equation in the top prefix.
The proof uses its prescribed left or right raw address. -/
theorem joinedView_law_alignment {i d} (law : (joinedView step).Law i d) :
    ∃ ordered : ((written step).presentationAt Index.appended).Law i d,
      ((written step).presentationAt Index.appended).equation ordered =
        OperationReindex.equation Top (jointRoot step) ((joinedView step).equation law) := by
  cases law with
  | index name =>
    rcases step.index_partition name with ⟨old, rfl⟩ | ⟨new, rfl⟩
    · let oldLaw : earlier.written.Law i d := .index old
      exact ⟨cumulativeLaw step grows (originalLaw step oldLaw),
        (original_law_exact step oldLaw).trans (congrArg (OperationReindex.equation Top (jointRoot step))
          (joinedView_left_index step old).symm)⟩
    · let ordered : ((written step).introducedAt Index.appended).Law i d := .index new
      exact ⟨cumulativeLaw step (StageOrder.refl _) ordered, new_index_exact step new⟩
  | endpoint name side =>
    rcases step.cell_partition name with ⟨old, rfl⟩ | ⟨new, rfl⟩
    · let oldLaw := @Presentation.Law.endpoint J earlier.signature earlier.written old side
      let ordered := cumulativeLaw step grows (originalLaw step oldLaw)
      have left := congrArg packed (original_law_exact step oldLaw)
      have right := congrArg (fun data => packedReindexedEndpoint Top (jointRoot step) data side)
        (joinedView_left_cell step old)
      exact law_of_packed_observation ordered _ (left.trans right.symm)
    · let ordered := @Presentation.Law.endpoint J Top ((written step).introducedAt Index.appended) new side
      exact ⟨cumulativeLaw step (StageOrder.refl _) ordered, new_endpoint_exact step new side⟩

private def topLookup : (Top).Constructor → (catalogue step).signature.Constructor := fun root => root.val

private def topLookupInverse : OperationReindex.Inverse (catalogue step).signature (topLookup step) where
  label root := ⟨root, by cases root.1 <;> exact True.intro⟩
  left root := Subtype.ext rfl
  right root := rfl

variable {Y : Diagram.{m,m,m} J}

private theorem restrict_top_injective {first next : Catalogue.UnionRows.{m,m} (catalogue step) C Y}
    (same : Catalogue.restrict Index.appended first = Catalogue.restrict Index.appended next) : first = next := by
  change OperationReindex.records (catalogue step).signature (topLookup step) first =
    OperationReindex.records (catalogue step).signature (topLookup step) next at same
  have restored := congrArg (OperationReindex.restore (catalogue step).signature (topLookup step) (topLookupInverse step)) same
  exact (OperationReindex.restore_records _ _ _ first).symm.trans
    (restored.trans (OperationReindex.restore_records _ _ _ next))

private theorem records_top_injective {first next : Catalogue.AtRows.{m,m} (catalogue step) C Index.appended Y}
    (same : OperationReindex.records Top (jointRoot step) first = OperationReindex.records Top (jointRoot step) next) :
    first = next :=
  (OperationReindex.restore_records Top (jointRoot step) (jointInverse step) first).symm.trans
    ((congrArg (OperationReindex.restore Top (jointRoot step) (jointInverse step)) same).trans
      (OperationReindex.restore_records Top (jointRoot step) (jointInverse step) next))

private theorem castAlong_cancel {A : Type u} (family : A → Type v) {a b : A} (same : a = b) (value : family a) :
    cast (congrArg family same.symm) (cast (congrArg family same) value) = value := by
  cases same
  rfl

/-- Read every union row at the exact joined compiler address on the
same diagram. The top prefix contains every union address. -/
def unionToJoinedRows (rows : Catalogue.UnionRows.{m,m} (catalogue step) C Y) : step.next.Rows Y :=
  cast (congrArg (fun sig : Signature J => DemandInterpretation (sig.profile C) Y) (joint_signature step))
    (OperationReindex.records Top (jointRoot step) (Catalogue.restrict Index.appended rows))

theorem unionToJoinedRows_joinedRows (rows : step.next.Rows Y) :
    unionToJoinedRows step (joinedRows step rows) = rows := by
  unfold unionToJoinedRows
  rw [joinedRows_at_top_eq_cast]
  exact castAlong_cancel (fun sig : Signature J => DemandInterpretation (sig.profile C) Y)
    (joint_signature step).symm rows

theorem joinedRows_unionToJoinedRows (rows : Catalogue.UnionRows.{m,m} (catalogue step) C Y) :
    joinedRows step (unionToJoinedRows step rows) = rows := by
  apply restrict_top_injective step
  apply records_top_injective step
  rw [joinedRows_at_top_eq_cast]
  exact castAlong_cancel (fun sig : Signature J => DemandInterpretation (sig.profile C) Y) (joint_signature step) _

/-- The original prefix seeds the same interpreted rows as the actual
compiler's reduct, with literal equality of the whole row model. -/
theorem unionToJoinedRows_reduct (rows : Catalogue.UnionRows.{m,m} (catalogue step) C Y) :
    step.reduct (unionToJoinedRows step rows) =
      OperationReindex.records (signatureAt step Index.original) (originalRoot step) (Catalogue.restrict Index.original rows) := by
  have inherited := (joinedRows_at_original step (unionToJoinedRows step rows)).symm
  rw [joinedRows_unionToJoinedRows] at inherited
  exact inherited

private theorem full_of_signature_cast {old next : Signature J} (same : old = next)
    (presentation : Presentation old) (rows : DemandInterpretation (next.profile C) Y)
    (full : FullTarget rows ((cast (congrArg Presentation same) presentation).domains.templates C)) :
    FullTarget (cast (congrArg (fun sig => DemandInterpretation (sig.profile C) Y) same.symm) rows)
      (presentation.domains.templates C) := by
  cases same
  exact full

/-- The inverse preserves the complete dependent domain and row
requirements on the same carrier. -/
theorem unionToJoinedRows_full (rows : Catalogue.UnionRows.{m,m} (catalogue step) C Y)
    (full : FullTarget rows ((written step).unionDomains.templates C)) :
    FullTarget (unionToJoinedRows step rows) (step.next.written.domains.templates C) := by
  have atTop := (written step).full_at rows full Index.appended
  have exact := (appended_full_iff step (Catalogue.restrict Index.appended rows)).mpr atTop
  apply full_of_signature_cast (joint_signature step).symm step.next.written
  rw [← joinedView_eq_cast]
  exact exact

private theorem computes_of_signature_cast {old next : Signature J} (same : old = next)
    (presentation : Presentation old) (rows : DemandInterpretation (next.profile C) Y)
    (computes : (cast (congrArg Presentation same) presentation).RowsCompute rows) :
    presentation.RowsCompute
      (cast (congrArg (fun sig => DemandInterpretation (sig.profile C) Y) same.symm) rows) := by
  cases same
  exact computes

/-- With an exact match of each joined law in the top prefix, the
inverse also recovers the guard equations on that same carrier. -/
theorem unionToJoinedRows_of_lawAlignment (rows : Catalogue.UnionRows.{m,m} (catalogue step) C Y)
    (full : FullTarget rows ((written step).unionDomains.templates C))
    (computes : (written step).union.RowsCompute rows)
    (align : ∀ {i d} (law : (joinedView step).Law i d),
      ∃ ordered : ((written step).presentationAt Index.appended).Law i d,
        ((written step).presentationAt Index.appended).equation ordered =
          OperationReindex.equation Top (jointRoot step) ((joinedView step).equation law)) :
    step.next.Full (unionToJoinedRows step rows) := by
  refine ⟨unionToJoinedRows_full step rows full, ?_⟩
  apply computes_of_signature_cast (joint_signature step).symm step.next.written
  rw [← joinedView_eq_cast]
  intro i d law
  obtain ⟨ordered, exact⟩ := align law
  have atTop := ((written step).rows_compute_iff rows).mp computes Index.appended ordered
  apply (OperationReindex.equation_iff Top (jointRoot step) (Catalogue.restrict Index.appended rows)
    ((joinedView step).equation law)).mpr
  exact exact ▸ atTop

/-- An ordered union model reflects to a full model of the actual
accepted append, with every joined law using its exact top-prefix
observation. No law alignment is supplied by the caller. -/
theorem union_model_to_joined (rows : Catalogue.UnionRows.{m,m} (catalogue step) C Y)
    (full : FullTarget rows ((written step).unionDomains.templates C))
    (computes : (written step).union.RowsCompute rows) :
    step.next.Full (unionToJoinedRows step rows) :=
  unionToJoinedRows_of_lawAlignment step rows full computes (fun law => joinedView_law_alignment step law)

theorem union_model_iff_joined (rows : Catalogue.UnionRows.{m,m} (catalogue step) C Y) :
    (FullTarget rows ((written step).unionDomains.templates C) ∧ (written step).union.RowsCompute rows) ↔
      step.next.Full (unionToJoinedRows step rows) := by
  constructor
  · rintro ⟨full, computes⟩
    exact union_model_to_joined step rows full computes
  · intro full
    simpa only [joinedRows_unionToJoinedRows] using
      joined_model_to_union step (unionToJoinedRows step rows) full

/-- A literal chosen seed is respected exactly when the reflected
model's original reduct is the supplied row model. -/
theorem union_seed_iff_joined_reduct (rows : Catalogue.UnionRows.{m,m} (catalogue step) C Y)
    (assigned : earlier.Rows Y) :
    Catalogue.restrict Index.original rows = seed step assigned ↔
      step.reduct (unionToJoinedRows step rows) = assigned := by
  let old := signatureAt step Index.original
  rw [unionToJoinedRows_reduct, ← seed_exact step assigned]
  constructor
  · exact congrArg (OperationReindex.records old (originalRoot step))
  · intro same
    let restore := OperationReindex.restore (C := C) (X := Y) old (originalRoot step) (originalInverse step)
    exact (OperationReindex.restore_records old (originalRoot step) (originalInverse step)
      (Catalogue.restrict Index.original rows)).symm.trans
      ((congrArg restore same).trans
        (OperationReindex.restore_records old (originalRoot step) (originalInverse step) (seed step assigned)))

end OrderedAcceptedAppend

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors
