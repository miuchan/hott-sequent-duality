import CubicalSignatureIndependentRawMergeAlignment

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent

open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)
open Signature

universe m

namespace RawInclusion

variable {SortLabel VarLabel Token A B AL BL : Type m}
  {first next : Table SortLabel VarLabel Token A AL} {target : Table SortLabel VarLabel Token B BL}

def retagSource (same : first = next) (inclusion : RawInclusion first target) :
    RawInclusion next target := same ▸ inclusion

theorem extensional {one two : RawInclusion first target}
    (name : one.name = two.name) (operation : one.apply = two.apply) : one = two := by
  cases one
  cases two
  cases name
  cases operation
  rfl

theorem retag_name (same : first = next) (inclusion : RawInclusion first target) :
    (retagSource same inclusion).name = inclusion.name := by
  cases same
  rfl

theorem retag_apply (same : first = next) (inclusion : RawInclusion first target)
    (op : first.RawOperation) :
    (retagSource same inclusion).apply (cast (congrArg Table.RawOperation same) op) = inclusion.apply op := by
  cases same
  rfl

theorem rawOperation_cast_root (same : first = next) (op : first.RawOperation) :
    (cast (congrArg Table.RawOperation same) op).1 = op.1 := by
  cases same
  rfl

theorem rawOperation_cast_choice (same : first = next) (op : first.RawOperation) :
    HEq (cast (congrArg Table.RawOperation same) op).2 op.2 := by
  cases same
  rfl

private theorem cast_inverse {V W : Sort _} (same : V = W) (value : W) :
    cast same (cast same.symm value) = value := by
  cases same
  rfl

theorem retag_extensional (same : first = next) {one : RawInclusion first target} {two : RawInclusion next target}
    (named : one.name = two.name)
    (operation : ∀ op, one.apply op = two.apply (cast (congrArg Table.RawOperation same) op)) :
    retagSource same one = two := by
  apply extensional ((retag_name same one).trans named)
  funext op
  let original := cast (congrArg Table.RawOperation same.symm) op
  have cancels : cast (congrArg Table.RawOperation same) original = op :=
    cast_inverse (congrArg Table.RawOperation same) op
  calc
    (retagSource same one).apply op =
        (retagSource same one).apply (cast (congrArg Table.RawOperation same) original) :=
      congrArg (retagSource same one).apply cancels.symm
    _ = one.apply original := retag_apply same one original
    _ = two.apply (cast (congrArg Table.RawOperation same) original) := operation original
    _ = two.apply op := congrArg two.apply cancels

variable {J : SortCategory.{m,m}}

theorem retag_term (same : first = next) (inclusion : RawInclusion first target) (body : Term (J := J) first) :
    (retagSource same inclusion).term (cast (congrArg (Term (J := J)) same) body) = inclusion.term body := by
  cases same
  rfl

theorem retag_domains {layout : Layout.{m}} (same : first = next) (inclusion : RawInclusion first target)
    (body : Domains (J := J) first layout) :
    (retagSource same inclusion).domains (cast (congrArg (fun table => Domains (J := J) table layout) same) body) =
      inclusion.domains body := by
  cases same
  rfl

theorem retag_equation {i d} (same : first = next) (inclusion : RawInclusion first target)
    (body : Equation (J := J) first i d) :
    (retagSource same inclusion).equation (cast (congrArg (fun table => Equation (J := J) table i d) same) body) =
      inclusion.equation body := by
  cases same
  rfl

theorem retag_cell (same : first = next) (inclusion : RawInclusion first target) (body : Cell (J := J) first) :
    (retagSource same inclusion).cell (cast (congrArg (Cell (J := J)) same) body) = inclusion.cell body := by
  cases same
  rfl

end RawInclusion

namespace HeaderInclusion

variable {J : SortCategory.{m,m}}
  {SortLabel VarLabel Token Old New OldLabel NewLabel : Type m}
  {tableBefore : Table SortLabel VarLabel Token Old OldLabel} {target : Table SortLabel VarLabel Token New NewLabel}
  {sorts : Names SortLabel J.Obj}
  (before : Table.Checked sorts tableBefore) (after : Table.Checked sorts target)
  (root : Old → New) (label : OldLabel → NewLabel)

/-- The raw inclusion and the checked header retain the same declarations
    after identifying the original table with its restriction. -/
structure Agreement (names : Names OldLabel Old)
    (lookup : ∀ name, target.names.lookup (label name) = (names.lookup name).map root)
    (inclusion : RawInclusion tableBefore target) where
  tableEq : tableBefore = HeaderInclusion.table (target := target) names root
  headerEq : cast (congrArg (Table.Checked sorts) tableEq) before = checked after names root
  rawEq : inclusion.retagSource tableEq = rawInclusion (target := target) names root label lookup

variable {before after root label} {names : Names OldLabel Old}
  {lookup : ∀ name, target.names.lookup (label name) = (names.lookup name).map root}
  {inclusion : RawInclusion tableBefore target}
  (agreement : Agreement before after root label names lookup inclusion)

include agreement in
theorem Agreement.signature_eq : before.signature = OperationReindex.indexed after.signature root := by
  rcases agreement with ⟨same, read, _⟩
  subst tableBefore
  dsimp only [cast_eq] at read
  subst before
  rfl

theorem Agreement.raw_operation (op : before.signature.Operation) :
    after.rawOperation (OperationReindex.operation after.signature root
      (cast (congrArg Signature.Operation agreement.signature_eq) op)) = inclusion.apply (before.rawOperation op) := by
  rcases agreement with ⟨same, read, included⟩
  subst tableBefore
  dsimp only [cast_eq, RawInclusion.retagSource] at read included
  subst before inclusion
  rfl

/-- Successful actual scope checks on an original telescope and its
    readdressed copy agree at the entire dependent context. -/
theorem Agreement.context_eq (sortEq : DecidableEq J.Obj) (solver : Assembly.{m}) (complete : solver.Complete)
    {layout : Layout.{m}} {arity : Arity J} (fit : Layout.Fits J layout arity)
    (body : Domains (J := J) tableBefore layout)
    {first : DeclarativeRaw.Named.Telescope VarLabel before.names arity}
    {next : DeclarativeRaw.Named.Telescope VarLabel after.names arity}
    (firstLower : Domains.lower before sortEq solver fit body = some first)
    (nextLower : Domains.lower after sortEq solver fit (inclusion.domains body) = some next)
    (old : DeclarativeRaw.Named.Telescope.Checked first)
    (new : DeclarativeRaw.Named.Telescope.Checked next) :
    new.context =
      OperationReindex.context after.signature root
        (cast (congrArg (fun signature => Signature.Context signature arity) agreement.signature_eq) old.context) := by
  rcases agreement with ⟨same, read, included⟩
  subst tableBefore
  dsimp only [cast_eq, RawInclusion.retagSource] at read included
  subst before inclusion
  exact checked_raw_context after names root label lookup sortEq solver complete fit body firstLower nextLower old new

/-- Read the complete equation from the checked subject and exact scoped code. -/
def indexObservation {i d} {sig : Signature J} {Head : Type m} {heads : Names Head sig.Operation}
    {raw : DeclarativeRaw.Named.Equation VarLabel heads i d} (checked : raw.Checked) : Signature.Equation sig i d :=
  ⟨checked.op.val, raw.face checked.op, raw.arrow checked.op, checked.body.code⟩

theorem Agreement.index_eq (sortEq : DecidableEq J.Obj) (solver : Assembly.{m}) (complete : solver.Complete)
    {i d} (raw : Equation (J := J) tableBefore i d)
    {first : DeclarativeRaw.Named.Equation VarLabel before.names i d}
    {next : DeclarativeRaw.Named.Equation VarLabel after.names i d}
    (firstLower : raw.lower before sortEq = some first)
    (nextLower : (inclusion.equation raw).lower after sortEq = some next)
    (old : first.Checked) (new : next.Checked) :
    indexObservation new = OperationReindex.equation after.signature root
      (cast (congrArg (fun signature => Signature.Equation signature i d) agreement.signature_eq) (indexObservation old)) := by
  rcases agreement with ⟨same, read, included⟩
  subst tableBefore
  dsimp only [cast_eq, RawInclusion.retagSource] at read included
  subst before inclusion
  obtain ⟨observed, picked⟩ := PointwiseCompiler.EquationReading.reflect (checked after names root) sortEq firstLower
  subst first
  have exactPrint := PointwiseCompiler.EquationReading.lower after sortEq
    (replayObservation after names root label lookup observed)
  have found := Option.some.inj (nextLower.symm.trans exactPrint)
  subst next
  exact checked_index_observation after names root label lookup sortEq solver complete observed old new

/-- Read the checked subject and both ends of one actual cell. -/
def cellObservation {d} {sig : Signature J} {Head : Type m} {heads : Names Head sig.Operation}
    {raw : DeclarativeRaw.Named.Cell VarLabel heads d} (checked : raw.Checked)
    (dimension : (sig.head checked.op.val).cube = d + 1) : Σ op, IdentityConstructor sig op d :=
  ⟨checked.op.val, ⟨dimension, fun side => (checked.ends side).code⟩⟩

theorem Agreement.cell_eq (sortEq : DecidableEq J.Obj) (solver : Assembly.{m}) (complete : solver.Complete)
    (raw : Cell (J := J) tableBefore)
    (old : (raw.lower before).Checked) (new : ((inclusion.cell raw).lower after).Checked)
    (oldDimension : (before.signature.head old.op.val).cube = raw.dimension + 1)
    (newDimension : (after.signature.head new.op.val).cube = raw.dimension + 1) :
    cellObservation new newDimension =
      OperationReindex.cellData after.signature root
        (cast (congrArg (fun signature => Σ op, IdentityConstructor signature op raw.dimension) agreement.signature_eq)
          (cellObservation old oldDimension)) := by
  rcases agreement with ⟨same, read, included⟩
  subst tableBefore
  dsimp only [cast_eq, RawInclusion.retagSource] at read included
  subst before inclusion
  exact checked_cell_observations after names root label lookup sortEq solver complete raw old new oldDimension newDimension

abbrev CellBundle (signature : Signature J) :=
  Σ dimension : Nat, Σ op, IdentityConstructor signature op dimension

def reindexCellBundle (signature : Signature J) {Labels : Type m} (root : Labels → signature.Constructor)
    (data : CellBundle (OperationReindex.indexed signature root)) : CellBundle signature :=
  ⟨data.1, OperationReindex.cellData signature root data.2⟩

theorem cast_cell_bundle {first next : Signature J} (same : first = next) {dim}
    (data : Σ op, IdentityConstructor first op dim) :
    cast (congrArg CellBundle same) ⟨dim, data⟩ =
      ⟨dim, cast (congrArg (fun signature => Σ op, IdentityConstructor signature op dim) same) data⟩ := by
  cases same
  rfl

theorem Agreement.cell_bundle_eq (sortEq : DecidableEq J.Obj) (solver : Assembly.{m}) (complete : solver.Complete)
    {raw : Cell (J := J) tableBefore} {expanded : Cell (J := J) target}
    (same : expanded = inclusion.cell raw)
    (old : (raw.lower before).Checked) (new : (expanded.lower after).Checked)
    (oldDimension : (before.signature.head old.op.val).cube = raw.dimension + 1)
    (newDimension : (after.signature.head new.op.val).cube = expanded.dimension + 1) :
    (⟨expanded.dimension, cellObservation new newDimension⟩ : CellBundle after.signature) =
      reindexCellBundle after.signature root
        (cast (congrArg CellBundle agreement.signature_eq) ⟨raw.dimension, cellObservation old oldDimension⟩) := by
  subst expanded
  rw [cast_cell_bundle agreement.signature_eq]
  exact congrArg (Sigma.mk raw.dimension) (agreement.cell_eq sortEq solver complete raw old new oldDimension newDimension)

/-- The operation selected in the syntactic header keeps its root. -/
theorem rawOperation_root {V VL : Type m} {current : Table SortLabel VarLabel Token V VL}
    (header : Table.Checked sorts current) (op : header.signature.Operation) :
    (header.rawOperation op).1 = op.1 := rfl

theorem castOperation_root {V : Type m} {first next : V → Declaration J} (same : first = next)
    (op : (Signature.mk V first).Operation) :
    (cast (congrArg Signature.Operation
      (congrArg (Signature.mk V) same)) op).1 = op.1 := by
  cases same
  rfl

theorem castOperation_root_of_signature {V : Type m} {first next : V → Declaration J}
    (same : Signature.mk V first = Signature.mk V next) (op : (Signature.mk V first).Operation) :
    (cast (congrArg Signature.Operation same) op).1 = op.1 :=
  castOperation_root (eq_of_heq (Signature.mk.inj same).2) op

theorem Agreement.compiled_domain_eq
    {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
    (sortEq : DecidableEq J.Obj) (solver : Assembly.{m}) (complete : solver.Complete)
    {oldBody : Body (J := J) tableBefore} {newBody : Body (J := J) target}
    {oldSource : DeclarativeRaw.Named.Source VarLabel before.names} {newSource : DeclarativeRaw.Named.Source VarLabel after.names}
    {oldPolicy : DeclarativeRaw.Named.Source.GuardPolicy (sig := before.signature) C}
    {newPolicy : DeclarativeRaw.Named.Source.GuardPolicy (sig := after.signature) C}
    (oldRead : oldBody.lower before sortEq solver = some oldSource)
    (newRead : newBody.lower after sortEq solver = some newSource)
    (oldAccepted : oldSource.Accepted oldPolicy) (newAccepted : newSource.Accepted newPolicy)
    (op : (OperationReindex.indexed after.signature root).Operation)
    (rawEq : HEq (newBody.arguments (after.rawOperation (OperationReindex.operation after.signature root op)))
      (inclusion.domains (oldBody.arguments
        (before.rawOperation (cast (congrArg Signature.Operation agreement.signature_eq.symm) op))))) :
    newAccepted.certificate.lower.domains.context (OperationReindex.operation after.signature root op) =
      OperationReindex.context after.signature root
        ((cast (congrArg Presentation agreement.signature_eq) oldAccepted.certificate.lower).domains.context op) := by
  rcases agreement with ⟨same, read, included⟩
  subst tableBefore
  dsimp only [cast_eq, RawInclusion.retagSource] at read included
  subst before inclusion
  let initial := checked after names root
  let current := OperationReindex.operation after.signature root op
  let parsed := oldBody.arguments (initial.rawOperation op)
  let widened := (rawInclusion (target := target) names root label lookup).domains parsed
  have precise : newBody.arguments (after.rawOperation current) = widened := eq_of_heq rawEq
  obtain ⟨oldArguments, _, oldEach, _, oldExact⟩ := oldBody.lower_exact initial sortEq solver oldRead
  obtain ⟨newArguments, _, newEach, _, newExact⟩ := newBody.lower_exact after sortEq solver newRead
  subst oldSource newSource
  have newest := newEach current
  rw [precise] at newest
  have fit :
      after.inputFit current = initial.inputFit op := Subsingleton.elim _ _
  have replayed :
      Domains.lower after sortEq solver (initial.inputFit op) widened = some (newArguments current) := by
    rw [← fit]
    exact newest
  exact checked_raw_context after names root label lookup sortEq solver complete
    (initial.inputFit op) parsed (oldEach op) replayed (oldAccepted.named.arguments op) (newAccepted.named.arguments current)

theorem Agreement.raw_operation_of_view (op : (OperationReindex.indexed after.signature root).Operation) :
    after.rawOperation (OperationReindex.operation after.signature root op) =
      inclusion.apply (before.rawOperation (cast (congrArg Signature.Operation agreement.signature_eq.symm) op)) := by
  have exact := agreement.raw_operation (cast (congrArg Signature.Operation agreement.signature_eq.symm) op)
  have cancels := RawInclusion.cast_inverse (congrArg Signature.Operation agreement.signature_eq) op
  rw [cancels] at exact
  exact exact

theorem body_arguments_heq {V VL : Type m} {current : Table SortLabel VarLabel Token V VL}
    (body : Body (J := J) current) {a b : current.RawOperation} (same : a = b) :
    HEq (body.arguments a) (body.arguments b) := by
  cases same
  rfl

end HeaderInclusion

namespace AppendConstruction.BinaryRawMerge

open FiniteAppendTower (Stage Step)

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}

set_option hygiene false in
local notation "StageType" => Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq Assembly.classical

variable {earlier : StageType} (left right : Step earlier)

set_option hygiene false in
local notation "LeftNames" => (Table.append earlier.table left.table).names
set_option hygiene false in
local notation "RightNames" => (Table.append earlier.table right.table).names
set_option hygiene false in
local notation "JointTable" => Table.append earlier.table (Table.append left.table right.table)
set_option hygiene false in
local notation "LeftRestriction" => HeaderInclusion.rawInclusion (target := JointTable) LeftNames
  (leftRootMap left right) (leftLabel left right) (left_name_lookup left right)
set_option hygiene false in
local notation "RightRestriction" => HeaderInclusion.rawInclusion (target := JointTable) RightNames
  (rightRootMap left right) (rightLabel left right) (right_name_lookup left right)

theorem left_raw_restriction :
    RawInclusion.retagSource (left_table_restriction left right) (leftInclusion left right) = LeftRestriction := by
  apply RawInclusion.retag_extensional
  · funext name
    rcases name with ⟨root | root, tokens⟩ <;> rfl
  · intro op
    let same := left_table_restriction left right
    have roots := RawInclusion.rawOperation_cast_root same op
    have choices := RawInclusion.rawOperation_cast_choice same op
    apply Sigma.ext
    · rcases op with ⟨root | root, choice⟩
      all_goals exact congrArg (leftRootMap left right) roots.symm
    · rcases op with ⟨root | root, choice⟩
      all_goals exact choices.symm

theorem right_raw_restriction :
    RawInclusion.retagSource (right_table_restriction left right) (rightInclusion left right) = RightRestriction := by
  apply RawInclusion.retag_extensional
  · funext name
    rcases name with ⟨root | root, tokens⟩ <;> rfl
  · intro op
    let same := right_table_restriction left right
    have roots := RawInclusion.rawOperation_cast_root same op
    have choices := RawInclusion.rawOperation_cast_choice same op
    apply Sigma.ext
    · rcases op with ⟨root | root, choice⟩
      all_goals exact congrArg (rightRootMap left right) roots.symm
    · rcases op with ⟨root | root, choice⟩
      all_goals exact choices.symm

set_option hygiene false in
local notation "Fresh" => PointwiseCompiler.headers (jointHeaderReads left right)
set_option hygiene false in
local notation "OfferedHeader" => Table.appendChecked earlier.table (Table.append left.table right.table) sorts
  earlier.compiled.headers Fresh

variable
  {policy : DeclarativeRaw.Named.Source.GuardPolicy (sig := (OfferedHeader).signature) C}
  {overlaps : SharedPolicy.SharedSupport earlier.compiled.headers Fresh Assembly.classical Assembly.classical_complete
    (earlier.policy earlier.compiled.headers)}
  {coverage : SharedPolicy.Coverage}
  (reads : (request left right policy overlaps coverage).NewReadings)
  (guards : (request left right policy overlaps coverage).Demands reads)

set_option hygiene false in
local notation "Merged" => accepted left right reads guards

theorem leftAgreement :
    HeaderInclusion.Agreement left.next.compiled.headers (Merged).next.compiled.headers (leftRoot left right reads guards)
      (leftLabel left right) LeftNames (left_name_lookup left right) (leftInclusion left right) :=
  ⟨left_table_restriction left right, accepted_left_header_restriction left right reads guards,
    left_raw_restriction left right⟩

theorem rightAgreement :
    HeaderInclusion.Agreement right.next.compiled.headers (Merged).next.compiled.headers (rightRoot left right reads guards)
      (rightLabel left right) RightNames (right_name_lookup left right) (rightInclusion left right) :=
  ⟨right_table_restriction left right, accepted_right_header_restriction left right reads guards,
    right_raw_restriction left right⟩

private theorem fresh_index_exact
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

theorem left_fresh_index {i d} (name : left.addition.IndexLaw i d) :
    (Merged).next.written.indexEquation (leftIndex left right reads guards name) =
      OperationReindex.equation (Merged).next.signature (leftRoot left right reads guards)
        (cast (congrArg (fun signature => Signature.Equation signature i d) (left_signature left right reads guards).symm)
          (left.next.written.indexEquation (left.appendedIndex name))) :=
  fresh_index_exact (leftAgreement left right reads guards) left.next.compiled.bodyRead (Merged).next.compiled.bodyRead
    left.next.compiled.result (Merged).next.compiled.result (Sum.inr name) (Sum.inr (Sum.inl name)) rfl

theorem right_fresh_index {i d} (name : right.addition.IndexLaw i d) :
    (Merged).next.written.indexEquation (rightIndex left right reads guards name) =
      OperationReindex.equation (Merged).next.signature (rightRoot left right reads guards)
        (cast (congrArg (fun signature => Signature.Equation signature i d) (right_signature left right reads guards).symm)
          (right.next.written.indexEquation (right.appendedIndex name))) :=
  fresh_index_exact (rightAgreement left right reads guards) right.next.compiled.bodyRead (Merged).next.compiled.bodyRead
    right.next.compiled.result (Merged).next.compiled.result (Sum.inr name) (Sum.inr (Sum.inr name)) rfl

private theorem fresh_cell_exact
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

theorem left_fresh_cell (name : left.addition.Identity) :
    let first := left.appendedCell name
    let next := leftCell left right reads guards name
    (⟨(Merged).next.written.dimension next, (Merged).next.written.cell next,
      (Merged).next.written.identity next⟩ : HeaderInclusion.CellBundle (Merged).next.signature) =
      HeaderInclusion.reindexCellBundle (Merged).next.signature (leftRoot left right reads guards)
        (cast (congrArg HeaderInclusion.CellBundle (left_signature left right reads guards).symm)
          ⟨left.next.written.dimension first, left.next.written.cell first, left.next.written.identity first⟩) :=
  fresh_cell_exact (leftAgreement left right reads guards) left.next.compiled.bodyRead (Merged).next.compiled.bodyRead
    left.next.compiled.result (Merged).next.compiled.result (Sum.inr name) (Sum.inr (Sum.inl name)) rfl

theorem right_fresh_cell (name : right.addition.Identity) :
    let first := right.appendedCell name
    let next := rightCell left right reads guards name
    (⟨(Merged).next.written.dimension next, (Merged).next.written.cell next,
      (Merged).next.written.identity next⟩ : HeaderInclusion.CellBundle (Merged).next.signature) =
      HeaderInclusion.reindexCellBundle (Merged).next.signature (rightRoot left right reads guards)
        (cast (congrArg HeaderInclusion.CellBundle (right_signature left right reads guards).symm)
          ⟨right.next.written.dimension first, right.next.written.cell first, right.next.written.identity first⟩) :=
  fresh_cell_exact (rightAgreement left right reads guards) right.next.compiled.bodyRead (Merged).next.compiled.bodyRead
    right.next.compiled.result (Merged).next.compiled.result (Sum.inr name) (Sum.inr (Sum.inr name)) rfl

set_option hygiene false in
local notation "LeftView" => OperationReindex.indexed (Merged).next.signature (leftRoot left right reads guards)

private theorem left_fresh_raw_domain (raw : left.next.table.RawOperation)
    (fresh : ∃ root, raw.1 = Sum.inr root) :
    HEq ((Merged).next.body.arguments ((leftInclusion left right).apply raw))
      ((leftInclusion left right).domains (left.next.body.arguments raw)) := by
  rcases raw with ⟨root | root, choice⟩
  · obtain ⟨_, impossible⟩ := fresh
    cases impossible
  · rfl

theorem left_fresh_context (op : (LeftView).Operation) (fresh : ∃ root, op.1 = Sum.inr root) :
    (Merged).next.written.domains.context
      (OperationReindex.operation (Merged).next.signature (leftRoot left right reads guards) op) =
      OperationReindex.context (Merged).next.signature (leftRoot left right reads guards)
        ((leftPresentation left right reads guards).domains.context op) := by
  let alignment := leftAgreement left right reads guards
  let sourceOp := cast (congrArg Signature.Operation (left_signature left right reads guards)) op
  let raw := left.next.compiled.headers.rawOperation sourceOp
  have sameRoot : raw.1 = op.1 :=
    (HeaderInclusion.rawOperation_root left.next.compiled.headers sourceOp).trans
      (HeaderInclusion.castOperation_root_of_signature (left_signature left right reads guards) op)
  obtain ⟨root, isFresh⟩ := fresh
  have actual := alignment.raw_operation_of_view op
  have replays := (HeaderInclusion.body_arguments_heq (Merged).next.body actual).trans
    (left_fresh_raw_domain left right reads guards raw ⟨root, sameRoot.trans isFresh⟩)
  exact alignment.compiled_domain_eq sortEq Assembly.classical Assembly.classical_complete
    left.next.compiled.bodyRead (Merged).next.compiled.bodyRead left.next.compiled.result (Merged).next.compiled.result op replays

set_option hygiene false in
local notation "RightView" => OperationReindex.indexed (Merged).next.signature (rightRoot left right reads guards)

private theorem right_fresh_raw_domain (raw : right.next.table.RawOperation)
    (fresh : ∃ root, raw.1 = Sum.inr root) :
    HEq ((Merged).next.body.arguments ((rightInclusion left right).apply raw))
      ((rightInclusion left right).domains (right.next.body.arguments raw)) := by
  rcases raw with ⟨root | root, choice⟩
  · obtain ⟨_, impossible⟩ := fresh
    cases impossible
  · rfl

theorem right_fresh_context (op : (RightView).Operation) (fresh : ∃ root, op.1 = Sum.inr root) :
    (Merged).next.written.domains.context
      (OperationReindex.operation (Merged).next.signature (rightRoot left right reads guards) op) =
      OperationReindex.context (Merged).next.signature (rightRoot left right reads guards)
        ((rightPresentation left right reads guards).domains.context op) := by
  let alignment := rightAgreement left right reads guards
  let sourceOp := cast (congrArg Signature.Operation (right_signature left right reads guards)) op
  let raw := right.next.compiled.headers.rawOperation sourceOp
  have sameRoot : raw.1 = op.1 :=
    (HeaderInclusion.rawOperation_root right.next.compiled.headers sourceOp).trans
      (HeaderInclusion.castOperation_root_of_signature (right_signature left right reads guards) op)
  obtain ⟨root, isFresh⟩ := fresh
  have actual := alignment.raw_operation_of_view op
  have replays := (HeaderInclusion.body_arguments_heq (Merged).next.body actual).trans
    (right_fresh_raw_domain left right reads guards raw ⟨root, sameRoot.trans isFresh⟩)
  exact alignment.compiled_domain_eq sortEq Assembly.classical Assembly.classical_complete
    right.next.compiled.bodyRead (Merged).next.compiled.bodyRead right.next.compiled.result (Merged).next.compiled.result op replays

end AppendConstruction.BinaryRawMerge

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent
