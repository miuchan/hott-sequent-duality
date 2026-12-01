import CubicalSignatureIndependentRawMerge

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction.BinaryRawMerge

open LedgerIteration ConstructorCharts Signature
open ProfileCompiler (Table)
open FiniteAppendTower (Stage Step)
open PointwiseCompiler (headers)
open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)
open OrderedUnion.CoherentRows (rowData ofData data_ext)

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

variable
  {policy : DeclarativeRaw.Named.Source.GuardPolicy (sig := Joint) C}
  {overlaps : SharedPolicy.SharedSupport earlier.compiled.headers Fresh Assembly.classical Assembly.classical_complete
    (earlier.policy earlier.compiled.headers)}
  {coverage : SharedPolicy.Coverage}
  (reads : (request left right policy overlaps coverage).NewReadings)
  (guards : (request left right policy overlaps coverage).Demands reads)

set_option hygiene false in
local notation "Merged" => accepted left right reads guards
set_option hygiene false in
local notation "LeftView" => OperationReindex.indexed (Merged).next.signature (leftRoot left right reads guards)
set_option hygiene false in
local notation "RightView" => OperationReindex.indexed (Merged).next.signature (rightRoot left right reads guards)

variable {X : Diagram.{m,m,m} J}

private abbrev Rows (sig : Signature J) (X : Diagram.{m,m,m} J) :=
  DemandInterpretation.{m,m,m,m,m,m,m,m,m} (sig.profile C) X

/-- Restrict rows at the actual inherited and new left-branch roots. -/
noncomputable def leftRows (model : (Merged).next.Rows X) : left.next.Rows X :=
  cast (congrArg (fun signature => Rows (C := C) signature X) (left_signature left right reads guards))
    (OperationReindex.records (Merged).next.signature (leftRoot left right reads guards) model)

noncomputable def rightRows (model : (Merged).next.Rows X) : right.next.Rows X :=
  cast (congrArg (fun signature => Rows (C := C) signature X) (right_signature left right reads guards))
    (OperationReindex.records (Merged).next.signature (rightRoot left right reads guards) model)

private def leftView (model : left.next.Rows X) : Rows (C := C) LeftView X :=
  cast (congrArg (fun signature => Rows (C := C) signature X) (left_signature left right reads guards).symm) model

private def rightView (model : right.next.Rows X) : Rows (C := C) RightView X :=
  cast (congrArg (fun signature => Rows (C := C) signature X) (right_signature left right reads guards).symm) model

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

private theorem left_declare : (LeftView).declare = left.next.signature.declare := by
  have eq := left_signature left right reads guards
  exact eq_of_heq (Signature.mk.inj eq).2

private theorem right_declare : (RightView).declare = right.next.signature.declare := by
  have eq := right_signature left right reads guards
  exact eq_of_heq (Signature.mk.inj eq).2

theorem left_reduct (model : (Merged).next.Rows X) :
    left.reduct (leftRows left right reads guards model) = (Merged).reduct model :=
  restrict_cast (left_declare left right reads guards) (Sum.inl : earlier.Root → earlier.Root ⊕ left.Root)
    (OperationReindex.records (Merged).next.signature (leftRoot left right reads guards) model)

theorem right_reduct (model : (Merged).next.Rows X) :
    right.reduct (rightRows left right reads guards model) = (Merged).reduct model :=
  restrict_cast (right_declare left right reads guards) (Sum.inl : earlier.Root → earlier.Root ⊕ right.Root)
    (OperationReindex.records (Merged).next.signature (rightRoot left right reads guards) model)

private theorem leftView_reduct (model : left.next.Rows X) :
    OperationReindex.records LeftView (Sum.inl : earlier.Root → earlier.Root ⊕ left.Root)
      (leftView left right reads guards model) = left.reduct model :=
  restrict_cast (left_declare left right reads guards).symm (Sum.inl : earlier.Root → earlier.Root ⊕ left.Root) model

private theorem rightView_reduct (model : right.next.Rows X) :
    OperationReindex.records RightView (Sum.inl : earlier.Root → earlier.Root ⊕ right.Root)
      (rightView left right reads guards model) = right.reduct model :=
  restrict_cast (right_declare left right reads guards).symm (Sum.inl : earlier.Root → earlier.Root ⊕ right.Root) model

/-- Use one literal row model on shared roots and the separate copies
on the disjoint branches. Matching of the two shared models is checked
in the projection theorem for the right branch. -/
noncomputable def glueRows (one : left.next.Rows X) (two : right.next.Rows X) : (Merged).next.Rows X :=
  ofData (D := C) fun op =>
    match op with
    | ⟨.inl root, choice⟩ => rowData (leftView left right reads guards one) ⟨.inl root, choice⟩
    | ⟨.inr (.inl root), choice⟩ => rowData (leftView left right reads guards one) ⟨.inr root, choice⟩
    | ⟨.inr (.inr root), choice⟩ => rowData (rightView left right reads guards two) ⟨.inr root, choice⟩

theorem left_glue (one : left.next.Rows X) (two : right.next.Rows X) :
    leftRows left right reads guards (glueRows left right reads guards one two) = one := by
  have rows : OperationReindex.records (Merged).next.signature (leftRoot left right reads guards)
      (glueRows left right reads guards one two) = leftView left right reads guards one := by
    apply data_ext
    rintro ⟨root | root, choice⟩ <;> rfl
  unfold leftRows
  rw [rows]
  exact cast_cancel (fun signature => Rows (C := C) signature X) (left_signature left right reads guards).symm one

theorem right_glue (one : left.next.Rows X) (two : right.next.Rows X) (agrees : left.reduct one = right.reduct two) :
    rightRows left right reads guards (glueRows left right reads guards one two) = two := by
  have rows : OperationReindex.records (Merged).next.signature (rightRoot left right reads guards)
      (glueRows left right reads guards one two) = rightView left right reads guards two := by
    apply data_ext
    rintro ⟨root | root, choice⟩
    · have old := (leftView_reduct left right reads guards one).trans
        (agrees.trans (rightView_reduct left right reads guards two).symm)
      exact congrArg (fun inherited => rowData inherited ⟨root, choice⟩) old
    · rfl
  unfold rightRows
  rw [rows]
  exact cast_cancel (fun signature => Rows (C := C) signature X) (right_signature left right reads guards).symm two

theorem glue_restrict (model : (Merged).next.Rows X) :
    glueRows left right reads guards (leftRows left right reads guards model) (rightRows left right reads guards model) =
      model := by
  have first : leftView left right reads guards (leftRows left right reads guards model) =
      OperationReindex.records (Merged).next.signature (leftRoot left right reads guards) model :=
    cast_cancel (fun signature => Rows (C := C) signature X) (left_signature left right reads guards) _
  have next : rightView left right reads guards (rightRows left right reads guards model) =
      OperationReindex.records (Merged).next.signature (rightRoot left right reads guards) model :=
    cast_cancel (fun signature => Rows (C := C) signature X) (right_signature left right reads guards) _
  apply data_ext
  rintro ⟨root | (root | root), choice⟩
  · exact congrArg (fun rows : Rows (C := C) LeftView X => rowData rows ⟨Sum.inl root, choice⟩) first
  · exact congrArg (fun rows : Rows (C := C) LeftView X => rowData rows ⟨Sum.inr root, choice⟩) first
  · exact congrArg (fun rows : Rows (C := C) RightView X => rowData rows ⟨Sum.inr root, choice⟩) next

noncomputable def leftPresentation : Presentation LeftView :=
  cast (congrArg Presentation (left_signature left right reads guards).symm) left.next.written

noncomputable def rightPresentation : Presentation RightView :=
  cast (congrArg Presentation (right_signature left right reads guards).symm) right.next.written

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

theorem left_original_domain (op : earlier.signature.Operation) :
    (leftPresentation left right reads guards).domains.context (⟨Sum.inl op.1, op.2⟩ : (LeftView).Operation) =
      OperationReindex.context LeftView (Sum.inl : earlier.Root → earlier.Root ⊕ left.Root)
        (earlier.written.domains.context op) := by
  let actualOp : left.next.signature.Operation := ⟨Sum.inl op.1, op.2⟩
  let same := (left_declare left right reads guards).symm
  have field := cast_domain_data same left.next.written actualOp
  let arity := (earlier.signature.head op).inputs
  change (⟨arity, (leftPresentation left right reads guards).domains.context ⟨Sum.inl op.1, op.2⟩⟩ :
    DomainData LeftView) =
      cast (congrArg (fun declare => DomainData (Signature.mk (earlier.Root ⊕ left.Root) declare)) same)
        ⟨arity, left.next.written.domains.context actualOp⟩ at field
  let lookup : earlier.Root → earlier.Root ⊕ left.Root := Sum.inl
  let oldType := earlier.written.domains.context op
  let expanded := OperationReindex.context left.next.signature lookup oldType
  have replaced : left.next.written.domains.context actualOp = expanded := left.original_domain_reindexed op
  have matched := field.trans
    ((congrArg (fun typed : Context left.next.signature arity =>
      cast (congrArg (fun declare => DomainData (Signature.mk (earlier.Root ⊕ left.Root) declare)) same)
        ⟨arity, typed⟩) replaced).trans (cast_domain_at_arity same expanded))
  have observed := matched.trans (congrArg (Sigma.mk arity) (cast_context_reindex same lookup oldType))
  exact eq_of_heq (Sigma.mk.inj observed).2

theorem right_original_domain (op : earlier.signature.Operation) :
    (rightPresentation left right reads guards).domains.context (⟨Sum.inl op.1, op.2⟩ : (RightView).Operation) =
      OperationReindex.context RightView (Sum.inl : earlier.Root → earlier.Root ⊕ right.Root)
        (earlier.written.domains.context op) := by
  let actualOp : right.next.signature.Operation := ⟨Sum.inl op.1, op.2⟩
  let same := (right_declare left right reads guards).symm
  have field := cast_domain_data same right.next.written actualOp
  let arity := (earlier.signature.head op).inputs
  change (⟨arity, (rightPresentation left right reads guards).domains.context ⟨Sum.inl op.1, op.2⟩⟩ :
    DomainData RightView) =
      cast (congrArg (fun declare => DomainData (Signature.mk (earlier.Root ⊕ right.Root) declare)) same)
        ⟨arity, right.next.written.domains.context actualOp⟩ at field
  let lookup : earlier.Root → earlier.Root ⊕ right.Root := Sum.inl
  let oldType := earlier.written.domains.context op
  let expanded := OperationReindex.context right.next.signature lookup oldType
  have replaced : right.next.written.domains.context actualOp = expanded := right.original_domain_reindexed op
  have matched := field.trans
    ((congrArg (fun typed : Context right.next.signature arity =>
      cast (congrArg (fun declare => DomainData (Signature.mk (earlier.Root ⊕ right.Root) declare)) same)
        ⟨arity, typed⟩) replaced).trans (cast_domain_at_arity same expanded))
  have observed := matched.trans (congrArg (Sigma.mk arity) (cast_context_reindex same lookup oldType))
  exact eq_of_heq (Sigma.mk.inj observed).2

/-- The old part of either branch's domain alignment is automatic.
Only fresh-root contexts remain to be compared for full restriction. -/
theorem left_original_alignment (op : earlier.signature.Operation) :
    (Merged).next.written.domains.context (⟨Sum.inl op.1, op.2⟩ : (Merged).next.signature.Operation) =
      OperationReindex.context (Merged).next.signature (leftRoot left right reads guards)
        ((leftPresentation left right reads guards).domains.context (⟨Sum.inl op.1, op.2⟩ : (LeftView).Operation)) := by
  let oldLookup : earlier.Root → earlier.Root ⊕ left.Root := Sum.inl
  let direct := OperationReindex.context_compose (Merged).next.signature (leftRoot left right reads guards)
    oldLookup (earlier.written.domains.context op)
  exact ((Merged).original_domain_reindexed op).trans
    (direct.symm.trans (congrArg (OperationReindex.context (Merged).next.signature (leftRoot left right reads guards))
      (left_original_domain left right reads guards op).symm))

theorem right_original_alignment (op : earlier.signature.Operation) :
    (Merged).next.written.domains.context (⟨Sum.inl op.1, op.2⟩ : (Merged).next.signature.Operation) =
      OperationReindex.context (Merged).next.signature (rightRoot left right reads guards)
        ((rightPresentation left right reads guards).domains.context (⟨Sum.inl op.1, op.2⟩ : (RightView).Operation)) := by
  let oldLookup : earlier.Root → earlier.Root ⊕ right.Root := Sum.inl
  let direct := OperationReindex.context_compose (Merged).next.signature (rightRoot left right reads guards)
    oldLookup (earlier.written.domains.context op)
  exact ((Merged).original_domain_reindexed op).trans
    (direct.symm.trans (congrArg (OperationReindex.context (Merged).next.signature (rightRoot left right reads guards))
      (right_original_domain left right reads guards op).symm))

private theorem cast_law {before after : Signature J} (same : before = after)
    (presentation : Presentation before) {i d} (law : presentation.Law i d) :
    ∃ moved : (cast (congrArg Presentation same) presentation).Law i d,
      (cast (congrArg Presentation same) presentation).equation moved =
        cast (congrArg (fun signature => Signature.Equation signature i d) same) (presentation.equation law) := by
  cases same
  exact ⟨law, rfl⟩

private theorem cast_equation_reindex {L M : Type m} {before after : L → Declaration J} (same : before = after)
    (lookup : M → L) {i d} (equation : Signature.Equation (OperationReindex.indexed (Signature.mk L before) lookup) i d) :
    cast (congrArg (fun declare => Signature.Equation (Signature.mk L declare) i d) same)
        (OperationReindex.equation (Signature.mk L before) lookup equation) =
      OperationReindex.equation (Signature.mk L after) lookup
        (cast (congrArg (fun declare => Signature.Equation (OperationReindex.indexed (Signature.mk L declare) lookup) i d)
          same) equation) := by
  cases same
  rfl

/-- Every equation of the common original, including either identity
endpoint, already has an exact match on both sides of the left
restriction. Fresh-law comparisons require separate alignment. -/
theorem left_original_law {i d} (law : earlier.written.Law i d) :
    ∃ (source : (leftPresentation left right reads guards).Law i d) (joint : (Merged).next.written.Law i d),
      (Merged).next.written.equation joint =
        OperationReindex.equation (Merged).next.signature (leftRoot left right reads guards)
          ((leftPresentation left right reads guards).equation source) := by
  let oldLookup : earlier.Root → earlier.Root ⊕ left.Root := Sum.inl
  let observed := earlier.written.equation law
  obtain ⟨branch, branchEq⟩ := left.original_equation_reindexed law
  obtain ⟨source, originalEq⟩ := cast_law (left_signature left right reads guards).symm left.next.written branch
  obtain ⟨joint, jointEq⟩ := (Merged).original_equation_reindexed law
  have sourceEq : (leftPresentation left right reads guards).equation source =
      OperationReindex.equation LeftView oldLookup observed :=
    originalEq.trans ((congrArg (cast (congrArg (fun signature => Signature.Equation signature i d)
        (left_signature left right reads guards).symm)) branchEq).trans
      (cast_equation_reindex (left_declare left right reads guards).symm oldLookup observed))
  refine ⟨source, joint, ?_⟩
  let comp := OperationReindex.equation_compose (Merged).next.signature (leftRoot left right reads guards) oldLookup observed
  exact jointEq.trans (comp.symm.trans
    (congrArg (OperationReindex.equation (Merged).next.signature (leftRoot left right reads guards)) sourceEq.symm))

theorem right_original_law {i d} (law : earlier.written.Law i d) :
    ∃ (source : (rightPresentation left right reads guards).Law i d) (joint : (Merged).next.written.Law i d),
      (Merged).next.written.equation joint =
        OperationReindex.equation (Merged).next.signature (rightRoot left right reads guards)
          ((rightPresentation left right reads guards).equation source) := by
  let oldLookup : earlier.Root → earlier.Root ⊕ right.Root := Sum.inl
  let observed := earlier.written.equation law
  obtain ⟨branch, branchEq⟩ := right.original_equation_reindexed law
  obtain ⟨source, originalEq⟩ := cast_law (right_signature left right reads guards).symm right.next.written branch
  obtain ⟨joint, jointEq⟩ := (Merged).original_equation_reindexed law
  have sourceEq : (rightPresentation left right reads guards).equation source =
      OperationReindex.equation RightView oldLookup observed :=
    originalEq.trans ((congrArg (cast (congrArg (fun signature => Signature.Equation signature i d)
        (right_signature left right reads guards).symm)) branchEq).trans
      (cast_equation_reindex (right_declare left right reads guards).symm oldLookup observed))
  refine ⟨source, joint, ?_⟩
  let comp := OperationReindex.equation_compose (Merged).next.signature (rightRoot left right reads guards) oldLookup observed
  exact jointEq.trans (comp.symm.trans
    (congrArg (OperationReindex.equation (Merged).next.signature (rightRoot left right reads guards)) sourceEq.symm))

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

/-- Literal comparisons of the actual compiled branch contexts and
laws at the combined addresses. The last field is the exhaustiveness
of the two branch law images in the actually accepted merged table. -/
structure BranchAlignment : Prop where
  leftDomains : ∀ op, (Merged).next.written.domains.context
      (OperationReindex.operation (Merged).next.signature (leftRoot left right reads guards) op) =
        OperationReindex.context (Merged).next.signature (leftRoot left right reads guards)
          ((leftPresentation left right reads guards).domains.context op)
  rightDomains : ∀ op, (Merged).next.written.domains.context
      (OperationReindex.operation (Merged).next.signature (rightRoot left right reads guards) op) =
        OperationReindex.context (Merged).next.signature (rightRoot left right reads guards)
          ((rightPresentation left right reads guards).domains.context op)
  leftLaws : ∀ {i d} (law : (leftPresentation left right reads guards).Law i d),
    ∃ actual : (Merged).next.written.Law i d, (Merged).next.written.equation actual =
      OperationReindex.equation (Merged).next.signature (leftRoot left right reads guards)
        ((leftPresentation left right reads guards).equation law)
  rightLaws : ∀ {i d} (law : (rightPresentation left right reads guards).Law i d),
    ∃ actual : (Merged).next.written.Law i d, (Merged).next.written.equation actual =
      OperationReindex.equation (Merged).next.signature (rightRoot left right reads guards)
        ((rightPresentation left right reads guards).equation law)
  lawCover : ∀ {i d} (actual : (Merged).next.written.Law i d),
    (∃ law : (leftPresentation left right reads guards).Law i d,
      (Merged).next.written.equation actual =
        OperationReindex.equation (Merged).next.signature (leftRoot left right reads guards)
          ((leftPresentation left right reads guards).equation law)) ∨
    (∃ law : (rightPresentation left right reads guards).Law i d,
      (Merged).next.written.equation actual =
        OperationReindex.equation (Merged).next.signature (rightRoot left right reads guards)
          ((rightPresentation left right reads guards).equation law))

private theorem left_full_view (model : (Merged).next.Rows X) :
    left.next.Full (leftRows left right reads guards model) ↔
      FullTarget (OperationReindex.records (Merged).next.signature (leftRoot left right reads guards) model)
        ((leftPresentation left right reads guards).domains.templates C) ∧
      (leftPresentation left right reads guards).RowsCompute
        (OperationReindex.records (Merged).next.signature (leftRoot left right reads guards) model) := by
  have same := full_retag (left_signature left right reads guards).symm left.next.written
    (leftRows left right reads guards model)
  have rows : leftView left right reads guards (leftRows left right reads guards model) =
      OperationReindex.records (Merged).next.signature (leftRoot left right reads guards) model :=
    cast_cancel (fun signature => Rows (C := C) signature X) (left_signature left right reads guards) _
  change _ ↔ FullTarget (leftView left right reads guards (leftRows left right reads guards model))
    ((leftPresentation left right reads guards).domains.templates C) ∧
    (leftPresentation left right reads guards).RowsCompute
      (leftView left right reads guards (leftRows left right reads guards model)) at same
  rw [rows] at same
  exact same

private theorem right_full_view (model : (Merged).next.Rows X) :
    right.next.Full (rightRows left right reads guards model) ↔
      FullTarget (OperationReindex.records (Merged).next.signature (rightRoot left right reads guards) model)
        ((rightPresentation left right reads guards).domains.templates C) ∧
      (rightPresentation left right reads guards).RowsCompute
        (OperationReindex.records (Merged).next.signature (rightRoot left right reads guards) model) := by
  have same := full_retag (right_signature left right reads guards).symm right.next.written
    (rightRows left right reads guards model)
  have rows : rightView left right reads guards (rightRows left right reads guards model) =
      OperationReindex.records (Merged).next.signature (rightRoot left right reads guards) model :=
    cast_cancel (fun signature => Rows (C := C) signature X) (right_signature left right reads guards) _
  change _ ↔ FullTarget (rightView left right reads guards (rightRows left right reads guards model))
    ((rightPresentation left right reads guards).domains.templates C) ∧
    (rightPresentation left right reads guards).RowsCompute
      (rightView left right reads guards (rightRows left right reads guards model)) at same
  rw [rows] at same
  exact same

variable (aligned : BranchAlignment left right reads guards)

include aligned in
theorem left_full (model : (Merged).next.Rows X) (full : (Merged).next.Full model) :
    left.next.Full (leftRows left right reads guards model) :=
  (left_full_view left right reads guards model).mpr
    ⟨full_on_branch (leftRoot left right reads guards) aligned.leftDomains full.1,
     computes_on_branch (leftRoot left right reads guards) aligned.leftLaws full.2⟩

include aligned in
theorem right_full (model : (Merged).next.Rows X) (full : (Merged).next.Full model) :
    right.next.Full (rightRows left right reads guards model) :=
  (right_full_view left right reads guards model).mpr
    ⟨full_on_branch (rightRoot left right reads guards) aligned.rightDomains full.1,
     computes_on_branch (rightRoot left right reads guards) aligned.rightLaws full.2⟩

private theorem root_cover (op : (Merged).next.signature.Operation) :
    (∃ source : (LeftView).Operation,
      OperationReindex.operation (Merged).next.signature (leftRoot left right reads guards) source = op) ∨
    (∃ source : (RightView).Operation,
      OperationReindex.operation (Merged).next.signature (rightRoot left right reads guards) source = op) := by
  rcases op with ⟨root | (root | root), choice⟩
  · exact .inl ⟨⟨.inl root, choice⟩, rfl⟩
  · exact .inl ⟨⟨.inr root, choice⟩, rfl⟩
  · exact .inr ⟨⟨.inr root, choice⟩, rfl⟩

include aligned in
/-- Where the actual typed branch presentations align at the
combined addresses, their two full-model restrictions jointly
characterize the actual accepted merge's complete model conditions. -/
theorem full_iff_branches (model : (Merged).next.Rows X) :
    (Merged).next.Full model ↔
      left.next.Full (leftRows left right reads guards model) ∧
      right.next.Full (rightRows left right reads guards model) := by
  constructor
  · intro full
    exact ⟨left_full left right reads guards aligned model full,
      right_full left right reads guards aligned model full⟩
  · rintro ⟨one, two⟩
    let first := OperationReindex.records (Merged).next.signature (leftRoot left right reads guards) model
    let next := OperationReindex.records (Merged).next.signature (rightRoot left right reads guards) model
    let firstP := leftPresentation left right reads guards
    let nextP := rightPresentation left right reads guards
    have firstFull : FullTarget first (firstP.domains.templates C) ∧ firstP.RowsCompute first :=
      (left_full_view left right reads guards model).mp one
    have nextFull : FullTarget next (nextP.domains.templates C) ∧ nextP.RowsCompute next :=
      (right_full_view left right reads guards model).mp two
    let functional : TargetEvaluation.Functional model := fun {op} before after compatible => by
      rcases root_cover left right reads guards op with ⟨source, rfl⟩ | ⟨source, rfl⟩
      · exact firstFull.1.functional (op := source) before after compatible
      · exact nextFull.1.functional (op := source) before after compatible
    refine ⟨⟨functional, ?_, ?_⟩, ?_⟩
    · intro op env checks
      have valid := (((Merged).next.written.domains.context op).valid_iff_checks model functional env).mpr checks
      rcases root_cover left right reads guards op with ⟨source, rfl⟩ | ⟨source, rfl⟩
      · have ready := (valid_on_branch (leftRoot left right reads guards) aligned.leftDomains source env).mpr valid
        exact firstFull.1.eligible (op := source) env
          (((firstP.domains.context source).valid_iff_checks first firstFull.1.functional env).mp ready)
      · have ready := (valid_on_branch (rightRoot left right reads guards) aligned.rightDomains source env).mpr valid
        exact nextFull.1.eligible (op := source) env
          (((nextP.domains.context source).valid_iff_checks next nextFull.1.functional env).mp ready)
    · intro op row
      let env := fun slot => model.input row slot
      apply (((Merged).next.written.domains.context op).valid_iff_checks model functional env).mp
      rcases root_cover left right reads guards op with ⟨source, rfl⟩ | ⟨source, rfl⟩
      · apply (valid_on_branch (leftRoot left right reads guards) aligned.leftDomains source env).mp
        exact (((firstP.domains.context source).valid_iff_checks first firstFull.1.functional env).mpr
          (firstFull.1.reverse (op := source) row))
      · apply (valid_on_branch (rightRoot left right reads guards) aligned.rightDomains source env).mp
        exact (((nextP.domains.context source).valid_iff_checks next nextFull.1.functional env).mpr
          (nextFull.1.reverse (op := source) row))
    · intro i d actual
      rcases aligned.lawCover actual with ⟨law, exact⟩ | ⟨law, exact⟩
      · rw [exact]
        exact (OperationReindex.equation_iff (Merged).next.signature (leftRoot left right reads guards) model
          (firstP.equation law)).mp (firstFull.2 law)
      · rw [exact]
        exact (OperationReindex.equation_iff (Merged).next.signature (rightRoot left right reads guards) model
          (nextP.equation law)).mp (nextFull.2 law)

include aligned in
/-- Compatible full branch models have a unique full merge on the same
diagram, with exact projections and exactly the common old reduct. -/
theorem compatible_full_glue
    (one : left.next.Rows X) (two : right.next.Rows X)
    (oneFull : left.next.Full one) (twoFull : right.next.Full two) (agrees : left.reduct one = right.reduct two) :
    ∃ joint : (Merged).next.Rows X, (Merged).next.Full joint ∧
      leftRows left right reads guards joint = one ∧ rightRows left right reads guards joint = two ∧
      (Merged).reduct joint = left.reduct one ∧
      ∀ other : (Merged).next.Rows X, leftRows left right reads guards other = one →
        rightRows left right reads guards other = two → other = joint := by
  let combined := glueRows left right reads guards one two
  have first := left_glue left right reads guards one two
  have next := right_glue left right reads guards one two agrees
  refine ⟨combined, (full_iff_branches left right reads guards aligned combined).mpr
    ⟨first.symm ▸ oneFull, next.symm ▸ twoFull⟩, first, next,
    (left_reduct left right reads guards combined).symm.trans (congrArg left.reduct first), ?_⟩
  intro other toLeft toRight
  have reconstructed := glue_restrict left right reads guards other
  rw [toLeft, toRight] at reconstructed
  exact reconstructed.symm

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction.BinaryRawMerge
