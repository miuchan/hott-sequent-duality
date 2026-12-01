import CubicalSignaturePrintedHeaderAppend

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrintedRawCompiler.PrintedBodyAppend

open Signature LedgerIteration
open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)
open AppendConstruction
open OrdinalRawCompiler (Position)

universe m

/-- A genuinely disjoint, exhaustive partition of root addresses. -/
structure Partition {A B U : Type m} (old : A → U) (fresh : B → U) where
  choose : ∀ u, {a // old a = u} ⊕ {b // fresh b = u}
  left : ∀ a, choose (old a) = .inl ⟨a,rfl⟩
  right : ∀ b, choose (fresh b) = .inr ⟨b,rfl⟩

namespace Partition

variable {A B U : Type m} {old : A → U} {fresh : B → U}
  (points : Partition old fresh)

def fold {P : U → Sort (m+2)} (first : ∀ a, P (old a)) (next : ∀ b, P (fresh b)) (u : U) : P u :=
  match points.choose u with
  | .inl ⟨a, equal⟩ => equal ▸ first a
  | .inr ⟨b, equal⟩ => equal ▸ next b

theorem fold_left {P : U → Sort (m+2)} (first : ∀ a, P (old a)) (next : ∀ b, P (fresh b)) (a : A) :
    points.fold first next (old a) = first a := by
  unfold fold
  rw [points.left]

theorem fold_right {P : U → Sort (m+2)} (first : ∀ a, P (old a)) (next : ∀ b, P (fresh b)) (b : B) :
    points.fold first next (fresh b) = next b := by
  unfold fold
  rw [points.right]

end Partition

/-- The actual ordinal embeddings used by the printed header reader. -/
def ordinalPartition (n k : Nat) :
    Partition (PrintedHeaderAppend.oldPosition k : Position.{m} n → _)
      (PrintedHeaderAppend.newPosition n : Position.{m} k → _) where
  choose u := Fin.addCases (motive := fun i =>
      {a : Position.{m} n // PrintedHeaderAppend.oldPosition k a = ULift.up i} ⊕
      {b : Position.{m} k // PrintedHeaderAppend.newPosition n b = ULift.up i})
    (fun a => .inl ⟨ULift.up a,rfl⟩) (fun b => .inr ⟨ULift.up b,rfl⟩) u.down
  left a := by simp [PrintedHeaderAppend.oldPosition, Fin.addCases_left]
  right b := by simp [PrintedHeaderAppend.newPosition, Fin.addCases_right]

section Header

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {Label Var Token U ULabel : Type m}
  {table : ProfileCompiler.Table Label Var Token U ULabel} {sorts : Names Label J.Obj}
  (header : ProfileCompiler.Table.Checked sorts table) (sortEq : DecidableEq J.Obj)
  (C : DiagramChain.{m,m,m,m} S J)

private noncomputable abbrev solver : Assembly.{m} := Assembly.classical

/-- A compiled body with its actual header made explicit in the type. -/
structure CheckedBody (body : Body (J := J) table) where
  named : DeclarativeRaw.Named.Source Var header.names
  read : body.lower header sortEq solver = some named
  scope : named.Scoped
  guards : AdaptiveGuards.Scoped.Conditions scope.directShape C

def CheckedBody.compile {body : Body (J := J) table} (done : CheckedBody header sortEq C body) :
    AdaptiveSequential.Compiled C sorts sortEq body :=
  ⟨header, done.named, done.read, done.scope, done.guards⟩

theorem CheckedBody.replay {body : Body (J := J) table} (done : CheckedBody header sortEq C body) :
    AdaptiveSequential.check body C sorts sortEq = some (done.compile header sortEq C) :=
  AdaptiveSequential.check_replay _ (done.compile header sortEq C)

namespace CheckedBody

def ofCompiled {body : Body (J := J) table} (done : AdaptiveSequential.Compiled C sorts sortEq body) :
    CheckedBody done.headers sortEq C body :=
  ⟨done.named, done.read, done.scope, done.guards⟩

end CheckedBody

variable {A ALabel : Type m}
  (names : Names ALabel A) (root : A → U) (tag : ALabel → ULabel)
  (namesRead : ∀ name, table.names.lookup (tag name) = (names.lookup name).map root)

set_option hygiene false in
local notation "View" => HeaderInclusion.table (target := table) names root
set_option hygiene false in
local notation "Before" => HeaderInclusion.checked header names root
set_option hygiene false in
local notation "Include" => HeaderInclusion.rawInclusion (target := table) names root tag namesRead

variable {before : Body (J := J) View}
  (done : CheckedBody Before sortEq C before)

private theorem indexType {i d} : done.named.IndexLaw i d = before.IndexLaw i d := by
  obtain ⟨_,_,_,_,text⟩ := before.lower_exact Before sortEq solver done.read
  exact congrArg (fun named => named.IndexLaw i d) text

private theorem cellType : done.named.Identity = before.Identity := by
  obtain ⟨_,_,_,_,text⟩ := before.lower_exact Before sortEq solver done.read
  exact congrArg (fun named => named.Identity) text

noncomputable def sourceIndex {i d} (name : before.IndexLaw i d) : done.named.IndexLaw i d :=
  cast (indexType header sortEq C names root done).symm name

noncomputable def sourceCell (name : before.Identity) : done.named.Identity :=
  cast (cellType header sortEq C names root done).symm name

private theorem domain_read (op : (Before).signature.Operation) :
    Domains.lower Before sortEq solver ((Before).inputFit op) (before.arguments ((Before).rawOperation op)) =
      some (done.named.arguments op) := by
  obtain ⟨args, _, each, _, shape⟩ := before.lower_exact Before sortEq solver done.read
  exact (each op).trans (congrArg (fun text => some (text.arguments op)) shape.symm)

private theorem index_read {i d} (name : before.IndexLaw i d) :
    (before.index name).lower Before sortEq = some (done.named.index (sourceIndex header sortEq C names root done name)) := by
  rcases done with ⟨named, read, scope, guards⟩
  obtain ⟨_, _, _, each, shape⟩ := before.lower_exact Before sortEq solver read
  subst named
  exact each ⟨i,d,name⟩

private theorem cellCheckedType (name : before.Identity) :
    (done.named.identity (sourceCell header sortEq C names root done name)).Checked =
      ((before.identity name).lower Before).Checked := by
  rcases done with ⟨named, read, scope, guards⟩
  obtain ⟨_, _, _, _, shape⟩ := before.lower_exact Before sortEq solver read
  subst named
  rfl

private noncomputable def typedCell (name : before.Identity) : ((before.identity name).lower Before).Checked :=
  cast (cellCheckedType header sortEq C names root done name)
    (done.scope.cells (sourceCell header sortEq C names root done name))

private theorem typedCell_dimension (name : before.Identity) :
    ((Before).signature.head (typedCell header sortEq C names root done name).op.val).cube =
      (before.identity name).dimension + 1 := by
  rcases done with ⟨named, read, scope, guards⟩
  obtain ⟨_, _, _, _, shape⟩ := before.lower_exact Before sortEq solver read
  subst named
  exact guards.2.2.1 name

/-- Actual original observations at the original raw law addresses. -/
noncomputable def originalIndex {i d} (name : before.IndexLaw i d) : Signature.Equation (Before).signature i d :=
  HeaderInclusion.indexObservation (done.scope.indices ⟨i,d,sourceIndex header sortEq C names root done name⟩)

noncomputable def originalCell (name : before.Identity) : HeaderInclusion.CellBundle (Before).signature :=
  ⟨(before.identity name).dimension, HeaderInclusion.cellObservation (typedCell header sortEq C names root done name)
    (typedCell_dimension header sortEq C names root done name)⟩

/-- Widen one original raw dependent domain, with its actual reading
    and full typed context. -/
def widenedDomain (op : (Before).signature.Operation) :
    DeclarativeRaw.Named.Telescope Var header.names ((Before).signature.head op).inputs :=
  HeaderInclusion.namedTelescope header names root tag namesRead (done.named.arguments op)

theorem widenedDomain_read (op : (Before).signature.Operation) :
    Domains.lower header sortEq solver ((Before).inputFit op)
      ((Include).domains (before.arguments ((Before).rawOperation op))) =
        some (widenedDomain header sortEq C names root tag namesRead done op) :=
  HeaderInclusion.lower_telescope_replay header names root tag namesRead sortEq solver Assembly.classical_complete
    ((Before).inputFit op) (before.arguments ((Before).rawOperation op)) _
    (domain_read header sortEq C names root done op)

def widenedDomain_scope (op : (Before).signature.Operation) :
    DeclarativeRaw.Named.Telescope.Checked (widenedDomain header sortEq C names root tag namesRead done op) :=
  ⟨OperationReindex.context header.signature root ((done.scope.arguments op).context),
    HeaderInclusion.namedTelescope_reads header names root tag namesRead (done.scope.arguments op).reads⟩

private noncomputable def equationReading {i d} (name : before.IndexLaw i d) :
    PointwiseCompiler.EquationReading Before (before.index name) :=
  Classical.choose (PointwiseCompiler.EquationReading.reflect Before sortEq
    (index_read header sortEq C names root done name))

private theorem equationReading_exact {i d} (name : before.IndexLaw i d) :
    PointwiseCompiler.EquationReading.print Before (equationReading header sortEq C names root done name) =
      done.named.index (sourceIndex header sortEq C names root done name) :=
  Classical.choose_spec (PointwiseCompiler.EquationReading.reflect Before sortEq
    (index_read header sortEq C names root done name))

private noncomputable def equationScope {i d} (name : before.IndexLaw i d) :
    (PointwiseCompiler.EquationReading.print Before (equationReading header sortEq C names root done name)).Checked :=
  (equationReading_exact header sortEq C names root done name).symm ▸
    done.scope.indices ⟨i,d,sourceIndex header sortEq C names root done name⟩

noncomputable def widenedIndex {i d} (name : before.IndexLaw i d) :
    DeclarativeRaw.Named.Equation Var header.names i d :=
  PointwiseCompiler.EquationReading.print header
    (HeaderInclusion.replayObservation header names root tag namesRead
      (equationReading header sortEq C names root done name))

theorem widenedIndex_read {i d} (name : before.IndexLaw i d) :
    ((Include).equation (before.index name)).lower header sortEq =
      some (widenedIndex header sortEq C names root tag namesRead done name) :=
  PointwiseCompiler.EquationReading.lower header sortEq
    (HeaderInclusion.replayObservation header names root tag namesRead
      (equationReading header sortEq C names root done name))

noncomputable def widenedIndex_scope {i d} (name : before.IndexLaw i d) :
    (widenedIndex header sortEq C names root tag namesRead done name).Checked :=
  HeaderInclusion.replayEquation header names root tag namesRead
    (equationReading header sortEq C names root done name) (equationScope header sortEq C names root done name)

private theorem observation_cast {sig : Signature J} {H : Type m} {reader : Names H sig.Operation}
    {i d} {one two : DeclarativeRaw.Named.Equation Var reader i d} (same : one = two)
    (value : two.Checked) :
    HeaderInclusion.indexObservation (same.symm ▸ value : one.Checked) =
      HeaderInclusion.indexObservation value := by
  cases same
  rfl

theorem widenedIndex_exact {i d} (name : before.IndexLaw i d) :
    HeaderInclusion.indexObservation (widenedIndex_scope header sortEq C names root tag namesRead done name) =
      OperationReindex.equation header.signature root (originalIndex header sortEq C names root done name) := by
  have included := HeaderInclusion.checked_index_observation header names root tag namesRead sortEq solver
    Assembly.classical_complete (equationReading header sortEq C names root done name)
    (equationScope header sortEq C names root done name)
    (widenedIndex_scope header sortEq C names root tag namesRead done name)
  exact included.trans (congrArg (OperationReindex.equation header.signature root)
    (observation_cast (equationReading_exact header sortEq C names root done name) _))

noncomputable def widenedCell_scope (name : before.Identity) : (((Include).cell (before.identity name)).lower header).Checked :=
  HeaderInclusion.replayCell header names root tag namesRead (before.identity name)
    (typedCell header sortEq C names root done name)

theorem widenedCell_dimension (name : before.Identity) :
    (header.signature.head (widenedCell_scope header sortEq C names root tag namesRead done name).op.val).cube =
      ((Include).cell (before.identity name)).dimension + 1 :=
  typedCell_dimension header sortEq C names root done name

theorem widenedCell_exact (name : before.Identity) :
    (⟨((Include).cell (before.identity name)).dimension,
        HeaderInclusion.cellObservation (widenedCell_scope header sortEq C names root tag namesRead done name)
          (widenedCell_dimension header sortEq C names root tag namesRead done name)⟩ :
        HeaderInclusion.CellBundle header.signature) =
      HeaderInclusion.reindexCellBundle header.signature root (originalCell header sortEq C names root done name) :=
  rfl

private theorem typedCell_licensed (name : before.Identity) (side : Bool) :
    ((typedCell header sortEq C names root done name).ends side).code.Licensed done.scope.domains C
      (AdaptiveGuards.Writer (done.scope.domains.context (typedCell header sortEq C names root done name).op.val)) := by
  rcases done with ⟨named, read, scope, guards⟩
  obtain ⟨_, _, _, _, shape⟩ := before.lower_exact Before sortEq solver read
  subst named
  exact guards.2.2.2 (name,side)

variable (target : Signature.Domains header.signature)
  (aligned : ∀ op, target.context (OperationReindex.operation header.signature root op) =
    OperationReindex.context header.signature root (done.scope.domains.context op))

include aligned in
theorem widenedIndex_licensed {i d} (name : before.IndexLaw i d) :
    (widenedIndex_scope header sortEq C names root tag namesRead done name).body.code.Licensed target C
      (AdaptiveGuards.Writer (target.context (widenedIndex_scope header sortEq C names root tag namesRead done name).op.val)) := by
  let permissible (equation : Signature.Equation header.signature i d) :=
    equation.result.Licensed target C (AdaptiveGuards.Writer (target.context equation.op))
  apply Eq.mpr (congrArg permissible (widenedIndex_exact header sortEq C names root tag namesRead done name))
  exact AdaptiveGuards.equation_reindex header.signature root done.scope.domains target aligned
    (originalIndex header sortEq C names root done name) (done.guards.2.1 ⟨i,d,sourceIndex header sortEq C names root done name⟩)

include aligned in
theorem widenedCell_licensed (name : before.Identity) (side : Bool) :
    ((widenedCell_scope header sortEq C names root tag namesRead done name).ends side).code.Licensed target C
      (AdaptiveGuards.Writer (target.context (widenedCell_scope header sortEq C names root tag namesRead done name).op.val)) := by
  let prior := typedCell header sortEq C names root done name
  change (OperationReindex.code header.signature root (prior.ends side).code).Licensed target C
    (AdaptiveGuards.Writer (target.context (OperationReindex.operation header.signature root prior.op.val)))
  apply Eq.mpr (congrArg (fun context =>
    (OperationReindex.code header.signature root (prior.ends side).code).Licensed target C
      (AdaptiveGuards.Writer context)) (aligned prior.op.val))
  exact AdaptiveGuards.licensed_reindex header.signature root done.scope.domains target aligned
    (done.scope.domains.context prior.op.val) (prior.ends side).code (typedCell_licensed header sortEq C names root done name side)

end Header

namespace Join

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {Label Var Token U ULabel A B ALabel BLabel : Type m}
  {table : ProfileCompiler.Table Label Var Token U ULabel} {sorts : Names Label J.Obj}
  (header : ProfileCompiler.Table.Checked sorts table) (sortEq : DecidableEq J.Obj)
  (C : DiagramChain.{m,m,m,m} S J)
  (oldNames : Names ALabel A) (newNames : Names BLabel B)
  {oldRoot : A → U} {newRoot : B → U} (split : Partition oldRoot newRoot)
  (oldTag : ALabel → ULabel) (newTag : BLabel → ULabel)
  (oldRead : ∀ name, table.names.lookup (oldTag name) = (oldNames.lookup name).map oldRoot)
  (newRead : ∀ name, table.names.lookup (newTag name) = (newNames.lookup name).map newRoot)

set_option hygiene false in
local notation "Old" => HeaderInclusion.table (target := table) oldNames oldRoot
set_option hygiene false in
local notation "New" => HeaderInclusion.table (target := table) newNames newRoot
set_option hygiene false in
local notation "Before" => HeaderInclusion.checked header oldNames oldRoot
set_option hygiene false in
local notation "After" => HeaderInclusion.checked header newNames newRoot
set_option hygiene false in
local notation "OldIn" => HeaderInclusion.rawInclusion (target := table) oldNames oldRoot oldTag oldRead
set_option hygiene false in
local notation "NewIn" => HeaderInclusion.rawInclusion (target := table) newNames newRoot newTag newRead

variable (old : Body (J := J) Old) (fresh : Body (J := J) New)

/-- The joined raw body carries both disjoint families of laws and no
    other domains. The selected external tape is reused at each root. -/
def body : Body (J := J) table where
  arguments op :=
    split.fold (P := fun root => ∀ choice : (table.declare root).Choice,
      Domains (J := J) table (table.rawLayout ⟨root,choice⟩))
      (fun a choice => (OldIn).domains (old.arguments ⟨a,choice⟩))
      (fun b choice => (NewIn).domains (fresh.arguments ⟨b,choice⟩)) op.1 op.2
  IndexLaw i d := old.IndexLaw i d ⊕ fresh.IndexLaw i d
  index := Sum.elim (fun law => (OldIn).equation (old.index law)) (fun law => (NewIn).equation (fresh.index law))
  Identity := old.Identity ⊕ fresh.Identity
  identity := Sum.elim (fun law => (OldIn).cell (old.identity law)) (fun law => (NewIn).cell (fresh.identity law))

set_option hygiene false in
local notation "Body" => body oldNames newNames split oldTag newTag oldRead newRead old fresh

theorem old_raw_domain (op : (Old).RawOperation) :
    (Body).arguments ((OldIn).apply op) = (OldIn).domains (old.arguments op) := by
  simp only [body, HeaderInclusion.rawInclusion, HeaderInclusion.raw]
  rw [split.fold_left]
  cases op
  rfl

theorem new_raw_domain (op : (New).RawOperation) :
    (Body).arguments ((NewIn).apply op) = (NewIn).domains (fresh.arguments op) := by
  simp only [body, HeaderInclusion.rawInclusion, HeaderInclusion.raw]
  rw [split.fold_right]
  cases op
  rfl

variable (oldRun : CheckedBody Before sortEq C old) (newRun : CheckedBody After sortEq C fresh)

set_option hygiene false in
local notation "WidenOld" => widenedDomain header sortEq C oldNames oldRoot oldTag oldRead oldRun
set_option hygiene false in
local notation "WidenNew" => widenedDomain header sortEq C newNames newRoot newTag newRead newRun
set_option hygiene false in
local notation "OldDomain" => widenedDomain_scope header sortEq C oldNames oldRoot oldTag oldRead oldRun
set_option hygiene false in
local notation "NewDomain" => widenedDomain_scope header sortEq C newNames newRoot newTag newRead newRun

private def arguments (op : header.signature.Operation) :
    (named : DeclarativeRaw.Named.Telescope Var header.names (header.signature.head op).inputs) ×
      DeclarativeRaw.Named.Telescope.Checked named :=
  split.fold (P := fun root => ∀ choice : (header.signature.declare root).Instance,
    (named : DeclarativeRaw.Named.Telescope Var header.names (header.signature.head ⟨root,choice⟩).inputs) ×
      DeclarativeRaw.Named.Telescope.Checked named)
    (fun a choice => ⟨WidenOld ⟨a,choice⟩, OldDomain ⟨a,choice⟩⟩)
    (fun b choice => ⟨WidenNew ⟨b,choice⟩, NewDomain ⟨b,choice⟩⟩) op.1 op.2

set_option hygiene false in
local notation "Arguments" => arguments header sortEq C oldNames newNames split oldTag newTag oldRead newRead old fresh oldRun newRun

private theorem old_argument (op : (Before).signature.Operation) :
    (Arguments (OperationReindex.operation header.signature oldRoot op)) = ⟨WidenOld op, OldDomain op⟩ := by
  rcases op with ⟨root, choice⟩
  change A at root
  change (header.signature.declare (oldRoot root)).Instance at choice
  simp only [arguments, OperationReindex.operation]
  rw [split.fold_left]

private theorem new_argument (op : (After).signature.Operation) :
    (Arguments (OperationReindex.operation header.signature newRoot op)) = ⟨WidenNew op, NewDomain op⟩ := by
  rcases op with ⟨root, choice⟩
  change B at root
  change (header.signature.declare (newRoot root)).Instance at choice
  simp only [arguments, OperationReindex.operation]
  rw [split.fold_right]

set_option hygiene false in
local notation "OldIndex" => widenedIndex header sortEq C oldNames oldRoot oldTag oldRead oldRun
set_option hygiene false in
local notation "NewIndex" => widenedIndex header sortEq C newNames newRoot newTag newRead newRun
set_option hygiene false in
local notation "OldIndexScope" => widenedIndex_scope header sortEq C oldNames oldRoot oldTag oldRead oldRun
set_option hygiene false in
local notation "NewIndexScope" => widenedIndex_scope header sortEq C newNames newRoot newTag newRead newRun

noncomputable def named : DeclarativeRaw.Named.Source Var header.names where
  arguments op := (Arguments op).1
  IndexLaw := (Body).IndexLaw
  index := Sum.elim (fun name => OldIndex name) (fun name => NewIndex name)
  Identity := (Body).Identity
  dimension name := ((Body).identity name).dimension
  identity name := ((Body).identity name).lower header

set_option hygiene false in
local notation "Named" => named header sortEq C oldNames newNames split oldTag newTag oldRead newRead old fresh oldRun newRun

noncomputable def scope : (Named).Scoped where
  arguments op := (Arguments op).2
  indices := fun
    | ⟨_,_,.inl name⟩ => OldIndexScope name
    | ⟨_,_,.inr name⟩ => NewIndexScope name
  cells := fun
    | .inl name => widenedCell_scope header sortEq C oldNames oldRoot oldTag oldRead oldRun name
    | .inr name => widenedCell_scope header sortEq C newNames newRoot newTag newRead newRun name

set_option hygiene false in
local notation "Scope" => scope header sortEq C oldNames newNames split oldTag newTag oldRead newRead old fresh oldRun newRun

theorem scope_old_context (op : (Before).signature.Operation) :
    (Scope).domains.context (OperationReindex.operation header.signature oldRoot op) =
      OperationReindex.context header.signature oldRoot (oldRun.scope.domains.context op) := by
  change (Arguments (OperationReindex.operation header.signature oldRoot op)).2.context = _
  rw [old_argument]
  rfl

theorem scope_new_context (op : (After).signature.Operation) :
    (Scope).domains.context (OperationReindex.operation header.signature newRoot op) =
      OperationReindex.context header.signature newRoot (newRun.scope.domains.context op) := by
  change (Arguments (OperationReindex.operation header.signature newRoot op)).2.context = _
  rw [new_argument]
  rfl

private theorem domain_lower (op : header.signature.Operation) :
    Domains.lower header sortEq solver (header.inputFit op) ((Body).arguments (header.rawOperation op)) =
      some ((Named).arguments op) := by
  rcases op with ⟨root,choice⟩
  rcases split.choose root with ⟨a,rfl⟩ | ⟨b,rfl⟩
  · let before : (Before).signature.Operation := ⟨a,choice⟩
    change Domains.lower header sortEq solver (header.inputFit (OperationReindex.operation header.signature oldRoot before))
      ((Body).arguments ((OldIn).apply ((Before).rawOperation before))) =
        some (Arguments (OperationReindex.operation header.signature oldRoot before)).1
    rw [old_raw_domain, old_argument]
    have fits : header.inputFit (OperationReindex.operation header.signature oldRoot before) = (Before).inputFit before :=
      Subsingleton.elim _ _
    rw [fits]
    exact widenedDomain_read header sortEq C oldNames oldRoot oldTag oldRead oldRun before
  · let after : (After).signature.Operation := ⟨b,choice⟩
    change Domains.lower header sortEq solver (header.inputFit (OperationReindex.operation header.signature newRoot after))
      ((Body).arguments ((NewIn).apply ((After).rawOperation after))) =
        some (Arguments (OperationReindex.operation header.signature newRoot after)).1
    rw [new_raw_domain, new_argument]
    have fits : header.inputFit (OperationReindex.operation header.signature newRoot after) = (After).inputFit after :=
      Subsingleton.elim _ _
    rw [fits]
    exact widenedDomain_read header sortEq C newNames newRoot newTag newRead newRun after

theorem lower : (Body).lower header sortEq solver = some (Named) := by
  apply (Body).lower_replay header sortEq solver Assembly.classical_complete
    (fun op => (Arguments op).1) (fun address => (Named).index address.2.2)
  · exact domain_lower header sortEq C oldNames newNames split oldTag newTag oldRead newRead old fresh oldRun newRun
  · rintro ⟨i,d,name⟩
    cases name with
    | inl name => exact widenedIndex_read header sortEq C oldNames oldRoot oldTag oldRead oldRun name
    | inr name => exact widenedIndex_read header sortEq C newNames newRoot newTag newRead newRun name

/-- All original context guards and signed law evidence transport
    from the two accepted compiler results, with no new guard basis. -/
theorem guards : AdaptiveGuards.Scoped.Conditions (Scope).directShape C := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨root,choice⟩
    rcases split.choose root with ⟨a,rfl⟩ | ⟨b,rfl⟩
    · let before : (Before).signature.Operation := ⟨a,choice⟩
      change AdaptiveGuards.PrefixReads (C := C) (Scope).domains
        ((Scope).domains.context (OperationReindex.operation header.signature oldRoot before))
      rw [scope_old_context]
      exact AdaptiveGuards.prefixes_reindex header.signature oldRoot oldRun.scope.domains (Scope).domains
        (scope_old_context header sortEq C oldNames newNames split oldTag newTag oldRead newRead old fresh oldRun newRun)
        (oldRun.scope.domains.context before) (oldRun.guards.1 before)
    · let after : (After).signature.Operation := ⟨b,choice⟩
      change AdaptiveGuards.PrefixReads (C := C) (Scope).domains
        ((Scope).domains.context (OperationReindex.operation header.signature newRoot after))
      rw [scope_new_context]
      exact AdaptiveGuards.prefixes_reindex header.signature newRoot newRun.scope.domains (Scope).domains
        (scope_new_context header sortEq C oldNames newNames split oldTag newTag oldRead newRead old fresh oldRun newRun)
        (newRun.scope.domains.context after) (newRun.guards.1 after)
  · rintro ⟨i,d,name⟩
    cases name with
    | inl name =>
      exact widenedIndex_licensed header sortEq C oldNames oldRoot oldTag oldRead oldRun
        (Scope).domains (scope_old_context header sortEq C oldNames newNames split oldTag newTag oldRead newRead old fresh oldRun newRun) name
    | inr name =>
      exact widenedIndex_licensed header sortEq C newNames newRoot newTag newRead newRun
        (Scope).domains (scope_new_context header sortEq C oldNames newNames split oldTag newTag oldRead newRead old fresh oldRun newRun) name
  · intro name
    cases name with
    | inl name => exact widenedCell_dimension header sortEq C oldNames oldRoot oldTag oldRead oldRun name
    | inr name => exact widenedCell_dimension header sortEq C newNames newRoot newTag newRead newRun name
  · rintro ⟨name,side⟩
    cases name with
    | inl name =>
      exact widenedCell_licensed header sortEq C oldNames oldRoot oldTag oldRead oldRun
        (Scope).domains (scope_old_context header sortEq C oldNames newNames split oldTag newTag oldRead newRead old fresh oldRun newRun) name side
    | inr name =>
      exact widenedCell_licensed header sortEq C newNames newRoot newTag newRead newRun
        (Scope).domains (scope_new_context header sortEq C oldNames newNames split oldTag newTag oldRead newRead old fresh oldRun newRun) name side

noncomputable def checked : CheckedBody header sortEq C (Body) :=
  ⟨Named, lower header sortEq C oldNames newNames split oldTag newTag oldRead newRead old fresh oldRun newRun,
    Scope, guards header sortEq C oldNames newNames split oldTag newTag oldRead newRead old fresh oldRun newRun⟩

theorem replay :
    AdaptiveSequential.check (Body) C sorts sortEq = some
      ((checked header sortEq C oldNames newNames split oldTag newTag oldRead newRead old fresh oldRun newRun).compile header sortEq C) :=
  (checked header sortEq C oldNames newNames split oldTag newTag oldRead newRead old fresh oldRun newRun).replay header sortEq C

theorem scope_old_index {i d} (name : old.IndexLaw i d) :
    HeaderInclusion.indexObservation ((Scope).indices ⟨i,d,.inl name⟩) =
      OperationReindex.equation header.signature oldRoot (originalIndex header sortEq C oldNames oldRoot oldRun name) :=
  widenedIndex_exact header sortEq C oldNames oldRoot oldTag oldRead oldRun name

theorem scope_new_index {i d} (name : fresh.IndexLaw i d) :
    HeaderInclusion.indexObservation ((Scope).indices ⟨i,d,.inr name⟩) =
      OperationReindex.equation header.signature newRoot (originalIndex header sortEq C newNames newRoot newRun name) :=
  widenedIndex_exact header sortEq C newNames newRoot newTag newRead newRun name

theorem scope_old_cell (name : old.Identity) :
    (⟨(Named).dimension (.inl name), HeaderInclusion.cellObservation ((Scope).cells (.inl name))
      ((guards header sortEq C oldNames newNames split oldTag newTag oldRead newRead old fresh oldRun newRun).2.2.1 (.inl name))⟩ :
      HeaderInclusion.CellBundle header.signature) =
      HeaderInclusion.reindexCellBundle header.signature oldRoot (originalCell header sortEq C oldNames oldRoot oldRun name) :=
  widenedCell_exact header sortEq C oldNames oldRoot oldTag oldRead oldRun name

theorem scope_new_cell (name : fresh.Identity) :
    (⟨(Named).dimension (.inr name), HeaderInclusion.cellObservation ((Scope).cells (.inr name))
      ((guards header sortEq C oldNames newNames split oldTag newTag oldRead newRead old fresh oldRun newRun).2.2.1 (.inr name))⟩ :
      HeaderInclusion.CellBundle header.signature) =
      HeaderInclusion.reindexCellBundle header.signature newRoot (originalCell header sortEq C newNames newRoot newRun name) :=
  widenedCell_exact header sortEq C newNames newRoot newTag newRead newRun name

end Join

section Reuse

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {Label Var Token Root RootLabel : Type m}
  {first next : ProfileCompiler.Table Label Var Token Root RootLabel}
  {sorts : Names Label J.Obj} {sortEq : DecidableEq J.Obj} {C : DiagramChain.{m,m,m,m} S J}

def CheckedBody.castTable (same : first = next)
    {before : ProfileCompiler.Table.Checked sorts first} {after : ProfileCompiler.Table.Checked sorts next}
    (checked : cast (congrArg (ProfileCompiler.Table.Checked sorts) same) before = after)
    {body : Body (J := J) first} (done : CheckedBody before sortEq C body) :
    CheckedBody after sortEq C (cast (congrArg (Body (J := J)) same) body) := by
  cases same
  cases checked
  exact done

theorem carried_indexType (same : first = next) (body : Body (J := J) first) (i : J.Obj) (d : Nat) :
    (cast (congrArg (Body (J := J)) same) body).IndexLaw i d = body.IndexLaw i d := by
  cases same
  rfl

theorem carried_cellType (same : first = next) (body : Body (J := J) first) :
    (cast (congrArg (Body (J := J)) same) body).Identity = body.Identity := by
  cases same
  rfl

private theorem carried_equation {U ULabel : Type m} {target : ProfileCompiler.Table Label Var Token U ULabel}
    (same : first = next) (inclusion : RawInclusion next target) (body : Body (J := J) first)
    {i d} (name : body.IndexLaw i d) :
    inclusion.equation ((cast (congrArg (Body (J := J)) same) body).index
      (cast (carried_indexType same body i d).symm name)) =
      (inclusion.retagSource same.symm).equation (body.index name) := by
  cases same
  rfl

private theorem carried_identity {U ULabel : Type m} {target : ProfileCompiler.Table Label Var Token U ULabel}
    (same : first = next) (inclusion : RawInclusion next target) (body : Body (J := J) first)
    (name : body.Identity) :
    inclusion.cell ((cast (congrArg (Body (J := J)) same) body).identity
      (cast (carried_cellType same body).symm name)) =
      (inclusion.retagSource same.symm).cell (body.identity name) := by
  cases same
  rfl

end Reuse

namespace Printed

open PrintedHeaderAppend

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {Label Var Token Left Right : Type m} {n k : Nat}
  [DecidableEq Var] [DecidableEq Token] [DecidableEq Left] [DecidableEq Right]
  (first : Header Label Var Token Left n) (next : Header Label Var Token Right k)
  {sorts : Names Label J.Obj} {sortEq : DecidableEq J.Obj} {C : DiagramChain.{m,m,m,m} S J}
  {oldBody : Body (J := J) first.lower.table} {newBody : Body (J := J) next.lower.table}
  (old : AdaptiveSequential.Compiled C sorts sortEq oldBody)
  (fresh : AdaptiveSequential.Compiled C sorts sortEq newBody)

set_option hygiene false in
local notation "Joined" => (PrintedHeaderAppend.append first next).lower.table
set_option hygiene false in
local notation "JointHeader" => PrintedHeaderAppend.checked first next sorts old.headers fresh.headers

def oldRestricted : Body (J := J) (HeaderInclusion.table (target := Joined) first.lower.table.names (oldPosition k)) :=
  cast (congrArg (Body (J := J)) (old_table first next)) oldBody

def newRestricted : Body (J := J) (HeaderInclusion.table (target := Joined) next.lower.table.names (newPosition n)) :=
  cast (congrArg (Body (J := J)) (new_table first next)) newBody

def oldCheck : CheckedBody (HeaderInclusion.checked (JointHeader) first.lower.table.names (oldPosition k)) sortEq C
    (oldRestricted first next (oldBody := oldBody)) :=
  (CheckedBody.ofCompiled sortEq C old).castTable (old_table first next)
    (oldAgreement first next sorts old.headers fresh.headers).headerEq

def newCheck : CheckedBody (HeaderInclusion.checked (JointHeader) next.lower.table.names (newPosition n)) sortEq C
    (newRestricted first next (newBody := newBody)) :=
  (CheckedBody.ofCompiled sortEq C fresh).castTable (new_table first next)
    (newAgreement first next sorts old.headers fresh.headers).headerEq

/-- The raw joint body uses exactly the bodies of the two previously
    accepted printed packages, along the actual ordinal append. -/
def body : Body (J := J) Joined :=
  Join.body first.lower.table.names next.lower.table.names (ordinalPartition n k) Sum.inl Sum.inr
    (old_lookup first next) (new_lookup first next) (oldRestricted first next (oldBody := oldBody)) (newRestricted first next (newBody := newBody))

noncomputable def compiled : AdaptiveSequential.Compiled C sorts sortEq (body first next (oldBody := oldBody) (newBody := newBody)) :=
  (Join.checked (JointHeader) sortEq C first.lower.table.names next.lower.table.names (ordinalPartition n k)
    Sum.inl Sum.inr (old_lookup first next) (new_lookup first next)
    (oldRestricted first next (oldBody := oldBody)) (newRestricted first next (newBody := newBody)) (oldCheck first next old fresh) (newCheck first next old fresh)).compile
    (JointHeader) sortEq C

theorem replay :
    AdaptiveSequential.check (body first next (oldBody := oldBody) (newBody := newBody)) C sorts sortEq = some (compiled first next old fresh) :=
  AdaptiveSequential.check_replay _ (compiled first next old fresh)

/-- The original raw addressed law names enter the two sides of the
    joined sum, with the same sort and cube profile. -/
def oldIndex {i d} (name : oldBody.IndexLaw i d) : (body first next (oldBody := oldBody) (newBody := newBody)).IndexLaw i d :=
  Sum.inl (cast (carried_indexType (old_table first next) oldBody i d).symm name)

def newIndex {i d} (name : newBody.IndexLaw i d) : (body first next (oldBody := oldBody) (newBody := newBody)).IndexLaw i d :=
  Sum.inr (cast (carried_indexType (new_table first next) newBody i d).symm name)

def oldCell (name : oldBody.Identity) : (body first next (oldBody := oldBody) (newBody := newBody)).Identity :=
  Sum.inl (cast (carried_cellType (old_table first next) oldBody).symm name)

def newCell (name : newBody.Identity) : (body first next (oldBody := oldBody) (newBody := newBody)).Identity :=
  Sum.inr (cast (carried_cellType (new_table first next) newBody).symm name)

theorem old_raw_index {i d} (name : oldBody.IndexLaw i d) :
    (body first next (oldBody := oldBody) (newBody := newBody)).index (oldIndex first next name) =
      (oldInclusion first next).equation (oldBody.index name) :=
  carried_equation (old_table first next) _ oldBody name

theorem new_raw_index {i d} (name : newBody.IndexLaw i d) :
    (body first next (oldBody := oldBody) (newBody := newBody)).index (newIndex first next name) =
      (newInclusion first next).equation (newBody.index name) :=
  carried_equation (new_table first next) _ newBody name

theorem old_raw_cell (name : oldBody.Identity) :
    (body first next (oldBody := oldBody) (newBody := newBody)).identity (oldCell first next name) =
      (oldInclusion first next).cell (oldBody.identity name) :=
  carried_identity (old_table first next) _ oldBody name

theorem new_raw_cell (name : newBody.Identity) :
    (body first next (oldBody := oldBody) (newBody := newBody)).identity (newCell first next name) =
      (newInclusion first next).cell (newBody.identity name) :=
  carried_identity (new_table first next) _ newBody name

private def imageCover {A B : Type m} (old : FiniteNamedCompiler.Cover A)
    (move : A → B) (onto : ∀ b, ∃ a, move a = b) : FiniteNamedCompiler.Cover B :=
  ⟨old.entries.map move, fun value =>
    let ⟨point, same⟩ := onto value
    List.mem_map.mpr ⟨point, old.covers point, same⟩⟩

private theorem undoCast {A B : Type m} (equal : A = B) (value : A) :
    cast equal.symm (cast equal value) = value := by
  cases equal
  rfl

/-- All finite covers for the actual appended body are generated
    from its printed roots and the two original law-address tables. -/
def layouts (earlier : FiniteRawScope.WrittenLayouts oldBody) (later : FiniteRawScope.WrittenLayouts newBody) :
    FiniteRawScope.WrittenLayouts (body first next (oldBody := oldBody) (newBody := newBody)) where
  roots := ConstructorOperands.Layout.ordinal (n+k)
  binders op := (((PrintedHeaderAppend.append first next).lower).declarations op).layouts
  indices := imageCover (earlier.indices.sum later.indices)
    (fun law => match law with
      | .inl ⟨i,d,name⟩ => ⟨i,d,oldIndex first next (newBody := newBody) name⟩
      | .inr ⟨i,d,name⟩ => ⟨i,d,newIndex first next (oldBody := oldBody) name⟩) (by
      rintro ⟨i,d,name⟩
      cases name with
      | inl a =>
        let same := carried_indexType (old_table first next) oldBody i d
        refine ⟨.inl ⟨i,d,cast same a⟩, ?_⟩
        exact congrArg (fun value => (⟨i,d,.inl value⟩ :
          (q : J.Obj) × (t : Nat) × (body first next (oldBody := oldBody) (newBody := newBody)).IndexLaw q t)) (undoCast same a)
      | inr a =>
        let same := carried_indexType (new_table first next) newBody i d
        refine ⟨.inr ⟨i,d,cast same a⟩, ?_⟩
        exact congrArg (fun value => (⟨i,d,.inr value⟩ :
          (q : J.Obj) × (t : Nat) × (body first next (oldBody := oldBody) (newBody := newBody)).IndexLaw q t)) (undoCast same a))
  cells := imageCover (earlier.cells.sum later.cells)
    (Sum.elim (oldCell first next (newBody := newBody)) (newCell first next (oldBody := oldBody))) (by
      rintro (old | fresh)
      · let same := carried_cellType (old_table first next) oldBody
        exact ⟨.inl (cast same old), congrArg Sum.inl (undoCast same old)⟩
      · let same := carried_cellType (new_table first next) newBody
        exact ⟨.inr (cast same fresh), congrArg Sum.inr (undoCast same fresh)⟩)

theorem finite_replay (earlier : FiniteRawScope.WrittenLayouts oldBody) (later : FiniteRawScope.WrittenLayouts newBody)
    (arrows : ∀ i j, DecidableEq (J.Hom i j)) :
    (layouts first next earlier later).compile C sorts sortEq arrows = some (compiled first next old fresh) :=
  ((layouts first next earlier later).compile_exact C sorts sortEq arrows).trans
    (replay first next old fresh)

end Printed

section Sparse

open NumericWrittenBody.SparseWrittenDomains (TextModule)

variable {Label Var Token Left Right : Type m} {n k : Nat} {S : DirectedStages.{m}}
  [DecidableEq Label] [DecidableEq Var] [DecidableEq Token] [DecidableEq Left] [DecidableEq Right]
  (first : Header Label Var Token Left n) (next : Header Label Var Token Right k)
  (raw : NumericSortCompiler.Table Label)
  (chain : ∀ bounded laws, DiagramChain.{m,m,m,m} S ((raw.restore bounded).category laws))
  {oldText : TextModule (Label := Label) (Var := Var) (Token := Token) (Root := Left)}
  {newText : TextModule (Label := Label) (Var := Var) (Token := Token) (Root := Right)}
  (old : raw.Resolved (oldText.resolve first raw) chain)
  (fresh : raw.Resolved (newText.resolve next raw) chain)

set_option hygiene false in
local notation "Category" => (raw.restore old.bounded).category old.law
set_option hygiene false in
local notation "Sorting" => raw.restore old.bounded

/-- Finite compilation of the disjoint qualified joint body. All
    root and law covers, sort comparisons, and arrow comparisons
    come from the actual source results. -/
def compileSparse :
    Option (AdaptiveSequential.Compiled (chain old.bounded old.law) (Sorting).sortReader (Sorting).sortEquality
      (Printed.body first next (oldBody := old.source.lower.body) (newBody := fresh.source.lower.body))) :=
  (Printed.layouts (J := (Category)) first next old.source.lower.layouts fresh.source.lower.layouts).compile
    (chain old.bounded old.law) (Sorting).sortReader (Sorting).sortEquality (Sorting).arrowEquality

theorem compileSparse_replay :
    compileSparse first next raw chain old fresh =
      some (Printed.compiled (J := (Category)) first next old.compiled fresh.compiled) :=
  Printed.finite_replay (J := (Category)) first next old.compiled fresh.compiled
    old.source.lower.layouts fresh.source.lower.layouts (Sorting).arrowEquality

end Sparse

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrintedRawCompiler.PrintedBodyAppend
