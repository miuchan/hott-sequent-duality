import CubicalSignatureAppendDomainCommutation

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendCommutation

open BoundSides (CubeSub)
open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names Raw)
open Signature (Code)

universe m u v w

variable {J : SortCategory.{m,m}} {SortLabel VarLabel Token Old New OldLabel NewLabel : Type m}
  {old : Table SortLabel VarLabel Token Old OldLabel} {new : Table SortLabel VarLabel Token New NewLabel}
  {sorts : Names SortLabel J.Obj} (before : Table.Checked sorts old) (after : Table.Checked sorts new)

local notation "Joined" => Table.appendChecked old new sorts before after
local notation "Inject" => Table.oldTyped old new sorts before after
local notation "SendRef" => Table.sendReference before after
local notation "RecoverRef" => Table.recoverReference before after

private theorem lookup_unique {Label Op : Type m} (lookup : Names Label Op) {label}
    (first next : lookup.Reference label) : first = next :=
  Subtype.ext (Option.some.inj (((lookup.exact _ _).mpr first.property).symm.trans
    ((lookup.exact _ _).mpr next.property)))

private theorem earlier_raw_at {label : Table.HeadName (RootLabel := OldLabel) (Token := Token)}
    (ref : before.names.Reference label) :
    (Table.oldReference old new ((Joined).rawReference (SendRef ref))).val = before.rawReference ref :=
  (congrArg (fun found => (Table.oldReference old new found).val) (Table.raw_reference_old before after ref)).trans
    (Table.oldReference_send old new (before.rawReference ref))

def namedCell {d : Nat} (body : DeclarativeRaw.Named.Cell VarLabel before.names d) :
    DeclarativeRaw.Named.Cell VarLabel (Joined).names d where
  subject := Table.oldName body.subject
  names := Table.originalNames before after body.names
  endpoint ref side := namedTerm before after (body.endpoint (RecoverRef ref).val side)

private theorem cells_eq
    {label : Table.HeadName (RootLabel := OldLabel ⊕ NewLabel) (Token := Token)}
    {names names' : ∀ r : (Joined).names.Reference label, Names VarLabel ((Joined).signature.head r.val).inputs.scope.Variable}
    {ends ends' : (Joined).names.Reference label → Bool → Raw VarLabel (Joined).names}
    {d : Nat} (nr : names = names') (er : ends = ends') :
    (⟨label, names, ends⟩ : DeclarativeRaw.Named.Cell VarLabel (Joined).names d) = ⟨label, names', ends'⟩ := by
  cases nr
  cases er
  rfl

/-- Lowering preserves the written endpoints and lexical environment
    of each original cell. -/
theorem cell_lower_commutes (raw : Cell (J := J) old) :
    (raw.embed old new).lower (Joined) = namedCell before after (raw.lower before) := by
  apply cells_eq before after
  · funext widened
    let oldRef := (RecoverRef widened).val
    have stable : ((raw.embed old new).lower (Joined)).names (SendRef oldRef) =
        (namedCell before after (raw.lower before)).names (SendRef oldRef) :=
      (Table.raw_bindings_old before after raw.names oldRef).trans
        (Table.originalNames_send before after (raw.lower before).names oldRef).symm
    exact Table.send_recover before after widened ▸ stable
  · funext widened side
    let oldRef := (RecoverRef widened).val
    have stable : ((raw.embed old new).lower (Joined)).endpoint (SendRef oldRef) side =
        (namedCell before after (raw.lower before)).endpoint (SendRef oldRef) side := by
      change (((raw.endpoint (Table.oldReference old new ((Joined).rawReference (SendRef oldRef))).val side).embed old new).lower (Joined)) =
        namedTerm before after ((raw.endpoint (before.rawReference (RecoverRef (SendRef oldRef)).val) side).lower before)
      rw [earlier_raw_at, Table.recover_send]
      exact lower_embed before after _
    exact Table.send_recover before after widened ▸ stable

def namedEquation {i : J.Obj} {d : Nat} (body : DeclarativeRaw.Named.Equation VarLabel before.names i d) :
    DeclarativeRaw.Named.Equation VarLabel (Joined).names i d where
  subject := Table.oldName body.subject
  face ref := congrArg (fun op => ((Joined).signature.head op).cube) (RecoverRef ref).property ▸
    body.face (RecoverRef ref).val
  arrow ref := congrArg (fun op => ((Joined).signature.head op).sort) (RecoverRef ref).property ▸
    body.arrow (RecoverRef ref).val
  names := Table.originalNames before after body.names
  rhs ref := namedTerm before after (body.rhs (RecoverRef ref).val)

private theorem value_at_reference {A : Type u} {Profile : Type v} {Value : Profile → Type w}
    (profile : A → Profile) (values : ∀ a, Value (profile a)) {first next : A}
    (same : first = next) (retag : profile first = profile next) :
    retag ▸ values first = values next := by
  cases same
  rfl

theorem namedEquation_face_send {i : J.Obj} {d : Nat}
    (body : DeclarativeRaw.Named.Equation VarLabel before.names i d) (ref : before.names.Reference body.subject) :
    (namedEquation before after body).face (SendRef ref) = body.face ref :=
  value_at_reference (Value := fun dim => CubeSub dim d)
    (fun (r : before.names.Reference body.subject) => (before.signature.head r.val).cube) body.face (Table.recover_send before after ref)
    (congrArg (fun op => ((Joined).signature.head op).cube) (RecoverRef (SendRef ref)).property)

theorem namedEquation_arrow_send {i : J.Obj} {d : Nat}
    (body : DeclarativeRaw.Named.Equation VarLabel before.names i d) (ref : before.names.Reference body.subject) :
    (namedEquation before after body).arrow (SendRef ref) = body.arrow ref :=
  value_at_reference (Value := fun sort => J.Hom sort i)
    (fun (r : before.names.Reference body.subject) => (before.signature.head r.val).sort) body.arrow (Table.recover_send before after ref)
    (congrArg (fun op => ((Joined).signature.head op).sort) (RecoverRef (SendRef ref)).property)

private theorem equations_eq
    {label : Table.HeadName (RootLabel := OldLabel ⊕ NewLabel) (Token := Token)}
    {i : J.Obj} {d : Nat}
    {faces faces' : ∀ r : (Joined).names.Reference label, CubeSub ((Joined).signature.head r.val).cube d}
    {arrows arrows' : ∀ r : (Joined).names.Reference label, J.Hom ((Joined).signature.head r.val).sort i}
    {names names' : ∀ r : (Joined).names.Reference label, Names VarLabel ((Joined).signature.head r.val).inputs.scope.Variable}
    {rhs rhs' : (Joined).names.Reference label → Raw VarLabel (Joined).names}
    (fr : faces = faces') (ar : arrows = arrows') (nr : names = names') (rr : rhs = rhs') :
    (⟨label, faces, arrows, names, rhs⟩ : DeclarativeRaw.Named.Equation VarLabel (Joined).names i d) =
      ⟨label, faces', arrows', names', rhs'⟩ := by
  cases fr
  cases ar
  cases nr
  cases rr
  rfl

variable (sortEq : DecidableEq J.Obj)

-- Display the selected observation without relying on the internal proof
-- term of the reference equality in the independent body checker.
private noncomputable def observed {Roots Labels : Type m}
    {table : Table SortLabel VarLabel Token Roots Labels} {i : J.Obj} {d : Nat} (header : Table.Checked sorts table)
    (raw : Equation table i d) (first : header.names.Reference raw.subject)
    (fits : raw.observe.Checked (header.signature.head first.val).sort (header.signature.head first.val).cube) :
    DeclarativeRaw.Named.Equation VarLabel header.names i d where
  subject := raw.subject
  face ref := congrArg (fun op => (header.signature.head op).cube) (congrArg Subtype.val (lookup_unique header.names first ref)) ▸ fits.restrict
  arrow ref := congrArg (fun op => (header.signature.head op).sort) (congrArg Subtype.val (lookup_unique header.names first ref)) ▸ fits.project
  names ref := (header.inputFit ref.val).bindings (raw.names (header.rawReference ref))
  rhs ref := (raw.rhs (header.rawReference ref)).lower header

private theorem observational_read {Roots Labels : Type m}
    {table : Table SortLabel VarLabel Token Roots Labels} {i : J.Obj} {d : Nat} (header : Table.Checked sorts table)
    (raw : Equation table i d) (first : header.names.Reference raw.subject)
    (fits : raw.observe.Checked (header.signature.head first.val).sort (header.signature.head first.val).cube) :
    raw.lower header sortEq = some (observed header raw first fits) := by
  unfold Equation.lower
  rw [header.names.read_exact first]
  change (raw.observe.check sortEq _ _).map _ = _
  rw [raw.observe.check_replay sortEq fits]
  rfl

private theorem equation_at_selected {i : J.Obj} {d : Nat} (raw : Equation old i d)
    (chosen : before.names.Reference raw.subject)
    (read : raw.observe.Checked (before.signature.head chosen.val).sort (before.signature.head chosen.val).cube) :
    (raw.embed old new).lower (Joined) sortEq = some (namedEquation before after (observed before raw chosen read)) := by
  refine (observational_read sortEq (Joined) (raw.embed old new) (SendRef chosen) read).trans ?_
  apply congrArg some
  apply equations_eq before after
  · funext ref
    have same := lookup_unique (Joined).names (SendRef chosen) ref
    cases same
    change read.restrict = _
    exact (namedEquation_face_send before after (observed before raw chosen read) chosen).symm
  · funext ref
    have same := lookup_unique (Joined).names (SendRef chosen) ref
    cases same
    change read.project = _
    exact (namedEquation_arrow_send before after (observed before raw chosen read) chosen).symm
  · funext ref
    have same := lookup_unique (Joined).names (SendRef chosen) ref
    cases same
    exact (Table.raw_bindings_old before after raw.names chosen).trans
      (Table.originalNames_send before after (observed before raw chosen read).names chosen).symm
  · funext ref
    have same := lookup_unique (Joined).names (SendRef chosen) ref
    cases same
    change ((raw.rhs (Table.oldReference old new ((Joined).rawReference (SendRef chosen))).val).embed old new).lower
      (Joined) = namedTerm before after ((raw.rhs (before.rawReference (RecoverRef (SendRef chosen)).val)).lower before)
    rw [earlier_raw_at, Table.recover_send]
    exact lower_embed before after _

/-- A successfully lowered original observation has the exact named
    widening. In particular it retains the actual signed map. -/
theorem equation_lower_replay {i : J.Obj} {d : Nat} (raw : Equation old i d)
    (named : DeclarativeRaw.Named.Equation VarLabel before.names i d)
    (read : raw.lower before sortEq = some named) :
    (raw.embed old new).lower (Joined) sortEq = some (namedEquation before after named) := by
  unfold Equation.lower at read
  cases chosen : before.names.read raw.subject with
  | none =>
    rw [chosen] at read
    cases read
  | some ref =>
    rw [chosen] at read
    change (raw.observe.check sortEq (before.signature.head ref.val).sort (before.signature.head ref.val).cube).map _ =
      some named at read
    obtain ⟨shape, _, exactScope⟩ := Option.map_eq_some_iff.mp read
    have found : observed before raw ref shape = named := exactScope
    subst named
    exact equation_at_selected before after sortEq raw ref shape

def checkedEquation {i : J.Obj} {d : Nat}
    {body : DeclarativeRaw.Named.Equation VarLabel before.names i d} (original : body.Checked) :
    (namedEquation before after body).Checked := by
  refine ⟨SendRef original.op, ⟨code before after original.body.code, ?_⟩⟩
  have bindings := Table.originalNames_send before after body.names original.op
  have expression : (namedEquation before after body).rhs (SendRef original.op) =
      namedTerm before after (body.rhs original.op) :=
    congrArg (fun ref => namedTerm before after (body.rhs ref)) (Table.recover_send before after original.op)
  rw [expression]
  change DeclarativeRaw.Named.Reads (Table.originalNames before after body.names (SendRef original.op)) _ _
  rw [bindings]
  exact named_reads before after original.body.read

def checkedCell {d : Nat} {body : DeclarativeRaw.Named.Cell VarLabel before.names d} (original : body.Checked) :
    (namedCell before after body).Checked := by
  refine ⟨SendRef original.op, fun side => ⟨code before after (original.ends side).code, ?_⟩⟩
  have bindings := Table.originalNames_send before after body.names original.op
  have expression : (namedCell before after body).endpoint (SendRef original.op) side =
      namedTerm before after (body.endpoint original.op side) :=
    congrArg (fun ref => namedTerm before after (body.endpoint ref side)) (Table.recover_send before after original.op)
  rw [expression]
  change DeclarativeRaw.Named.Reads (Table.originalNames before after body.names (SendRef original.op)) _ _
  rw [bindings]
  exact named_reads before after (original.ends side).read

variable (solver : Assembly.{m})

include sortEq in
/-- The actual compiled equation is uniquely the widening of the old
    checked equation, including the typed right-hand side. -/
theorem scoped_equation_exact (complete : solver.Complete) {i : J.Obj} {d : Nat}
    {body : DeclarativeRaw.Named.Equation VarLabel before.names i d}
    (original : body.Checked) (actual : (namedEquation before after body).Checked) :
    actual = checkedEquation before after original :=
  Option.some.inj (((namedEquation before after body).check_replay sortEq solver complete actual).symm.trans
    ((namedEquation before after body).check_replay sortEq solver complete (checkedEquation before after original)))

include sortEq in
/-- Both actual checked endpoints of the widened cell are exactly the
    widened compiled endpoints of the original cell. -/
theorem scoped_cell_exact (complete : solver.Complete) {d : Nat}
    {body : DeclarativeRaw.Named.Cell VarLabel before.names d}
    (original : body.Checked) (actual : (namedCell before after body).Checked) :
    actual = checkedCell before after original :=
  Option.some.inj (((namedCell before after body).check_replay sortEq solver complete actual).symm.trans
    ((namedCell before after body).check_replay sortEq solver complete (checkedCell before after original)))

include sortEq in
private theorem scoped_equation_fields (complete : solver.Complete) {i : J.Obj} {d : Nat}
    {body : DeclarativeRaw.Named.Equation VarLabel before.names i d}
    {widened : DeclarativeRaw.Named.Equation VarLabel (Joined).names i d}
    (agrees : widened = namedEquation before after body)
    (original : body.Checked) (actual : widened.Checked) :
    actual.op.val = Inject original.op.val ∧
      HEq actual.body.code (code before after original.body.code) := by
  cases agrees
  have same := scoped_equation_exact before after sortEq solver complete original actual
  cases same
  exact ⟨rfl, HEq.rfl⟩

include sortEq in
private theorem scoped_cell_fields (complete : solver.Complete) {d : Nat}
    {body : DeclarativeRaw.Named.Cell VarLabel before.names d}
    {widened : DeclarativeRaw.Named.Cell VarLabel (Joined).names d}
    (agrees : widened = namedCell before after body)
    (original : body.Checked) (actual : widened.Checked) :
    actual.op.val = Inject original.op.val ∧
      ∀ side, HEq (actual.ends side).code (code before after (original.ends side).code) := by
  cases agrees
  have same := scoped_cell_exact before after sortEq solver complete original actual
  cases same
  exact ⟨rfl, fun _ => HEq.rfl⟩

/-- The original written index law occurs in both actual whole-source
    readings. The selected head and typed result code are exactly the
    widened original values. -/
theorem original_index_law (complete : solver.Complete)
    (raw : Body (J := J) old) (additions : Additions (J := J) old new)
    {original : DeclarativeRaw.Named.Source VarLabel before.names}
    {widened : DeclarativeRaw.Named.Source VarLabel (Joined).names}
    (oldRead : raw.lower before sortEq solver = some original)
    (joinedRead : (Body.append old new raw additions).lower (Joined) sortEq solver = some widened)
    (oldScope : original.Scoped) (joinedScope : widened.Scoped)
    {i : J.Obj} {d : Nat} (law : raw.IndexLaw i d) :
    ∃ first : original.IndexLaw i d, ∃ next : widened.IndexLaw i d,
      (raw.index law).lower before sortEq = some (original.index first) ∧
      widened.index next = namedEquation before after (original.index first) ∧
      (joinedScope.indices ⟨i,d,next⟩).op.val = Inject (oldScope.indices ⟨i,d,first⟩).op.val ∧
      HEq (joinedScope.indices ⟨i,d,next⟩).body.code (code before after (oldScope.indices ⟨i,d,first⟩).body.code) := by
  obtain ⟨originalArgs, originalLaws, _, eachOld, oldEq⟩ := raw.lower_exact before sortEq solver oldRead
  obtain ⟨joinedArgs, joinedLaws, _, eachJoined, joinedEq⟩ :=
    (Body.append old new raw additions).lower_exact (Joined) sortEq solver joinedRead
  subst original
  subst widened
  let left := originalLaws ⟨i, d, law⟩
  let right := joinedLaws ⟨i, d, Sum.inl law⟩
  have replayed := equation_lower_replay before after sortEq (raw.index law) left (eachOld ⟨i,d,law⟩)
  have widenedEq : right = namedEquation before after left :=
    Option.some.inj ((eachJoined ⟨i, d, Sum.inl law⟩).symm.trans replayed)
  exact ⟨law, Sum.inl law, eachOld ⟨i,d,law⟩, widenedEq,
    scoped_equation_fields before after sortEq solver complete widenedEq
      (oldScope.indices ⟨i,d,law⟩) (joinedScope.indices ⟨i,d,Sum.inl law⟩)⟩

/-- An original cell in the joined scoped package retains its dimension
    and the exact compiled code on each original named endpoint. -/
theorem original_cell_laws (complete : solver.Complete)
    (raw : Body (J := J) old) (additions : Additions (J := J) old new)
    {original : DeclarativeRaw.Named.Source VarLabel before.names}
    {widened : DeclarativeRaw.Named.Source VarLabel (Joined).names}
    (oldRead : raw.lower before sortEq solver = some original)
    (joinedRead : (Body.append old new raw additions).lower (Joined) sortEq solver = some widened)
    (oldScope : original.Scoped) (joinedScope : widened.Scoped)
    (cell : raw.Identity) :
    ∃ first : original.Identity, ∃ next : widened.Identity,
      original.dimension first = (raw.identity cell).dimension ∧
      widened.dimension next = (raw.identity cell).dimension ∧
      HEq (original.identity first) ((raw.identity cell).lower before) ∧
      HEq (widened.identity next) (namedCell before after (original.identity first)) ∧
      (joinedScope.cells next).op.val = Inject (oldScope.cells first).op.val ∧
      ∀ side, HEq ((joinedScope.cells next).ends side).code (code before after ((oldScope.cells first).ends side).code) := by
  obtain ⟨originalArgs, originalLaws, _, _, oldEq⟩ := raw.lower_exact before sortEq solver oldRead
  obtain ⟨joinedArgs, joinedLaws, _, _, joinedEq⟩ :=
    (Body.append old new raw additions).lower_exact (Joined) sortEq solver joinedRead
  subst original
  subst widened
  have same := cell_lower_commutes before after (raw.identity cell)
  exact ⟨cell, Sum.inl cell, rfl, rfl, HEq.rfl, heq_of_eq same,
    scoped_cell_fields before after sortEq solver complete same (oldScope.cells cell)
      (joinedScope.cells (Sum.inl cell))⟩

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendCommutation
