import CubicalSignatureAppendLawCommutation

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction

open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)

universe m

variable {J : SortCategory.{m,m}} {SortLabel VarLabel Token Old New OldLabel NewLabel : Type m}
  {old : Table SortLabel VarLabel Token Old OldLabel} {new : Table SortLabel VarLabel Token New NewLabel}
  {sorts : Names SortLabel J.Obj} (before : Table.Checked sorts old) (after : Table.Checked sorts new)

local notation "Joined" => Table.appendChecked old new sorts before after
local notation "OldHead" => Table.oldTyped old new sorts before after

def newTyped (op : after.signature.Operation) : (Joined).signature.Operation :=
  ⟨Sum.inr op.1, op.2⟩

local notation "NewHead" => newTyped before after

theorem rawOperation_new (op : after.signature.Operation) :
    (Joined).rawOperation (NewHead op) = Table.newRaw old new (after.rawOperation op) := by
  let root := op.1
  let read := (after.interleaved.decode op).2
  have structural : (Joined).alignment (Sum.inr root) = after.alignment root := Subsingleton.elim _ _
  change (⟨Sum.inr root, ((Joined).alignment (Sum.inr root)).decode read⟩ : (Table.append old new).RawOperation) =
    ⟨Sum.inr root, (after.alignment root).decode read⟩
  exact congrArg (fun aligning => (⟨Sum.inr root, aligning.decode read⟩ : (Table.append old new).RawOperation)) structural

variable (additions : Additions (J := J) old new)

noncomputable def newDomain (op : after.signature.Operation) :
    Domains (J := J) (Table.append old new) ((Table.append old new).rawLayout ((Joined).rawOperation (NewHead op))) :=
  let address := (congrArg (Table.append old new).rawLayout (rawOperation_new before after op)).symm
  address ▸ additions.arguments (after.rawOperation op)

private theorem arguments_at_new (oldBody : Body (J := J) old)
    (op : new.RawOperation) {widened : (Table.append old new).RawOperation}
    (same : widened = Table.newRaw old new op) :
    (Body.append old new oldBody additions).arguments widened =
      (congrArg (Table.append old new).rawLayout same).symm ▸ additions.arguments op := by
  subst widened
  rcases op with ⟨root, label⟩
  rfl

theorem newDomain_eq (oldBody : Body (J := J) old) (op : after.signature.Operation) :
    (Body.append old new oldBody additions).arguments ((Joined).rawOperation (NewHead op)) =
      newDomain before after additions op :=
  arguments_at_new additions oldBody (after.rawOperation op) (rawOperation_new before after op)

variable (sortEq : DecidableEq J.Obj) (solver : Assembly.{m})

/-- Evidence for the genuinely new declarations, read in the actual
    widened signature. A new law may refer to old or new operations. -/
structure NewRead where
  domain : ∀ op : after.signature.Operation,
    DeclarativeRaw.Named.Telescope VarLabel (Joined).names ((Joined).signature.head (NewHead op)).inputs
  domainLower : ∀ op, Domains.lower (Joined) sortEq solver ((Joined).inputFit (NewHead op))
    (newDomain before after additions op) = some (domain op)
  domainScope : ∀ op, DeclarativeRaw.Named.Telescope.Checked (domain op)
  equation : ∀ entry : (i : J.Obj) × (d : Nat) × additions.IndexLaw i d,
    DeclarativeRaw.Named.Equation VarLabel (Joined).names entry.1 entry.2.1
  equationLower : ∀ entry, (additions.index entry.2.2).lower (Joined) sortEq = some (equation entry)
  equationScope : ∀ entry, (equation entry).Checked
  cellScope : ∀ name : additions.Identity, ((additions.identity name).lower (Joined)).Checked

namespace NewRead

structure DomainResult (op : after.signature.Operation) where
  named : DeclarativeRaw.Named.Telescope VarLabel (Joined).names ((Joined).signature.head (NewHead op)).inputs
  lowered : Domains.lower (Joined) sortEq solver ((Joined).inputFit (NewHead op))
    (newDomain before after additions op) = some named
  checked : DeclarativeRaw.Named.Telescope.Checked named

structure EquationResult (entry : (i : J.Obj) × (d : Nat) × additions.IndexLaw i d) where
  named : DeclarativeRaw.Named.Equation VarLabel (Joined).names entry.1 entry.2.1
  lowered : (additions.index entry.2.2).lower (Joined) sortEq = some named
  checked : named.Checked

noncomputable def readDomain (op : after.signature.Operation) :
    Option (DomainResult before after additions sortEq solver op) := do
  let named ← (Domains.lower (Joined) sortEq solver ((Joined).inputFit (NewHead op))
    (newDomain before after additions op)).attach
  (DeclarativeRaw.Named.Telescope.check sortEq solver named.val).map
    (fun checked => ⟨named.val, named.property, checked⟩)

noncomputable def readLaw (entry : (i : J.Obj) × (d : Nat) × additions.IndexLaw i d) :
    Option (EquationResult before after additions sortEq entry) := do
  let named ← ((additions.index entry.2.2).lower (Joined) sortEq).attach
  (named.val.check sortEq solver).map (fun checked => ⟨named.val, named.property, checked⟩)

noncomputable def check : Option (NewRead before after additions sortEq solver) := do
  let domains ← DeclarativeRaw.Named.Assembly.collect solver (readDomain before after additions sortEq solver)
  let laws ← DeclarativeRaw.Named.Assembly.collect solver (readLaw before after additions sortEq solver)
  let cells ← DeclarativeRaw.Named.Assembly.collect solver (fun name => ((additions.identity name).lower (Joined)).check sortEq solver)
  pure ⟨fun op => (domains op).named, fun op => (domains op).lowered, fun op => (domains op).checked,
    fun name => (laws name).named, fun name => (laws name).lowered, fun name => (laws name).checked, cells⟩

private theorem readDomain_replay (complete : solver.Complete)
    {op} (read : DomainResult before after additions sortEq solver op) :
    readDomain before after additions sortEq solver op = some read := by
  cases read with
  | mk named lowered readScope =>
    unfold readDomain
    rw [Option.attach_eq_some _ ⟨named, lowered⟩]
    change (DeclarativeRaw.Named.Telescope.check sortEq solver named).map _ = _
    rw [DeclarativeRaw.Named.Telescope.check_replay sortEq solver complete readScope]
    rfl

private theorem readLaw_replay (complete : solver.Complete)
    {entry} (read : EquationResult before after additions sortEq entry) :
    readLaw before after additions sortEq solver entry = some read := by
  cases read with
  | mk named lowered readScope =>
    unfold readLaw
    rw [Option.attach_eq_some _ ⟨named, lowered⟩]
    change (named.check sortEq solver).map _ = _
    rw [named.check_replay sortEq solver complete readScope]
    rfl

theorem replay (complete : solver.Complete) (read : NewRead before after additions sortEq solver) :
    check before after additions sortEq solver = some read := by
  have domains := DeclarativeRaw.Named.Assembly.collect_of_exact solver complete
    (fun op => (⟨read.domain op, read.domainLower op, read.domainScope op⟩ :
      DomainResult before after additions sortEq solver op))
    (fun op => readDomain_replay before after additions sortEq solver complete _)
  have laws := DeclarativeRaw.Named.Assembly.collect_of_exact solver complete
    (fun name => (⟨read.equation name, read.equationLower name, read.equationScope name⟩ :
      EquationResult before after additions sortEq name))
    (fun name => readLaw_replay before after additions sortEq solver complete _)
  have cells := DeclarativeRaw.Named.Assembly.collect_of_exact solver complete read.cellScope
    (fun cell => ((additions.identity cell).lower (Joined)).check_replay sortEq solver complete (read.cellScope cell))
  unfold check
  rw [domains, laws, cells]
  cases read
  rfl

theorem check_iff (complete : solver.Complete) :
    (check before after additions sortEq solver).isSome ↔ Nonempty (NewRead before after additions sortEq solver) := by
  constructor
  · intro success
    exact ⟨(check before after additions sortEq solver).get success⟩
  · rintro ⟨data⟩
    exact Option.isSome_of_eq_some (replay before after additions sortEq solver complete data)

end NewRead

variable (raw : Body (J := J) old)

local notation "Appended" => Body.append old new raw additions

/-- The scope pass and its whole-body lowering witness, with the
    guard obligations left in the resulting actual scopes. -/
structure ScopedPackage where
  named : DeclarativeRaw.Named.Source VarLabel (Joined).names
  lowered : (Appended).lower (Joined) sortEq solver = some named
  scope : named.Scoped

private theorem replay_original_argument (complete : solver.Complete)
    {arity : Arity J} (oldOp : old.RawOperation) (oldFit : Layout.Fits J (old.rawLayout oldOp) arity)
    (previous : DeclarativeRaw.Named.Telescope VarLabel before.names arity)
    (read : Domains.lower before sortEq solver oldFit (raw.arguments oldOp) = some previous)
    {selected : (Table.append old new).RawOperation} (same : selected = Table.oldRaw old new oldOp)
    (freshFit : Layout.Fits J ((Table.append old new).rawLayout selected) arity) :
    Domains.lower (Joined) sortEq solver freshFit ((Appended).arguments selected) =
      some (AppendCommutation.namedTelescope before after previous) := by
  subst selected
  have fitEq : freshFit = oldFit := Subsingleton.elim _ _
  cases fitEq
  exact AppendCommutation.lower_telescope_replay before after sortEq solver complete oldFit (raw.arguments oldOp) previous read

/-- Build the exact entire widened scope from the original successful
    scope and the readings of only the added declarations. -/
theorem build_scope (complete : solver.Complete)
    {oldNamed : DeclarativeRaw.Named.Source VarLabel before.names}
    (oldRead : raw.lower before sortEq solver = some oldNamed)
    (oldScope : oldNamed.Scoped)
    (extension : NewRead before after additions sortEq solver) :
    Nonempty (ScopedPackage before after additions sortEq solver raw) := by
  obtain ⟨oldArgs, oldLaws, eachOldArg, eachOldLaw, oldEq⟩ := raw.lower_exact before sortEq solver oldRead
  subst oldNamed
  let args : ∀ op : (Joined).signature.Operation,
      DeclarativeRaw.Named.Telescope VarLabel (Joined).names ((Joined).signature.head op).inputs
    | ⟨.inl root, tag⟩ => AppendCommutation.namedTelescope before after (oldArgs ⟨root, tag⟩)
    | ⟨.inr root, tag⟩ => extension.domain ⟨root, tag⟩
  have readArgs : ∀ op : (Joined).signature.Operation,
      Domains.lower (Joined) sortEq solver ((Joined).inputFit op) ((Appended).arguments ((Joined).rawOperation op)) =
        some (args op) := by
    rintro ⟨root, tag⟩
    cases root with
    | inl root =>
      let op : before.signature.Operation := ⟨root, tag⟩
      exact replay_original_argument before after additions sortEq solver raw complete (before.rawOperation op)
        (before.inputFit op) (oldArgs op) (eachOldArg op) (Table.rawOperation_old before after op)
        ((Joined).inputFit (OldHead op))
    | inr root =>
      let op : after.signature.Operation := ⟨root, tag⟩
      exact (congrArg (Domains.lower (Joined) sortEq solver ((Joined).inputFit (NewHead op)))
        (newDomain_eq before after additions raw op)).trans (extension.domainLower op)
  let laws : ∀ a : (i : J.Obj) × (d : Nat) × (Appended).IndexLaw i d,
      DeclarativeRaw.Named.Equation VarLabel (Joined).names a.1 a.2.1 :=
    fun ⟨i, d, label⟩ => match label with
      | .inl oldLaw => AppendCommutation.namedEquation before after (oldLaws ⟨i,d,oldLaw⟩)
      | .inr newLaw => extension.equation ⟨i,d,newLaw⟩
  have readLaws : ∀ a : (i : J.Obj) × (d : Nat) × (Appended).IndexLaw i d,
      ((Appended).index a.2.2).lower (Joined) sortEq = some (laws a) := by
    rintro ⟨i, d, label⟩
    rcases label with oldLaw | newLaw
    · exact AppendCommutation.equation_lower_replay before after sortEq (raw.index oldLaw)
        (oldLaws ⟨i,d,oldLaw⟩) (eachOldLaw ⟨i,d,oldLaw⟩)
    · exact extension.equationLower ⟨i,d,newLaw⟩
  let named : DeclarativeRaw.Named.Source VarLabel (Joined).names :=
    { arguments := args
      IndexLaw := (Appended).IndexLaw
      index := fun {i d} label => laws ⟨i,d,label⟩
      Identity := (Appended).Identity
      dimension := fun cell => ((Appended).identity cell).dimension
      identity := fun cell => ((Appended).identity cell).lower (Joined) }
  refine ⟨⟨named, (Appended).lower_replay (Joined) sortEq solver complete args laws readArgs readLaws, ?_⟩⟩
  constructor
  · rintro ⟨root, tag⟩
    cases root with
    | inl root =>
      let op : before.signature.Operation := ⟨root, tag⟩
      exact ⟨AppendCommutation.typedContext before after (oldScope.arguments op).context,
        AppendCommutation.namedTelescope_reads before after (oldScope.arguments op).reads⟩
    | inr root => exact extension.domainScope ⟨root,tag⟩
  · rintro ⟨i, d, name⟩
    rcases name with original | added
    · exact AppendCommutation.checkedEquation before after (oldScope.indices ⟨i,d,original⟩)
    · exact extension.equationScope ⟨i,d,added⟩
  · rintro (original | added)
    · change (((raw.identity original).embed old new).lower (Joined)).Checked
      rw [AppendCommutation.cell_lower_commutes before after (raw.identity original)]
      exact AppendCommutation.checkedCell before after (oldScope.cells original)
    · exact extension.cellScope added

/-- Conversely, reading the whole appended scope gives independent
    readings of its added declarations. -/
theorem new_reads_of_scope (whole : ScopedPackage before after additions sortEq solver raw) :
    Nonempty (NewRead before after additions sortEq solver) := by
  obtain ⟨named, lowered, readScope⟩ := whole
  obtain ⟨arguments, laws, readArguments, readLaws, exactNamed⟩ :=
    (Appended).lower_exact (Joined) sortEq solver lowered
  subst named
  refine ⟨{
    domain := fun op => arguments (NewHead op)
    domainLower := ?_
    domainScope := fun op => readScope.arguments (NewHead op)
    equation := fun ⟨i,d,law⟩ => laws ⟨i,d,Sum.inr law⟩
    equationLower := fun ⟨i,d,law⟩ => readLaws ⟨i,d,Sum.inr law⟩
    equationScope := fun ⟨i,d,law⟩ => readScope.indices ⟨i,d,Sum.inr law⟩
    cellScope := fun cell => readScope.cells (Sum.inr cell) }⟩
  intro op
  exact (congrArg (Domains.lower (Joined) sortEq solver ((Joined).inputFit (NewHead op)))
    (newDomain_eq before after additions raw op).symm).trans (readArguments (NewHead op))

theorem scope_iff_new_reads (complete : solver.Complete)
    {oldNamed : DeclarativeRaw.Named.Source VarLabel before.names}
    (oldRead : raw.lower before sortEq solver = some oldNamed) (oldScope : oldNamed.Scoped) :
    Nonempty (ScopedPackage before after additions sortEq solver raw) ↔
      (NewRead.check before after additions sortEq solver).isSome := by
  refine Iff.trans ?_ (NewRead.check_iff before after additions sortEq solver complete).symm
  exact ⟨fun ⟨whole⟩ => new_reads_of_scope before after additions sortEq solver raw whole,
    fun ⟨data⟩ => build_scope before after additions sortEq solver raw complete oldRead oldScope data⟩

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction
