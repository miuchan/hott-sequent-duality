import CubicalSignatureAppendTermCommutation

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendCommutation

open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)
open Signature

universe m

variable {J : SortCategory.{m,m}} {SortLabel VarLabel Token Old New OldLabel NewLabel : Type m}
  {old : Table SortLabel VarLabel Token Old OldLabel} {new : Table SortLabel VarLabel Token New NewLabel}
  {sorts : Names SortLabel J.Obj} (before : Table.Checked sorts old) (after : Table.Checked sorts new)

local notation "Joined" => Table.appendChecked old new sorts before after
local notation "Inject" => Table.oldTyped old new sorts before after

def namedIndex {arity : Arity J} {sort : J.Obj} {cube : Nat}
    (raw : DeclarativeRaw.Named.IndexDecl VarLabel before.names arity sort cube) :
    DeclarativeRaw.Named.IndexDecl VarLabel (Joined).names arity sort cube :=
  ⟨raw.parent, raw.dimension, raw.arrow, raw.face, namedTerm before after raw.expected⟩

def namedTelescope : ∀ {arity : Arity J},
    DeclarativeRaw.Named.Telescope VarLabel before.names arity →
      DeclarativeRaw.Named.Telescope VarLabel (Joined).names arity
  | _, .empty => .empty
  | _, .extend earlier names fields => .extend (namedTelescope earlier) names fun slot =>
    (fields slot).map (namedIndex before after)

def typedIndex {arity : Arity J} {sort : J.Obj} {cube : Nat}
    (index : IndexAt before.signature arity.scope sort cube) :
    IndexAt (Joined).signature arity.scope sort cube :=
  ⟨index.parent, index.indexCube, index.project, index.restrict, code before after index.expected⟩

def typedContext : ∀ {arity : Arity J},
    Context before.signature arity → Context (Joined).signature arity
  | _, .empty => .empty
  | _, .extend earlier fields => .extend (typedContext earlier) fun slot =>
    (fields slot).map (typedIndex before after)

private theorem readField_widen {arity : Arity J} {sort : J.Obj} {cube : Nat}
    {names : Names VarLabel arity.scope.Variable}
    {raw : Option (DeclarativeRaw.Named.IndexDecl VarLabel before.names arity sort cube)}
    {typed : Option (IndexAt before.signature arity.scope sort cube)}
    (reads : DeclarativeRaw.Named.Telescope.FieldRead names raw typed) :
    DeclarativeRaw.Named.Telescope.FieldRead names (raw.map (namedIndex before after))
      (typed.map (typedIndex before after)) := by
  cases reads with
  | absent => exact .absent
  | present raw proof => exact .present (namedIndex before after raw) (named_reads before after proof)

theorem namedTelescope_reads {arity : Arity J}
    {raw : DeclarativeRaw.Named.Telescope VarLabel before.names arity} {typed : Context before.signature arity}
    (reads : DeclarativeRaw.Named.Telescope.Reads raw typed) :
    DeclarativeRaw.Named.Telescope.Reads (namedTelescope before after raw) (typedContext before after typed) := by
  induction reads with
  | empty => exact .empty
  | extend _ each earlier => exact .extend earlier (fun slot => readField_widen before after (each slot))

variable (sortEq : DecidableEq J.Obj) (solver : Assembly.{m})

theorem index_lower_commutes {arity : Arity J} (sort : J.Obj) (cube : Nat) (raw : Index (J := J) old) :
    (raw.embed old new).lower (arity := arity) (Joined) sortEq sort cube =
      (raw.lower (arity := arity) before sortEq sort cube).map (namedIndex before after) := by
  change ((raw.observe.check sortEq sort cube).map (fun read =>
    (⟨raw.parent, raw.dimension, read.project, read.restrict, (raw.expected.embed old new).lower (Joined)⟩ :
      DeclarativeRaw.Named.IndexDecl VarLabel (Joined).names arity sort cube))) =
    ((raw.observe.check sortEq sort cube).map (fun read =>
      (⟨raw.parent, raw.dimension, read.project, read.restrict, raw.expected.lower before⟩ :
        DeclarativeRaw.Named.IndexDecl VarLabel before.names arity sort cube))).map (namedIndex before after)
  rw [lower_embed before after]
  cases raw.observe.check sortEq sort cube <;> rfl

/-- Replay of an independent old telescope under a widening. All
    actual indexed fields are gathered with exactly the widened code. -/
theorem lower_telescope_replay (complete : solver.Complete)
    {layout : Layout.{m}} {arity : Arity J} (fits : Layout.Fits J layout arity)
    (raw : Domains (J := J) old layout)
    (named : DeclarativeRaw.Named.Telescope VarLabel before.names arity)
    (reads : Domains.lower before sortEq solver fits raw = some named) :
    Domains.lower (Joined) sortEq solver fits (raw.embed old new) = some (namedTelescope before after named) := by
  induction fits with
  | empty =>
    cases raw
    cases Option.some.inj reads
    rfl
  | @extend layout arity I sort cube prior ih =>
    cases raw with
    | extend previous names fields =>
      let attempts : ∀ slot : I, Option (Option
          (DeclarativeRaw.Named.IndexDecl VarLabel before.names arity (sort slot) (cube slot))) :=
        fun slot => match fields slot with
          | none => some none
          | some index => (index.lower before sortEq (sort slot) (cube slot)).map some
      rw [Domains.lower] at reads
      change (Domains.lower before sortEq solver prior previous).bind _ = some named at reads
      obtain ⟨beforeNamed, beforeRead, outer⟩ := Option.bind_eq_some_iff.mp reads
      change (DeclarativeRaw.Named.Assembly.collect solver attempts).bind _ = some named at outer
      obtain ⟨values, supplied, result⟩ := Option.bind_eq_some_iff.mp outer
      have exactTable := DeclarativeRaw.Named.Assembly.collect_exact solver supplied
      have displayShape : named = .extend beforeNamed (prior.bindings names) values :=
        (Option.some.inj result).symm
      cases displayShape
      change Domains.lower (Joined) sortEq solver (.extend prior)
        (.extend (previous.embed old new) names (fun slot => (fields slot).map (Index.embed old new))) = _
      apply Domains.lower_extend_replay _ _ _ complete _ _ _ _ _ (ih previous beforeNamed beforeRead)
        (fun slot => (values slot).map (namedIndex before after))
      intro slot
      have selected := exactTable slot
      dsimp only [attempts] at selected
      cases field : fields slot with
      | none =>
        have agreed : values slot = none :=
          (Option.some.inj (by simpa only [field] using selected)).symm
        simp only [agreed, Option.map_none]
      | some index =>
        have actual : ((index.lower before sortEq (sort slot) (cube slot)).map some) = some (values slot) := by
          simpa only [field] using selected
        have exactIndex : ∃ read, index.lower before sortEq (sort slot) (cube slot) = some read ∧ some read = values slot :=
          Option.map_eq_some_iff.mp actual
        obtain ⟨read, accepted, output⟩ := exactIndex
        rw [← output]
        simp only [Option.map_some, index_lower_commutes, accepted]

/-- The widened and original named scoping certificates agree exactly
    at the typed dependent context. -/
theorem checked_context (sortEq : DecidableEq J.Obj) (solver : Assembly.{m}) (complete : solver.Complete)
    {arity : Arity J} {source : DeclarativeRaw.Named.Telescope VarLabel before.names arity}
    (original : DeclarativeRaw.Named.Telescope.Checked source)
    (widened : DeclarativeRaw.Named.Telescope.Checked (namedTelescope before after source)) :
    widened.context = typedContext before after original.context := by
  obtain ⟨same, compiled, context⟩ := DeclarativeRaw.Named.Telescope.check_of_reads sortEq solver complete
    (namedTelescope_reads before after original.reads)
  exact (congrArg DeclarativeRaw.Named.Telescope.Checked.context
    (Option.some.inj ((DeclarativeRaw.Named.Telescope.check_replay sortEq solver complete widened).symm.trans compiled))).trans context

private theorem collected_argument {table : Table SortLabel VarLabel Token Old OldLabel}
    {header : Table.Checked sorts table} {source : Body (J := J) table}
    {named : DeclarativeRaw.Named.Source VarLabel header.names}
    (read : source.lower header sortEq solver = some named) (op : header.signature.Operation) :
    Domains.lower header sortEq solver (header.inputFit op) (source.arguments (header.rawOperation op)) =
      some (named.arguments op) := by
  obtain ⟨all, indices, each, _, same⟩ := source.lower_exact header sortEq solver read
  exact (each op).trans (congrArg some (congrArg (fun body => body.arguments op) same).symm)

private theorem from_original_operation (complete : solver.Complete)
    (raw : Body (J := J) old) (additions : Additions (J := J) old new)
    {arity : Arity J} (oldOp : old.RawOperation) (beforeFit : Layout.Fits J (old.rawLayout oldOp) arity)
    (expected : DeclarativeRaw.Named.Telescope VarLabel before.names arity)
    (input : Domains.lower before sortEq solver beforeFit (raw.arguments oldOp) = some expected)
    {op : (Table.append old new).RawOperation} (matchesOp : op = Table.oldRaw old new oldOp)
    (fits : Layout.Fits J ((Table.append old new).rawLayout op) arity) :
    Domains.lower (Joined) sortEq solver fits ((Body.append old new raw additions).arguments op) =
      some (namedTelescope before after expected) := by
  subst op
  have shape : fits = beforeFit := Subsingleton.elim _ _
  cases shape
  exact lower_telescope_replay before after sortEq solver complete beforeFit (raw.arguments oldOp) expected input

/-- Collecting the whole joined raw body already forces the original
    named argument telescope at every old operation. -/
theorem original_arguments (complete : solver.Complete)
    (raw : Body (J := J) old) (additions : Additions (J := J) old new)
    {original : DeclarativeRaw.Named.Source VarLabel before.names}
    {widened : DeclarativeRaw.Named.Source VarLabel (Joined).names}
    (oldRead : raw.lower before sortEq solver = some original)
    (joinedRead : (Body.append old new raw additions).lower (Joined) sortEq solver = some widened)
    (op : before.signature.Operation) :
    widened.arguments (Inject op) = namedTelescope before after (original.arguments op) := by
  have read := collected_argument sortEq solver oldRead op
  have found := collected_argument sortEq solver joinedRead (Inject op)
  have exact := from_original_operation before after sortEq solver complete raw additions (before.rawOperation op)
    (before.inputFit op) (original.arguments op) read (Table.rawOperation_old before after op)
    ((Joined).inputFit (Inject op))
  exact Option.some.inj (found.symm.trans exact)

private theorem retype_context {sig : Signature J} {heads : Names (Table.HeadName
      (RootLabel := OldLabel ⊕ NewLabel) (Token := Token)) sig.Operation}
    {arity : Arity J} {a b : DeclarativeRaw.Named.Telescope VarLabel heads arity}
    (same : a = b) (read : DeclarativeRaw.Named.Telescope.Checked a) :
    ((same ▸ read) : DeclarativeRaw.Named.Telescope.Checked b).context = read.context := by
  cases same
  rfl

/-- The original dependent domains of any successful whole joined
    scoping result are exactly the typed append of the old domains. -/
theorem original_domains (complete : solver.Complete)
    (raw : Body (J := J) old) (additions : Additions (J := J) old new)
    {original : DeclarativeRaw.Named.Source VarLabel before.names}
    {widened : DeclarativeRaw.Named.Source VarLabel (Joined).names}
    (oldRead : raw.lower before sortEq solver = some original)
    (joinedRead : (Body.append old new raw additions).lower (Joined) sortEq solver = some widened)
    (oldScope : original.Scoped) (joinedScope : widened.Scoped)
    (op : before.signature.Operation) :
    joinedScope.domains.context (Inject op) = typedContext before after (oldScope.domains.context op) := by
  have domain := original_arguments before after sortEq solver complete raw additions oldRead joinedRead op
  let renamed := domain ▸ joinedScope.arguments (Inject op)
  exact (retype_context domain (joinedScope.arguments (Inject op))).symm.trans
    (checked_context before after sortEq solver complete (oldScope.arguments op) renamed)

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendCommutation
