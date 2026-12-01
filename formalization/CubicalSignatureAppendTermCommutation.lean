import CubicalSignatureAppendAddresses

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendCommutation

open DeclarativeRaw.Named (Names Raw)
open DeclarativeRaw (Assembly)
open Signature (Code)

universe m

variable {J : SortCategory.{m,m}} {SortLabel VarLabel Token Old New OldLabel NewLabel : Type m}
  {old : Table SortLabel VarLabel Token Old OldLabel} {new : Table SortLabel VarLabel Token New NewLabel}
  {sorts : Names SortLabel J.Obj} (before : Table.Checked sorts old) (after : Table.Checked sorts new)

local notation "Joined" => Table.appendChecked old new sorts before after
local notation "Inject" => Table.oldTyped old new sorts before after

def namedTerm : Raw VarLabel before.names → Raw VarLabel (Joined).names
  | .var name => .var name
  | .restrict d e face body => .restrict d e face (namedTerm body)
  | .project i k arrow body => .project i k arrow (namedTerm body)
  | .call label args => .call (Table.oldName label) fun actual slot =>
    let earlier := Table.recoverReference before after actual
    let keep : (before.signature.head earlier.val.val).inputs.scope.Variable =
        ((Joined).signature.head actual.val).inputs.scope.Variable :=
      congrArg (fun op => ((Joined).signature.head op).inputs.scope.Variable) earlier.property
    namedTerm (args earlier.val (keep.symm ▸ slot))
termination_by structural term => term

theorem namedTerm_argument {label : Table.HeadName (RootLabel := OldLabel) (Token := Token)}
    (args : ∀ ref : before.names.Reference label, (before.signature.head ref.val).inputs.scope.Variable → Raw VarLabel before.names)
    (reference : before.names.Reference label) (slot : (before.signature.head reference.val).inputs.scope.Variable) :
    namedTerm before after (Table.originalArgument before after args (Table.sendReference before after reference) slot) =
      namedTerm before after (args reference slot) :=
  congrArg (namedTerm before after) (Table.originalArgument_send before after args reference slot)

/-- Widening the independent body and then resolving its addresses
    equals resolution first and weakening in the named language. -/
theorem lower_embed (raw : Term (J := J) old) :
    (raw.embed old new).lower (Joined) = namedTerm before after (raw.lower before) := by
  induction raw with
  | var _ => rfl
  | restrict d e face body previous =>
    exact congrArg (Raw.restrict d e face) previous
  | project i k arrow body previous =>
    exact congrArg (Raw.project i k arrow) previous
  | call label args previous =>
    let left : ∀ ref : (Joined).names.Reference (Table.oldName label),
        ((Joined).signature.head ref.val).inputs.scope.Variable → Raw VarLabel (Joined).names :=
      fun ref slot =>
        let joinedRef := (Joined).rawReference ref
        let earlier := Table.oldReference old new joinedRef
        let keep : old.rawLayout earlier.val.val = (Table.append old new).rawLayout joinedRef.val :=
          congrArg (Table.append old new).rawLayout earlier.property
        (args earlier.val (congrArg Layout.Slot keep.symm ▸ ((Joined).inputFit ref.val).decode slot)).embed old new
          |>.lower (Joined)
    let original : ∀ ref : before.names.Reference label,
        (before.signature.head ref.val).inputs.scope.Variable → Raw VarLabel before.names :=
      fun ref slot => (args (before.rawReference ref) ((before.inputFit ref.val).decode slot)).lower before
    let right : ∀ ref : (Joined).names.Reference (Table.oldName label),
        ((Joined).signature.head ref.val).inputs.scope.Variable → Raw VarLabel (Joined).names :=
      fun ref slot => namedTerm before after (Table.originalArgument before after original ref slot)
    change Raw.call (Table.oldName label) left = Raw.call (Table.oldName label) right
    have atOriginal (ref : before.names.Reference label) :
        left (Table.sendReference before after ref) = right (Table.sendReference before after ref) := by
      funext slot
      have same := Table.raw_argument_old before after args ref slot
      exact (congrArg (fun child => (child.embed old new).lower (Joined)) same).trans
        ((previous (before.rawReference ref) ((before.inputFit ref.val).decode slot)).trans
          (namedTerm_argument before after original ref slot).symm)
    apply congrArg (Raw.call (Table.oldName label))
    funext ref
    exact Table.send_recover before after ref ▸ atOriginal (Table.recoverReference before after ref).val

variable {scope : DemandScope.{m,m,m} J}

def code : ∀ {i d}, Code before.signature scope i d → Code (Joined).signature scope i d
  | _, _, .var name => .var name
  | _, _, .restrict face body => .restrict face (code body)
  | _, _, .project arrow body => .project arrow (code body)
  | _, _, .apply op args => .apply (Inject op) fun slot => code (args slot)

theorem named_reads {names : Names VarLabel scope.Variable} {i d}
    {raw : Raw VarLabel before.names} {decoded : Code before.signature scope i d}
    (read : DeclarativeRaw.Named.Reads names raw decoded) :
    DeclarativeRaw.Named.Reads names (namedTerm before after raw) (code before after decoded) := by
  induction read with
  | var token position known => exact .var token position known
  | restrict face _ ih => exact .restrict face ih
  | project arrow _ ih => exact .project arrow ih
  | @call label args ref codes each ih =>
    change DeclarativeRaw.Named.Reads names
      (.call (Table.oldName label) (fun ref slot => namedTerm before after (Table.originalArgument before after args ref slot)))
      (.apply (Inject ref.val) (fun slot => code before after (codes slot)))
    apply DeclarativeRaw.Named.Reads.call (Table.sendReference before after ref)
    intro slot
    exact (namedTerm_argument before after args ref slot).symm ▸ ih slot

/-- A successfully scoped old expression in the independent language
    has the widened reading with exactly its typed code. -/
theorem raw_reads {names : Names VarLabel scope.Variable} {i d}
    {raw : Term (J := J) old} {decoded : Code before.signature scope i d}
    (read : DeclarativeRaw.Named.Reads names (raw.lower before) decoded) :
    DeclarativeRaw.Named.Reads names ((raw.embed old new).lower (Joined)) (code before after decoded) :=
  (lower_embed before after raw).symm ▸ named_reads before after read

theorem checked_code {names : Names VarLabel scope.Variable} {i d} {raw : Term (J := J) old}
    (original : DeclarativeRaw.Named.Checked names (raw.lower before) i d)
    (joined : DeclarativeRaw.Named.Checked names ((raw.embed old new).lower (Joined)) i d)
    (sortEq : DecidableEq J.Obj) (solver : Assembly.{m}) (complete : solver.Complete) :
    joined.code = code before after original.code := by
  obtain ⟨widened, accepts, preserve⟩ := DeclarativeRaw.Named.check_of_reads names sortEq solver complete
    (raw_reads before after original.read)
  exact (congrArg DeclarativeRaw.Named.Checked.code (Option.some.inj
    ((joined.check_replay sortEq solver complete).symm.trans accepts))).trans preserve

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendCommutation
