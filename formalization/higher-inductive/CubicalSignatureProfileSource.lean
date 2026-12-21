import CubicalSignatureProfileCompiler
import CubicalSignatureNamedRawSource

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler

open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root RootLabel : Type m}

/-- An arbitrary small declaration table, with exact reading of the
    host's source constructor names. -/
structure Table (SortLabel VarLabel Token Root RootLabel : Type m) where
  names : Names RootLabel Root
  declare : Root → Written SortLabel VarLabel Token PEmpty

namespace Table

variable (sorts : Names SortLabel J.Obj) (table : Table SortLabel VarLabel Token Root RootLabel)

structure Checked where
  declarations : ∀ root, Written.Checked sorts (table.declare root) (Prefix.empty J)

variable (solver : Assembly.{m})

def check : Option (Checked sorts table) :=
  (DeclarativeRaw.Named.Assembly.collect solver
    (fun root => Written.check sorts solver (table.declare root) (Prefix.empty J))).map Checked.mk

theorem check_replay (complete : solver.Complete) (accepted : Checked sorts table) :
    check sorts table solver = some accepted := by
  unfold check
  rw [DeclarativeRaw.Named.Assembly.collect_of_exact solver complete accepted.declarations
    (fun root => Written.check_replay sorts solver complete (accepted.declarations root))]
  cases accepted
  rfl

theorem check_iff (complete : solver.Complete) :
    (check sorts table solver).isSome ↔
      ∀ root, ∃ decl, ∃ reader, Written.Reads sorts (table.declare root) (Prefix.empty J) decl reader := by
  constructor
  · intro chosen root
    let found := ((check sorts table solver).get chosen).declarations root
    exact ⟨found.telescope, found.reader, found.reads⟩
  · intro each
    let accepted : Checked sorts table := ⟨fun root =>
      let telescope := Classical.choose (each root)
      let rest := Classical.choose_spec (each root)
      ⟨telescope, Classical.choose rest, Classical.choose_spec rest⟩⟩
    exact Option.isSome_of_eq_some (check_replay sorts table solver complete accepted)

namespace Checked

variable {sorts table} (accepted : Checked sorts table)

def interleaved : InterleavedSignature J where
  Constructor := Root
  declare root := (accepted.declarations root).telescope

abbrev signature := accepted.interleaved.lower

abbrev HeadName := RootLabel × List Token

def directResolution (name : HeadName (RootLabel := RootLabel) (Token := Token))
    (op : accepted.interleaved.Operation) : Prop :=
  table.names.denotes name.1 op.1 ∧ (accepted.declarations op.1).reader.Reads name.2 op.2

def directLookup (name : HeadName (RootLabel := RootLabel) (Token := Token)) :
    Option accepted.interleaved.Operation :=
  (table.names.lookup name.1).bind fun root =>
    ((accepted.declarations root).reader.read name.2).map (Sigma.mk root)

theorem direct_lookup_iff (name : HeadName (RootLabel := RootLabel) (Token := Token))
    (op : accepted.interleaved.Operation) :
    accepted.directLookup name = some op ↔ accepted.directResolution name op := by
  rcases op with ⟨root, instanceName⟩
  change (table.names.lookup name.1).bind (fun r =>
    ((accepted.declarations r).reader.read name.2).map (Sigma.mk r)) = some ⟨root, instanceName⟩ ↔ _
  rw [Option.bind_eq_some_iff]
  constructor
  · rintro ⟨actual, named, found⟩
    obtain ⟨tag, selected, same⟩ := Option.map_eq_some_iff.mp found
    cases same
    exact ⟨(table.names.exact _ _).mp named, ((accepted.declarations _).reader.read_iff _ _).mp selected⟩
  · rintro ⟨head, path⟩
    exact ⟨root, (table.names.exact _ _).mpr head,
      Option.map_eq_some_iff.mpr ⟨instanceName, ((accepted.declarations root).reader.read_iff _ _).mpr path, rfl⟩⟩

/-- Adapter to the named raw telescope and law compiler. The type of
    an operation here comes from the written input and result profiles. -/
def names : Names (HeadName (RootLabel := RootLabel) (Token := Token)) accepted.signature.Operation where
  lookup name := (accepted.directLookup name).map accepted.interleaved.encode
  denotes name op := accepted.directResolution name (accepted.interleaved.decode op)
  exact name op := by
    change (accepted.directLookup name).map accepted.interleaved.encode = some op ↔
      accepted.directResolution name (accepted.interleaved.decode op)
    rw [Option.map_eq_some_iff]
    constructor
    · rintro ⟨direct, found, rfl⟩
      rw [accepted.interleaved.decode_encode]
      exact (accepted.direct_lookup_iff name direct).mp found
    · intro resolved
      exact ⟨accepted.interleaved.decode op,
        (accepted.direct_lookup_iff name (accepted.interleaved.decode op)).mpr resolved,
        accepted.interleaved.encode_decode op⟩

/-- The scoped declaration has the actual retained input arity and
    written result profile of the selected external branch. -/
theorem generated_head {name : HeadName (RootLabel := RootLabel) (Token := Token)}
    (op : accepted.names.Reference name) :
    accepted.signature.head op.val = accepted.interleaved.head (accepted.interleaved.decode op.val) :=
  (congrArg accepted.signature.head (accepted.interleaved.encode_decode op.val)).symm.trans
    (accepted.interleaved.head_lower (accepted.interleaved.decode op.val))

end Checked

/-- The written body is supplied to the named checker over the
    generated signature and resolver. Its arities are those just read. -/
structure Body (headers : Checked sorts table) (C : DiagramChain.{m,m,m,m} S J) where
  named : DeclarativeRaw.Named.Source VarLabel headers.names
  policy : DeclarativeRaw.Named.Source.GuardPolicy (sig := headers.signature) C

variable (body : ∀ headers : Checked sorts table, Body sorts table headers C)
  (sortEq : DecidableEq J.Obj)

structure Compiled where
  headers : Checked sorts table
  checked : (body headers).named.Accepted (body headers).policy

def compile : Option (Compiled sorts table body) :=
  (check sorts table solver).bind fun headers =>
    ((body headers).named.check sortEq solver (body headers).policy).map fun checked => ⟨headers, checked⟩

/-- The full header and body compiler is complete for pointwise header
    readings, exact named body readings, and the declared local guard
    fragment, relative to the complete table supplier. -/
theorem compile_iff (complete : solver.Complete) :
    (compile sorts table solver body sortEq).isSome ↔
      ∃ headers : Checked sorts table, ∃ source : (body headers).named.Scoped,
        (source.plan (body headers).policy).Conditions := by
  constructor
  · intro success
    let found := (compile sorts table solver body sortEq).get success
    exact ⟨found.headers, found.checked.named, found.checked.guards⟩
  · rintro ⟨headers, source, guards⟩
    unfold compile
    rw [check_replay sorts table solver complete headers]
    have verified := ((body headers).named.check_iff sortEq solver (body headers).policy complete).mpr ⟨source, guards⟩
    simpa only [Option.bind, Option.isSome_map] using verified

theorem compile_replay (complete : solver.Complete) (accepted : Compiled sorts table body) :
    compile sorts table solver body sortEq = some accepted := by
  cases accepted with
  | mk headers checked =>
    unfold compile
    rw [check_replay sorts table solver complete headers]
    change ((body headers).named.check sortEq solver (body headers).policy).map _ = _
    rw [(body headers).named.check_replay sortEq solver (body headers).policy complete checked]
    rfl

end Table

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler
