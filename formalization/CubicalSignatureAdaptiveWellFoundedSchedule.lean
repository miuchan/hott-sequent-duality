import CubicalSignatureAdaptivePrefixLimits

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction.AdaptiveSequential

open Signature
open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)

universe m

namespace WellFoundedSchedule

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m}
  {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}

set_option hygiene false in
local notation "AcceptedStage" => AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq

/-- The raw source at each scheduled index is independently specified.
    The type contains its written declarations and no compiler result. -/
structure Source (J : SortCategory.{m,m}) (SortLabel VarLabel Token : Type m) where
  Root : Type m
  Label : Type m
  table : Table SortLabel VarLabel Token Root Label
  body : Body (J := J) table

namespace Source

abbrev Certificate (source : Source J SortLabel VarLabel Token)
    (C : DiagramChain.{m,m,m,m} S J) (sorts : Names SortLabel J.Obj) (sortEq : DecidableEq J.Obj) :=
  AdaptiveSequential.Compiled C sorts sortEq source.body

def stage (source : Source J SortLabel VarLabel Token) (accepted : source.Certificate C sorts sortEq) :
    AcceptedStage :=
  ⟨source.Root, source.Label, source.table, source.body, accepted⟩

def written (checked : AcceptedStage) : Source J SortLabel VarLabel Token :=
  ⟨checked.Root, checked.Label, checked.table, checked.body⟩

theorem written_stage (source : Source J SortLabel VarLabel Token) (accepted : source.Certificate C sorts sortEq) :
    written (source.stage accepted) = source := rfl

theorem stage_written (checked : AcceptedStage) :
    (written checked).stage checked.compiled = checked := rfl

def reassign {before after : Source J SortLabel VarLabel Token} (same : before = after)
    (accepted : before.Certificate C sorts sortEq) : after.Certificate C sorts sortEq :=
  cast (congrArg (fun source => source.Certificate C sorts sortEq) same) accepted

theorem stage_reassign {before after : Source J SortLabel VarLabel Token} (same : before = after)
    (accepted : before.Certificate C sorts sortEq) :
    after.stage (reassign same accepted) = before.stage accepted := by
  cases same
  rfl

/-- The raw source of the appended stage is specified before the
    fresh reader or its adaptive checks are run. -/
def pending {earlier : AcceptedStage} (request : AdaptiveSequential.Request earlier) :
    Source J SortLabel VarLabel Token :=
  ⟨earlier.Root ⊕ request.Root, earlier.Label ⊕ request.Label,
    Table.append earlier.table request.table, request.written⟩

theorem append_written {earlier : AcceptedStage} {request : AdaptiveSequential.Request earlier}
    (proof : request.Evidence) : written (request.next proof) = pending request := rfl

end Source

variable {Index : Type m} (precedes : Index → Index → Prop)
  (sources : Index → Source J SortLabel VarLabel Token)

abbrev Past (index : Index) (C : DiagramChain.{m,m,m,m} S J)
    (sorts : Names SortLabel J.Obj) (sortEq : DecidableEq J.Obj) :=
  ∀ earlier, precedes earlier index → (sources earlier).Certificate C sorts sortEq

variable {index : Index} (past : Past precedes sources index C sorts sortEq)

/-- The limit cover records the actual predecessor that supplied each
    checked part. No acceptance of the limit source is assumed. -/
structure Limit where
  Index : Type m
  header : Table.Checked sorts (sources index).table
  origins : Index → { earlier // precedes earlier index }
  parts : Index → PrefixLimits.Prefix (C := C) header (sources index).body
  previous : ∀ k, (parts k).stage sortEq =
    (sources (origins k).val).stage (past (origins k).val (origins k).property)
  covers : PrefixLimits.Cover header (sources index).body parts

namespace Limit
variable {precedes sources past} (data : Limit precedes sources past)

noncomputable def compile : (sources index).Certificate C sorts sortEq :=
  PrefixLimits.compile (sortEq := sortEq) data.covers

theorem header_replay : data.compile.headers = data.header := rfl

theorem check_exact :
    AdaptiveSequential.check (sources index).body C sorts sortEq = some data.compile :=
  PrefixLimits.compiler_exact (sortEq := sortEq) data.covers

/-- The header and the body of the checked limit are available for a
    fresh successor request. -/
noncomputable def stage : AcceptedStage := (sources index).stage data.compile

theorem part_exact (key : data.Index) :
    (data.parts key).stage sortEq =
      (sources (data.origins key).val).stage (past (data.origins key).val (data.origins key).property) :=
  data.previous key

set_option hygiene false in
local notation "PartHeader(" key ")" =>
  RawPrefixRecovery.checkedHeader (sources index).table (data.parts key).visible data.header
set_option hygiene false in
local notation "Into(" key ")" => (fun root : {root : (sources index).Root // (data.parts key).visible root} => root.val)

/-- The limit's exact inherited dependent context uses the selected
    part's actual earlier compiler, identified by part_exact. -/
theorem domain_at (key : data.Index) (op : (PartHeader(key)).signature.Operation) :
    data.stage.written.domains.context (OperationReindex.operation data.header.signature (Into(key)) op) =
      OperationReindex.context data.header.signature (Into(key)) (((data.parts key).stage sortEq).written.domains.context op) :=
  PrefixLimits.compiled_domain (sortEq := sortEq) data.covers key op

theorem index_at (key : data.Index) {i d} (name : (data.parts key).raw.IndexLaw i d) :
    data.stage.written.indexEquation ((data.parts key).indexAddress name) =
      OperationReindex.equation data.header.signature (Into(key)) (((data.parts key).stage sortEq).written.indexEquation name) :=
  PrefixLimits.compiled_index (sortEq := sortEq) data.covers key name

theorem cell_at (key : data.Index) (name : (data.parts key).raw.Identity) :
    RawPrefixRecovery.Models.cellValue data.stage.written ((data.parts key).cellAddress name) =
      HeaderInclusion.reindexCell data.header.signature (Into(key))
        (RawPrefixRecovery.Models.cellValue ((data.parts key).stage sortEq).written name) :=
  PrefixLimits.compiled_cell (sortEq := sortEq) data.covers key name

end Limit

section RawLimitLinks

variable {target old : Source J SortLabel VarLabel Token} (header : Table.Checked sorts target.table)

set_option hygiene false in
local notation "PrefixTable(" visible ")" => RawPrefixRecovery.table target.table visible
set_option hygiene false in
local notation "PrefixHeader(" visible ")" => RawPrefixRecovery.checkedHeader target.table visible header
set_option hygiene false in
local notation "Widen(" visible ")" => RawPrefixRecovery.inclusion target.table visible
set_option hygiene false in
local notation "Symbol(" visible ")" => (fun name : {root : target.Root // visible root} => name.val)

/-- A raw description of one limit leg. The predecessor's already
    checked certificate supplies all local scope and guard proofs. -/
structure RawLink (old : Source J SortLabel VarLabel Token) where
  visible : target.Root → Prop
  raw : Body (J := J) (PrefixTable(visible))
  source_exact :
    (⟨{root : target.Root // visible root},
      {name : target.Label // RawPrefixRecovery.StableName (whole := target.table) visible name},
      PrefixTable(visible), raw⟩ : Source J SortLabel VarLabel Token) = old
  indexAddress : ∀ {i d}, raw.IndexLaw i d → target.body.IndexLaw i d
  cellAddress : raw.Identity → target.body.Identity
  rawDomain : ∀ op : (PrefixHeader(visible)).signature.Operation,
    (Widen(visible)).domains (raw.arguments ((PrefixHeader(visible)).rawOperation op)) =
      target.body.arguments (header.rawOperation (OperationReindex.operation header.signature (Symbol(visible)) op))
  rawIndex : ∀ {i d} (name : raw.IndexLaw i d),
    (Widen(visible)).equation (raw.index name) = target.body.index (indexAddress name)
  rawCell : ∀ name, (Widen(visible)).cell (raw.identity name) = target.body.identity (cellAddress name)

namespace RawLink

variable {header} (link : RawLink header old)

def localSource : Source J SortLabel VarLabel Token :=
  ⟨{root : target.Root // link.visible root},
    {name : target.Label // RawPrefixRecovery.StableName (whole := target.table) link.visible name},
    PrefixTable(link.visible), link.raw⟩

structure Realized (accepted : old.Certificate C sorts sortEq) where
  part : PrefixLimits.Prefix (C := C) header target.body
  source : part.stage sortEq = old.stage accepted
  visible : part.visible = link.visible
  indices : ∀ {i d} (name : link.raw.IndexLaw i d),
    ∃ found : part.raw.IndexLaw i d, part.indexAddress found = link.indexAddress name
  cells : ∀ name : link.raw.Identity, ∃ found : part.raw.Identity, part.cellAddress found = link.cellAddress name

private theorem local_realized (checked : link.localSource.Certificate C sorts sortEq) :
    ∃ part : PrefixLimits.Prefix (C := C) header target.body,
      part.stage sortEq = link.localSource.stage checked ∧
      part.visible = link.visible ∧
      (∀ {i d} (name : link.raw.IndexLaw i d),
        ∃ found : part.raw.IndexLaw i d, part.indexAddress found = link.indexAddress name) ∧
      (∀ name : link.raw.Identity, ∃ found : part.raw.Identity, part.cellAddress found = link.cellAddress name) := by
  obtain ⟨checkedHeader, named, lowered, scope, guards⟩ := checked
  have canonical : checkedHeader = PrefixHeader(link.visible) :=
    Option.some.inj ((Table.check_replay sorts _ Assembly.classical Assembly.classical_complete checkedHeader).symm.trans
      (Table.check_replay sorts _ Assembly.classical Assembly.classical_complete (PrefixHeader(link.visible))))
  subst checkedHeader
  obtain ⟨reading, exactNamed⟩ := PointwiseCompiler.BodyReading.reflect (PrefixHeader(link.visible)) sortEq link.raw lowered
  subst named
  let part : PrefixLimits.Prefix (C := C) header target.body :=
    ⟨link.visible, link.raw, reading, scope, guards, link.indexAddress, link.cellAddress, link.rawDomain, link.rawIndex, link.rawCell⟩
  exact ⟨part, rfl, rfl, fun name => ⟨name, rfl⟩, fun name => ⟨name, rfl⟩⟩

/-- Realize a raw leg using the actual predecessor certificate.
    Agreement on all its fields follows from exact header checking. -/
noncomputable def realize (accepted : old.Certificate C sorts sortEq) : Realized link accepted :=
  let moved := Source.reassign link.source_exact.symm accepted
  let facts := link.local_realized moved
  let exact := Classical.choose_spec facts
  ⟨Classical.choose facts, exact.1.trans (Source.stage_reassign link.source_exact.symm accepted),
    exact.2.1, exact.2.2.1, exact.2.2.2⟩

end RawLink

end RawLimitLinks

namespace Limit

variable {precedes sources past}

/-- Raw limit links suffice to assemble a limit at the given fixed
    source. This consumes the actual compiled predecessors from past. -/
noncomputable def of_raw_links {Keys : Type m}
    (header : Table.Checked sorts (sources index).table)
    (origins : Keys → {earlier // precedes earlier index})
    (links : ∀ key, RawLink header (sources (origins key).val))
    (roots : ∀ root, ∃ key, (links key).visible root)
    (indices : ∀ {i d} (name : (sources index).body.IndexLaw i d),
      ∃ (key : Keys) (found : (links key).raw.IndexLaw i d), (links key).indexAddress found = name)
    (cells : ∀ name : (sources index).body.Identity,
      ∃ (key : Keys) (found : (links key).raw.Identity), (links key).cellAddress found = name) :
    Limit precedes sources past := by
  let packed key := (links key).realize (past (origins key).val (origins key).property)
  let parts key := (packed key).part
  refine ⟨Keys, header, origins, parts, fun key => (packed key).source, ?_⟩
  apply PrefixLimits.Cover.of_roots
  · intro root
    obtain ⟨key, listed⟩ := roots root
    exact ⟨key, (packed key).visible.symm ▸ listed⟩
  · intro i d index
    obtain ⟨key, listed, exact⟩ := indices index
    obtain ⟨found, same⟩ := (packed key).indices listed
    exact ⟨key, found, same.trans exact⟩
  · intro name
    obtain ⟨key, listed, exact⟩ := cells name
    obtain ⟨found, same⟩ := (packed key).cells listed
    exact ⟨key, found, same.trans exact⟩

end Limit

/-- A successor uses only the fresh adaptive append evidence over an
    already checked predecessor. A limit uses its checked parts. -/
inductive Instruction : Type (m+1) where
  | input (checked : (sources index).Certificate C sorts sortEq)
  | append (earlier : Index) (prior : precedes earlier index)
      (request : AdaptiveSequential.Request ((sources earlier).stage (past earlier prior)))
      (rawExact : Source.pending request = sources index)
      (accepted : request.Evidence)
  | limit (data : Limit precedes sources past)

namespace Instruction

variable {precedes sources past}

noncomputable def run (instruction : Instruction precedes sources past) :
    (sources index).Certificate C sorts sortEq :=
  match instruction with
  | .input proof => proof
  | .append _ _ request rawExact accepted =>
    Source.reassign rawExact (request.next accepted).compiled
  | .limit data => data.compile

theorem check_exact (instruction : Instruction precedes sources past) :
    AdaptiveSequential.check (sources index).body C sorts sortEq = some instruction.run :=
  AdaptiveSequential.check_replay (sources index).body instruction.run

theorem append_stage (earlier : Index) (prior : precedes earlier index)
    (request : AdaptiveSequential.Request ((sources earlier).stage (past earlier prior)))
    (rawExact : Source.pending request = sources index) (accepted : request.Evidence) :
    (sources index).stage ((Instruction.append earlier prior request rawExact accepted).run) =
      request.next accepted :=
  Source.stage_reassign rawExact (request.next accepted).compiled

end Instruction

/-- A local scheduling rule receives only the compiler outputs at its
    strict predecessors, each at the independently specified source. -/
structure Schedule (C : DiagramChain.{m,m,m,m} S J) (sorts : Names SortLabel J.Obj) (sortEq : DecidableEq J.Obj) where
  descends : WellFounded precedes
  instruction : ∀ index (prior : Past precedes sources index C sorts sortEq), Instruction precedes sources prior

namespace Schedule

variable {precedes sources} (plan : Schedule precedes sources C sorts sortEq)

noncomputable def compile (index : Index) : (sources index).Certificate C sorts sortEq :=
  plan.descends.fix (fun index prior => (plan.instruction index prior).run) index

theorem compile_unfold (index : Index) :
    plan.compile index = (plan.instruction index (fun earlier _ => plan.compile earlier)).run :=
  WellFounded.fix_eq plan.descends (fun index prior => (plan.instruction index prior).run) index

noncomputable def stage (index : Index) : AcceptedStage :=
  (sources index).stage (plan.compile index)

theorem stage_written (index : Index) : Source.written (plan.stage index) = sources index := rfl

/-- Every independently specified source is accepted by the actual
    whole compiler, including at small infinitary limits. -/
theorem compiler_replay (index : Index) :
    AdaptiveSequential.check (sources index).body C sorts sortEq = some (plan.compile index) :=
  AdaptiveSequential.check_replay (sources index).body (plan.compile index)

theorem stage_at_limit (index : Index)
    (data : Limit precedes sources (fun earlier (_ : precedes earlier index) => plan.compile earlier))
    (selected : plan.instruction index (fun earlier _ => plan.compile earlier) = .limit data) :
    plan.stage index = data.stage := by
  unfold stage
  rw [plan.compile_unfold index, selected]
  rfl

theorem stage_at_append {index earlier : Index} (prior : precedes earlier index)
    (request : AdaptiveSequential.Request (plan.stage earlier))
    (rawExact : Source.pending request = sources index) (accepted : request.Evidence)
    (selected : plan.instruction index (fun earlier _ => plan.compile earlier) =
      .append earlier prior request rawExact accepted) :
    plan.stage index = request.next accepted := by
  unfold stage
  rw [plan.compile_unfold index, selected]
  exact Source.stage_reassign rawExact (request.next accepted).compiled

/-- The actual adaptive successor reader returns the supplied fresh
    certificate, and that same certificate produces the scheduled stage. -/
theorem local_append_exact {index earlier : Index} (prior : precedes earlier index)
    (request : AdaptiveSequential.Request (plan.stage earlier))
    (rawExact : Source.pending request = sources index) (accepted : request.Evidence)
    (selected : plan.instruction index (fun earlier _ => plan.compile earlier) =
      .append earlier prior request rawExact accepted) :
    request.admit = some accepted ∧ plan.stage index = request.next accepted :=
  ⟨request.admit_replay accepted, plan.stage_at_append prior request rawExact accepted selected⟩

/-- Uniqueness is literal for any two schedules of the same raw
    specification, even if their dependency relations differ. -/
theorem compiler_independent {other : Index → Index → Prop}
    (different : Schedule other sources C sorts sortEq) (index : Index) :
    plan.compile index = different.compile index :=
  Option.some.inj ((plan.compiler_replay index).symm.trans (different.compiler_replay index))

end Schedule

end WellFoundedSchedule

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction.AdaptiveSequential
