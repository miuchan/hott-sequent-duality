import CubicalSignatureFiniteWrittenLayouts
import CubicalSignatureAdaptiveAppendChains

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.FiniteRawScope.RelativeCompilation

open Signature LedgerIteration ConstructorCharts ScheduledTarget
open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)
open FiniteNamedCompiler (Cover)
open AppendConstruction

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}

set_option hygiene false in
local notation "StageType" => AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq

variable {earlier : StageType} {Root Label : Type m} {new : Table SortLabel VarLabel Token Root Label}
  {added : Additions (J := J) earlier.table new}

/-- Finite data attached to the fresh written declarations alone.
    Their domains and laws may refer to the old operations. -/
structure AddedLayouts (added : Additions (J := J) earlier.table new) where
  roots : ConstructorOperands.Layout Root
  binders : ∀ root, BinderLayouts (new.declare root)
  indices : Cover ((i : J.Obj) × (d : Nat) × added.IndexLaw i d)
  cells : Cover added.Identity

set_option hygiene false in
local notation "Appended" => Body.append earlier.table new earlier.body added

private def oldAddress (key : (i : J.Obj) × (d : Nat) × earlier.body.IndexLaw i d) :
    (i : J.Obj) × (d : Nat) × (Appended).IndexLaw i d :=
  ⟨key.1,key.2.1,Sum.inl key.2.2⟩

private def freshAddress (key : (i : J.Obj) × (d : Nat) × added.IndexLaw i d) :
    (i : J.Obj) × (d : Nat) × (Appended).IndexLaw i d :=
  ⟨key.1,key.2.1,Sum.inr key.2.2⟩

/-- Assemble layouts on the actual raw append, retaining each original
    law address in its corresponding injection. -/
def AddedLayouts.append (old : WrittenLayouts earlier.body) (fresh : AddedLayouts added) :
    WrittenLayouts (Appended) where
  roots := old.roots.merge fresh.roots
  binders
    | .inl root => old.binders root
    | .inr root => fresh.binders root
  indices := {
    entries := old.indices.entries.map (oldAddress (added := added)) ++ fresh.indices.entries.map (freshAddress (added := added))
    covers := by
      rintro ⟨i,d,key⟩
      cases key with
      | inl oldKey =>
        exact List.mem_append_left _ (List.mem_map.mpr ⟨⟨i,d,oldKey⟩, old.indices.covers ⟨i,d,oldKey⟩, rfl⟩)
      | inr newKey =>
        exact List.mem_append_right _ (List.mem_map.mpr ⟨⟨i,d,newKey⟩, fresh.indices.covers ⟨i,d,newKey⟩, rfl⟩) }
  cells := old.cells.sum fresh.cells

/-- The executable output is the original adaptive compiler certificate
    for the actual joined raw table and body. -/
abbrev Accepted (added : Additions (J := J) earlier.table new) :=
  AdaptiveSequential.Compiled C sorts sortEq (Appended)

def execute (arrows : ∀ i k, DecidableEq (J.Hom i k)) (old : WrittenLayouts earlier.body)
    (fresh : AddedLayouts added) : Option (Accepted added) :=
  (fresh.append old).compile C sorts sortEq arrows

theorem execute_exact (arrows : ∀ i k, DecidableEq (J.Hom i k)) (old : WrittenLayouts earlier.body)
    (fresh : AddedLayouts added) :
    execute arrows old fresh = AdaptiveSequential.check (Appended) C sorts sortEq :=
  (fresh.append old).compile_exact C sorts sortEq arrows

/-- Changing any finite enumeration leaves the whole accepted result
    and the rejection cases literally unchanged. -/
theorem execute_independent (firstArrows secondArrows : ∀ i k, DecidableEq (J.Hom i k))
    (firstOld secondOld : WrittenLayouts earlier.body) (firstFresh secondFresh : AddedLayouts added) :
    execute firstArrows firstOld firstFresh = execute secondArrows secondOld secondFresh :=
  (execute_exact firstArrows firstOld firstFresh).trans (execute_exact secondArrows secondOld secondFresh).symm

namespace Accepted

variable (accepted : Accepted added)

/-- Read the new header directly from the right branch of the
    executable certificate. -/
def freshHeader : Table.Checked sorts new :=
  ⟨fun root => accepted.headers.declarations (.inr root)⟩

theorem old_header (root : earlier.Root) :
    accepted.headers.declarations (.inl root) = earlier.compiled.headers.declarations root := by
  let actual : Table.Checked sorts earlier.table :=
    ⟨fun root => accepted.headers.declarations (.inl root)⟩
  have same := Option.some.inj ((Table.check_replay sorts earlier.table Assembly.classical Assembly.classical_complete actual).symm.trans
    (Table.check_replay sorts earlier.table Assembly.classical Assembly.classical_complete earlier.compiled.headers))
  exact congrArg (fun h : Table.Checked sorts earlier.table => h.declarations root) same

theorem header_exact :
    accepted.headers = Table.appendChecked earlier.table new sorts earlier.compiled.headers (freshHeader accepted) := by
  let actual := Table.append earlier.table new
  exact Option.some.inj ((Table.check_replay sorts actual Assembly.classical Assembly.classical_complete accepted.headers).symm.trans
    (Table.check_replay sorts actual Assembly.classical Assembly.classical_complete
      (Table.appendChecked earlier.table new sorts earlier.compiled.headers (freshHeader accepted))))

/-- The upper accepted stage can immediately be passed back to the
    executable compiler for the next raw append. -/
def stage : StageType :=
  ⟨earlier.Root ⊕ Root, earlier.Label ⊕ Label, Table.append earlier.table new, Appended, accepted⟩

def request : AdaptiveSequential.Request earlier :=
  ⟨Root, Label, new, freshHeader accepted, added⟩

/-- Reflect the actual finite compiler output into the accepted
    dependent append used by relative model construction. -/
noncomputable def step : AdaptiveSequential.Step earlier :=
  ⟨request accepted, Classical.choice ((request accepted).evidence_iff.mpr
    (Option.isSome_of_eq_some (AdaptiveSequential.check_replay (Appended) accepted)))⟩

theorem step_compiled :
    (step accepted).next.compiled = accepted :=
  Option.some.inj (((step accepted).next.replays).symm.trans (AdaptiveSequential.check_replay (Appended) accepted))

theorem step_stage : (step accepted).next = stage accepted := by
  exact congrArg (fun compiled : Accepted added =>
    (⟨earlier.Root ⊕ Root, earlier.Label ⊕ Label, Table.append earlier.table new, Appended, compiled⟩ : StageType))
    (step_compiled accepted)

section RelativeModel

variable {X Y : Diagram.{m,m,m} J}

set_option hygiene false in
local notation "Widened" => (step accepted).next
set_option hygiene false in
local notation "Reduct" => (step accepted).reduct

theorem reduct_full (target : (Widened).Rows Y) (full : (Widened).Full target) :
    earlier.Full (Reduct target) :=
  (step accepted).reduct_full target full

theorem retained_context (op : earlier.signature.Operation) :
    (Widened).written.domains.context
      (OperationReindex.operation (Widened).signature Sum.inl op) =
      OperationReindex.context (Widened).signature Sum.inl (earlier.written.domains.context op) :=
  (step accepted).retained_context op

theorem retained_equation {i d} (law : earlier.written.Law i d) :
    ∃ retained : (Widened).written.Law i d,
      (Widened).written.equation retained =
        OperationReindex.equation ((Widened).signature) Sum.inl (earlier.written.equation law) :=
  (step accepted).retained_equation law

/-- A full upper model with the strict relative universal property
    over the original assigned rows. The seed carrier is unrestricted. -/
structure Extension (seed : earlier.Rows X) where
  carrier : Diagram.{m,m,m} J
  rows : (Widened).Rows carrier
  full : (Widened).Full rows
  unit : DiagramMap X carrier
  unitRows : DemandInterpretation.Map seed (Reduct rows) unit
  initial :
    ∀ {targetCarrier : Diagram.{m,m,m} J} (target : (Widened).Rows targetCarrier),
      (Widened).Full target → ∀ (seedFunction : DiagramMap X targetCarrier),
      DemandInterpretation.Map seed (Reduct target) seedFunction →
      ∃ map : DiagramMap carrier targetCarrier,
        Nonempty (DemandInterpretation.Map rows target map) ∧ composeMap unit map = seedFunction ∧
        ∀ other, DemandInterpretation.Map rows target other → composeMap unit other = seedFunction → other = map

/-- Form the actual free extension of the accepted raw append.
    The underlying relative saturation is the existing noncomputable construction. -/
noncomputable def free (seed : earlier.Rows X) : Extension accepted seed :=
  let checked := step accepted
  let read := checked.evidence.read
  let guards := checked.evidence.guards
  { carrier := AdaptiveSequential.relativeFree earlier checked.headers checked.addition read guards seed
    rows := AdaptiveSequential.relativeRows earlier checked.headers checked.addition read guards seed
    full := AdaptiveSequential.relative_model earlier checked.headers checked.addition read guards seed
    unit := AdaptiveSequential.relativeUnit earlier checked.headers checked.addition read guards seed
    unitRows := AdaptiveSequential.relativeUnitRows earlier checked.headers checked.addition read guards seed
    initial := fun target full map carries =>
      AdaptiveSequential.relative_initial earlier checked.headers checked.addition read guards seed
        target full.1 full.2 map carries }

theorem free_old_full (seed : earlier.Rows X) :
    earlier.Full (Reduct (free accepted seed).rows) :=
  reduct_full accepted _ (free accepted seed).full

private def diagramIdentity (target : Diagram.{m,m,m} J) : DiagramMap target target where
  component sort := Map.identityMap (target.carrier sort)
  commutes _ _ := rfl

private def rowIdentity {target : Diagram.{m,m,m} J} (rows : (Widened).Rows target) :
    DemandInterpretation.Map rows rows (diagramIdentity target) where
  row row := row
  input _ _ := rfl
  output _ := rfl

namespace Extension

variable {accepted} {seed : earlier.Rows X}

theorem unique_map (source : Extension accepted seed) {target : ((step accepted).next).Rows Y}
    (full : (step accepted).next.Full target) {first next : DiagramMap source.carrier Y}
    (one : DemandInterpretation.Map source.rows target first) (two : DemandInterpretation.Map source.rows target next)
    (same : composeMap source.unit first = composeMap source.unit next)
    (seedMap : DemandInterpretation.Map seed ((step accepted).reduct target) (composeMap source.unit next)) :
    first = next := by
  obtain ⟨_, _, _, unique⟩ := source.initial target full _ seedMap
  exact (unique first one same).trans (unique next two rfl).symm

/-- The two full extensions have unique underlying carrier maps over
    the literal seed, and each of these maps preserves actual rows. -/
structure Comparison (first next : Extension accepted seed) where
  forward : DiagramMap first.carrier next.carrier
  backward : DiagramMap next.carrier first.carrier
  forwardRows : DemandInterpretation.Map first.rows next.rows forward
  backwardRows : DemandInterpretation.Map next.rows first.rows backward
  forwardUnit : composeMap first.unit forward = next.unit
  backwardUnit : composeMap next.unit backward = first.unit
  firstInverse : composeMap forward backward = diagramIdentity first.carrier
  nextInverse : composeMap backward forward = diagramIdentity next.carrier

theorem compare (first next : Extension accepted seed) : Nonempty (Comparison first next) := by
  obtain ⟨forward, ⟨fRows⟩, fUnit, _⟩ := first.initial next.rows next.full next.unit next.unitRows
  obtain ⟨backward, ⟨bRows⟩, bUnit, _⟩ := next.initial first.rows first.full first.unit first.unitRows
  refine ⟨⟨forward,backward,fRows,bRows,fUnit,bUnit,?_,?_⟩⟩
  · exact first.unique_map first.full (composeRows fRows bRows) (rowIdentity accepted first.rows)
      ((congrArg (fun map => composeMap map backward) fUnit).trans bUnit) first.unitRows
  · exact next.unique_map next.full (composeRows bRows fRows) (rowIdentity accepted next.rows)
      ((congrArg (fun map => composeMap map forward) bUnit).trans fUnit) next.unitRows

theorem Comparison.unique (first next : Extension accepted seed) (a b : Comparison first next) :
    a.forward = b.forward ∧ a.backward = b.backward := by
  refine ⟨first.unique_map next.full a.forwardRows b.forwardRows (a.forwardUnit.trans b.forwardUnit.symm) ?_,
    next.unique_map first.full a.backwardRows b.backwardRows (a.backwardUnit.trans b.backwardUnit.symm) ?_⟩
  · exact b.forwardUnit.symm ▸ next.unitRows
  · exact b.backwardUnit.symm ▸ first.unitRows

end Extension

end RelativeModel

end Accepted

/-- Run the finite append and retain its exact reusable runtime stage. -/
def executeStage (arrows : ∀ i k, DecidableEq (J.Hom i k)) (old : WrittenLayouts earlier.body)
    (fresh : AddedLayouts added) : Option StageType :=
  (execute arrows old fresh).map Accepted.stage

theorem executeStage_exact (arrows : ∀ i k, DecidableEq (J.Hom i k)) (old : WrittenLayouts earlier.body)
    (fresh : AddedLayouts added) :
    executeStage arrows old fresh = (AdaptiveSequential.check (Appended) C sorts sortEq).map Accepted.stage :=
  congrArg (Option.map Accepted.stage) (execute_exact arrows old fresh)

/-- Materialize the free model only after an accepted finite raw run. -/
noncomputable def executeFree {X : Diagram.{m,m,m} J} (seed : earlier.Rows X)
    (arrows : ∀ i k, DecidableEq (J.Hom i k)) (old : WrittenLayouts earlier.body) (fresh : AddedLayouts added) :
    Option ((accepted : Accepted added) × Accepted.Extension accepted seed) :=
  (execute arrows old fresh).map fun accepted => ⟨accepted, Accepted.free accepted seed⟩

theorem executeFree_exact {X : Diagram.{m,m,m} J} (seed : earlier.Rows X)
    (arrows : ∀ i k, DecidableEq (J.Hom i k)) (old : WrittenLayouts earlier.body) (fresh : AddedLayouts added) :
    (executeFree seed arrows old fresh).map Sigma.fst = AdaptiveSequential.check (Appended) C sorts sortEq := by
  unfold executeFree
  rw [Option.map_map, ← execute_exact arrows old fresh]
  cases execute arrows old fresh <;> rfl

theorem executeFree_independent {X : Diagram.{m,m,m} J} (seed : earlier.Rows X)
    (firstArrows secondArrows : ∀ i k, DecidableEq (J.Hom i k))
    (firstOld secondOld : WrittenLayouts earlier.body) (firstFresh secondFresh : AddedLayouts added) :
    executeFree seed firstArrows firstOld firstFresh = executeFree seed secondArrows secondOld secondFresh :=
  congrArg (Option.map fun accepted => (⟨accepted, Accepted.free accepted seed⟩ :
    (checked : Accepted added) × Accepted.Extension checked seed))
    (execute_independent firstArrows secondArrows firstOld secondOld firstFresh secondFresh)

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.FiniteRawScope.RelativeCompilation
