import CubicalSignatureAdaptivePrefixLimits

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels

open Signature LedgerIteration ConstructorCharts ScheduledTarget PresentationEquivalence
open DeclarativeRaw.Named (Names)
open OrderedUnion.CoherentRows (rowData ofData data_ext)
open RawPrefixRecovery.Models (Rows Full Inclusion cellValue)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} {header : Table.Checked sorts table} {body : Body (J := J) table}
  {I : Type m} {parts : I → Prefix (C := C) header body} (covers : Cover header body parts)

set_option hygiene false in
local notation "Whole" => (stage (sortEq := sortEq) covers).written
set_option hygiene false in
local notation "Part(" i ")" => ((parts i).stage sortEq).written

abbrev included (level : I) (root : {r : Root // (parts level).visible r}) : Root := root.val

set_option hygiene false in
local notation "Into(" i ")" => included (parts := parts) i

abbrev localSignature (level : I) := OperationReindex.indexed header.signature (Into(level))

private abbrev Packed (sig : Signature J) := Σ sort : J.Obj, Σ dim : Nat, Signature.Equation sig sort dim

private def pack {sig : Signature J} {i d} (eqn : Signature.Equation sig i d) : Packed sig :=
  ⟨i,d,eqn⟩

private theorem unpack {base target : Signature J} {written : Presentation base}
    (describe : ∀ {i d}, written.Law i d → Signature.Equation target i d)
    {i d j e} (name : written.Law i d) (wanted : Signature.Equation target j e)
    (agrees : pack (describe name) = pack wanted) :
    ∃ actual : written.Law j e, describe actual = wanted := by
  obtain ⟨rfl, rest⟩ := Sigma.mk.inj agrees
  obtain ⟨rfl, exact⟩ := Sigma.mk.inj (eq_of_heq rest)
  exact ⟨name, eq_of_heq exact⟩

theorem includes_part (level : I) : Inclusion (base := header.signature) (Into(level)) Whole (Part(level)) := by
  refine ⟨compiled_domain covers level, ?_⟩
  intro i d law
  cases law with
  | index name =>
    exact ⟨.index ((parts level).indexAddress name), compiled_index covers level name⟩
  | endpoint name side =>
    let original := Presentation.Law.endpoint (written := Part(level)) name side
    let actual := Presentation.Law.endpoint (written := Whole) ((parts level).cellAddress name) side
    apply unpack (fun law => (Whole).equation law) actual
    exact congrArg (fun cell : HeaderInclusion.CellData header.signature => pack (cell.2.2.equation side))
      (compiled_cell covers level name)

theorem covers_law {i d} (law : (Whole).Law i d) :
    ∃ (level : I) (selected : (Part(level)).Law i d), (Whole).equation law =
      OperationReindex.equation header.signature (Into(level)) ((Part(level)).equation selected) := by
  cases law with
  | index name =>
    obtain ⟨level, given, readback⟩ := covers.index name
    exact ⟨level, .index given, (congrArg (Whole).indexEquation readback).symm.trans
      (compiled_index covers level given)⟩
  | endpoint name side =>
    obtain ⟨level, given, readback⟩ := covers.cell name
    let localLaw := Presentation.Law.endpoint (written := Part(level)) given side
    have observed := (congrArg (cellValue Whole) readback).symm.trans (compiled_cell covers level given)
    obtain ⟨selected, exact⟩ := unpack
      (fun law => OperationReindex.equation header.signature (Into(level)) ((Part(level)).equation law))
      localLaw _ (congrArg (fun cell : HeaderInclusion.CellData header.signature => pack (cell.2.2.equation side)) observed.symm)
    exact ⟨level, selected, exact.symm⟩

variable {X Y : Diagram.{m,m,m} J}

def restrictRows (level : I) (model : Rows (C := C) header.signature X) :
    Rows (C := C) (localSignature (parts := parts) level) X :=
  OperationReindex.records header.signature (Into(level)) model

def atLocal (level : I) (op : header.signature.Operation) (visible : (parts level).visible op.1) :
    (localSignature (parts := parts) level).Operation := ⟨⟨op.1, visible⟩, op.2⟩

include covers in
private theorem visible_at (op : header.signature.Operation) : ∃ level, (parts level).visible op.1 := by
  obtain ⟨level, ⟨⟨root, present⟩, choice⟩, exact⟩ := covers.operation op
  have same : root = op.1 := congrArg Sigma.fst exact
  exact ⟨level, same ▸ present⟩

/-- The exact domains and original laws over an arbitrary cover detect a
    whole full model. Pieces may overlap without an ordering. -/
theorem full_iff (model : Rows (C := C) header.signature X) :
    Full (Whole) model ↔ ∀ level, Full (Part(level)) (restrictRows (parts := parts) level model) := by
  constructor
  · intro full level
    exact (includes_part covers level).restrict_full model full
  · intro localFull
    let functional : TargetEvaluation.Functional model := by
      intro op first next agrees
      obtain ⟨level, localOp, rfl⟩ := covers.operation op
      exact (localFull level).1.functional (op := localOp) first next agrees
    refine ⟨⟨functional, ?_, ?_⟩, ?_⟩
    · intro op env checks
      have valid := ((Whole).domains.context op).valid_iff_checks model functional env |>.mpr checks
      obtain ⟨level, localOp, rfl⟩ := covers.operation op
      let context := (Part(level)).domains.context localOp
      let localRows := restrictRows (parts := parts) level model
      have inside := ((includes_part covers level).valid_iff model localOp env).mpr valid
      exact (localFull level).1.eligible (op := localOp) env
        ((context.valid_iff_checks localRows (localFull level).1.functional env).mp inside)
    · intro op row
      let env := fun slot => model.input row slot
      apply ((Whole).domains.context op).valid_iff_checks model functional env |>.mp
      obtain ⟨level, localOp, rfl⟩ := covers.operation op
      let context := (Part(level)).domains.context localOp
      let localRows := restrictRows (parts := parts) level model
      have inside := (context.valid_iff_checks localRows (localFull level).1.functional env).mpr
        ((localFull level).1.reverse (op := localOp) row)
      exact ((includes_part covers level).valid_iff model localOp env).mp inside
    · intro i d law
      obtain ⟨level, read, exact⟩ := covers_law covers law
      have computes := (OperationReindex.equation_iff header.signature (Into(level)) model
        ((Part(level)).equation read)).mp ((localFull level).2 read)
      exact Eq.mpr (congrArg (Observation.Computes model) exact) computes

/-- Compatible models on one fixed carrier agree on the literal row
    data at every common operation, including its external choice. -/
structure MatchingRows (X : Diagram.{m,m,m} J) where
  atPiece : ∀ level, Rows (C := C) (localSignature (parts := parts) level) X
  overlap : ∀ (left right : I) (op : header.signature.Operation)
    (onLeft : (parts left).visible op.1) (onRight : (parts right).visible op.1),
    rowData (atPiece left) (atLocal (parts := parts) left op onLeft) =
      rowData (atPiece right) (atLocal (parts := parts) right op onRight)

namespace MatchingRows

def restrict (model : Rows (C := C) header.signature X) : MatchingRows (parts := parts) X where
  atPiece level := restrictRows (parts := parts) level model
  overlap _ _ _ _ _ := rfl

variable (family : MatchingRows (parts := parts) X)

noncomputable def glue : Rows (C := C) header.signature X :=
  ofData (D := C) fun op =>
    let level := Classical.choose (visible_at covers op)
    let present := Classical.choose_spec (visible_at covers op)
    rowData (family.atPiece level) (atLocal (parts := parts) level op present)

theorem restrict_glue (level : I) : restrictRows (parts := parts) level (family.glue covers) = family.atPiece level := by
  apply data_ext
  rintro ⟨⟨root, present⟩, choice⟩
  let op : header.signature.Operation := ⟨root, choice⟩
  exact family.overlap _ level op (Classical.choose_spec (visible_at covers op)) present

theorem glue_unique (other : Rows (C := C) header.signature X)
    (exact : ∀ level, restrictRows (parts := parts) level other = family.atPiece level) :
    other = family.glue covers := by
  apply data_ext
  intro op
  let level := Classical.choose (visible_at covers op)
  let present := Classical.choose_spec (visible_at covers op)
  exact congrArg (fun rows => rowData rows (atLocal (parts := parts) level op present)) (exact level)

theorem glue_restrict (model : Rows (C := C) header.signature X) :
    (restrict (parts := parts) model).glue covers = model :=
  ((restrict (parts := parts) model).glue_unique covers model (fun _ => rfl)).symm

theorem glue_full (all : ∀ level, Full (Part(level)) (family.atPiece level)) : Full (Whole) (family.glue covers) :=
  (full_iff covers (family.glue covers)).mpr (fun level => (family.restrict_glue covers level).symm ▸ all level)

theorem exists_unique_full (all : ∀ level, Full (Part(level)) (family.atPiece level)) :
    ∃ model : Rows (C := C) header.signature X,
      Full (Whole) model ∧
      (∀ level, restrictRows (parts := parts) level model = family.atPiece level) ∧
      ∀ other : Rows (C := C) header.signature X,
        (∀ level, restrictRows (parts := parts) level other = family.atPiece level) → other = model :=
  ⟨family.glue covers, family.glue_full covers all, family.restrict_glue covers,
    family.glue_unique covers⟩

end MatchingRows

variable {source : Rows (C := C) header.signature X} {target : Rows (C := C) header.signature Y}
  {map : DiagramMap X Y}

abbrev LocalMap (level : I) (source : Rows (C := C) header.signature X)
    (target : Rows (C := C) header.signature Y) (map : DiagramMap X Y) :=
  DemandInterpretation.Map (restrictRows (parts := parts) level source) (restrictRows (parts := parts) level target) map

def restrictMap (level : I) (strict : DemandInterpretation.Map source target map) :
    LocalMap (parts := parts) level source target map :=
  OperationReindex.rowMap header.signature (Into(level)) source strict

private theorem maps_ext {sig : Signature J} {start : Rows (C := C) sig X} {finish : Rows (C := C) sig Y}
    {first next : DemandInterpretation.Map start finish map}
    (same : ∀ op entry, first.row (op := op) entry = next.row (op := op) entry) : first = next := by
  cases first with
  | mk first inputs outputs =>
    cases next with
    | mk next inputs' outputs' =>
      have rowsEq : @first = @next := funext (fun op => funext (same op))
      cases rowsEq
      rfl

private noncomputable def assembleMaps (all : ∀ level, LocalMap (parts := parts) level source target map) :
    DemandInterpretation.Map source target map where
  row {op} entry :=
    let level := Classical.choose (visible_at covers op)
    let present := Classical.choose_spec (visible_at covers op)
    (all level).row (op := atLocal (parts := parts) level op present) entry
  input {op} entry slot :=
    let level := Classical.choose (visible_at covers op)
    let present := Classical.choose_spec (visible_at covers op)
    (all level).input (op := atLocal (parts := parts) level op present) entry slot
  output {op} entry :=
    let level := Classical.choose (visible_at covers op)
    let present := Classical.choose_spec (visible_at covers op)
    (all level).output (op := atLocal (parts := parts) level op present) entry

include covers in
/-- The existence of a strict lift of one diagram map is detected
    locally. Retaining specified witnesses also requires overlap agreement. -/
theorem strict_iff :
    Nonempty (DemandInterpretation.Map source target map) ↔
      ∀ level, Nonempty (LocalMap (parts := parts) level source target map) :=
  ⟨fun ⟨strict⟩ level => ⟨restrictMap (parts := parts) level strict⟩,
    fun atAll => ⟨assembleMaps covers (fun level => Classical.choice (atAll level))⟩⟩

structure MatchingMaps (source : Rows (C := C) header.signature X)
    (target : Rows (C := C) header.signature Y) (map : DiagramMap X Y) where
  atPiece : ∀ level, LocalMap (parts := parts) level source target map
  overlap : ∀ (left right : I) (op : header.signature.Operation)
    (onLeft : (parts left).visible op.1) (onRight : (parts right).visible op.1) (entry : source.Row op),
    (atPiece left).row (op := atLocal (parts := parts) left op onLeft) entry =
      (atPiece right).row (op := atLocal (parts := parts) right op onRight) entry

namespace MatchingMaps

def restrict (strict : DemandInterpretation.Map source target map) : MatchingMaps (parts := parts) source target map where
  atPiece level := restrictMap (parts := parts) level strict
  overlap _ _ _ _ _ _ := rfl

variable (family : MatchingMaps (parts := parts) source target map)

noncomputable def glue : DemandInterpretation.Map source target map := assembleMaps covers family.atPiece

theorem restrict_glue (level : I) : restrictMap (parts := parts) level (family.glue covers) = family.atPiece level := by
  apply maps_ext
  rintro ⟨⟨root, present⟩, choice⟩ entry
  let op : header.signature.Operation := ⟨root, choice⟩
  exact family.overlap _ level op (Classical.choose_spec (visible_at covers op)) present entry

theorem glue_unique (other : DemandInterpretation.Map source target map)
    (exact : ∀ level, restrictMap (parts := parts) level other = family.atPiece level) :
    other = family.glue covers := by
  apply maps_ext
  intro op entry
  let level := Classical.choose (visible_at covers op)
  let present := Classical.choose_spec (visible_at covers op)
  exact congrArg (fun carry => carry.row (op := atLocal (parts := parts) level op present) entry) (exact level)

theorem glue_restrict (strict : DemandInterpretation.Map source target map) :
    (restrict (parts := parts) strict).glue covers = strict :=
  ((restrict (parts := parts) strict).glue_unique covers strict (fun _ => rfl)).symm

end MatchingMaps

section RelativeInitiality

variable (seed : MatchingRows (parts := parts) X) (target : MatchingRows (parts := parts) Y)

noncomputable abbrev free := RelativeModel.Free (Whole) (seed.glue covers)
noncomputable abbrev freeRows := RelativeModel.rows (Whole) (seed.glue covers)
noncomputable abbrev unit := RelativeModel.unit (Whole) (seed.glue covers)

theorem free_full : Full (Whole) (freeRows (sortEq := sortEq) covers seed) :=
  ⟨RelativeModel.full (Whole) (seed.glue covers),
    RelativeModel.computes (Whole) (seed.glue covers) (stage (sortEq := sortEq) covers).certificate.typed⟩

/-- The canonical whole relative model factors exactly the strict
    interpretations specified on each piece of the overlap cover. -/
theorem initial_over_cover (valid : ∀ level, Full (Part(level)) (target.atPiece level))
    (base : DiagramMap X Y)
    (seedAt : ∀ level, Nonempty (DemandInterpretation.Map (seed.atPiece level) (target.atPiece level) base)) :
    ∃ comparison : DiagramMap (free (sortEq := sortEq) covers seed) Y,
      (∀ level, Nonempty (DemandInterpretation.Map
        (restrictRows (parts := parts) level (freeRows (sortEq := sortEq) covers seed)) (target.atPiece level) comparison)) ∧
      composeMap (unit (sortEq := sortEq) covers seed) comparison = base ∧
      ∀ other, (∀ level, Nonempty (DemandInterpretation.Map
        (restrictRows (parts := parts) level (freeRows (sortEq := sortEq) covers seed)) (target.atPiece level) other)) →
        composeMap (unit (sortEq := sortEq) covers seed) other = base → other = comparison := by
  have full := target.glue_full covers valid
  have seedStrict : Nonempty (DemandInterpretation.Map (seed.glue covers) (target.glue covers) base) := by
    apply (strict_iff covers).mpr
    intro level
    simpa only [LocalMap, seed.restrict_glue covers level, target.restrict_glue covers level] using seedAt level
  obtain ⟨seedMap⟩ := seedStrict
  obtain ⟨comparison, carries, agrees, unique⟩ := RelativeModel.initial (Whole) (seed.glue covers)
    (stage (sortEq := sortEq) covers).certificate.typed (target.glue covers) full.1 full.2 base seedMap
  refine ⟨comparison, ?_, agrees, ?_⟩
  · intro level
    simpa only [LocalMap, target.restrict_glue covers level] using (strict_iff covers).mp carries level
  · intro other localMaps agrees
    have isStrict : Nonempty (DemandInterpretation.Map (freeRows (sortEq := sortEq) covers seed) (target.glue covers) other) := by
      apply (strict_iff covers).mpr
      intro level
      simpa only [LocalMap, target.restrict_glue covers level] using localMaps level
    obtain ⟨strict⟩ := isStrict
    exact unique other strict agrees

end RelativeInitiality

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
