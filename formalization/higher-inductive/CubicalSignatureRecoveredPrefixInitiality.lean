import CubicalSignatureRecoveredPrefixModels

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.RawPrefixRecovery.Models.Family

open Signature LedgerIteration ConstructorCharts ScheduledTarget
open PresentationEquivalence
open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)
open OrderedUnion (StageOrder)
open OrderedUnion.CoherentRows (AtHead rowData ofData data_ext)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label Index : Type m} [StageOrder Index]
  {whole : Table SortLabel VarLabel Token Root Label} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {body : Body (J := J) whole}
  {policy : ∀ header : Table.Checked sorts whole, DeclarativeRaw.Named.Source.GuardPolicy (sig := header.signature) C}
  {compiler : Independent.Compiled body sortEq Assembly.classical policy}
  (family : Family (Index := Index) whole body compiler)

private def identityDiagram {X : Diagram.{m,m,m} J} : DiagramMap X X where
  component i := Map.identityMap (X.carrier i)
  commutes _ _ := rfl

private def identityRows {sig : Signature J} {X : Diagram.{m,m,m} J} (rows : Rows (C := C) sig X) :
    DemandInterpretation.Map rows rows identityDiagram where
  row row := row
  input _ _ := rfl
  output _ := rfl

variable {X Y : Diagram.{m,m,m} J} {origin : Index}
  (original : Rows (C := C) (family.signatureAt origin) X)

section Seed

private def emptyData {X : Diagram.{m,m,m} J} (head : Head J) : AtHead (Z := X) head :=
  ⟨PEmpty, fun row _ => row.elim, fun row => row.elim⟩

private noncomputable def seedData (op : compiler.headers.signature.Operation) :
    AtHead (Z := X) (compiler.headers.signature.head op) :=
  open Classical in
  if present : family.visible origin op.1 then rowData original (family.localOperation origin op present)
  else emptyData (compiler.headers.signature.head op)

/-- All assigned seed rows come from the specified actual recovered
    prefix. Operations absent at that prefix carry no assigned rows. -/
noncomputable def seedRows : Rows (C := C) compiler.headers.signature X :=
  ofData (seedData family original)

theorem restrict_seedRows : family.restrict origin (seedRows family original) = original := by
  apply data_ext
  rintro ⟨⟨root, present⟩, choice⟩
  change seedData family original ⟨root, choice⟩ = _
  exact dite_eq_left present

theorem seedRows_empty (op : compiler.headers.signature.Operation) (outside : ¬ family.visible origin op.1) :
    (seedRows family original).Row op = PEmpty := by
  change (seedData family original op).Row = PEmpty
  exact congrArg AtHead.Row (dite_eq_right outside)

private structure MapAt {head : Head J}
    (source : AtHead (Z := X) head) (target : AtHead (Z := Y) head) (map : DiagramMap X Y) where
  row : source.Row → target.Row
  input : ∀ record slot, target.input (row record) slot =
    (map.component (head.inputs.scope.sort slot)).apply (source.input record slot)
  output : ∀ record, target.output (row record) = (map.component head.sort).apply (source.output record)

private noncomputable def seedMapAt {rows : Rows (C := C) compiler.headers.signature Y} {map : DiagramMap X Y}
    (carries : DemandInterpretation.Map original (family.restrict origin rows) map)
    (op : compiler.headers.signature.Operation) : MapAt (seedData family original op) (rowData rows op) map := by
  classical
  by_cases present : family.visible origin op.1
  · exact Eq.mpr (congrArg (fun data => MapAt data (rowData rows op) map)
      (show seedData family original op = rowData original (family.localOperation origin op present) from dite_eq_left present))
      ⟨carries.row (op := family.localOperation origin op present), carries.input (op := family.localOperation origin op present),
        carries.output (op := family.localOperation origin op present)⟩
  · exact Eq.mpr (congrArg (fun data => MapAt data (rowData rows op) map)
      (show seedData family original op = emptyData (compiler.headers.signature.head op) from dite_eq_right present))
      ⟨fun record => record.elim, fun record _ => record.elim, fun record => record.elim⟩

/-- Extend a strict map defined on the actual assigned rows to the
    padded whole seed. Nothing is required of operations with no seed row. -/
noncomputable def seedRowsMap {rows : Rows (C := C) compiler.headers.signature Y} {map : DiagramMap X Y}
    (carries : DemandInterpretation.Map original (family.restrict origin rows) map) :
    DemandInterpretation.Map (seedRows family original) rows map where
  row {op} := (seedMapAt family original carries op).row
  input {op} := (seedMapAt family original carries op).input
  output {op} := (seedMapAt family original carries op).output

/-- This is exactly the assigned seed visible at the requested stage. -/
noncomputable def seedAt (level : Index) : Rows (C := C) (family.signatureAt level) X :=
  family.restrict level (seedRows family original)

end Seed

section Free

noncomputable abbrev freeAt (level : Index) :=
  RelativeModel.Free (family.presentationAt level) (seedAt family original level)

noncomputable abbrev freeRowsAt (level : Index) : Rows (C := C) (family.signatureAt level) (freeAt family original level) :=
  RelativeModel.rows (family.presentationAt level) (seedAt family original level)

noncomputable def unitAt (level : Index) : DiagramMap X (freeAt family original level) :=
  RelativeModel.unit (family.presentationAt level) (seedAt family original level)

noncomputable def unitAtRows (level : Index) :
    DemandInterpretation.Map (seedAt family original level) (freeRowsAt family original level) (unitAt family original level) :=
  RelativeModel.unitRows (family.presentationAt level) (seedAt family original level)

theorem freeAt_full (level : Index) : Full (family.presentationAt level) (freeRowsAt family original level) :=
  ⟨RelativeModel.full _ _, RelativeModel.computes _ _ (family.compiledAt level).result.certificate.typed⟩

structure Factor (level : Index) (target : Rows (C := C) (family.signatureAt level) Y) (base : DiagramMap X Y) where
  map : DiagramMap (freeAt family original level) Y
  strict : DemandInterpretation.Map (freeRowsAt family original level) target map
  agrees : composeMap (unitAt family original level) map = base

private theorem factor_exists {level : Index} {target : Rows (C := C) (family.signatureAt level) Y}
    (full : Full (family.presentationAt level) target) {base : DiagramMap X Y}
    (carries : DemandInterpretation.Map (seedAt family original level) target base) :
    ∃ map : DiagramMap (freeAt family original level) Y,
      Nonempty (DemandInterpretation.Map (freeRowsAt family original level) target map) ∧
      composeMap (unitAt family original level) map = base ∧
      ∀ next : Factor family original level target base, next.map = map := by
  obtain ⟨map, strict, agrees, unique⟩ := RelativeModel.initial (family.presentationAt level) (seedAt family original level)
    (family.compiledAt level).result.certificate.typed target full.1 full.2 base carries
  exact ⟨map, strict, agrees, fun next => unique next.map next.strict next.agrees⟩

noncomputable def factor {level : Index} {target : Rows (C := C) (family.signatureAt level) Y}
    (full : Full (family.presentationAt level) target) {base : DiagramMap X Y}
    (carries : DemandInterpretation.Map (seedAt family original level) target base) :
    Factor family original level target base :=
  let evidence := factor_exists family original full carries
  ⟨Classical.choose evidence, Classical.choice (Classical.choose_spec evidence).1, (Classical.choose_spec evidence).2.1⟩

theorem factor_unique {level : Index} {target : Rows (C := C) (family.signatureAt level) Y}
    (full : Full (family.presentationAt level) target) {base : DiagramMap X Y}
    (carries : DemandInterpretation.Map (seedAt family original level) target base)
    (next : Factor family original level target base) :
    next.map = (factor family original full carries).map :=
  (Classical.choose_spec (factor_exists family original full carries)).2.2 next

/-- Canonical maps are strict on the earlier native row presentation. -/
noncomputable def transition {i j : Index} (before : i ≤ j) :
    Factor family original i (family.restrictAlong before (freeRowsAt family original j)) (unitAt family original j) :=
  factor family original
    (family.restrictAlong_full before (freeRowsAt family original j) (freeAt_full family original j))
    (family.restrictMapAlong before (unitAtRows family original j))

theorem transition_id (i : Index) :
    (transition family original (StageOrder.refl i)).map = identityDiagram := by
  let other : Factor family original i (family.restrictAlong (StageOrder.refl i) (freeRowsAt family original i))
      (unitAt family original i) := ⟨identityDiagram, identityRows _, rfl⟩
  exact (factor_unique family original _ _ other).symm

theorem transition_comp {i j k : Index} (before : i ≤ j) (later : j ≤ k) :
    composeMap (transition family original before).map (transition family original later).map =
      (transition family original (StageOrder.trans before later)).map := by
  let one := transition family original before
  let two := transition family original later
  let compared : Factor family original i (family.restrictAlong (StageOrder.trans before later)
      (freeRowsAt family original k)) (unitAt family original k) :=
    ⟨composeMap one.map two.map, composeRows one.strict (family.restrictMapAlong before two.strict),
      (congrArg (fun go => composeMap go two.map) one.agrees).trans two.agrees⟩
  exact factor_unique family original _ _ compared

end Free

section Varying

structure FullAt (level : Index) where
  carrier : Diagram.{m,m,m} J
  rows : Rows (C := C) (family.signatureAt level) carrier
  full : Full (family.presentationAt level) rows

structure Arrow {i j : Index} (before : i ≤ j) (source : FullAt family i) (target : FullAt family j) where
  map : DiagramMap source.carrier target.carrier
  strict : DemandInterpretation.Map source.rows (family.restrictAlong before target.rows) map

/-- The carrier varies with the compiled prefix. Each transition is
    strict on the earlier recovered theory and commutes with the old seed. -/
structure SeededFamily where
  atLevel : ∀ i, FullAt family i
  arrow : ∀ {i j} (before : i ≤ j), Arrow family before (atLevel i) (atLevel j)
  arrow_id : ∀ i, (arrow (StageOrder.refl i)).map = identityDiagram
  arrow_comp : ∀ {i j k} (before : i ≤ j) (later : j ≤ k),
    composeMap (arrow before).map (arrow later).map = (arrow (StageOrder.trans before later)).map
  unit : ∀ i, DiagramMap X (atLevel i).carrier
  carries : ∀ i, DemandInterpretation.Map (seedAt family original i) (atLevel i).rows (unit i)
  unit_natural : ∀ {i j} (before : i ≤ j), composeMap (unit i) (arrow before).map = unit j

namespace SeededFamily

variable {family original}

structure Hom (source target : SeededFamily family original) where
  map : ∀ i, DiagramMap (source.atLevel i).carrier (target.atLevel i).carrier
  strict : ∀ i, Nonempty (DemandInterpretation.Map (source.atLevel i).rows (target.atLevel i).rows (map i))
  agrees : ∀ i, composeMap (source.unit i) (map i) = target.unit i
  natural : ∀ {i j} (before : i ≤ j),
    composeMap (source.arrow before).map (map j) = composeMap (map i) (target.arrow before).map

namespace Hom

theorem ext {source target : SeededFamily family original} {one two : Hom source target}
    (same : ∀ level, one.map level = two.map level) : one = two := by
  cases one with
  | mk first decl unit arrows =>
    cases two with
    | mk next decl' unit' arrows' =>
      dsimp only at same
      cases funext same
      rfl

def id (target : SeededFamily family original) : Hom target target where
  map _ := identityDiagram
  strict i := ⟨identityRows (target.atLevel i).rows⟩
  agrees _ := rfl
  natural _ := rfl

def comp {source middle target : SeededFamily family original} (one : Hom source middle) (two : Hom middle target) :
    Hom source target where
  map level := composeMap (one.map level) (two.map level)
  strict level := by
    obtain ⟨first⟩ := one.strict level
    obtain ⟨next⟩ := two.strict level
    exact ⟨composeRows first next⟩
  agrees level :=
    (congrArg (fun move => composeMap move (two.map level)) (one.agrees level)).trans (two.agrees level)
  natural before :=
    (congrArg (fun move => composeMap move (two.map _)) (one.natural before)).trans
      (congrArg (composeMap (one.map _)) (two.natural before))

theorem id_comp {source target : SeededFamily family original} (map : Hom source target) : (id source).comp map = map :=
  ext (fun _ => rfl)

theorem comp_id {source target : SeededFamily family original} (map : Hom source target) : map.comp (id target) = map :=
  ext (fun _ => rfl)

theorem comp_assoc {source middle next target : SeededFamily family original}
    (a : Hom source middle) (b : Hom middle next) (c : Hom next target) :
    (a.comp b).comp c = a.comp (b.comp c) :=
  ext (fun _ => rfl)

end Hom
end SeededFamily

/-- Each member is the genuine free model of the independently
    recovered prefix, over the restriction of the same assigned rows. -/
noncomputable def freeFamily : SeededFamily family original where
  atLevel i := ⟨freeAt family original i, freeRowsAt family original i, freeAt_full family original i⟩
  arrow before := ⟨(transition family original before).map, (transition family original before).strict⟩
  arrow_id := transition_id family original
  arrow_comp := transition_comp family original
  unit := unitAt family original
  carries := unitAtRows family original
  unit_natural before := (transition family original before).agrees

variable (target : SeededFamily family original)

private noncomputable def levelFactor (i : Index) :
    Factor family original i (target.atLevel i).rows (target.unit i) :=
  factor family original (target.atLevel i).full (target.carries i)

private theorem levelFactor_natural {i j : Index} (before : i ≤ j) :
    composeMap (transition family original before).map (levelFactor family original target j).map =
      composeMap (levelFactor family original target i).map (target.arrow before).map := by
  let first := levelFactor family original target i
  let next := levelFactor family original target j
  let step := transition family original before
  let arrow := target.arrow before
  let native := family.restrictAlong before (target.atLevel j).rows
  let viaFree : Factor family original i native (target.unit j) :=
    ⟨composeMap step.map next.map, composeRows step.strict (family.restrictMapAlong before next.strict),
      (congrArg (fun move => composeMap move next.map) step.agrees).trans next.agrees⟩
  let viaTarget : Factor family original i native (target.unit j) :=
    ⟨composeMap first.map arrow.map, composeRows first.strict arrow.strict,
      (congrArg (fun move => composeMap move arrow.map) first.agrees).trans (target.unit_natural before)⟩
  let full := family.restrictAlong_full before _ (target.atLevel j).full
  let fixed := family.restrictMapAlong before (target.carries j)
  exact (factor_unique family original full fixed viaFree).trans (factor_unique family original full fixed viaTarget).symm

/-- Initiality against full families with varying carriers, relative
    to the actual assigned seed rows and the recovered law selection. -/
noncomputable def initialMap : SeededFamily.Hom (freeFamily family original) target where
  map i := (levelFactor family original target i).map
  strict i := ⟨(levelFactor family original target i).strict⟩
  agrees i := (levelFactor family original target i).agrees
  natural before := levelFactor_natural family original target before

theorem initialMap_unique (other : SeededFamily.Hom (freeFamily family original) target) :
    other = initialMap family original target := by
  apply SeededFamily.Hom.ext
  intro i
  obtain ⟨strict⟩ := other.strict i
  exact factor_unique family original (target.atLevel i).full (target.carries i)
    ⟨other.map i, strict, other.agrees i⟩

end Varying

section Whole

/-- A whole full model over the designated actual earlier rows. -/
structure WholeModel where
  carrier : Diagram.{m,m,m} J
  rows : Rows (C := C) compiler.headers.signature carrier
  full : Full compiler.result.certificate.lower rows
  unit : DiagramMap X carrier
  assigned : DemandInterpretation.Map original (family.restrict origin rows) unit

namespace WholeModel

variable {family original}

structure Hom (source target : WholeModel family original) where
  map : DiagramMap source.carrier target.carrier
  strict : Nonempty (DemandInterpretation.Map source.rows target.rows map)
  agrees : composeMap source.unit map = target.unit

namespace Hom

theorem ext {source target : WholeModel family original} {one two : Hom source target}
    (same : one.map = two.map) : one = two := by
  cases one
  cases two
  cases same
  rfl

end Hom

/-- Every whole model gives the exact constant-carrier family obtained
    from restriction of all its selected row presentations. -/
noncomputable def restricted (model : WholeModel family original) : SeededFamily family original where
  atLevel i := ⟨model.carrier, family.restrict i model.rows, family.restrict_full i model.rows model.full⟩
  arrow _ := ⟨identityDiagram, identityRows _⟩
  arrow_id _ := rfl
  arrow_comp _ _ := rfl
  unit _ := model.unit
  carries i := family.restrictMap i (seedRowsMap family original model.assigned)
  unit_natural _ := rfl

namespace Hom

def restrict {source target : WholeModel family original} (move : Hom source target) :
    SeededFamily.Hom source.restricted target.restricted where
  map _ := move.map
  strict level := by
    obtain ⟨strict⟩ := move.strict
    exact ⟨family.restrictMap level strict⟩
  agrees _ := move.agrees
  natural _ := rfl

theorem restrict_inj {source target : WholeModel family original} {one two : Hom source target}
    (same : one.restrict = two.restrict) : one = two :=
  Hom.ext (congrArg (fun comparison => comparison.map origin) same)

end Hom

variable (covers : family.Covers) {source target : WholeModel family original}

include covers in
private theorem constant_map (comparison : SeededFamily.Hom source.restricted target.restricted) (i j : Index) :
    comparison.map i = comparison.map j := by
  obtain ⟨k, earlier, later⟩ := covers.together i j
  have first : comparison.map k = comparison.map i := comparison.natural earlier
  have next : comparison.map k = comparison.map j := comparison.natural later
  exact first.symm.trans next

/-- Directed coverage makes restriction fully faithful on exact seeded
    whole models, with strictness determined by the native prefix tests. -/
noncomputable def recoverHom (comparison : SeededFamily.Hom source.restricted target.restricted) : Hom source target := by
  refine ⟨comparison.map origin, (family.strict_iff covers).mpr ?_, comparison.agrees origin⟩
  intro level
  have agreement := constant_map covers comparison level origin
  exact agreement ▸ comparison.strict level

theorem recover_restrict (move : Hom source target) :
    recoverHom covers move.restrict = move := Hom.ext rfl

theorem restrict_recover (comparison : SeededFamily.Hom source.restricted target.restricted) :
    (recoverHom covers comparison).restrict = comparison :=
  SeededFamily.Hom.ext (fun level => (constant_map covers comparison level origin).symm)

/-- Glue the actual compatible full prefix rows on their common
    carrier and keep the given map on the original assigned rows. -/
noncomputable def fromCoherent {Y : Diagram.{m,m,m} J}
    (rows : family.CoherentRows Y) (full : ∀ i, Full (family.presentationAt i) (rows.atLevel i))
    (base : DiagramMap X Y) (legacy : DemandInterpretation.Map original (rows.atLevel origin) base) :
    WholeModel family original where
  carrier := Y
  rows := rows.glue covers
  full := rows.glue_full (family := family) covers full
  unit := base
  assigned := (rows.restrict_glue covers origin).symm ▸ legacy

theorem fromCoherent_at {Y : Diagram.{m,m,m} J}
    (rows : family.CoherentRows Y) (full : ∀ i, Full (family.presentationAt i) (rows.atLevel i))
    (base : DiagramMap X Y) (legacy : DemandInterpretation.Map original (rows.atLevel origin) base) (i : Index) :
    ((fromCoherent covers rows full base legacy).restricted.atLevel i).rows = rows.atLevel i :=
  rows.restrict_glue covers i

end WholeModel

set_option hygiene false in
local notation "Written" => compiler.result.certificate.lower
set_option hygiene false in
local notation "OldSeed" => seedRows family original

/-- The whole actual presentation is freely completed over the padded
    original rows. Its unit on the designated prefix is literal. -/
noncomputable def freeWhole : WholeModel family original where
  carrier := RelativeModel.Free Written OldSeed
  rows := RelativeModel.rows Written OldSeed
  full := ⟨RelativeModel.full _ _, RelativeModel.computes _ _ compiler.result.certificate.typed⟩
  unit := RelativeModel.unit Written OldSeed
  assigned :=
    Eq.mp (congrArg (fun rows : Rows (C := C) (family.signatureAt origin) X =>
      DemandInterpretation.Map rows (family.restrict origin (RelativeModel.rows Written OldSeed))
        (RelativeModel.unit Written OldSeed)) (restrict_seedRows family original))
      (family.restrictMap origin (RelativeModel.unitRows Written OldSeed))

theorem freeWhole_unique (target : WholeModel family original) :
    ∃ chosen : WholeModel.Hom (freeWhole family original) target,
      ∀ other : WholeModel.Hom (freeWhole family original) target, other = chosen := by
  obtain ⟨map, strict, shares, unique⟩ := RelativeModel.initial Written OldSeed compiler.result.certificate.typed
    target.rows target.full.1 target.full.2 target.unit (seedRowsMap family original target.assigned)
  refine ⟨⟨map, strict, shares⟩, ?_⟩
  intro other
  obtain ⟨moves⟩ := other.strict
  exact WholeModel.Hom.ext (unique other.map moves other.agrees)

/-- Canonical leg from each actual free prefix into the restriction
    of the free whole model. -/
noncomputable def freeCocone : SeededFamily.Hom (freeFamily family original) (freeWhole family original).restricted :=
  initialMap family original (freeWhole family original).restricted

/-- Any compatible strict cocone into a full whole target factors
    through the whole free completion, preserving the actual old seed. -/
theorem cocone_initial (target : WholeModel family original)
    (cocone : SeededFamily.Hom (freeFamily family original) target.restricted) :
    ∃ chosen : WholeModel.Hom (freeWhole family original) target,
      (freeCocone family original).comp chosen.restrict = cocone ∧
      ∀ other : WholeModel.Hom (freeWhole family original) target, other = chosen := by
  obtain ⟨chosen, unique⟩ := freeWhole_unique family original target
  exact ⟨chosen, (initialMap_unique family original target.restricted
    ((freeCocone family original).comp chosen.restrict)).trans
      (initialMap_unique family original target.restricted cocone).symm, unique⟩

end Whole

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.RawPrefixRecovery.Models.Family
