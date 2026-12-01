import CubicalSignatureNestedRawPrefixes

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.RawPrefixRecovery

open Signature LedgerIteration ConstructorCharts
open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)
open OrderedUnion (StageOrder)
open OrderedUnion.CoherentRows (rowData ofData data_ext)

universe m

namespace Models

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}

abbrev Rows (sig : Signature J) (X : Diagram.{m,m,m} J) :=
  DemandInterpretation.{m,m,m,m,m,m,m,m,m} (sig.profile C) X

def Full {sig : Signature J} {X : Diagram.{m,m,m} J} (written : Presentation sig) (rows : Rows (C := C) sig X) : Prop :=
  FullTarget rows (written.domains.templates C) ∧ written.RowsCompute rows

section Inclusions

variable {base : Signature J} {L : Type m} (rename : L → base.Constructor)
  (outer : Presentation base) (inner : Presentation (OperationReindex.indexed base rename))

/-- Only inner operations and inner law addresses need to match for
    restriction. Covering all outer operations is a separate condition. -/
structure Inclusion : Prop where
  domains : ∀ op, outer.domains.context (OperationReindex.operation base rename op) =
    OperationReindex.context base rename (inner.domains.context op)
  laws : ∀ {i d} (law : inner.Law i d), ∃ actual : outer.Law i d,
    outer.equation actual = OperationReindex.equation base rename (inner.equation law)

variable {rename outer inner} (aligned : Inclusion rename outer inner)
  {X : Diagram.{m,m,m} J} (rows : Rows (C := C) base X)

include aligned in
theorem Inclusion.valid_iff (op : (OperationReindex.indexed base rename).Operation)
    (env : ((OperationReindex.indexed base rename).head op).inputs.scope.Env X) :
    (inner.domains.context op).Valid (OperationReindex.records base rename rows) env ↔
      (outer.domains.context (OperationReindex.operation base rename op)).Valid rows env :=
  (OperationReindex.context_iff base rename rows (inner.domains.context op) env).trans
    (Iff.of_eq (congrArg (fun (context : Context base (base.head (OperationReindex.operation base rename op)).inputs) => context.Valid rows env) (aligned.domains op).symm))

include aligned in
theorem Inclusion.restrict_full (valid : Full outer rows) :
    Full inner (OperationReindex.records base rename rows) := by
  let localRows := OperationReindex.records base rename rows
  let functional : TargetEvaluation.Functional localRows := fun one two => valid.1.functional one two
  refine ⟨⟨functional, ?_, ?_⟩, ?_⟩
  · intro op env checks
    have actual := (aligned.valid_iff rows op env).mp
      (((inner.domains.context op).valid_iff_checks localRows functional env).mpr checks)
    exact valid.1.eligible (op := OperationReindex.operation base rename op) env
      (((outer.domains.context (OperationReindex.operation base rename op)).valid_iff_checks rows valid.1.functional env).mp actual)
  · intro op row
    let env := fun slot => localRows.input row slot
    have rules := ((outer.domains.context (OperationReindex.operation base rename op)).valid_iff_checks rows valid.1.functional env).mpr
      (valid.1.reverse (op := OperationReindex.operation base rename op) row)
    exact ((inner.domains.context op).valid_iff_checks localRows functional env).mp
      ((aligned.valid_iff rows op env).mpr rules)
  · intro i d law
    obtain ⟨actual, agrees⟩ := aligned.laws law
    apply (OperationReindex.equation_iff base rename rows (inner.equation law)).mpr
    exact Eq.mp (congrArg (PresentationEquivalence.Observation.Computes rows) agrees) (valid.2 actual)

end Inclusions

section LawTransport

private abbrev PackedEquation (sig : Signature J) := Σ sort : J.Obj, Σ dim : Nat, Signature.Equation sig sort dim

private def pack {sig : Signature J} {i d} (equation : Signature.Equation sig i d) : PackedEquation sig := ⟨i,d,equation⟩

private theorem unpack {base view : Signature J} {written : Presentation base}
    (describe : ∀ {i d}, written.Law i d → Signature.Equation view i d)
    {i d j e} (name : written.Law i d) (wanted : Signature.Equation view j e)
    (same : pack (describe name) = pack wanted) :
    ∃ actual : written.Law j e, describe actual = wanted := by
  obtain ⟨rfl, rest⟩ := Sigma.mk.inj same
  obtain ⟨rfl, exact⟩ := Sigma.mk.inj (eq_of_heq rest)
  exact ⟨name, eq_of_heq exact⟩

def cellValue {sig : Signature J} (written : Presentation sig) (name : written.Identity) :
    HeaderInclusion.CellData sig :=
  ⟨written.dimension name, written.cell name, written.identity name⟩

private theorem endpoints_forward {base : Signature J} {L : Type m} (lookup : L → base.Constructor)
    (part : Presentation (OperationReindex.indexed base lookup)) (whole : Presentation base)
    (source : part.Identity) (target : whole.Identity)
    (exact : HeaderInclusion.reindexCell base lookup (cellValue part source) = cellValue whole target)
    (side : Bool) :
    let original := Presentation.Law.endpoint (written := part) source side
    ∃ law : whole.Law _ _, whole.equation law = OperationReindex.equation base lookup (part.equation original) :=
  unpack whole.equation (.endpoint target side) _
    (congrArg (fun cell : HeaderInclusion.CellData base => pack (cell.2.2.equation side)) exact.symm)

private theorem endpoints_backward {base : Signature J} {L : Type m} (lookup : L → base.Constructor)
    (part : Presentation (OperationReindex.indexed base lookup)) (whole : Presentation base)
    (source : part.Identity) (target : whole.Identity)
    (exact : HeaderInclusion.reindexCell base lookup (cellValue part source) = cellValue whole target)
    (side : Bool) :
    let actual := Presentation.Law.endpoint (written := whole) target side
    ∃ law : part.Law _ _, whole.equation actual = OperationReindex.equation base lookup (part.equation law) := by
  obtain ⟨law, meaning⟩ := unpack (fun law => OperationReindex.equation base lookup (part.equation law))
    (Presentation.Law.endpoint (written := part) source side) _
    (congrArg (fun cell : HeaderInclusion.CellData base => pack (cell.2.2.equation side)) exact)
  exact ⟨law, meaning.symm⟩

end LawTransport

section PrefixInterpretation

variable {SortLabel VarLabel Token Root Label : Type m}
  (whole : Table SortLabel VarLabel Token Root Label) (visible : Root → Prop)
  {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  (body : Body (J := J) whole)
  {policy : ∀ header : Table.Checked sorts whole, DeclarativeRaw.Named.Source.GuardPolicy (sig := header.signature) C}
  (compiler : Independent.Compiled body sortEq Assembly.classical policy)
  (laws : LawSelection whole body) (closed : Closed whole visible body compiler laws)

set_option hygiene false in
local notation "Prefix" => compiledPrefix whole visible body compiler laws closed
set_option hygiene false in
local notation "Recovered" => recoverSource whole visible body compiler laws closed
set_option hygiene false in
local notation "WideWritten" => compiler.result.certificate.lower
set_option hygiene false in
local notation "LocalWritten" => (Prefix).result.certificate.lower
set_option hygiene false in
local notation "Into" => (fun root : {root : Root // visible root} => root.val)

def outerIndex {i d} (name : body.IndexLaw i d) : (WideWritten).IndexLaw i d :=
  cast (AppendConstruction.acceptedIndexType compiler.bodyRead compiler.result).symm name

def outerCell (name : body.Identity) : (WideWritten).Identity :=
  cast (AppendConstruction.acceptedCellType compiler.bodyRead compiler.result).symm name

theorem prefix_domain (op : (Prefix).headers.signature.Operation) :
    (WideWritten).domains.context (OperationReindex.operation compiler.headers.signature Into op) =
      OperationReindex.context compiler.headers.signature Into ((LocalWritten).domains.context op) :=
  ((Recovered).domainTyped op).symm

theorem prefix_index {i d} (name : {address : body.IndexLaw i d // laws.index address}) :
    OperationReindex.equation compiler.headers.signature Into ((LocalWritten).indexEquation name) =
      (WideWritten).indexEquation (outerIndex whole body compiler name.val) :=
  (Recovered).indexTyped name

theorem prefix_cell (name : {address : body.Identity // laws.cell address}) :
    HeaderInclusion.reindexCell compiler.headers.signature Into (cellValue LocalWritten name) =
      cellValue WideWritten (outerCell whole body compiler name.val) :=
  (Recovered).cellTyped name

theorem prefix_inclusion : Inclusion (base := compiler.headers.signature) Into WideWritten LocalWritten := by
  refine ⟨prefix_domain whole visible body compiler laws closed, ?_⟩
  intro i d law
  cases law with
  | index name =>
    exact ⟨.index (outerIndex whole body compiler name.val), (prefix_index whole visible body compiler laws closed name).symm⟩
  | endpoint name side =>
    exact endpoints_forward (base := compiler.headers.signature) Into LocalWritten WideWritten name (outerCell whole body compiler name.val)
      (prefix_cell whole visible body compiler laws closed name) side

variable {X : Diagram.{m,m,m} J}

def prefixRows (rows : Rows (C := C) compiler.headers.signature X) :
    Rows (C := C) (Prefix).headers.signature X :=
  OperationReindex.records compiler.headers.signature Into rows

theorem prefix_full (rows : Rows (C := C) compiler.headers.signature X) (full : Full WideWritten rows) :
    Full LocalWritten (prefixRows whole visible body compiler laws closed rows) :=
  (prefix_inclusion whole visible body compiler laws closed).restrict_full rows full

end PrefixInterpretation

section Family

variable {SortLabel VarLabel Token Root Label : Type m} {Index : Type m} [StageOrder Index]
  (whole : Table SortLabel VarLabel Token Root Label)
  {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  (body : Body (J := J) whole)
  {policy : ∀ header : Table.Checked sorts whole, DeclarativeRaw.Named.Source.GuardPolicy (sig := header.signature) C}
  (compiler : Independent.Compiled body sortEq Assembly.classical policy)

structure Family where
  visible : Index → Root → Prop
  selected : Index → LawSelection whole body
  closed : ∀ level, Closed whole (visible level) body compiler (selected level)
  roots_mono : ∀ {i j}, i ≤ j → ∀ root, visible i root → visible j root
  indices_mono : ∀ {i j}, i ≤ j → ∀ {sort dim} (name : body.IndexLaw sort dim),
    (selected i).index name → (selected j).index name
  cells_mono : ∀ {i j}, i ≤ j → ∀ (name : body.Identity), (selected i).cell name → (selected j).cell name

namespace Family

variable {whole body compiler} (family : Family (Index := Index) whole body compiler)

abbrev RootAt (level : Index) := {root : Root // family.visible level root}

def into (level : Index) : family.RootAt level → Root := Subtype.val

def along {i j : Index} (before : i ≤ j) (root : family.RootAt i) : family.RootAt j :=
  ⟨root.val, family.roots_mono before root.val root.property⟩

abbrev signatureAt (level : Index) : Signature J := OperationReindex.indexed compiler.headers.signature (family.into level)

noncomputable def compiledAt (level : Index) :=
  compiledPrefix whole (family.visible level) body compiler (family.selected level) (family.closed level)

noncomputable def presentationAt (level : Index) : Presentation (family.signatureAt level) :=
  (family.compiledAt level).result.certificate.lower

theorem inclusion_into (level : Index) :
    Inclusion (base := compiler.headers.signature) (family.into level) compiler.result.certificate.lower (family.presentationAt level) :=
  prefix_inclusion whole (family.visible level) body compiler (family.selected level) (family.closed level)

private def moveIndex {i j : Index} (before : i ≤ j) {sort dim}
    (name : {name : body.IndexLaw sort dim // (family.selected i).index name}) :
    {name : body.IndexLaw sort dim // (family.selected j).index name} :=
  ⟨name.val, family.indices_mono before name.val name.property⟩

private def moveCell {i j : Index} (before : i ≤ j) (name : {name : body.Identity // (family.selected i).cell name}) :
    {name : body.Identity // (family.selected j).cell name} :=
  ⟨name.val, family.cells_mono before name.val name.property⟩

theorem context_along {i j : Index} (before : i ≤ j) (op : (family.signatureAt i).Operation) :
    (family.presentationAt j).domains.context (OperationReindex.operation (family.signatureAt j) (family.along before) op) =
      OperationReindex.context (family.signatureAt j) (family.along before) ((family.presentationAt i).domains.context op) := by
  apply NestedTyping.context_inj (C := C) compiler.headers.signature (family.into j) (fun same => Subtype.ext same)
  erw [OperationReindex.context_compose]
  exact ((family.inclusion_into j).domains _).symm.trans ((family.inclusion_into i).domains op)

theorem index_along {i j : Index} (before : i ≤ j) {sort dim}
    (name : {name : body.IndexLaw sort dim // (family.selected i).index name}) :
    OperationReindex.equation (family.signatureAt j) (family.along before) ((family.presentationAt i).indexEquation name) =
      (family.presentationAt j).indexEquation (family.moveIndex before name) := by
  apply NestedTyping.equation_inj (C := C) compiler.headers.signature (family.into j) (fun same => Subtype.ext same)
  erw [OperationReindex.equation_compose]
  exact (prefix_index whole (family.visible i) body compiler (family.selected i) (family.closed i) name).trans
    (prefix_index whole (family.visible j) body compiler (family.selected j) (family.closed j) (family.moveIndex before name)).symm

theorem cell_along {i j : Index} (before : i ≤ j) (name : {name : body.Identity // (family.selected i).cell name}) :
    HeaderInclusion.reindexCell (family.signatureAt j) (family.along before) (cellValue (family.presentationAt i) name) =
      cellValue (family.presentationAt j) (family.moveCell before name) := by
  apply NestedTyping.cell_inj (C := C) compiler.headers.signature (family.into j) (fun same => Subtype.ext same)
  erw [NestedTyping.cell_compose]
  exact (prefix_cell whole (family.visible i) body compiler (family.selected i) (family.closed i) name).trans
    (prefix_cell whole (family.visible j) body compiler (family.selected j) (family.closed j) (family.moveCell before name)).symm

theorem inclusion_along {i j : Index} (before : i ≤ j) :
    Inclusion (base := family.signatureAt j) (family.along before) (family.presentationAt j) (family.presentationAt i) := by
  refine ⟨family.context_along before, ?_⟩
  intro sort dim law
  cases law with
  | index name => exact ⟨.index (family.moveIndex before name), (family.index_along before name).symm⟩
  | endpoint name side =>
    exact endpoints_forward (base := family.signatureAt j) (family.along before) (family.presentationAt i)
      (family.presentationAt j) name (family.moveCell before name) (family.cell_along before name) side

variable {X Y : Diagram.{m,m,m} J}

def restrict (level : Index) (rows : Rows (C := C) compiler.headers.signature X) :
    Rows (C := C) (family.signatureAt level) X :=
  OperationReindex.records compiler.headers.signature (family.into level) rows

def restrictAlong {i j : Index} (before : i ≤ j) (rows : Rows (C := C) (family.signatureAt j) X) :
    Rows (C := C) (family.signatureAt i) X :=
  OperationReindex.records (family.signatureAt j) (family.along before) rows

theorem restrict_through {i j : Index} (before : i ≤ j) (rows : Rows (C := C) compiler.headers.signature X) :
    family.restrictAlong before (family.restrict j rows) = family.restrict i rows := rfl

theorem restrict_trans {i j k : Index} (before : i ≤ j) (later : j ≤ k)
    (rows : Rows (C := C) (family.signatureAt k) X) :
    family.restrictAlong before (family.restrictAlong later rows) = family.restrictAlong (StageOrder.trans before later) rows := rfl

theorem restrict_full (level : Index) (rows : Rows (C := C) compiler.headers.signature X)
    (full : Full compiler.result.certificate.lower rows) : Full (family.presentationAt level) (family.restrict level rows) :=
  (family.inclusion_into level).restrict_full rows full

theorem restrictAlong_full {i j : Index} (before : i ≤ j) (rows : Rows (C := C) (family.signatureAt j) X)
    (full : Full (family.presentationAt j) rows) : Full (family.presentationAt i) (family.restrictAlong before rows) :=
  (family.inclusion_along before).restrict_full rows full

def restrictMap (level : Index) {source : Rows (C := C) compiler.headers.signature X}
    {target : Rows (C := C) compiler.headers.signature Y} {map : DiagramMap X Y}
    (strict : DemandInterpretation.Map source target map) :
    DemandInterpretation.Map (family.restrict level source) (family.restrict level target) map :=
  OperationReindex.rowMap compiler.headers.signature (family.into level) source strict

def restrictMapAlong {i j : Index} (before : i ≤ j) {source : Rows (C := C) (family.signatureAt j) X}
    {target : Rows (C := C) (family.signatureAt j) Y} {map : DiagramMap X Y}
    (strict : DemandInterpretation.Map source target map) :
    DemandInterpretation.Map (family.restrictAlong before source) (family.restrictAlong before target) map :=
  OperationReindex.rowMap (family.signatureAt j) (family.along before) source strict

theorem restrictMap_through {i j : Index} (before : i ≤ j) {source : Rows (C := C) compiler.headers.signature X}
    {target : Rows (C := C) compiler.headers.signature Y} {map : DiagramMap X Y}
    (strict : DemandInterpretation.Map source target map) :
    family.restrictMapAlong before (family.restrictMap j strict) = family.restrictMap i strict := rfl

theorem restrictMap_trans {i j k : Index} (before : i ≤ j) (later : j ≤ k)
    {source : Rows (C := C) (family.signatureAt k) X} {target : Rows (C := C) (family.signatureAt k) Y}
    {map : DiagramMap X Y} (strict : DemandInterpretation.Map source target map) :
    family.restrictMapAlong before (family.restrictMapAlong later strict) =
      family.restrictMapAlong (StageOrder.trans before later) strict := rfl

/-- Covering assumptions concern actual constructor roots and original
    raw law addresses. Directedness only identifies overlapping rows. -/
structure Covers : Prop where
  together : ∀ i j : Index, ∃ k, i ≤ k ∧ j ≤ k
  roots : ∀ root, ∃ level, family.visible level root
  indices : ∀ {sort dim} (name : body.IndexLaw sort dim), ∃ level, (family.selected level).index name
  cells : ∀ name : body.Identity, ∃ level, (family.selected level).cell name

variable (covers : family.Covers)

private theorem uncast {A B : Type m} (same : A = B) (value : A) :
    cast same.symm (cast same value) = value := by
  cases same
  rfl

include covers in
theorem covers_law {i d} (law : compiler.result.certificate.lower.Law i d) :
    ∃ (level : Index) (found : (family.presentationAt level).Law i d),
      compiler.result.certificate.lower.equation law =
        OperationReindex.equation compiler.headers.signature (family.into level) ((family.presentationAt level).equation found) := by
  cases law with
  | index name =>
    let raw := cast (AppendConstruction.acceptedIndexType compiler.bodyRead compiler.result) name
    obtain ⟨level, present⟩ := covers.indices raw
    let localName := (⟨raw, present⟩ : {name : body.IndexLaw _ _ // (family.selected level).index name})
    have same : outerIndex whole body compiler raw = name :=
      uncast (AppendConstruction.acceptedIndexType compiler.bodyRead compiler.result) name
    exact ⟨level, .index localName,
      (congrArg compiler.result.certificate.lower.indexEquation same).symm.trans
        (prefix_index whole (family.visible level) body compiler (family.selected level) (family.closed level) localName).symm⟩
  | endpoint name side =>
    let raw := cast (AppendConstruction.acceptedCellType compiler.bodyRead compiler.result) name
    obtain ⟨level, present⟩ := covers.cells raw
    let localName : {name : body.Identity // (family.selected level).cell name} := ⟨raw, present⟩
    have same : outerCell whole body compiler raw = name :=
      uncast (AppendConstruction.acceptedCellType compiler.bodyRead compiler.result) name
    have bundle := (prefix_cell whole (family.visible level) body compiler (family.selected level)
      (family.closed level) localName).trans (congrArg (cellValue compiler.result.certificate.lower) same)
    obtain ⟨found, agrees⟩ := endpoints_backward (family.into level) (family.presentationAt level)
      compiler.result.certificate.lower localName name bundle side
    exact ⟨level, found, agrees⟩

def localOperation (level : Index) (op : compiler.headers.signature.Operation) (present : family.visible level op.1) :
    (family.signatureAt level).Operation := ⟨⟨op.1, present⟩, op.2⟩

include covers in
theorem operation_coverage (op : compiler.headers.signature.Operation) :
    ∃ level, ∃ found : (family.signatureAt level).Operation,
      OperationReindex.operation compiler.headers.signature (family.into level) found = op := by
  obtain ⟨level, present⟩ := covers.roots op.1
  exact ⟨level, family.localOperation level op present, rfl⟩

/-- Each row structure of a coherent family is over the same diagram. -/
structure CoherentRows (X : Diagram.{m,m,m} J) where
  atLevel : ∀ level, Rows (C := C) (family.signatureAt level) X
  compatible : ∀ {i j} (before : i ≤ j), family.restrictAlong before (atLevel j) = atLevel i

namespace CoherentRows

def ofWhole (rows : Rows (C := C) compiler.headers.signature X) : family.CoherentRows X :=
  ⟨fun level => family.restrict level rows, fun {_ _} before => family.restrict_through before rows⟩

variable {family} (rows : family.CoherentRows X)

include covers in
private theorem same_operation {i j : Index} (op : compiler.headers.signature.Operation)
    (atI : family.visible i op.1) (atJ : family.visible j op.1) :
    rowData (rows.atLevel i) (family.localOperation i op atI) =
      rowData (rows.atLevel j) (family.localOperation j op atJ) := by
  obtain ⟨k, iToK, jToK⟩ := covers.together i j
  have first := congrArg (fun data => rowData data (family.localOperation i op atI)) (rows.compatible iToK)
  have next := congrArg (fun data => rowData data (family.localOperation j op atJ)) (rows.compatible jToK)
  exact first.symm.trans next

noncomputable def glue : Rows (C := C) compiler.headers.signature X :=
  ofData (D := C) fun op =>
    let level := Classical.choose (covers.roots op.1)
    let present := Classical.choose_spec (covers.roots op.1)
    rowData (rows.atLevel level) (family.localOperation level op present)

theorem restrict_glue (level : Index) : family.restrict level (rows.glue covers) = rows.atLevel level := by
  apply data_ext
  rintro ⟨⟨root, present⟩, slot⟩
  let op : compiler.headers.signature.Operation := ⟨root, slot⟩
  exact rows.same_operation covers op (Classical.choose_spec (covers.roots op.1)) present

theorem glue_ofWhole (model : Rows (C := C) compiler.headers.signature X) :
    (ofWhole family model).glue covers = model := by
  apply data_ext
  rintro ⟨root, slot⟩
  rfl

theorem glue_unique (another : Rows (C := C) compiler.headers.signature X)
    (seen : ∀ level, family.restrict level another = rows.atLevel level) : another = rows.glue covers := by
  apply data_ext
  intro op
  let level := Classical.choose (covers.roots op.1)
  let present := Classical.choose_spec (covers.roots op.1)
  exact congrArg (fun data => rowData data (family.localOperation level op present)) (seen level)

end CoherentRows

include covers in
/-- Complete fullness on the outer source is detected jointly by all
    actual covering prefixes, including both endpoints of every cell. -/
theorem full_iff (rows : Rows (C := C) compiler.headers.signature X) :
    Full compiler.result.certificate.lower rows ↔
      ∀ level, Full (family.presentationAt level) (family.restrict level rows) := by
  constructor
  · intro all level
    exact family.restrict_full level rows all
  · intro atLevels
    let whole := compiler.result.certificate.lower
    let functional : TargetEvaluation.Functional rows := fun {op} first next agrees => by
      obtain ⟨level, localOp, rfl⟩ := family.operation_coverage covers op
      exact (atLevels level).1.functional (op := localOp) first next agrees
    refine ⟨⟨functional, ?_, ?_⟩, ?_⟩
    · intro op env checks
      have valid := ((whole.domains.context op).valid_iff_checks rows functional env).mpr checks
      obtain ⟨level, localOp, rfl⟩ := family.operation_coverage covers op
      let context := (family.presentationAt level).domains.context localOp
      let localRows := family.restrict level rows
      have inside := ((family.inclusion_into level).valid_iff rows localOp env).mpr valid
      exact (atLevels level).1.eligible (op := localOp) env
        ((context.valid_iff_checks localRows (atLevels level).1.functional env).mp inside)
    · intro op row
      let env := fun slot => rows.input row slot
      apply ((whole.domains.context op).valid_iff_checks rows functional env).mp
      obtain ⟨level, localOp, rfl⟩ := family.operation_coverage covers op
      let context := (family.presentationAt level).domains.context localOp
      let localRows := family.restrict level rows
      have inside := (context.valid_iff_checks localRows (atLevels level).1.functional env).mpr
        ((atLevels level).1.reverse (op := localOp) row)
      exact ((family.inclusion_into level).valid_iff rows localOp env).mp inside
    · intro i d law
      obtain ⟨level, read, exact⟩ := family.covers_law covers law
      have computes := (OperationReindex.equation_iff compiler.headers.signature (family.into level) rows
        ((family.presentationAt level).equation read)).mp ((atLevels level).2 read)
      exact Eq.mpr (congrArg (PresentationEquivalence.Observation.Computes rows) exact) computes

theorem CoherentRows.glue_full (rows : family.CoherentRows X)
    (full : ∀ level, Full (family.presentationAt level) (rows.atLevel level)) :
    Full compiler.result.certificate.lower (rows.glue covers) :=
  (family.full_iff covers (rows.glue covers)).mpr (fun level => (rows.restrict_glue covers level).symm ▸ full level)

include covers in
/-- A coherent family of complete prefix models reconstructs one
    unique complete model with the exact restrictions. -/
theorem CoherentRows.exists_unique_full (rows : family.CoherentRows X)
    (full : ∀ level, Full (family.presentationAt level) (rows.atLevel level)) :
    ∃ target : Rows (C := C) compiler.headers.signature X,
      Full compiler.result.certificate.lower target ∧
      (∀ level, family.restrict level target = rows.atLevel level) ∧
      ∀ another : Rows (C := C) compiler.headers.signature X,
        (∀ level, family.restrict level another = rows.atLevel level) → another = target :=
  ⟨rows.glue covers, CoherentRows.glue_full (family := family) covers rows full,
    rows.restrict_glue covers, fun other exact => rows.glue_unique covers other exact⟩

variable {source : Rows (C := C) compiler.headers.signature X} {target : Rows (C := C) compiler.headers.signature Y}
  {map : DiagramMap X Y}

private theorem maps_ext {sig : Signature J} {domain : Rows (C := C) sig X} {codomain : Rows (C := C) sig Y}
    {first next : DemandInterpretation.Map domain codomain map}
    (same : ∀ op row, first.row (op := op) row = next.row (op := op) row) : first = next := by
  cases first with
  | mk first inputs outputs =>
    cases next with
    | mk next inputs' outputs' =>
      have rowsEq : @first = @next := funext (fun op => funext (same op))
      cases rowsEq
      rfl

private noncomputable def liftMaps
    (proved : ∀ level, DemandInterpretation.Map (family.restrict level source) (family.restrict level target) map) :
    DemandInterpretation.Map source target map where
  row {op} row :=
    let level := Classical.choose (covers.roots op.1)
    let present := Classical.choose_spec (covers.roots op.1)
    (proved level).row (op := family.localOperation level op present) row
  input {op} row slot :=
    let level := Classical.choose (covers.roots op.1)
    let present := Classical.choose_spec (covers.roots op.1)
    (proved level).input (op := family.localOperation level op present) row slot
  output {op} row :=
    let level := Classical.choose (covers.roots op.1)
    let present := Classical.choose_spec (covers.roots op.1)
    (proved level).output (op := family.localOperation level op present) row

include covers in
/-- Existence of a strict map along a fixed diagram map is detected
    on all actual recovered prefixes. -/
theorem strict_iff :
    Nonempty (DemandInterpretation.Map source target map) ↔ ∀ level,
      Nonempty (DemandInterpretation.Map (family.restrict level source) (family.restrict level target) map) :=
  ⟨fun ⟨strict⟩ level => ⟨family.restrictMap level strict⟩,
    fun atAll => ⟨family.liftMaps covers (fun level => Classical.choice (atAll level))⟩⟩

structure CoherentMaps (source : Rows (C := C) compiler.headers.signature X) (target : Rows (C := C) compiler.headers.signature Y)
    (map : DiagramMap X Y) where
  atLevel : ∀ level, DemandInterpretation.Map (family.restrict level source) (family.restrict level target) map
  compatible : ∀ {i j} (before : i ≤ j), family.restrictMapAlong before (atLevel j) = atLevel i

namespace CoherentMaps

def ofWhole (strict : DemandInterpretation.Map source target map) : family.CoherentMaps source target map :=
  ⟨fun level => family.restrictMap level strict, fun {_ _} before => family.restrictMap_through before strict⟩

variable {family} (selected : family.CoherentMaps source target map)

noncomputable def glue : DemandInterpretation.Map source target map := family.liftMaps covers selected.atLevel

include covers in
private theorem same_operation {i j : Index} (op : compiler.headers.signature.Operation)
    (atI : family.visible i op.1) (atJ : family.visible j op.1) (row : source.Row op) :
    (selected.atLevel i).row (op := family.localOperation i op atI) row =
      (selected.atLevel j).row (op := family.localOperation j op atJ) row := by
  obtain ⟨k, iToK, jToK⟩ := covers.together i j
  have first := congrArg (fun strict => strict.row (op := family.localOperation i op atI) row) (selected.compatible iToK)
  have next := congrArg (fun strict => strict.row (op := family.localOperation j op atJ) row) (selected.compatible jToK)
  exact first.symm.trans next

theorem restrict_glue (level : Index) : family.restrictMap level (selected.glue covers) = selected.atLevel level := by
  apply maps_ext
  rintro ⟨⟨root, present⟩, slot⟩ row
  let op : compiler.headers.signature.Operation := ⟨root, slot⟩
  exact selected.same_operation covers op (Classical.choose_spec (covers.roots op.1)) present row

theorem glue_unique (another : DemandInterpretation.Map source target map)
    (seen : ∀ i, family.restrictMap i another = selected.atLevel i) : another = selected.glue covers := by
  apply maps_ext
  intro op row
  let level := Classical.choose (covers.roots op.1)
  let present := Classical.choose_spec (covers.roots op.1)
  exact congrArg (fun witness => witness.row (op := family.localOperation level op present) row) (seen level)

end CoherentMaps

include covers in
/-- The actual whole compiler's free model over its original seed is
    initial with strictness tested on the exact, coherently glued prefix rows. -/
theorem initial_over_family (base : Diagram.{m,m,m} J)
    (rows : family.CoherentRows Y) (valid : ∀ level, Full (family.presentationAt level) (rows.atLevel level))
    (seed : DiagramMap base Y) :
    let written := compiler.result.certificate.lower
    ∃ map : DiagramMap (ConsequentLaws.canonicalAt written C base) Y,
      (∀ level, Nonempty (DemandInterpretation.Map
        (family.restrict level (written.model C base)) (rows.atLevel level) map)) ∧
      ScheduledTarget.composeMap (ConsequentLaws.seedInclusion written C base) map = seed ∧
      ∀ other, (∀ level, Nonempty (DemandInterpretation.Map
        (family.restrict level (written.model C base)) (rows.atLevel level) other)) →
        ScheduledTarget.composeMap (ConsequentLaws.seedInclusion written C base) other = seed → other = map := by
  let model := rows.glue covers
  have full : Full compiler.result.certificate.lower model := rows.glue_full (family := family) covers valid
  obtain ⟨map, strict, fixed, unique⟩ := compiler.result.certificate.original_seed_initial base model full.1 full.2 seed
  have onEach := (family.strict_iff covers).mp strict
  refine ⟨map, fun level => (rows.restrict_glue covers level) ▸ onEach level, fixed, ?_⟩
  intro other atAll keeps
  obtain ⟨strict⟩ := (family.strict_iff covers).mpr (fun level => (rows.restrict_glue covers level).symm ▸ atAll level)
  exact unique other strict keeps

end Family

/-- Give a birth stage to each actual original declaration and law.
    Dependencies are checked on the independent original clauses at
    their real constructor choices and signed endpoint addresses. -/
structure Births where
  rootAt : Root → Index
  indexAt : ∀ {i d}, body.IndexLaw i d → Index
  cellAt : body.Identity → Index
  domains : ∀ op : compiler.headers.signature.Operation, ∀ root,
    DependencyProvenance.domains root (body.arguments (compiler.headers.rawOperation op)) → rootAt root ≤ rootAt op.1
  indices : ∀ {i d} (name : body.IndexLaw i d) root,
    DependencyProvenance.rawEquation root (body.index name) → rootAt root ≤ indexAt name
  cells : ∀ name : body.Identity, ∀ root side,
    DependencyProvenance.rawCellEndpoint root (body.identity name) side → rootAt root ≤ cellAt name

namespace Births

variable (births : Births (Index := Index) whole body compiler)

/-- The compiler recovers all initial stage restrictions from the same
    accepted source. Their actual raw closure follows by transitivity. -/
def prefixFamily : Family (Index := Index) whole body compiler where
  visible stage root := births.rootAt root ≤ stage
  selected stage := ⟨fun key => births.indexAt key ≤ stage, fun key => births.cellAt key ≤ stage⟩
  closed stage := by
    constructor
    · intro op root found
      exact StageOrder.trans (births.domains (OperationReindex.operation compiler.headers.signature
        (fun root : {root : Root // births.rootAt root ≤ stage} => root.val) op) root found) op.1.property
    · intro i d key root found
      exact StageOrder.trans (births.indices key.val root found) key.property
    · intro key root side found
      exact StageOrder.trans (births.cells key.val root side found) key.property
  roots_mono before _ found := StageOrder.trans found before
  indices_mono := by
    intro i j before sort dim name found
    exact StageOrder.trans found before
  cells_mono before _ found := StageOrder.trans found before

theorem cover (directed : ∀ i j : Index, ∃ k, i ≤ k ∧ j ≤ k) : births.prefixFamily.Covers :=
  ⟨directed, fun root => ⟨births.rootAt root, StageOrder.refl _⟩,
    fun key => ⟨births.indexAt key, StageOrder.refl _⟩,
    fun key => ⟨births.cellAt key, StageOrder.refl _⟩⟩

end Births
end Family

end Models

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.RawPrefixRecovery
