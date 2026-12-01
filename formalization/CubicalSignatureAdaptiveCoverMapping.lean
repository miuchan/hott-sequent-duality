import CubicalSignatureAdaptiveCoverModels

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps

open Signature LedgerIteration ConstructorCharts ScheduledTarget
open DeclarativeRaw.Named (Names)
open RawPrefixRecovery.Models (Rows)
open BoundSides (CubeSub)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}

namespace Tests

private def parameter {d e k : Nat} (sub : CubeSub d e) (point : (representable e).At k) : (representable d).At k :=
  Quot.lift (fun probe => Quot.mk _ (sub.thenDo probe)) (fun _ _ same => Quot.sound (same.before sub)) point

private theorem parameter_natural {d e k l : Nat} (sub : CubeSub d e) (point : (representable e).At k)
    (next : CubeSub k l) :
    (representable d).restrict (parameter sub point) next = parameter sub ((representable e).restrict point next) := by
  induction point using Quot.ind with
  | mk probe => exact congrArg (Quot.mk _) (cube_compose sub probe next)

private theorem parameter_id {d k : Nat} (point : (representable d).At k) :
    parameter CubeSub.identity point = point := by
  induction point using Quot.ind with
  | mk probe => rfl

private theorem parameter_compose {d e f k : Nat} (first : CubeSub d e) (next : CubeSub e f)
    (point : (representable f).At k) :
    parameter first (parameter next point) = parameter (first.thenDo next) point := by
  induction point using Quot.ind with
  | mk probe => exact congrArg (Quot.mk _) (cube_compose first next probe).symm

private theorem parameter_congr {d e k : Nat} {first next : CubeSub d e} (same : CubeEquivalent first next)
    (point : (representable e).At k) : parameter first point = parameter next point := by
  induction point using Quot.ind with
  | mk probe => exact Quot.sound (same.after probe)

abbrev space (base : Presheaf.{m}) (d : Nat) : Presheaf.{m} where
  At k := base.At k × (representable d).At k
  restrict point sub := (base.restrict point.1 sub, (representable d).restrict point.2 sub)
  identity point := Prod.ext (base.identity point.1) ((representable d).identity point.2)
  compose point first next := Prod.ext (base.compose point.1 first next)
    ((representable d).compose point.2 first next)
  congruent := by
    intro _ _ point _ _ same
    exact Prod.ext (base.congruent point.1 same) ((representable d).congruent point.2 same)

abbrev diagram (base : Diagram.{m,m,m} J) (d : Nat) : Diagram.{m,m,m} J where
  carrier i := space (base.carrier i) d
  arrow f := ⟨fun point => ((base.arrow f).apply point.1, point.2),
    fun point sub => Prod.ext ((base.arrow f).natural point.1 sub) rfl⟩
  identity point := Prod.ext (base.identity point.1) rfl
  compose first next point := Prod.ext (base.compose first next point.1) rfl

def change (base : Diagram.{m,m,m} J) {d e : Nat} (sub : CubeSub d e) :
    DiagramMap (diagram base e) (diagram base d) where
  component _ := ⟨fun point => (point.1, parameter sub point.2),
    fun point next => Prod.ext rfl (parameter_natural sub point.2 next)⟩
  commutes _ _ := rfl

def projection (base : Diagram.{m,m,m} J) (d : Nat) : DiagramMap (diagram base d) base where
  component _ := ⟨Prod.fst, fun _ _ => rfl⟩
  commutes _ _ := rfl

variable {base : Diagram.{m,m,m} J} {sig : Signature J} (source : Rows (C := C) sig base)

/-- All representable coordinates of one actual row, at each of its
    input cube degrees and the output cube degree. -/
structure Entry (op : sig.Operation) (d : Nat) where
  original : source.Row op
  inputs : ∀ slot : (sig.head op).inputs.scope.Variable, (representable d).At ((sig.head op).inputs.scope.cube slot)
  output : (representable d).At (sig.head op).cube

def records (d : Nat) : Rows (C := C) sig (diagram base d) where
  Row op := Entry source op d
  input entry slot := (source.input entry.original slot, entry.inputs slot)
  output entry := (source.output entry.original, entry.output)

variable {source}

def Entry.change {op : sig.Operation} {d e : Nat} (entry : Entry source op e) (sub : CubeSub d e) :
    Entry source op d :=
  ⟨entry.original, fun slot => parameter sub (entry.inputs slot), parameter sub entry.output⟩

private theorem Entry.ext {op : sig.Operation} {d : Nat} {left right : Entry source op d}
    (original : left.original = right.original) (inputs : ∀ slot, left.inputs slot = right.inputs slot)
    (output : left.output = right.output) : left = right := by
  cases left
  cases right
  congr
  exact funext inputs

theorem Entry.change_id {op : sig.Operation} {d : Nat} (entry : Entry source op d) :
    entry.change CubeSub.identity = entry :=
  Entry.ext rfl (fun slot => parameter_id (entry.inputs slot)) (parameter_id entry.output)

theorem Entry.change_compose {op : sig.Operation} {d e f : Nat}
    (entry : Entry source op f) (first : CubeSub d e) (next : CubeSub e f) :
    (entry.change next).change first = entry.change (first.thenDo next) :=
  Entry.ext rfl (fun slot => parameter_compose first next (entry.inputs slot)) (parameter_compose first next entry.output)

theorem Entry.change_congr {op : sig.Operation} {d e : Nat} (entry : Entry source op e)
    {first next : CubeSub d e} (same : CubeEquivalent first next) : entry.change first = entry.change next :=
  Entry.ext rfl (fun slot => parameter_congr same (entry.inputs slot)) (parameter_congr same entry.output)

def reindexRows {d e : Nat} (sub : CubeSub d e) :
    DemandInterpretation.Map (records source e) (records source d) (change base sub) where
  row entry := entry.change sub
  input _ _ := rfl
  output _ := rfl

def projectionRows (d : Nat) :
    DemandInterpretation.Map (records source d) source (projection base d) where
  row := Entry.original
  input _ _ := rfl
  output _ := rfl

private def zeroCoordinate (k : Nat) : (representable 0).At k :=
  Quot.mk _ fun name => name.elim0

private theorem zeroCoordinate_unique {k : Nat} (point : (representable 0).At k) : point = zeroCoordinate k := by
  induction point using Quot.ind with
  | mk named => exact Quot.sound (fun name => name.elim0)

def zero (base : Diagram.{m,m,m} J) : DiagramMap base (diagram base 0) where
  component _ := ⟨fun {k} point => (point, zeroCoordinate k),
    fun _ _ => Prod.ext rfl (zeroCoordinate_unique _)⟩
  commutes _ _ := rfl

def zeroEntry {op : sig.Operation} (entry : source.Row op) : Entry source op 0 :=
  ⟨entry, fun _ => zeroCoordinate _, zeroCoordinate _⟩

theorem zeroEntry_original {op : sig.Operation} (entry : Entry source op 0) :
    zeroEntry entry.original = entry :=
  Entry.ext rfl (fun slot => (zeroCoordinate_unique (entry.inputs slot)).symm)
    (zeroCoordinate_unique entry.output).symm

def zeroRows : DemandInterpretation.Map source (records source 0) (zero base) where
  row := zeroEntry
  input _ _ := rfl
  output _ := rfl

end Tests

variable {X Y : Diagram.{m,m,m} J} {sig : Signature J}
  (source : Rows (C := C) sig X) (target : Rows (C := C) sig Y)

structure Cell (d : Nat) where
  value : DiagramMap (Tests.diagram X d) Y
  rows : DemandInterpretation.Map (Tests.records source d) target value

namespace Cell

variable {source target}

theorem ext {d : Nat} {first next : Cell source target d} (equal : first.value = next.value)
    (rowValues : ∀ op entry, first.rows.row (op := op) entry = next.rows.row (op := op) entry) :
    first = next := by
  cases first with
  | mk first firstStrict =>
    cases next with
    | mk next nextStrict =>
      change first = next at equal
      subst next
      cases firstStrict with
      | mk first inputs outputs =>
        cases nextStrict with
        | mk next nextInputs nextOutputs =>
          have agrees : @first = @next := funext fun op => funext (rowValues op)
          cases agrees
          rfl

def pull {d e : Nat} (value : Cell source target d) (sub : CubeSub d e) : Cell source target e :=
  ⟨composeMap (Tests.change X sub) value.value, composeRows (Tests.reindexRows sub) value.rows⟩

theorem pull_id {d : Nat} (value : Cell source target d) : value.pull CubeSub.identity = value := by
  apply ext
  · apply DiagramMap.ext_components
    intro i k point
    exact congrArg (fun time => (value.value.component i).apply (point.1, time)) (Tests.parameter_id point.2)
  · intro op entry
    exact congrArg (value.rows.row (op := op)) (Tests.Entry.change_id entry)

theorem pull_compose {d e f : Nat} (value : Cell source target d) (first : CubeSub d e) (next : CubeSub e f) :
    (value.pull first).pull next = value.pull (first.thenDo next) := by
  apply ext
  · apply DiagramMap.ext_components
    intro i k point
    exact congrArg (fun time => (value.value.component i).apply (point.1, time))
      (Tests.parameter_compose first next point.2)
  · intro op entry
    exact congrArg (value.rows.row (op := op)) (Tests.Entry.change_compose entry first next)

theorem pull_congr {d e : Nat} (value : Cell source target d) {first next : CubeSub d e}
    (same : CubeEquivalent first next) : value.pull first = value.pull next := by
  apply ext
  · apply DiagramMap.ext_components
    intro i k point
    exact congrArg (fun time => (value.value.component i).apply (point.1, time)) (Tests.parameter_congr same point.2)
  · intro op entry
    exact congrArg (value.rows.row (op := op)) (Tests.Entry.change_congr entry same)

abbrev Ordinary (source : Rows (C := C) sig X) (target : Rows (C := C) sig Y) :=
  (map : DiagramMap X Y) × DemandInterpretation.Map source target map

def atZero (value : Cell source target 0) : Ordinary source target :=
  ⟨composeMap (Tests.zero X) value.value, composeRows Tests.zeroRows value.rows⟩

def fromStrict (value : Ordinary source target) : Cell source target 0 :=
  ⟨composeMap (Tests.projection X 0) value.1, composeRows (Tests.projectionRows 0) value.2⟩

theorem fromStrict_atZero (value : Cell source target 0) : fromStrict value.atZero = value := by
  apply ext
  · apply DiagramMap.ext_components
    intro i k point
    exact congrArg (fun time => (value.value.component i).apply (point.1, time))
      (Tests.zeroCoordinate_unique point.2).symm
  · intro op entry
    exact congrArg (value.rows.row (op := op)) (Tests.zeroEntry_original entry)

theorem atZero_fromStrict (value : Ordinary source target) : (fromStrict value).atZero = value := by
  cases value
  rfl

/-- The identity of the actual test-row diagram gives a cube with
    genuine representable coordinates. -/
def probe (source : Rows (C := C) sig X) (d : Nat) : Cell source (Tests.records source d) d where
  value := ⟨fun i => Map.identityMap ((Tests.diagram X d).carrier i), fun _ _ => rfl⟩
  rows := ⟨id, fun _ _ => rfl, fun _ => rfl⟩

theorem probe_detects_coordinates (source : Rows (C := C) sig X) {d e : Nat}
    {first next : CubeSub d e} (i : J.Obj) (point : (X.carrier i).At e)
    (same : (probe source d).pull first = (probe source d).pull next) :
    (Quot.mk CubeEquivalent first : (representable d).At e) = Quot.mk _ next := by
  let generic : (representable e).At e := Quot.mk _ CubeSub.identity
  have reading := congrArg (fun (cell : Cell source (Tests.records source d) e) =>
    ((cell.value.component i).apply (point, generic)).2) same
  change Quot.mk CubeEquivalent (first.thenDo CubeSub.identity) = Quot.mk CubeEquivalent (next.thenDo CubeSub.identity) at reading
  simpa only [cube_right_identity] using reading

end Cell

/-- Cubes are literal strict row interpretations of the test diagram,
    with precomposition by all substitutions in the cube category. -/
def global : Presheaf.{m} where
  At d := Cell source target d
  restrict value sub := value.pull sub
  identity value := value.pull_id
  compose value first next := value.pull_compose first next
  congruent := by
    intro _ _ value _ _ same
    exact value.pull_congr same

section Cover

variable {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} {header : Table.Checked sorts table} {body : Body (J := J) table}
  {I : Type m} {parts : I → Prefix (C := C) header body} (covers : Cover header body parts)
  (seed : Rows (C := C) header.signature X) (dest : Rows (C := C) header.signature Y)

/-- Each piece uses the same actual cubical carrier map. Its row
    witnesses agree on every common operation choice. -/
structure OverlapCell (d : Nat) where
  value : DiagramMap (Tests.diagram X d) Y
  rows : MatchingMaps (parts := parts) (Tests.records seed d) dest value

variable {seed dest}

def restrictPieces {d : Nat} (whole : Cell seed dest d) : OverlapCell (parts := parts) seed dest d :=
  ⟨whole.value, MatchingMaps.restrict (parts := parts) whole.rows⟩

noncomputable def assemblePieces {d : Nat} (pieces : OverlapCell (parts := parts) seed dest d) : Cell seed dest d :=
  ⟨pieces.value, pieces.rows.glue covers⟩

theorem assemble_restrict {d : Nat} (whole : Cell seed dest d) :
    assemblePieces covers (restrictPieces (parts := parts) whole) = whole := by
  cases whole with
  | mk value rows =>
    exact congrArg (Cell.mk value) (MatchingMaps.glue_restrict (parts := parts) covers rows)

private theorem matching_ext {d : Nat} {value : DiagramMap (Tests.diagram X d) Y}
    {first next : MatchingMaps (parts := parts) (Tests.records seed d) dest value}
    (same : first.atPiece = next.atPiece) : first = next := by
  cases first
  cases next
  cases same
  rfl

theorem restrict_assemble {d : Nat} (pieces : OverlapCell (parts := parts) seed dest d) :
    restrictPieces (assemblePieces covers pieces) = pieces := by
  cases pieces with
  | mk value rows =>
    apply congrArg (OverlapCell.mk value)
    apply matching_ext
    exact funext (rows.restrict_glue covers)

variable (seed dest)

/-- The compatible local cubes inherit the same cubical action; its
    exact pointwise formula is given by `overlap_restrict_rows`. -/
noncomputable def overlapPresheaf : Presheaf.{m} where
  At d := OverlapCell (parts := parts) seed dest d
  restrict pieces sub := restrictPieces ((assemblePieces covers pieces).pull sub)
  identity pieces := (congrArg restrictPieces ((assemblePieces covers pieces).pull_id)).trans (restrict_assemble covers pieces)
  compose pieces first next := by
    simp only [assemble_restrict, Cell.pull_compose]
  congruent := by
    intro _ _ value _ _ same
    exact congrArg restrictPieces ((assemblePieces covers value).pull_congr same)

variable {seed dest}

/-- The map on literal rows is local precomposition by the
    representable cube change. Gluing chooses no different row. -/
theorem overlap_restrict_rows {d e : Nat} (pieces : (overlapPresheaf covers seed dest).At d) (sub : CubeSub d e)
    (level : I) (op : (localSignature (parts := parts) level).Operation)
    (entry : (restrictRows (parts := parts) level (Tests.records seed e)).Row op) :
    (((overlapPresheaf covers seed dest).restrict pieces sub).rows.atPiece level).row (op := op) entry =
      (pieces.rows.atPiece level).row (op := op) (Tests.Entry.change entry sub) := by
  exact congrArg (fun rows => rows.row (op := op) (Tests.Entry.change entry sub))
    (pieces.rows.restrict_glue covers level)

variable (seed dest)

noncomputable def restriction : Map (global seed dest) (overlapPresheaf covers seed dest) where
  apply := restrictPieces
  natural whole sub := by
    exact congrArg (fun value => restrictPieces (value.pull sub)) (assemble_restrict covers whole)

noncomputable def reassembly : Map (overlapPresheaf covers seed dest) (global seed dest) where
  apply := assemblePieces covers
  natural pieces sub := (assemble_restrict covers ((assemblePieces covers pieces).pull sub)).symm

theorem reassemble_restrict {d : Nat} (whole : (global seed dest).At d) :
    (reassembly covers seed dest).apply ((restriction covers seed dest).apply whole) = whole :=
  assemble_restrict covers whole

theorem restrict_reassemble {d : Nat} (pieces : (overlapPresheaf covers seed dest).At d) :
    (restriction covers seed dest).apply ((reassembly covers seed dest).apply pieces) = pieces :=
  restrict_assemble covers pieces

/-- All specified cube restrictions, including shared edges and
    iterated faces of higher cubes, are read identically on both sides. -/
theorem boundary_iff {d : Nat} {FaceIndex : Type m} (degree : FaceIndex → Nat)
    (face : ∀ label, CubeSub d (degree label))
    (boundary : ∀ label, (overlapPresheaf covers seed dest).At (degree label)) :
    (∃ whole : (global seed dest).At d, ∀ label,
        (global seed dest).restrict whole (face label) = (reassembly covers seed dest).apply (boundary label)) ↔
      (∃ pieces : (overlapPresheaf covers seed dest).At d, ∀ label,
        (overlapPresheaf covers seed dest).restrict pieces (face label) = boundary label) := by
  constructor
  · rintro ⟨whole, consistent⟩
    refine ⟨(restriction covers seed dest).apply whole, fun label => ?_⟩
    exact ((restriction covers seed dest).natural whole (face label)).trans
      ((congrArg (restriction covers seed dest).apply (consistent label)).trans
        (restrict_reassemble covers seed dest (boundary label)))
  · rintro ⟨pieces, consistent⟩
    refine ⟨(reassembly covers seed dest).apply pieces, fun label => ?_⟩
    exact ((reassembly covers seed dest).natural pieces (face label)).trans
      (congrArg (reassembly covers seed dest).apply (consistent label))

section Sections

variable {seed dest} (over : DiagramMap Y X) (project : DemandInterpretation.Map dest seed over)

/-- Over the base means being a section on the carrier and returning
    the actual original assigned row at every test entry. -/
def IsSection {d : Nat} (whole : (global seed dest).At d) : Prop :=
  composeMap whole.value over = Tests.projection X d ∧
    ∀ op entry, project.row (op := op) (whole.rows.row (op := op) entry) =
      (entry : Tests.Entry seed op d).original

theorem section_pull {d e : Nat} {whole : (global seed dest).At d}
    (valid : IsSection over project whole) (sub : CubeSub d e) :
    IsSection over project ((global seed dest).restrict whole sub) := by
  refine ⟨?_, fun op entry => valid.2 op (entry.change sub)⟩
  apply DiagramMap.ext_components
  intro i k point
  exact congrArg (fun map : DiagramMap (Tests.diagram X d) X =>
    (map.component i).apply ((Tests.change X sub).component i |>.apply point)) valid.1

def GlobalSectionFace : Face (global seed dest) where
  holds := IsSection over project
  stable valid sub := section_pull over project valid sub

noncomputable def OverlapSectionFace : Face (overlapPresheaf covers seed dest) :=
  (GlobalSectionFace over project).pull (reassembly covers seed dest)

/-- Sectionhood is detected at the local row witnesses, on the same
    cubical map over the base. This uses coverage of actual operations. -/
theorem sections_at_pieces_iff {d : Nat} (pieces : (overlapPresheaf covers seed dest).At d) :
    (OverlapSectionFace covers over project).holds pieces ↔
      composeMap pieces.value over = Tests.projection X d ∧
        ∀ level (op : (localSignature (parts := parts) level).Operation)
          (entry : (restrictRows (parts := parts) level (Tests.records seed d)).Row op),
          project.row (op := OperationReindex.operation header.signature (included (parts := parts) level) op)
            ((pieces.rows.atPiece level).row (op := op) entry) = entry.original := by
  change IsSection over project (assemblePieces covers pieces) ↔ _
  let glued := (assemblePieces covers pieces).rows
  have compare (level : I) (op : (localSignature (parts := parts) level).Operation)
      (entry : (restrictRows (parts := parts) level (Tests.records seed d)).Row op) :
      glued.row (op := OperationReindex.operation header.signature (included (parts := parts) level) op) entry =
        (pieces.rows.atPiece level).row (op := op) entry :=
    congrArg (fun (rows : LocalMap (parts := parts) level (Tests.records seed d) dest pieces.value) =>
      rows.row (op := op) entry) (pieces.rows.restrict_glue covers level)
  constructor
  · intro valid
    refine ⟨valid.1, fun level op entry => ?_⟩
    rw [← compare level op entry]
    exact valid.2 _ entry
  · rintro ⟨overBase, atEach⟩
    refine ⟨overBase, fun op entry => ?_⟩
    obtain ⟨level, localOp, rfl⟩ := covers.operation op
    change project.row (glued.row entry) = entry.original
    rw [compare level localOp entry]
    exact atEach level localOp entry

noncomputable def restrictSection :
    Map (GlobalSectionFace over project).context (OverlapSectionFace covers over project).context where
  apply entry := ⟨(restriction covers seed dest).apply entry.val, by
    change IsSection over project (assemblePieces covers (restrictPieces entry.val))
    exact Eq.mpr (congrArg (IsSection over project) (assemble_restrict covers entry.val)) entry.property⟩
  natural entry sub := Subtype.ext ((restriction covers seed dest).natural entry.val sub)

noncomputable def reassembleSection :
    Map (OverlapSectionFace covers over project).context (GlobalSectionFace over project).context where
  apply entry := ⟨(reassembly covers seed dest).apply entry.val, entry.property⟩
  natural entry sub := Subtype.ext ((reassembly covers seed dest).natural entry.val sub)

theorem reassemble_restrict_section {d : Nat} (whole : (GlobalSectionFace over project).context.At d) :
    (reassembleSection covers over project).apply ((restrictSection covers over project).apply whole) = whole :=
  Subtype.ext (reassemble_restrict covers seed dest whole.val)

theorem restrict_reassemble_section {d : Nat} (pieces : (OverlapSectionFace covers over project).context.At d) :
    (restrictSection covers over project).apply ((reassembleSection covers over project).apply pieces) = pieces :=
  Subtype.ext (restrict_reassemble covers seed dest pieces.val)

end Sections

end Cover

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps
