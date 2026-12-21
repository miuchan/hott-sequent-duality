import CubicalSignatureAdaptiveSourceSemantics
import CubicalSignatureGeneratedProfiles

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AllFaces

open BoundSides
open DeclarativeRaw.Named (Names)
open LedgerIteration ConstructorCharts

universe m

/-- Coordinates are numbered from the most recently bound dimension,
as in the signed cube substitutions used by the raw checker. -/
def faceAt : {d : Nat} → Fin (d + 1) → Bool → CubeSub (d + 1) d
  | 0, _, side => CubeSub.close side
  | d + 1, coordinate, side =>
    Fin.cases (CubeSub.close side) (fun earlier : Fin (d + 1) => (faceAt earlier side).lift) coordinate

theorem faceAt_zero {d : Nat} (side : Bool) : faceAt (0 : Fin (d + 1)) side = CubeSub.close side := by
  cases d <;> rfl

theorem faceAt_succ {d : Nat} (coordinate : Fin (d + 1)) (side : Bool) :
    faceAt coordinate.succ side = (faceAt coordinate side).lift := rfl

/-- The later coordinate after deleting an earlier coordinate. -/
def afterEarlier {d : Nat} (first later : Fin (d + 2)) (ordered : first.val < later.val) : Fin (d + 1) :=
  ⟨later.val - 1, by have := later.isLt; omega⟩

/-- The earlier coordinate after deleting a later coordinate. -/
def afterLater {d : Nat} (first later : Fin (d + 2)) (ordered : first.val < later.val) : Fin (d + 1) :=
  ⟨first.val, by have := later.isLt; omega⟩

/-- Both ways of reaching a signed intersection are the same literal
substitution, including the renumbering of each surviving dimension. -/
theorem faceAt_interchange (d : Nat) (first later : Fin (d + 2)) (ordered : first.val < later.val)
    (left right : Bool) :
    (faceAt first left).thenDo (faceAt (afterEarlier first later ordered) right) =
      (faceAt later right).thenDo (faceAt (afterLater first later ordered) left) := by
  induction d with
  | zero =>
    have firstZero : first = 0 := Fin.ext (show first.val = 0 by have := later.isLt; omega)
    have laterOne : later = (0 : Fin 1).succ := Fin.ext (show later.val = 1 by have := later.isLt; omega)
    subst first later
    rw [faceAt_zero, faceAt_succ]
    exact ((faceAt (0 : Fin 1) right).lift_close left).symm
  | succ d ih =>
    revert ordered
    refine Fin.cases ?_ (fun first => ?_) first
    · refine Fin.cases ?_ (fun later => ?_) later
      · intro impossible
        exact (Nat.lt_irrefl 0 impossible).elim
      · intro ordered
        have lower : afterEarlier (0 : Fin (d + 3)) later.succ ordered = later := Fin.ext (Nat.succ_sub_one _)
        have upper : afterLater (0 : Fin (d + 3)) later.succ ordered = 0 := Fin.ext rfl
        rw [faceAt_zero, faceAt_succ, lower, upper, faceAt_zero]
        exact ((faceAt later right).lift_close left).symm
    · refine Fin.cases ?_ (fun later => ?_) later
      · intro impossible
        exact (Nat.not_lt_zero _ impossible).elim
      · intro ordered
        have original : first.val < later.val := Nat.lt_of_succ_lt_succ ordered
        have lower : afterEarlier first.succ later.succ ordered = (afterEarlier first later original).succ :=
          Fin.ext (by
            change later.val + 1 - 1 = later.val - 1 + 1
            omega)
        have upper : afterLater first.succ later.succ ordered = (afterLater first later original).succ := Fin.ext rfl
        rw [faceAt_succ, faceAt_succ, lower, upper, faceAt_succ, faceAt_succ,
          CubeSub.lift_compose, CubeSub.lift_compose, ih first later original]

theorem restrict_interchange (family : Presheaf.{m}) {d : Nat} (value : family.At (d + 2))
    (first later : Fin (d + 2)) (ordered : first.val < later.val) (left right : Bool) :
    family.restrict (family.restrict value (faceAt first left)) (faceAt (afterEarlier first later ordered) right) =
      family.restrict (family.restrict value (faceAt later right)) (faceAt (afterLater first later ordered) left) := by
  rw [family.compose, family.compose, faceAt_interchange d first later ordered]

/-- The weakening that adds the given number of recent dimensions,
preserving the order and signs of the original names. -/
def forgetRecent (degree recent : Nat) : CubeSub (degree - recent) degree :=
  fun coordinate => .literal ⟨coordinate.val + recent, by have := coordinate.isLt; omega⟩ true

variable {J : SortCategory.{m,m}} {SortLabel VarLabel Token Root RootLabel : Type m}

/-- A written higher cell specifies every codimension-one face in
the common retained constructor scope. -/
structure WrittenCell (table : Table SortLabel VarLabel Token Root RootLabel) where
  subject : Table.HeadName (RootLabel := RootLabel) (Token := Token)
  sort : J.Obj
  dimension : Nat
  names : ∀ ref : table.RawReference subject, Names VarLabel (table.rawLayout ref.val).Slot
  endpoints : table.RawReference subject → Fin (dimension + 1) → Bool → Term (J := J) table

namespace WrittenCell

variable {table : Table SortLabel VarLabel Token Root RootLabel} (source : WrittenCell (J := J) table)

def cell : Cell (J := J) table :=
  ⟨source.subject, source.dimension, source.names, fun ref side => source.endpoints ref 0 side⟩

def indexFace (coordinate : Fin (source.dimension + 1)) (side : Bool) : Equation table source.sort source.dimension :=
  ⟨source.subject, ⟨source.sort, source.dimension + 1, J.id source.sort, faceAt coordinate side⟩,
    source.names, fun ref => source.endpoints ref coordinate side⟩

def olderLaw (coordinate : Fin source.dimension) (side : Bool) : Equation table source.sort source.dimension :=
  source.indexFace coordinate.succ side

section IdentityTower

open GeneratedProfiles (CellType)
universe v

variable {Boundary : Type v} (type : CellType SortLabel VarLabel Boundary)
  (subject : Table.HeadName (RootLabel := RootLabel) (Token := Token))
  (sort : J.Obj) (baseDegree degree : Nat) (width : baseDegree + type.identityDepth = degree + 1)
  (names : ∀ ref : table.RawReference subject, Names VarLabel (table.rawLayout ref.val).Slot)
  (render : table.RawReference subject → Boundary → Term (J := J) table)
  (baseFace : table.RawReference subject → Fin baseDegree → Bool → Term (J := J) table)

private def weakenTerm (recent : Nat) (body : Term (J := J) table) : Term (J := J) table :=
  if recent = 0 then body else .restrict (degree - recent) degree (forgetRecent degree recent) body

/-- The outer identity supplies the newest pair. Older identity
layers are weakened across their later dimensions. If a decoded
argument already has a positive degree, its own faces supply the
remaining coordinates. -/
def fromTower : WrittenCell (J := J) table where
  subject := subject
  sort := sort
  dimension := degree
  names := names
  endpoints ref coordinate side :=
    if layer : coordinate.val < type.identityDepth then
      weakenTerm degree coordinate.val (render ref (type.endpointAt ⟨coordinate.val, layer⟩ side))
    else
      let axis : Fin baseDegree := ⟨coordinate.val - type.identityDepth, by
        have := coordinate.isLt
        omega⟩
      weakenTerm degree type.identityDepth (baseFace ref axis side)

theorem fromTower_identity (ref : table.RawReference subject) (coordinate : Fin (degree + 1)) (side : Bool)
    (layer : coordinate.val < type.identityDepth) :
    (fromTower type subject sort baseDegree degree width names render baseFace).endpoints ref coordinate side =
      weakenTerm degree coordinate.val (render ref (type.endpointAt ⟨coordinate.val, layer⟩ side)) := by
  simp only [fromTower, dite_eq_left layer]

theorem fromTower_base (ref : table.RawReference subject) (coordinate : Fin (degree + 1)) (side : Bool)
    (inherited : type.identityDepth ≤ coordinate.val) :
    (fromTower type subject sort baseDegree degree width names render baseFace).endpoints ref coordinate side =
      weakenTerm degree type.identityDepth (baseFace ref ⟨coordinate.val - type.identityDepth, by
        have := coordinate.isLt
        omega⟩ side) := by
  simp only [fromTower, dite_eq_right (Nat.not_lt.mpr inherited)]

/-- A positive identity tower over a named sort supplies all faces
without any inherited base coordinates. -/
def fromNamedTower (outer : type.identityDepth = degree + 1) : WrittenCell (J := J) table :=
  fromTower type subject sort 0 degree ((Nat.zero_add _).trans outer) names render (fun _ axis => axis.elim0)

theorem fromNamedTower_newest (outer : type.identityDepth = degree + 1)
    (ref : table.RawReference subject) (side : Bool) :
    (fromNamedTower type subject sort degree names render outer).cell.endpoint ref side =
      render ref (type.endpointAt ⟨0, outer ▸ Nat.zero_lt_succ degree⟩ side) := by
  have positive : 0 < type.identityDepth := by omega
  exact (fromTower_identity type subject sort 0 degree ((Nat.zero_add _).trans outer)
    names render (fun _ axis => axis.elim0) ref 0 side positive).trans rfl

end IdentityTower

variable {sortNames : Names SortLabel J.Obj} (header : Table.Checked sortNames table)

/-- The written degree and sort must agree with the actual subject
chosen by the generated profile. -/
structure Profile where
  subject : header.names.Reference source.subject
  sort : (header.signature.head subject.val).sort = source.sort
  cube : (header.signature.head subject.val).cube = source.dimension + 1

namespace Profile

variable {source header} (profile : Profile source header)

theorem same_subject (other : header.names.Reference source.subject) :
    profile.subject = other :=
  Subtype.ext (Option.some.inj (((header.names.exact _ _).mpr profile.subject.property).symm.trans
    ((header.names.exact _ _).mpr other.property)))

def face {ref : header.names.Reference source.subject} (coordinate : Fin (source.dimension + 1)) (side : Bool) :
    CubeSub (header.signature.head ref.val).cube source.dimension :=
  (profile.same_subject ref) ▸ (profile.cube.symm ▸ faceAt coordinate side)

def arrow {ref : header.names.Reference source.subject} : J.Hom (header.signature.head ref.val).sort source.sort :=
  (profile.same_subject ref) ▸ (profile.sort.symm ▸ J.id source.sort)

noncomputable def namedIndex (coordinate : Fin (source.dimension + 1)) (side : Bool) :
    DeclarativeRaw.Named.Equation VarLabel header.names source.sort source.dimension where
  subject := source.subject
  face _ := profile.face coordinate side
  arrow _ := profile.arrow
  names ref := (header.inputFit ref.val).bindings (source.names (header.rawReference ref))
  rhs ref := (source.endpoints (header.rawReference ref) coordinate side).lower header

/-- Lowering the generated law retains its exact original name, all
scoped arguments, and the signed restriction at the selected coordinate. -/
theorem lower_index (sortEq : DecidableEq J.Obj) (coordinate : Fin (source.dimension + 1)) (side : Bool) :
    (source.indexFace coordinate side).lower header sortEq = some (profile.namedIndex coordinate side) := by
  dsimp only [indexFace, Equation.lower]
  rw [header.names.read_exact profile.subject]
  dsimp only
  let observation : Observation J source.sort source.dimension :=
    ⟨source.sort, source.dimension + 1, J.id source.sort, faceAt coordinate side⟩
  rw [observation.check_replay sortEq ⟨profile.sort.symm, profile.cube.symm⟩]
  simp only [Option.map_some, namedIndex]
  congr 2
  · funext ref
    obtain rfl := profile.same_subject ref |>.symm
    rfl
  · funext ref
    obtain rfl := profile.same_subject ref |>.symm
    rfl

abbrev Code := Signature.Code header.signature (header.signature.head profile.subject.val).inputs.scope
    source.sort source.dimension

/-- The checked code is read from the original expression in the
actual constructor scope and at the specified coordinate. -/
def Reads (coordinate : Fin (source.dimension + 1)) (side : Bool) (code : profile.Code) : Prop :=
  DeclarativeRaw.Named.Reads ((profile.namedIndex coordinate side).names profile.subject)
    ((profile.namedIndex coordinate side).rhs profile.subject) code

def equation (coordinate : Fin (source.dimension + 1)) (side : Bool) (code : profile.Code) :
    Signature.Equation header.signature source.sort source.dimension :=
  ⟨profile.subject.val, profile.face coordinate side, profile.arrow, code⟩

private theorem transport_observe {Y : Diagram.{m,m,m} J} {i k : J.Obj} {width d : Nat}
    (sort : i = k) (cube : width = d + 1) (value : (Y.carrier i).At width) (face : CubeSub (d + 1) d) :
    (Y.arrow (sort.symm ▸ J.id k)).apply ((Y.carrier i).restrict value (cube.symm ▸ face)) =
      (Y.carrier k).restrict (sort ▸ (cube ▸ value)) face := by
  cases sort
  cases cube
  exact Y.identity _

theorem observes_face {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J} {Y : Diagram.{m,m,m} J}
    (coordinate : Fin (source.dimension + 1)) (side : Bool) (code : profile.Code)
    (value : (Y.carrier (header.signature.head profile.subject.val).sort).At
      (header.signature.head profile.subject.val).cube) :
    ((profile.equation coordinate side code).lower C).observe value =
      (Y.carrier source.sort).restrict (profile.sort ▸ (profile.cube ▸ value)) (faceAt coordinate side) :=
  transport_observe profile.sort profile.cube value (faceAt coordinate side)

end Profile

section GeneratedCells

open GeneratedProfiles (ConstructorTable)
universe v

variable {Boundary : Type v} (declarations : ConstructorTable SortLabel VarLabel Token Root RootLabel Boundary)
  {sortNames : Names SortLabel J.Obj} (header : Table.Checked sortNames declarations.table)
  {subject : Table.HeadName (RootLabel := RootLabel) (Token := Token)}
  (ref : header.names.Reference subject)

/-- The source of a generated operation is the result type on its
actual external branch. -/
noncomputable abbrev resultType :=
  declarations.resultAt (header.rawOperation ref.val)

/-- Recover the degree and all faces from the actual checked result
of a positive identity tower over a named sort. -/
noncomputable def fromCheckedNamed {label : SortLabel}
    (named : (resultType declarations header ref).code = .sort label)
    (positive : 0 < (header.signature.head ref.val).cube)
    (names : ∀ raw : declarations.table.RawReference subject,
      Names VarLabel (declarations.table.rawLayout raw.val).Slot)
    (render : declarations.table.RawReference subject → Boundary → Term (J := J) declarations.table) :
    (cell : WrittenCell (J := J) declarations.table) × cell.Profile header := by
  let type := resultType declarations header ref
  let operation := header.signature.head ref.val
  let degree := operation.cube - 1
  have indexed : operation.cube = type.identityDepth := by
    obtain ⟨_, namesAt, site, _, reads⟩ := declarations.checked_result header ref.val
    exact (GeneratedProfiles.CellType.named_sort_grade sortNames namesAt site named reads).2
  have width : operation.cube = degree + 1 := by
    change 0 < operation.cube at positive
    change operation.cube = operation.cube - 1 + 1
    omega
  let cell := fromNamedTower type subject operation.sort degree names render (indexed.symm.trans width)
  exact ⟨cell, ⟨ref, rfl, width⟩⟩

end GeneratedCells

end WrittenCell

/-- Use the common observation language for all coordinates. The
original domain and law tables remain embedded at their own addresses. -/
structure Source (table : Table SortLabel VarLabel Token Root RootLabel) where
  base : Body (J := J) table
  CellName : Type m
  cell : CellName → WrittenCell (J := J) table

namespace Source

variable {table : Table SortLabel VarLabel Token Root RootLabel} (source : Source (J := J) table)

abbrev SignedAddress := (name : source.CellName) × (Fin ((source.cell name).dimension + 1) × Bool)

abbrev AddressAt (i : J.Obj) (d : Nat) :=
  {selected : source.SignedAddress // (source.cell selected.1).sort = i ∧ (source.cell selected.1).dimension = d}

private def readAt {i d} (selected : source.AddressAt i d) : Equation table i d := by
  obtain ⟨⟨name, coordinate, side⟩, rfl, rfl⟩ := selected
  exact (source.cell name).indexFace coordinate side

def body : Body (J := J) table where
  arguments := source.base.arguments
  IndexLaw i d := source.base.IndexLaw i d ⊕ source.AddressAt i d
  index
    | .inl old => source.base.index old
    | .inr selected => source.readAt selected
  Identity := source.base.Identity
  identity := source.base.identity

def address (name : source.CellName) (coordinate : Fin ((source.cell name).dimension + 1)) (side : Bool) :
    source.body.IndexLaw (source.cell name).sort (source.cell name).dimension :=
  .inr ⟨⟨name, coordinate, side⟩, rfl, rfl⟩

theorem face_written (name : source.CellName) (coordinate : Fin ((source.cell name).dimension + 1)) (side : Bool) :
    source.body.index (source.address name coordinate side) = (source.cell name).indexFace coordinate side :=
  rfl

open DeclarativeRaw (Assembly)

variable {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {sortNames : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  (accepted : AppendConstruction.AdaptiveSequential.Compiled C sortNames sortEq source.body)

private theorem index_names (i : J.Obj) (d : Nat) : accepted.named.IndexLaw i d = source.body.IndexLaw i d := by
  obtain ⟨_, _, _, _, same⟩ := source.body.lower_exact accepted.headers sortEq Assembly.classical accepted.read
  exact congrArg (fun named => named.IndexLaw i d) same

/-- Name of the actual compiled law for a written signed coordinate. -/
noncomputable def checkedAddress (name : source.CellName)
    (coordinate : Fin ((source.cell name).dimension + 1)) (side : Bool) :
    accepted.written.IndexLaw (source.cell name).sort (source.cell name).dimension :=
  cast (source.index_names accepted _ _).symm (source.address name coordinate side)

private theorem index_read {i d} (address : source.body.IndexLaw i d) :
    (source.body.index address).lower accepted.headers sortEq =
      some (accepted.named.index (cast (source.index_names accepted i d).symm address)) := by
  obtain ⟨header, named, lowers, scope, guards⟩ := accepted
  obtain ⟨domains, laws, _, each, same⟩ := source.body.lower_exact header sortEq Assembly.classical lowers
  subst named
  exact each ⟨i, d, address⟩

/-- A successful face table establishes the subject, result sort and
degree directly. No extra profile witness is needed from the caller. -/
theorem has_profile (name : source.CellName) : Nonempty ((source.cell name).Profile accepted.headers) := by
  have lowered : ((source.cell name).indexFace 0 false |>.lower accepted.headers sortEq).isSome :=
    Option.isSome_of_eq_some (source.index_read accepted (source.address name 0 false))
  obtain ⟨subject, sort, cube⟩ :=
    ((source.cell name).indexFace 0 false |>.lower_iff accepted.headers sortEq).mp lowered
  exact ⟨⟨subject, sort.symm, cube.symm⟩⟩

noncomputable def profile (name : source.CellName) : (source.cell name).Profile accepted.headers :=
  Classical.choice (source.has_profile accepted name)

theorem named_face (name : source.CellName) (profile : (source.cell name).Profile accepted.headers)
    (coordinate : Fin ((source.cell name).dimension + 1)) (side : Bool) :
    accepted.named.index (source.checkedAddress accepted name coordinate side) = profile.namedIndex coordinate side :=
  Option.some.inj ((source.index_read accepted (source.address name coordinate side)).symm.trans
    (profile.lower_index sortEq coordinate side))

private theorem exact_scoped_face {name : source.CellName} (profile : (source.cell name).Profile accepted.headers)
    (coordinate : Fin ((source.cell name).dimension + 1)) (side : Bool)
    {named : DeclarativeRaw.Named.Equation VarLabel accepted.headers.names (source.cell name).sort
      (source.cell name).dimension} (same : named = profile.namedIndex coordinate side) (checked : named.Checked) :
    ∃ code : profile.Code, profile.Reads coordinate side code ∧
      HeaderInclusion.indexObservation checked = profile.equation coordinate side code := by
  subst named
  obtain ⟨op, read⟩ := checked
  obtain rfl := profile.same_subject op |>.symm
  exact ⟨read.code, read.read, rfl⟩

/-- A successful adaptive check supplies the original typed reading
and the actual law at every signed coordinate, including older ones. -/
theorem checked_face (name : source.CellName) (profile : (source.cell name).Profile accepted.headers)
    (coordinate : Fin ((source.cell name).dimension + 1)) (side : Bool) :
    ∃ code : profile.Code, profile.Reads coordinate side code ∧
      accepted.written.indexEquation (source.checkedAddress accepted name coordinate side) =
        profile.equation coordinate side code := by
  let address := source.checkedAddress accepted name coordinate side
  exact source.exact_scoped_face accepted profile coordinate side (source.named_face accepted name profile coordinate side)
    (accepted.scope.indices ⟨_, _, address⟩)

/-- Every actual row realizes all its original boundary expressions
at their prescribed geometric faces. -/
theorem computes_face {Y : Diagram.{m,m,m} J}
    (rows : accepted.Rows Y) (full : accepted.Models rows)
    (name : source.CellName) (profile : (source.cell name).Profile accepted.headers)
    (row : rows.Row profile.subject.val)
    (coordinate : Fin ((source.cell name).dimension + 1)) (side : Bool) :
    ∃ code : profile.Code, profile.Reads coordinate side code ∧
      DemandTerm.Eval rows (fun slot => rows.input row slot) (code.lower C)
        ((Y.carrier (source.cell name).sort).restrict
          (profile.sort ▸ (profile.cube ▸ rows.output row)) (faceAt coordinate side)) := by
  obtain ⟨code, reads, same⟩ := source.checked_face accepted name profile coordinate side
  let law := Signature.Presentation.Law.index (written := accepted.written)
    (source.checkedAddress accepted name coordinate side)
  let computesAt (equation : Signature.Equation accepted.headers.signature
      (source.cell name).sort (source.cell name).dimension) :=
    ∀ actual : rows.Row equation.op,
      DemandTerm.Eval rows (fun slot => rows.input actual slot) (equation.result.lower C)
        ((equation.lower C).observe (rows.output actual))
  have computes : computesAt (accepted.written.indexEquation (source.checkedAddress accepted name coordinate side)) :=
    full.2 law
  have evaluated := (Eq.mp (congrArg computesAt same) computes) row
  exact ⟨code, reads, profile.observes_face coordinate side code (rows.output row) ▸ evaluated⟩

/-- The actual relative free model has the complete family of original
signed computations at every realized input tuple. -/
theorem free_faces {X : Diagram.{m,m,m} J} (seed : accepted.Rows X)
    (name : source.CellName) (row : (accepted.freeRows seed).Row (source.profile accepted name).subject.val) :
    let selected := source.profile accepted name
    let rows := accepted.freeRows seed
    ∀ coordinate : Fin ((source.cell name).dimension + 1), ∀ side,
      ∃ code : selected.Code, selected.Reads coordinate side code ∧
        DemandTerm.Eval rows (fun slot => rows.input row slot) (code.lower C)
          (((accepted.Free seed).carrier (source.cell name).sort).restrict
            (selected.sort ▸ (selected.cube ▸ rows.output row)) (faceAt coordinate side)) :=
  source.computes_face accepted _ (accepted.free_is_source_model seed) name (source.profile accepted name) row

end Source

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AllFaces
