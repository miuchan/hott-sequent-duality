import CubicalJudgementCompiler
import CubicalPresheafNatElimination
import CubicalCanonicalFaceCharts

namespace NatCubical.Glue.Sections.AnnotatedJudgementCheck

open BoundSides (CubeSub Dimension Profile)
open GeneratedGuard (clampClause selectClause)
open JudgementCompiler (Value Walls wallLine wallUnion Overlap)

/-- Equality needs to be decidable only between the values denoted by
the finite code language. The presheaf itself may have other members. -/
structure Language where
  family : Presheaf.{0}
  Code : Nat → Type
  denote : {d : Nat} → Code d → family.At d
  rename : {d e : Nat} → Code d → CubeSub d e → Code e
  rename_denote : ∀ {d e} (term : Code d) (sub : CubeSub d e),
    denote (rename term sub) = family.restrict (denote term) sub
  equal : {d : Nat} → Code d → Code d → Bool
  equal_iff : ∀ {d} (left right : Code d), equal left right = true ↔ denote left = denote right
  derivation : ∀ {d} (term : Code d), Value family (denote term)

namespace Language

variable (lang : Language)

theorem equal_reindex (left right : lang.Code d) (equal : lang.equal left right = true)
    (sub : CubeSub d e) : lang.equal (lang.rename left sub) (lang.rename right sub) = true := by
  rw [lang.equal_iff, lang.rename_denote, lang.rename_denote, (lang.equal_iff _ _).mp equal]

/-- Each generalized cube forcing a face factors, up to signed equality,
through the specialization of a canonical chart of that face. -/
private theorem factorChart (guard : Dimension d) (sub : CubeSub d e)
    (active : (Extent.formula guard).holds sub) :
    ∃ chart ∈ FaceCharts.canonical guard, CubeEquivalent ((clampClause chart).thenDo sub) sub := by
  obtain ⟨chart, member, onChart⟩ := (FaceCharts.covers_iff guard sub).mp active
  obtain ⟨chosen, inChart, _, factor⟩ := selectClause (BoundSides.profileDimension chart) sub onChart
  rw [FaceCharts.chart_clauses, List.mem_singleton] at inChart
  subst chosen
  exact ⟨chart, member, factor⟩

/-- Check a property coherent under generalized cube restriction on a
finite canonical cover. Its completeness comes from chart factorization. -/
def checkOn (guard : Dimension d) (test : CubeSub d d → Bool) : Bool :=
  (FaceCharts.canonical guard).all fun chart => test (clampClause chart)

private theorem checkOn_iff (guard : Dimension d) (test : CubeSub d d → Bool)
    (property : Extent d) (test_iff : ∀ sub, test sub = true ↔ property.holds sub) :
    checkOn guard test = true ↔ ∀ {e} (sub : CubeSub d e),
      (Extent.formula guard).holds sub → property.holds sub := by
  rw [checkOn, List.all_eq_true]
  constructor
  · intro checked e sub active
    obtain ⟨chart, member, factor⟩ := factorChart guard sub active
    exact (property.congruent factor).mp
      (property.stable ((test_iff _).mp (checked chart member)) sub)
  · intro holds chart member
    exact (test_iff _).mpr (holds _ (FaceCharts.canonical_active member))

/-- Boundary checking at the exterior dimension. -/
def equalOn (left right : lang.Code d) (guard : Dimension d) : Bool :=
  checkOn guard fun sub => lang.equal (lang.rename left sub) (lang.rename right sub)

theorem equalOn_iff (left right : lang.Code d) (guard : Dimension d) :
    lang.equalOn left right guard = true ↔ ∀ {e} (sub : CubeSub d e),
      (Extent.formula guard).holds sub →
      lang.family.restrict (lang.denote left) sub = lang.family.restrict (lang.denote right) sub := by
  let property : Extent d := {
    holds := fun sub =>
      lang.family.restrict (lang.denote left) sub = lang.family.restrict (lang.denote right) sub
    stable := by
      intro e f sub same next
      rw [← lang.family.compose, ← lang.family.compose, same]
    congruent := by
      intro e sub next same
      rw [lang.family.congruent (lang.denote left) same, lang.family.congruent (lang.denote right) same] }
  apply checkOn_iff guard _ property
  intro sub
  rw [lang.equal_iff, lang.rename_denote, lang.rename_denote]

/-- Overlap checking leaves the newest dimension generic. -/
def linesEqualOn (left right : lang.Code (d+1)) (guard : Dimension d) : Bool :=
  checkOn guard fun sub => lang.equal (lang.rename left sub.lift) (lang.rename right sub.lift)

theorem linesEqualOn_iff (left right : lang.Code (d+1)) (guard : Dimension d) :
    lang.linesEqualOn left right guard = true ↔ ∀ {e} (sub : CubeSub d e),
      (Extent.formula guard).holds sub →
      lang.family.restrict (lang.denote left) sub.lift = lang.family.restrict (lang.denote right) sub.lift := by
  let property : Extent d := {
    holds := fun sub =>
      lang.family.restrict (lang.denote left) sub.lift = lang.family.restrict (lang.denote right) sub.lift
    stable := by
      intro e f sub same next
      rw [← sub.lift_compose, ← lang.family.compose, ← lang.family.compose, same]
    congruent := by
      intro e sub next same
      rw [lang.family.congruent (lang.denote left) same.lift, lang.family.congruent (lang.denote right) same.lift] }
  apply checkOn_iff guard _ property
  intro sub
  rw [lang.equal_iff, lang.rename_denote, lang.rename_denote]

end Language

structure CodedMap (source target : Language) where
  map : Map source.family target.family
  encode : {d : Nat} → source.Code d → target.Code d
  sound : ∀ {d} (term : source.Code d), target.denote (encode term) = map.apply (source.denote term)

structure Row (source : Language) (d : Nat) where
  guard : Dimension d
  line : source.Code (d+1)

def Row.reindex (row : Row source d) (sub : CubeSub d e) : Row source e :=
  ⟨row.guard.subst sub, source.rename row.line sub.lift⟩

structure RawBox (source target : Language) (d : Nat) where
  parameter : target.Code (d+1)
  cap : source.Code d
  rows : List (Row source d)

namespace RawBox

variable {source target : Language}

def reindex (raw : RawBox source target d) (sub : CubeSub d e) : RawBox source target e where
  parameter := target.rename raw.parameter sub.lift
  cap := source.rename raw.cap sub
  rows := raw.rows.map fun row => row.reindex sub

private def rowLower (cap : source.Code d) (row : Row source d) : Bool :=
  source.equalOn (source.rename row.line (CubeSub.close false)) cap row.guard

private def rowOver (over : CodedMap source target) (parameter : target.Code (d+1))
    (row : Row source d) : Bool :=
  target.linesEqualOn (over.encode row.line) parameter row.guard

private def overlap (left right : Row source d) : Bool :=
  source.linesEqualOn left.line right.line (.meet left.guard right.guard)

private def pairwise (test : α → α → Bool) : List α → Bool
  | [] => true
  | row :: rest => rest.all (test row) && pairwise test rest

/-- Automatic checking includes the cap's base, each side's base,
each lower endpoint, and all whole-line intersections. -/
def check (over : CodedMap source target) (raw : RawBox source target d) : Bool :=
  target.equal (over.encode raw.cap) (target.rename raw.parameter (CubeSub.close false)) &&
  raw.rows.all (fun row => rowLower raw.cap row && rowOver over raw.parameter row) &&
  pairwise overlap raw.rows

private theorem pairwise_iff (test : α → α → Bool) (rows : List α) :
    pairwise test rows = true ↔ rows.Pairwise (fun left right => test left right = true) := by
  induction rows with
  | nil => simp [pairwise]
  | cons row rest ih =>
    rw [pairwise, Bool.and_eq_true, List.all_eq_true, ih, List.pairwise_cons]

private abbrev rowWall (row : Row source d) := wallLine source.family (Extent.formula row.guard) (source.denote row.line)

private theorem overlap_iff (left right : Row source d) :
    overlap left right = true ↔ Overlap (rowWall left) (rowWall right) := by
  rw [overlap, source.linesEqualOn_iff]
  have activeBoth {e} (sub : CubeSub d e) : (Extent.formula (.meet left.guard right.guard)).holds sub ↔
      (Extent.formula left.guard).holds sub ∧ (Extent.formula right.guard).holds sub :=
    iff_of_eq (Bool.and_eq_true _ _)
  exact ⟨fun h {_} sub onLeft onRight => h sub ((activeBoth sub).mpr ⟨onLeft, onRight⟩),
    fun h {_} sub active => h sub ((activeBoth sub).mp active).1 ((activeBoth sub).mp active).2⟩

private theorem row_reindex_holds (row : Row source d) (sub : CubeSub d e) (next : CubeSub e f) :
    (Extent.formula (row.reindex sub).guard).holds next ↔
      (Extent.formula row.guard).holds (sub.thenDo next) := by
  change (Extent.formula (row.guard.subst sub)).holds next ↔ _
  rw [← Extent.formula_pull]

private theorem line_reindex (term : source.Code (d+1)) (sub : CubeSub d e) (next : CubeSub e f) :
    source.family.restrict (source.denote (source.rename term sub.lift)) next.lift =
      source.family.restrict (source.denote term) (sub.thenDo next).lift := by
  rw [source.rename_denote, source.family.compose, sub.lift_compose]

private abbrev Lower (cap : source.Code d) (row : Row source d) :=
  ∀ {e} (sub : CubeSub d e),
    (Extent.formula row.guard).holds sub →
    source.family.restrict (source.family.restrict (source.denote row.line) sub.lift) (CubeSub.close false) =
      source.family.restrict (source.denote cap) sub

private theorem lower_iff (cap : source.Code d) (row : Row source d) :
    rowLower cap row = true ↔ Lower cap row := by
  rw [rowLower, source.equalOn_iff]
  simp only [Lower, source.rename_denote, source.family.compose, CubeSub.lift_close]

private abbrev OnParameter (over : CodedMap source target) (parameter : target.Code (d+1))
    (row : Row source d) :=
  ∀ {e} (sub : CubeSub d e), (Extent.formula row.guard).holds sub →
    over.map.apply (source.family.restrict (source.denote row.line) sub.lift) =
      target.family.restrict (target.denote parameter) sub.lift

private theorem over_iff (over : CodedMap source target) (parameter : target.Code (d+1))
    (row : Row source d) :
    rowOver over parameter row = true ↔ OnParameter over parameter row := by
  rw [rowOver, target.linesEqualOn_iff]
  simp only [OnParameter, over.sound, over.map.natural]

/-- The semantic boundary conditions for the finite written rows. -/
structure Valid (over : CodedMap source target) (raw : RawBox source target d) : Prop where
  capAt : over.map.apply (source.denote raw.cap) =
    target.family.restrict (target.denote raw.parameter) (CubeSub.close false)
  lower : ∀ row ∈ raw.rows, Lower raw.cap row
  overLine : ∀ row ∈ raw.rows, OnParameter over raw.parameter row
  agrees : raw.rows.Pairwise (fun first next => Overlap (rowWall first) (rowWall next))

theorem check_iff (over : CodedMap source target) (raw : RawBox source target d) :
    raw.check over = true ↔ Valid over raw := by
  unfold check
  simp only [Bool.and_eq_true, List.all_eq_true, pairwise_iff, target.equal_iff, over.sound,
    target.rename_denote, lower_iff, over_iff]
  rw [List.Pairwise.iff (fun _ _ => overlap_iff _ _)]
  exact ⟨fun ⟨⟨capAt, sides⟩, agrees⟩ =>
    ⟨capAt, fun row mem => (sides row mem).1, fun row mem => (sides row mem).2, agrees⟩,
    fun h => ⟨⟨h.capAt, fun row mem => ⟨h.lower row mem, h.overLine row mem⟩⟩, h.agrees⟩⟩

theorem Valid.reindex {over : CodedMap source target} {raw : RawBox source target d}
    (valid : Valid over raw) (sub : CubeSub d e) : Valid over (raw.reindex sub) := by
  constructor
  · change over.map.apply (source.denote (source.rename raw.cap sub)) =
      target.family.restrict (target.denote (target.rename raw.parameter sub.lift)) (CubeSub.close false)
    rw [source.rename_denote, ← over.map.natural, valid.capAt, target.rename_denote, Box.end_restrict]
  · intro row member f next active
    obtain ⟨original, listed, rfl⟩ := List.mem_map.mp member
    change source.family.restrict (source.family.restrict
      (source.denote (source.rename original.line sub.lift)) next.lift) (CubeSub.close false) =
        source.family.restrict (source.denote (source.rename raw.cap sub)) next
    rw [line_reindex, source.rename_denote, source.family.compose (source.denote raw.cap) sub next]
    exact valid.lower original listed _ ((row_reindex_holds original sub next).mp active)
  · intro row member f next active
    obtain ⟨original, listed, rfl⟩ := List.mem_map.mp member
    change over.map.apply (source.family.restrict (source.denote (source.rename original.line sub.lift))
      next.lift) = target.family.restrict (target.denote (target.rename raw.parameter sub.lift)) next.lift
    rw [line_reindex, line_reindex]
    exact valid.overLine original listed _ ((row_reindex_holds original sub next).mp active)
  · change (raw.rows.map (fun row => row.reindex sub)).Pairwise _
    rw [List.pairwise_map]
    apply valid.agrees.imp
    intro first next same f probe onFirst onNext
    change source.family.restrict (source.denote (source.rename first.line sub.lift)) probe.lift =
      source.family.restrict (source.denote (source.rename next.line sub.lift)) probe.lift
    rw [line_reindex, line_reindex]
    exact same _ ((row_reindex_holds first sub probe).mp onFirst) ((row_reindex_holds next sub probe).mp onNext)

theorem check_reindex {over : CodedMap source target} {raw : RawBox source target d}
    (checked : raw.check over = true) (sub : CubeSub d e) :
    (raw.reindex sub).check over = true :=
  ((raw.reindex sub).check_iff over).mpr (((raw.check_iff over).mp checked).reindex sub)

/-- A whole wall with a derivation that compiles its individual lines.
Any active cube has a source row supplying the actual selected value. -/
private structure CheckedRows (source : Language) (rows : List (Row source d)) where
  extent : Extent d
  allowed : Cofibrations.original.allows extent
  test : ∀ {e} (sub : CubeSub d e), Decidable (extent.holds sub)
  wall : Wall source.family extent
  derivation : Walls source.family wall
  origin : ∀ {e} (sub : CubeSub d e) (active : extent.holds sub),
    ∃ row ∈ rows, ∃ onRow : (Extent.formula row.guard).holds sub,
      wall.value sub active = (rowWall row).value sub onRow
  includes : ∀ {e} (sub : CubeSub d e) (row : Row source d), row ∈ rows →
    (Extent.formula row.guard).holds sub → extent.holds sub

private def faceTest (guard : Dimension d) (sub : CubeSub d e) :
    Decidable ((Extent.formula guard).holds sub) :=
  decidable_of_iff ((GeneratedGuard.face guard).check sub = true) (GeneratedGuard.check_iff _ _)

private def compileRows (source : Language) : (rows : List (Row source d)) →
    rows.Pairwise (fun left right => Overlap (rowWall left) (rowWall right)) →
    (∀ i : Fin rows.length, Value source.family (source.denote (rows.get i).line)) → CheckedRows source rows
  | [], _, _ => {
      extent := Extent.formula .bottom
      allowed := ⟨.bottom, rfl⟩
      test := fun sub => faceTest .bottom sub
      wall := { value := fun _ impossible => Bool.noConfusion impossible
                natural := by intro e f sub next active; exact Bool.noConfusion active
                congruent := by intro e sub next same active; exact Bool.noConfusion active }
      derivation := .given _
      origin := fun _ impossible => Bool.noConfusion impossible
      includes := by simp }
  | row :: rest, checked, derive =>
    let facts := List.pairwise_cons.mp checked
    let suffix := compileRows source rest facts.2 (fun i => derive i.succ)
    let head := rowWall row
    let tested := fun {e} (sub : CubeSub d e) => faceTest row.guard sub
    let agree : Overlap head suffix.wall := fun sub first next => by
      obtain ⟨other, member, onRow, equal⟩ := suffix.origin sub next
      exact (facts.1 other member sub first onRow).trans equal.symm
    letI {e : Nat} (sub : CubeSub d e) := tested sub
    {
      extent := (Extent.formula row.guard).union suffix.extent
      allowed := Cofibrations.original.union ⟨row.guard, rfl⟩ suffix.allowed
      test := fun sub => @instDecidableOr _ _ (tested sub) (suffix.test sub)
      wall := wallUnion head suffix.wall tested agree
      derivation := .union (.line (derive 0) (Extent.formula row.guard))
        suffix.derivation tested agree
      origin := by
        intro e sub active
        rcases active with first | next
        · exact ⟨row, List.mem_cons_self, first, Wall.union_left head suffix.wall agree sub first⟩
        · obtain ⟨other, member, onRow, value⟩ := suffix.origin sub next
          exact ⟨other, List.mem_cons_of_mem _ member, onRow,
            (Wall.union_right head suffix.wall agree sub next).trans value⟩
      includes := by
        intro e sub other member onRow
        rcases List.mem_cons.mp member with rfl | inRest
        · exact .inl onRow
        · exact .inr (suffix.includes sub other inRest onRow)
    }

structure Checked (over : CodedMap source target) (raw : RawBox source target d) where
  box : Box over.map d
  allowed : Cofibrations.original.allows box.extent
  cap : Value source.family box.cap
  sides : Walls source.family box.side
  cap_exact : box.cap = source.denote raw.cap
  parameter_exact : box.parameter = target.denote raw.parameter
  extent_exact : ∀ {e} (sub : CubeSub d e),
    box.extent.holds sub ↔ ∃ row ∈ raw.rows, (Extent.formula row.guard).holds sub
  row_exact : ∀ {e} (sub : CubeSub d e) (active : box.extent.holds sub)
    (row : Row source d) (_member : row ∈ raw.rows) (onRow : (Extent.formula row.guard).holds sub),
      box.side.value sub active = (rowWall row).value sub onRow

/-- Use already compiled operands at the written cap and each row of
the box without changing the boundary check or its selected wall. -/
def certifyWith (over : CodedMap source target) (raw : RawBox source target d)
    (checked : raw.check over = true) (cap : Value source.family (source.denote raw.cap))
    (derive : ∀ i : Fin raw.rows.length, Value source.family (source.denote (raw.rows.get i).line)) : Checked over raw := by
  have valid := (raw.check_iff over).mp checked
  let rows := compileRows source raw.rows valid.agrees derive
  let box : Box over.map d :=
    ⟨target.denote raw.parameter, rows.extent, source.denote raw.cap, rows.wall, valid.capAt,
      by
        intro e sub active
        obtain ⟨row, member, onRow, selected⟩ := rows.origin sub active
        rw [selected]
        exact valid.overLine row member sub onRow,
      by
        intro e sub active
        obtain ⟨row, member, onRow, selected⟩ := rows.origin sub active
        change source.family.restrict (rows.wall.value sub active) _ = _
        rw [selected]
        exact valid.lower row member sub onRow⟩
  refine ⟨box, rows.allowed, cap, rows.derivation, rfl, rfl, ?_, ?_⟩
  · intro e sub
    exact ⟨fun active => by
      obtain ⟨row, member, onRow, _⟩ := rows.origin sub active
      exact ⟨row, member, onRow⟩,
      fun ⟨row, member, onRow⟩ => rows.includes sub row member onRow⟩
  · intro e sub active row member onRow
    obtain ⟨other, present, onOther, selected⟩ := rows.origin sub active
    have all : ∀ first ∈ raw.rows, ∀ next ∈ raw.rows, Overlap (rowWall first) (rowWall next) := by
      intro first inFirst next inNext
      have pair := valid.agrees
      have flipped : raw.rows.Pairwise (fun next first => Overlap (rowWall first) (rowWall next)) :=
        pair.imp (by intro first next h e sub l r; exact (h sub r l).symm)
      intro e probe onFirst onNext
      exact List.Pairwise.forall_of_forall_of_flip
        (by intro first member e sub l r; rfl) pair flipped inFirst inNext probe onFirst onNext
    exact selected.trans (all other present row member sub onOther onRow)

/-- The finite wall has an empty-wall node, with a line constructor
and a union node for every written row. -/
def rowsReadyCost (source : Language) : (rows : List (Row source d)) →
    (∀ i : Fin rows.length, Value source.family (source.denote (rows.get i).line)) → Nat
  | [], _ => 1
  | _ :: rest, derive =>
    (derive 0).compile.program.count + rowsReadyCost source rest (fun i => derive i.succ) + 2

private theorem compileRows_readyCost (source : Language) :
    (rows : List (Row source d)) →
    (valid : rows.Pairwise (fun left right => Overlap (rowWall left) (rowWall right))) →
    (derive : ∀ i : Fin rows.length, Value source.family (source.denote (rows.get i).line)) →
    (compileRows source rows valid derive).derivation.compile.program.count = rowsReadyCost source rows derive
  | [], _, _ => rfl
  | _ :: rest, valid, derive => by
    let facts := List.pairwise_cons.mp valid
    change (derive 0).compile.program.count + 1 +
        (compileRows source rest facts.2 (fun i => derive i.succ)).derivation.compile.program.count + 1 = _
    rw [compileRows_readyCost]
    change _ = (derive 0).compile.program.count + rowsReadyCost source rest (fun i => derive i.succ) + 2
    omega

theorem certifyWith_sides_readyCost (over : CodedMap source target) (raw : RawBox source target d)
    (checked : raw.check over = true) (cap : Value source.family (source.denote raw.cap))
    (derive : ∀ i : Fin raw.rows.length, Value source.family (source.denote (raw.rows.get i).line)) :
    (raw.certifyWith over checked cap derive).sides.compile.program.count =
      rowsReadyCost source raw.rows derive :=
  compileRows_readyCost source raw.rows ((raw.check_iff over).mp checked).agrees derive

def certify (over : CodedMap source target) (raw : RawBox source target d)
    (checked : raw.check over = true) : Checked over raw :=
  raw.certifyWith over checked (source.derivation raw.cap) (fun i => source.derivation (raw.rows.get i).line)

def checkBox (over : CodedMap source target) (raw : RawBox source target d) :
    Option (Checked over raw) :=
  if checked : raw.check over = true then some (raw.certify over checked) else none

theorem checkBox_accepted (over : CodedMap source target) (raw : RawBox source target d) :
    (raw.checkBox over).isSome = true ↔ raw.check over = true := by
  unfold checkBox
  split <;> simp_all

def Checked.compose {over : CodedMap source target} {raw : RawBox source target d}
    (checked : Checked over raw) (kan : Kan Cofibrations.original over.map) :
    Value source.family (kan.compose checked.box checked.allowed) :=
  .comp checked.cap checked.sides kan checked.allowed

/-- Successful raw checking supplies the semantic value and a
derivation usable as the argument of another compiled judgement. -/
def checkAndDerive (over : CodedMap source target) (raw : RawBox source target d)
    (kan : Kan Cofibrations.original over.map) :
    Option ((value : source.family.At d) × Value source.family value) :=
  (raw.checkBox over).map fun checked => ⟨kan.compose checked.box checked.allowed, checked.compose kan⟩

theorem checkAndDerive_accepted (over : CodedMap source target) (raw : RawBox source target d)
    (kan : Kan Cofibrations.original over.map) :
    (raw.checkAndDerive over kan).isSome = true ↔ Valid over raw := by
  rw [checkAndDerive, Option.isSome_map, checkBox_accepted, check_iff]

theorem Checked.reindex_box {over : CodedMap source target} {raw : RawBox source target d}
    (checked : Checked over raw) (sub : CubeSub d e) (pulled : Checked over (raw.reindex sub)) :
    pulled.box = checked.box.pull sub := by
  apply Box.ext_components
  · change pulled.box.parameter = target.family.restrict checked.box.parameter sub.lift
    rw [pulled.parameter_exact, checked.parameter_exact]
    exact target.rename_denote raw.parameter sub.lift
  · apply Extent.ext_holds
    intro f next
    change pulled.box.extent.holds next ↔ checked.box.extent.holds (sub.thenDo next)
    rw [pulled.extent_exact, checked.extent_exact]
    constructor
    · rintro ⟨row, member, exposed⟩
      obtain ⟨original, present, rfl⟩ := List.mem_map.mp member
      exact ⟨original, present, (row_reindex_holds original sub next).mp exposed⟩
    · rintro ⟨original, present, exposed⟩
      exact ⟨original.reindex sub, List.mem_map.mpr ⟨original, present, rfl⟩,
        (row_reindex_holds original sub next).mpr exposed⟩
  · change pulled.box.cap = source.family.restrict checked.box.cap sub
    rw [pulled.cap_exact, checked.cap_exact]
    exact source.rename_denote raw.cap sub
  · intro f next before after
    obtain ⟨row, member, exposed⟩ := (pulled.extent_exact next).mp before
    obtain ⟨original, present, rfl⟩ := List.mem_map.mp member
    have active := (row_reindex_holds original sub next).mp exposed
    change pulled.box.side.value next before = checked.box.side.value (sub.thenDo next) after
    rw [pulled.row_exact next before _ (List.mem_map.mpr ⟨original, present, rfl⟩) exposed,
      checked.row_exact _ after original present active]
    exact line_reindex original.line sub next

theorem Checked.compose_natural {over : CodedMap source target} {raw : RawBox source target d}
    (checked : Checked over raw) (sub : CubeSub d e) (pulled : Checked over (raw.reindex sub))
    (kan : Kan Cofibrations.original over.map) :
    source.family.restrict (checked.compose kan).compile.canonical.val sub =
      (pulled.compose kan).compile.canonical.val := by
  rw [(checked.compose kan).compile.canonical.property, (pulled.compose kan).compile.canonical.property]
  rw [kan.natural]
  exact kan.compose_equal (checked.reindex_box sub pulled).symm _ _

end RawBox


section CodedValues

open PresheafNat (terminal fibrantNat)

abbrev terminalLanguage : Language where
  family := terminal
  Code _ := Unit
  denote _ := ()
  rename _ _ := ()
  rename_denote _ _ := rfl
  equal _ _ := true
  equal_iff _ _ := ⟨fun _ => rfl, fun _ => rfl⟩
  derivation {d} _ := .given (family := terminal) (d := d) ()

inductive NatCode where
  | numeral : Nat → NatCode
  | next : NatCode → NatCode

def NatCode.read : NatCode → Nat
  | .numeral n => n
  | .next previous => previous.read + 1

abbrev natFamily := fibrantNat.family.total

private def successorMap : Map natFamily natFamily :=
  ⟨fun value => ⟨value.1, value.2+1⟩, fun _ _ => rfl⟩

private def NatCode.derive {d : Nat} : (raw : NatCode) →
    Value natFamily (d := d) ⟨(), raw.read⟩
  | .numeral n => .given (family := natFamily) ⟨(), n⟩
  | .next previous => (NatCode.derive previous).mapped successorMap

abbrev natLanguage : Language where
  family := natFamily
  Code _ := NatCode
  denote raw := ⟨(), raw.read⟩
  rename raw _ := raw
  rename_denote _ _ := rfl
  equal left right := left.read == right.read
  equal_iff left right := by
    change (left.read == right.read) = true ↔
      (⟨(), left.read⟩ : natFamily.At _) = ⟨(), right.read⟩
    rw [beq_iff_eq]
    exact ⟨fun h => congrArg (fun n : Nat => (⟨(), n⟩ : natFamily.At _)) h,
      fun h => congrArg (fun n : natFamily.At _ => n.2) h⟩
  derivation := NatCode.derive

abbrev natOver : CodedMap natLanguage terminalLanguage where
  map := fibrantNat.family.projection
  encode _ := ()
  sound _ := rfl

private def probe (dim : Dimension d) : CubeSub 1 d := fun _ => dim

private def cubeSetoid (d : Nat) : Setoid (CubeSub 1 d) where
  r := CubeEquivalent
  iseqv := ⟨fun _ _ _ => rfl, fun same a b => (same a b).symm,
    fun first next a b => (first a b).trans (next a b)⟩

/-- Raw signed dimensions in the actual representable interval.
The equality test is equality in the free De Morgan algebra. -/
abbrev intervalLanguage : Language where
  family := representable 1
  Code d := Dimension d
  denote dim := Quot.mk _ (probe dim)
  rename dim sub := dim.subst sub
  rename_denote _ _ := rfl
  equal left right := CCHMGeometry.dimEqual left.erase right.erase
  equal_iff {d} left right := by
    rw [CCHMGeometry.dimEqual_iff]
    change (∀ valuation, left.erase.eval valuation = right.erase.eval valuation) ↔
      Quotient.mk (cubeSetoid d) (probe left) = Quotient.mk (cubeSetoid d) (probe right)
    exact ⟨fun same => Quotient.sound (fun _ => same),
      fun same => Quotient.exact same 0⟩
  derivation dim := .given (family := representable 1) (Quot.mk _ (probe dim))

abbrev intervalOver : CodedMap intervalLanguage intervalLanguage where
  map := Map.identityMap (representable 1)
  encode dim := dim
  sound _ := rfl

end CodedValues

namespace Examples

private def i : Dimension 2 := .literal 0 true
private def j : Dimension 2 := .literal 1 true
private def time : Dimension 3 := .literal 0 true
private def iLine : Dimension 3 := .literal 1 true
private def jLine : Dimension 3 := .literal 2 true

private def first : Row intervalLanguage 2 := ⟨i.neg, .join time iLine⟩
private def next : Row intervalLanguage 2 := ⟨j.neg, .join time jLine⟩
private def bad : Row intervalLanguage 2 := ⟨j.neg, .meet time jLine⟩

/-- Distinct moving lines agree on the proper intersection i = j = 0. -/
private def moving : RawBox intervalLanguage intervalLanguage 2 :=
  ⟨time, .bottom, [first, next]⟩

private def reverseI : CubeSub 2 2 :=
  fun name => Fin.cases (.literal 0 false) (fun _ => .literal 1 true) name

#guard !intervalLanguage.equal first.line next.line
#guard RawBox.overlap first next
#guard moving.check intervalOver
#guard (moving.reindex reverseI).check intervalOver
#guard RawBox.rowLower (source := intervalLanguage) (.bottom : Dimension 2) bad
#guard !RawBox.overlap first bad
#guard !(RawBox.mk (source := intervalLanguage) (target := intervalLanguage) time .bottom [first, bad]).check intervalOver

theorem moving_reindex :
    ((moving.reindex reverseI).certify intervalOver (RawBox.check_reindex (by rfl) reverseI)).box =
      (moving.certify intervalOver (by rfl)).box.pull reverseI :=
  RawBox.Checked.reindex_box _ reverseI _

open PresheafNat (naturals discreteMotive Methods terminal fibrantNat)

private def natInput : RawBox natLanguage terminalLanguage 2 :=
  ⟨(), .next (.numeral 2),
    [⟨i.neg, .numeral 3⟩, ⟨j.neg, .next (.next (.numeral 1))⟩, ⟨.meet i i.neg, .numeral 10⟩]⟩

#guard natInput.check natOver
#guard !(RawBox.mk (source := natLanguage) (target := terminalLanguage) () (.numeral 2) natInput.rows).check natOver

private def checkedArgument := natInput.certify natOver (by rfl)
private def argument := checkedArgument.compose fibrantNat.kan
private abbrev argumentValue := fibrantNat.kan.compose checkedArgument.box checkedArgument.allowed

private def natIndex : Map natFamily naturals :=
  ⟨fun value => value.2, fun _ _ => rfl⟩

private abbrev motive : Fibrant.{0,0} naturals := discreteMotive (fun n => Fin (n+1))
private abbrev codomain : Fibrant.{0,0} natFamily := motive.reindex natIndex
private def marks : Methods motive where
  zero _ := ⟨0, Nat.zero_lt_succ _⟩
  step _ value := value.succ
  zero_natural _ := rfl
  step_natural _ _ _ := rfl

private def markMap : Map natFamily codomain.family.total where
  apply {d} n := ⟨n, marks.eliminate d n.2⟩
  natural n sub := Sigma.ext rfl (heq_of_eq (marks.eliminate_natural n.2 sub))

private def fn : (fibrantNat.pi codomain).family.total.At 2 :=
  (DependentProduct.abstract (a := fibrantNat.family.projection) (b := codomain.family.projection)
    markMap (fun _ => rfl)).apply ()

private def formation : FormationCompiler.Derivation natFamily codomain := .pull (.given motive) natIndex

private abbrev selected := DependentProduct.evaluate fn argumentValue rfl
private def resultTerm : Value codomain.family.total selected := .app (.given fn) argument rfl

private def checkedJudgement :=
  JudgementCompiler.compileJudgement formation resultTerm (DependentProduct.evaluate_at fn _ rfl)

private def readResult {input : natFamily.At 2} {output : codomain.family.total.At 2}
    (completed : JudgementCompiler.JudgementResult (selected := codomain) input output) : Nat × Nat :=
  let actual := cast (congrArg (fun type : Fibrant.{0,0} natFamily => type.family.total.At 2)
    completed.atType) completed.member
  let n : Nat := actual.1.2
  let mark : Fin (n+1) := actual.2
  (n+1, mark.val)

#guard readResult checkedJudgement.canonical == (4, 3)

private def execute (raw : RawBox natLanguage terminalLanguage 2) : Option (Nat × Nat) :=
  (raw.checkAndDerive natOver fibrantNat.kan).map fun ⟨input, checked⟩ =>
    let output : Value codomain.family.total (DependentProduct.evaluate fn input rfl) :=
      .app (.given fn) checked rfl
    let graph := JudgementCompiler.compileJudgement formation output (DependentProduct.evaluate_at fn input rfl)
    readResult graph.canonical

#guard execute natInput == some (4, 3)
#guard execute { natInput with cap := .numeral 2 } == none

theorem dependent_terminal {state : ReadyCuts.State checkedJudgement.program}
    (reached : ReadyCuts.Reaches (ReadyCuts.initial checkedJudgement.program) state)
    (terminalState : ReadyCuts.Terminal state) :
    ((state.values checkedJudgement.root).map (cast checkedJudgement.resultType)).map readResult = some (4, 3) := by
  exact (congrArg (Option.map readResult)
    (JudgementCompiler.judgement_terminal formation resultTerm _ reached terminalState)).trans (by rfl)

end Examples

end NatCubical.Glue.Sections.AnnotatedJudgementCheck
