import CubicalScheduledCircleMotive

namespace NatCubical.Glue.Sections.ScheduledCircleSystems

open BoundSides (CubeSub Dimension Profile)
open NatCubical.DependentVectors (CircleAtom)
open NatCubical.DependentVectors.RecursiveCircle (Expr Rows SystemTyped)
open ScheduledCircleMotive (Outcome Methods LiftedBoundary eliminateBox eliminateBox_at eliminateBox_natural eliminateBox_onSide)

universe u

variable {context circle motive : Presheaf.{u}} {circleOver : Map circle context} {over : Map motive circle}

structure WholeRow (family : Presheaf.{u}) (d : Nat) where
  guard : Dimension d
  line : family.At (d+1)

def WholeRow.face (row : WholeRow family d) : Extent d :=
  Extent.formula row.guard

def WholeRow.pull (row : WholeRow family d) (sub : CubeSub d e) : WholeRow family e :=
  ⟨row.guard.subst sub, family.restrict row.line sub.lift⟩

def systemExtent : List (WholeRow family d) → Extent d
  | [] => Extent.formula .bottom
  | row :: rest => row.face.union (systemExtent rest)

theorem systemExtent_allowed (rows : List (WholeRow family d)) : Cofibrations.original.allows (systemExtent rows) :=
  match rows with
  | [] => ⟨.bottom, rfl⟩
  | row :: rest => Cofibrations.original.union ⟨row.guard, rfl⟩ (systemExtent_allowed rest)

theorem systemExtent_iff (rows : List (WholeRow family d)) (sub : CubeSub d e) :
    (systemExtent rows).holds sub ↔ ∃ row ∈ rows, row.face.holds sub := by
  induction rows with
  | nil =>
    constructor
    · intro active
      have never := (Extent.formula_holds (.bottom : Dimension d) sub).mp active
      exact Bool.noConfusion never
    · rintro ⟨_, impossible, _⟩
      cases impossible
  | cons row rest ih =>
    change (row.face.holds sub ∨ (systemExtent rest).holds sub) ↔ _
    rw [ih]
    constructor
    · rintro (head | ⟨found, member, active⟩)
      · exact ⟨row, List.mem_cons_self, head⟩
      · exact ⟨found, List.mem_cons_of_mem _ member, active⟩
    · rintro ⟨found, member, active⟩
      rcases List.mem_cons.mp member with same | tail
      · subst found
        exact .inl active
      · exact .inr ⟨found, tail, active⟩

/-- Exact overlap compatibility concerns the entire open line. -/
def WholeOverlap (rows : List (WholeRow family d)) : Prop :=
  ∀ first ∈ rows, ∀ next ∈ rows, ∀ {e} (sub : CubeSub d e),
    first.face.holds sub → next.face.holds sub →
      family.restrict first.line sub.lift = family.restrict next.line sub.lift

private def enabled (row : WholeRow family d) (sub : CubeSub d e) : Bool :=
  (row.guard.subst sub).erase.holds []

private theorem enabled_iff (row : WholeRow family d) (sub : CubeSub d e) :
    enabled row sub = true ↔ row.face.holds sub :=
  (Extent.formula_holds row.guard sub).symm

private def pickRow (rows : List (WholeRow family d)) (sub : CubeSub d e) (active : (systemExtent rows).holds sub) :
    {row : WholeRow family d // row ∈ rows ∧ row.face.holds sub} :=
  match chosen : rows.find? (fun row => enabled row sub) with
  | some row => ⟨row, List.mem_of_find?_eq_some chosen, (enabled_iff row sub).mp
      (List.find?_some (p := fun row => enabled row sub) chosen)⟩
  | none => False.elim (by
      obtain ⟨row, member, shown⟩ := (systemExtent_iff rows sub).mp active
      have finds : (rows.find? (fun row => enabled row sub)).isSome = true := by
        simp only [List.find?_isSome]
        exact ⟨row, member, (enabled_iff row sub).mpr shown⟩
      rw [chosen] at finds
      cases finds)

/-- Assemble a natural wall using the first enabled original row. The
    proof makes the choice interchangeable with every enabled row. -/
def gluedWall (rows : List (WholeRow family d)) (agree : WholeOverlap rows) : Wall family (systemExtent rows) where
  value sub active := family.restrict (pickRow rows sub active).val.line sub.lift
  natural sub next active after := by
    let first := pickRow rows sub active
    let second := pickRow rows (sub.thenDo next) after
    exact ((family.compose first.val.line sub.lift next.lift).trans
      (congrArg (family.restrict first.val.line) (CubeSub.lift_compose sub next))).trans
        (agree first.val first.property.1 second.val second.property.1 _
          (first.val.face.stable first.property.2 next) second.property.2)
  congruent same active after := by
    rename_i e firstMap nextMap
    let first := pickRow rows firstMap active
    let second := pickRow rows nextMap after
    exact (family.congruent first.val.line same.lift).trans
      (agree first.val first.property.1 second.val second.property.1 _
        ((first.val.face.congruent same).mp first.property.2) second.property.2)

theorem gluedWall_onRow {rows : List (WholeRow family d)} (agree : WholeOverlap rows)
    {row : WholeRow family d} (member : row ∈ rows) (sub : CubeSub d e)
    (active : row.face.holds sub) (whole : (systemExtent rows).holds sub) :
    (gluedWall rows agree).value sub whole = family.restrict row.line sub.lift :=
  let first := pickRow rows sub whole
  agree first.val first.property.1 row member sub first.property.2 active

theorem systemExtent_pull (rows : List (WholeRow family d)) (sub : CubeSub d e) :
    (systemExtent rows).pull sub = systemExtent (rows.map (WholeRow.pull · sub)) := by
  induction rows with
  | nil => exact Extent.formula_pull (.bottom : Dimension d) sub
  | cons row rest ih =>
    change (row.face.union (systemExtent rest)).pull sub =
      (row.pull sub).face.union (systemExtent (rest.map (WholeRow.pull · sub)))
    have face : row.face.pull sub = (row.pull sub).face := Extent.formula_pull row.guard sub
    have union : (row.face.union (systemExtent rest)).pull sub =
        (row.face.pull sub).union ((systemExtent rest).pull sub) := by
      exact Extent.ext_holds (fun _ => Iff.rfl)
    rw [union, face, ih]

theorem WholeOverlap.pull {rows : List (WholeRow family d)} (old : WholeOverlap rows) (sub : CubeSub d e) :
    WholeOverlap (rows.map (WholeRow.pull · sub)) := by
  intro first firstIn next nextIn f q firstActive nextActive
  obtain ⟨a, aIn, rfl⟩ := List.mem_map.mp firstIn
  obtain ⟨b, bIn, rfl⟩ := List.mem_map.mp nextIn
  have atFirst : a.face.holds (sub.thenDo q) := by
    have faces : a.face.pull sub = (a.pull sub).face := Extent.formula_pull a.guard sub
    rw [← faces] at firstActive
    exact firstActive
  have atNext : b.face.holds (sub.thenDo q) := by
    have faces : b.face.pull sub = (b.pull sub).face := Extent.formula_pull b.guard sub
    rw [← faces] at nextActive
    exact nextActive
  change family.restrict (family.restrict a.line sub.lift) q.lift =
    family.restrict (family.restrict b.line sub.lift) q.lift
  rw [family.compose, family.compose, CubeSub.lift_compose]
  exact old a aIn b bIn _ atFirst atNext

/-- The assembled actual wall commutes with any signed exterior cube
    map, even when the written row formulas change. -/
theorem gluedWall_pull {rows : List (WholeRow family d)} (agree : WholeOverlap rows) (sub : CubeSub d e) :
    HEq ((gluedWall rows agree).pull sub) (gluedWall (rows.map (WholeRow.pull · sub)) (agree.pull sub)) := by
  apply Wall.values_eq (systemExtent_pull rows sub)
  intro f next firstActive nextActive
  let selected := pickRow (rows.map (WholeRow.pull · sub)) next nextActive
  obtain ⟨old, member, shape⟩ := List.mem_map.mp selected.property.1
  have visible : old.face.holds (sub.thenDo next) := by
    have newActive := selected.property.2
    have faces : old.face.pull sub = (old.pull sub).face := Extent.formula_pull old.guard sub
    rw [← shape, ← faces] at newActive
    exact newActive
  change (gluedWall rows agree).value (sub.thenDo next) firstActive =
    family.restrict selected.val.line next.lift
  rw [gluedWall_onRow agree member _ visible firstActive, ← shape]
  change family.restrict old.line (sub.thenDo next).lift =
    family.restrict (family.restrict old.line sub.lift) next.lift
  rw [family.compose, CubeSub.lift_compose]

/-- A finite system whose fields are already interpreted in the actual
    motive, with independent lower, coincidence and ambient line laws. -/
structure TableNode (over : Map motive circle) (circleOver : Map circle context)
    (cap : Outcome over d) (rows : List (WholeRow motive d)) where
  parameter : context.At (d+1)
  capAt : circleOver.apply cap.base = context.restrict parameter (CubeSub.close false)
  overlap : WholeOverlap rows
  lineAt : ∀ row ∈ rows, ∀ {e} (sub : CubeSub d e), row.face.holds sub →
    circleOver.apply (circle.restrict (over.apply row.line) sub.lift) = context.restrict parameter sub.lift
  lower : ∀ row ∈ rows, ∀ {e} (sub : CubeSub d e), row.face.holds sub →
    motive.restrict (motive.restrict row.line sub.lift) (CubeSub.close false) = motive.restrict cap.value sub

private theorem TableNode.gluedLower {cap : Outcome over d} {rows : List (WholeRow motive d)}
    (node : TableNode over circleOver cap rows) {e : Nat} (sub : CubeSub d e)
    (active : (systemExtent rows).holds sub) :
    ((gluedWall rows node.overlap).endpoint false).value sub active = motive.restrict cap.value sub := by
  obtain ⟨row, present, visible⟩ := (systemExtent_iff rows sub).mp active
  change motive.restrict ((gluedWall rows node.overlap).value sub active) (CubeSub.close false) = _
  rw [gluedWall_onRow node.overlap present sub visible active]
  exact node.lower row present sub visible

def TableNode.baseBox {cap : Outcome over d} {rows : List (WholeRow motive d)}
    (node : TableNode over circleOver cap rows) : Box circleOver d where
  parameter := node.parameter
  extent := systemExtent rows
  cap := cap.base
  side := (gluedWall rows node.overlap).map over
  capAt := node.capAt
  sideAt sub active := by
    obtain ⟨row, present, visible⟩ := (systemExtent_iff rows sub).mp active
    change circleOver.apply (over.apply ((gluedWall rows node.overlap).value sub active)) = _
    rw [gluedWall_onRow node.overlap present sub visible active, ← over.natural]
    exact node.lineAt row present sub visible
  lower sub active := by
    change circle.restrict (over.apply ((gluedWall rows node.overlap).value sub active)) (CubeSub.close false) = _
    rw [over.natural]
    exact (congrArg over.apply (node.gluedLower sub active)).trans
      ((over.natural cap.value sub).symm.trans (congrArg (fun term => circle.restrict term sub) cap.atBase))

def TableNode.boundary {cap : Outcome over d} {rows : List (WholeRow motive d)}
    (node : TableNode over circleOver cap rows) : LiftedBoundary (over := over) node.baseBox where
  cap := cap.value
  capAt := cap.atBase
  side := gluedWall rows node.overlap
  sideAt _ _ := rfl
  lower := node.gluedLower

def TableNode.outcome {cap : Outcome over d} {rows : List (WholeRow motive d)}
    (node : TableNode over circleOver cap rows) (circleKan : Kan Cofibrations.original circleOver)
    (motiveKan : Kan Cofibrations.original over) : Outcome over d :=
  ⟨circleKan.compose node.baseBox (systemExtent_allowed rows),
    eliminateBox circleKan motiveKan (systemExtent_allowed rows) node.boundary,
    eliminateBox_at circleKan motiveKan (systemExtent_allowed rows) node.boundary⟩

/-- On any enabled original guard, the chosen eliminator returns the
    actual upper edge of that row's recursively interpreted value. -/
theorem TableNode.outcome_onRow {cap : Outcome over d} {rows : List (WholeRow motive d)}
    (node : TableNode over circleOver cap rows) (circleKan : Kan Cofibrations.original circleOver)
    (motiveKan : Kan Cofibrations.original over) {row : WholeRow motive d} (member : row ∈ rows)
    (sub : CubeSub d e) (active : row.face.holds sub) :
    motive.restrict (node.outcome circleKan motiveKan).value sub =
      motive.restrict (motive.restrict row.line sub.lift) (CubeSub.close true) := by
  have whole := (systemExtent_iff rows sub).mpr ⟨row, member, active⟩
  have side := eliminateBox_onSide circleKan motiveKan (systemExtent_allowed rows) node.boundary sub whole
  exact side.trans (congrArg (fun line => motive.restrict line (CubeSub.close true))
    (gluedWall_onRow node.overlap member sub active whole))

def pullOutcome (value : Outcome over d) (sub : CubeSub d e) : Outcome over e :=
  ⟨circle.restrict value.base sub, motive.restrict value.value sub,
    (over.natural value.value sub).symm.trans
      (congrArg (fun point => circle.restrict point sub) value.atBase)⟩

def TableNode.pull {cap : Outcome over d} {rows : List (WholeRow motive d)}
    (node : TableNode over circleOver cap rows) (sub : CubeSub d e) :
    TableNode over circleOver (pullOutcome cap sub) (rows.map (WholeRow.pull · sub)) where
  parameter := context.restrict node.parameter sub.lift
  capAt := ((circleOver.natural cap.base sub).symm.trans
    (congrArg (fun value => context.restrict value sub) node.capAt)).trans (Box.end_restrict node.parameter sub false)
  overlap := node.overlap.pull sub
  lineAt := by
    intro row member f next active
    obtain ⟨old, found, rfl⟩ := List.mem_map.mp member
    have face : old.face.pull sub = (old.pull sub).face := Extent.formula_pull old.guard sub
    rw [← face] at active
    change circleOver.apply (circle.restrict (over.apply (motive.restrict old.line sub.lift)) next.lift) =
      context.restrict (context.restrict node.parameter sub.lift) next.lift
    rw [← over.natural, circle.compose, context.compose, CubeSub.lift_compose]
    exact node.lineAt old found _ active
  lower := by
    intro row member f next active
    obtain ⟨old, found, rfl⟩ := List.mem_map.mp member
    have face : old.face.pull sub = (old.pull sub).face := Extent.formula_pull old.guard sub
    rw [← face] at active
    change motive.restrict (motive.restrict (motive.restrict old.line sub.lift) next.lift) (CubeSub.close false) =
      motive.restrict (motive.restrict cap.value sub) next
    rw [motive.compose old.line, CubeSub.lift_compose, motive.compose cap.value]
    exact node.lower old found _ active

private theorem wallValue_eq {first next : Extent d} (support : first = next)
    {left : Wall motive first} {right : Wall motive next} (same : HEq left right)
    (sub : CubeSub d e) (old : first.holds sub) (new : next.holds sub) :
    left.value sub old = right.value sub new := by
  subst next
  cases same
  rfl

theorem TableNode.baseBox_pull {cap : Outcome over d} {rows : List (WholeRow motive d)}
    (node : TableNode over circleOver cap rows) (sub : CubeSub d e) :
    node.baseBox.pull sub = (node.pull sub).baseBox := by
  apply Box.ext_components
  · rfl
  · exact systemExtent_pull rows sub
  · rfl
  · intro f next oldActive newActive
    have glued := wallValue_eq (systemExtent_pull rows sub) (gluedWall_pull node.overlap sub)
      next oldActive newActive
    exact congrArg over.apply glued

private theorem equalBoundary {first next : Box circleOver d} (boxes : first = next)
    {left : LiftedBoundary (over := over) first} {right : LiftedBoundary (over := over) next}
    (caps : left.cap = right.cap) (walls : HEq left.side right.side) : HEq left right := by
  subst next
  cases left
  cases right
  cases caps
  cases walls
  rfl

private theorem eliminateBox_change {first next : Box circleOver d} (boxes : first = next)
    (circleKan : Kan Cofibrations.original circleOver) (motiveKan : Kan Cofibrations.original over)
    {left : LiftedBoundary (over := over) first} {right : LiftedBoundary (over := over) next}
    (same : HEq left right)
    (old : Cofibrations.original.allows first.extent) (new : Cofibrations.original.allows next.extent) :
    eliminateBox circleKan motiveKan old left = eliminateBox circleKan motiveKan new right := by
  subst next
  cases same
  rfl

/-- Recomputing the chosen circle fill and motive composition after
    any exterior De Morgan map gives the restriction of the old output. -/
theorem TableNode.outcome_natural {cap : Outcome over d} {rows : List (WholeRow motive d)}
    (node : TableNode over circleOver cap rows) (circleKan : Kan Cofibrations.original circleOver)
    (motiveKan : Kan Cofibrations.original over) (sub : CubeSub d e) :
    motive.restrict (node.outcome circleKan motiveKan).value sub =
      ((node.pull sub).outcome circleKan motiveKan).value := by
  have boundary : HEq (node.boundary.pull sub) (node.pull sub).boundary :=
    equalBoundary (node.baseBox_pull sub) rfl (gluedWall_pull node.overlap sub)
  exact (eliminateBox_natural circleKan motiveKan (systemExtent_allowed rows) node.boundary sub).trans
    (eliminateBox_change (node.baseBox_pull sub) circleKan motiveKan boundary _ _)

structure SourceRow (over : Map motive circle) (d : Nat) where
  guard : Profile d
  term : Expr (d+1)
  output : Outcome over (d+1)

def SourceRow.field (row : SourceRow over d) : WholeRow motive d :=
  ⟨BoundSides.profileDimension row.guard, row.output.value⟩

def sourceRows : List (SourceRow over d) → Rows d
  | [] => .empty
  | row :: rest => .cons row.guard row.term (sourceRows rest)

mutual
  /-- A certificate tree for recursive circle source terms whose original
      finite side systems have actual compatible motive realizations. -/
  inductive Elimination (circleKan : Kan Cofibrations.original circleOver)
      (motiveKan : Kan Cofibrations.original over) (methods : Methods over) :
      {d : Nat} → Expr d → Outcome over d → Type u
    | atom (value : CircleAtom d) : Elimination circleKan motiveKan methods (.atom value) (methods.atomOutcome value)
    | hcomp {cap : Expr d} {rows : List (SourceRow over d)} {value : Outcome over d}
        (typed : SystemTyped (.hcomp cap (sourceRows rows)))
        (capProgram : Elimination circleKan motiveKan methods cap value)
        (sidePrograms : SideEliminations circleKan motiveKan methods rows)
        (node : TableNode over circleOver value (rows.map SourceRow.field)) :
        Elimination circleKan motiveKan methods (.hcomp cap (sourceRows rows)) (node.outcome circleKan motiveKan)

  inductive SideEliminations (circleKan : Kan Cofibrations.original circleOver)
      (motiveKan : Kan Cofibrations.original over) (methods : Methods over) :
      {d : Nat} → List (SourceRow over d) → Type u
    | nil : SideEliminations circleKan motiveKan methods ([] : List (SourceRow over d))
    | cons {row : SourceRow over d} {rest : List (SourceRow over d)}
        (line : Elimination circleKan motiveKan methods row.term row.output)
        (tail : SideEliminations circleKan motiveKan methods rest) :
        SideEliminations circleKan motiveKan methods (row :: rest)
end

theorem Elimination.sourceTyped {circleKan : Kan Cofibrations.original circleOver}
    {motiveKan : Kan Cofibrations.original over} {methods : Methods over}
    {term : Expr d} {result : Outcome over d} (input : Elimination circleKan motiveKan methods term result) :
    SystemTyped term :=
  match input with
  | .atom value => NatCubical.DependentVectors.RecursiveCircle.systemTyped_atom value
  | .hcomp valid _ _ _ => valid

private def installRows {rows : List (WholeRow motive d)} (agree : WholeOverlap rows)
    (wire : {values : List (WholeRow motive d) // values = rows}) : Wall motive (systemExtent rows) :=
  (congrArg systemExtent wire.property) ▸ gluedWall wire.val (wire.property.symm ▸ agree)

private theorem installRows_eq {rows : List (WholeRow motive d)} (agree : WholeOverlap rows)
    (wire : {values : List (WholeRow motive d) // values = rows}) :
    installRows agree wire = gluedWall rows agree := by
  obtain ⟨_, rfl⟩ := wire
  rfl

private def install {cap : Outcome over d} {rows : List (WholeRow motive d)}
    (node : TableNode over circleOver cap rows)
    (capWire : {value : motive.At d // value = cap.value})
    (sideWires : {values : List (WholeRow motive d) // values = rows}) :
    LiftedBoundary (over := over) node.baseBox where
  cap := capWire.val
  capAt := capWire.property.symm ▸ cap.atBase
  side := installRows node.overlap sideWires
  sideAt sub active := by rw [installRows_eq]; rfl
  lower sub active := by
    rw [installRows_eq, capWire.property]
    exact node.gluedLower sub active

private theorem install_eq {cap : Outcome over d} {rows : List (WholeRow motive d)}
    (node : TableNode over circleOver cap rows)
    (capWire : {value : motive.At d // value = cap.value})
    (sideWires : {values : List (WholeRow motive d) // values = rows}) :
    install node capWire sideWires = node.boundary := by
  obtain ⟨_, rfl⟩ := capWire
  obtain ⟨_, rfl⟩ := sideWires
  rfl

mutual
  def Elimination.compile {circleKan : Kan Cofibrations.original circleOver}
      {motiveKan : Kan Cofibrations.original over} {methods : Methods over}
      {term : Expr d} {result : Outcome over d} (input : Elimination circleKan motiveKan methods term result) :
      ReadyCuts.Rooted {value : motive.At d // value = result.value} :=
    match input with
    | .atom constructor => .atom ⟨methods.atomValue constructor, rfl⟩
    | .hcomp _ cap sides node =>
      cap.compile.map₂ sides.compile (fun lower wall =>
        ⟨eliminateBox circleKan motiveKan (systemExtent_allowed _) (install node lower wall), by
          rw [install_eq]
          rfl⟩)

  def SideEliminations.compile {circleKan : Kan Cofibrations.original circleOver}
      {motiveKan : Kan Cofibrations.original over} {methods : Methods over}
      {rows : List (SourceRow over d)} (sides : SideEliminations circleKan motiveKan methods rows) :
      ReadyCuts.Rooted {values : List (WholeRow motive d) // values = rows.map SourceRow.field} :=
    match sides with
    | .nil => .atom ⟨[], rfl⟩
    | .cons (row := row) head tail =>
      head.compile.map₂ tail.compile (fun line rest =>
        ⟨⟨BoundSides.profileDimension row.guard, line.val⟩ :: rest.val, by
          rw [line.property, rest.property]
          rfl⟩)
end

theorem Elimination.terminal {circleKan : Kan Cofibrations.original circleOver}
    {motiveKan : Kan Cofibrations.original over} {methods : Methods over}
    {term : Expr d} {result : Outcome over d} (input : Elimination circleKan motiveKan methods term result)
    {state : ReadyCuts.State input.compile.program}
    (reached : ReadyCuts.Reaches (ReadyCuts.initial input.compile.program) state)
    (terminal : ReadyCuts.Terminal state) :
    ((state.values input.compile.root).map (cast input.compile.resultType)).map Subtype.val = some result.value := by
  have final := input.compile.terminal_value reached terminal
  rw [final, Option.map_some, input.compile.canonical.property]

namespace Example

open ScheduledCircleMotive.Cofree.Example
  (methods circleProjection motiveProjection circleKan motiveKan atomAt atomLower)

private abbrev sourceOf {source target : Presheaf.{0}} (_ : Map source target) := source
private abbrev exampleMotive := sourceOf motiveProjection

private def equalRows (guards : List (Profile d)) (line : Expr (d+1)) (value : Outcome motiveProjection (d+1)) :
    List (SourceRow motiveProjection d) :=
  guards.map (fun guard => ⟨guard, line, value⟩)

private theorem equalRows_sameLine {guards : List (Profile d)} {line : Expr (d+1)}
    {value : Outcome motiveProjection (d+1)} {row : WholeRow exampleMotive d}
    (member : row ∈ (equalRows guards line value).map SourceRow.field) : row.line = value.value := by
  obtain ⟨record, present, rfl⟩ := List.mem_map.mp member
  obtain ⟨guard, _, rfl⟩ := List.mem_map.mp present
  rfl

private def stationary (guards : List (Profile d)) {term : Expr (d+1)}
    (cap : Outcome motiveProjection d) (line : Outcome motiveProjection (d+1))
    (lower : exampleMotive.restrict line.value (CubeSub.close false) = cap.value) :
    TableNode motiveProjection circleProjection cap ((equalRows guards term line).map SourceRow.field) where
  parameter := fun _ => PUnit.unit
  capAt := rfl
  overlap := by
    intro first a next b e sub ha hb
    rw [equalRows_sameLine a, equalRows_sameLine b]
  lineAt := by intros; rfl
  lower := by
    intro row member e sub active
    rw [equalRows_sameLine member]
    exact (Box.end_restrict line.value sub false).symm.trans
      (congrArg (fun value => exampleMotive.restrict value sub) lower)

private def loopTerm (coordinate : Fin d) : Expr d :=
  .atom (.loop (.literal coordinate true))

private def fullSide (coordinate : Fin d) : SourceRow motiveProjection d :=
  ⟨[], loopTerm coordinate.succ, atomAt coordinate.succ⟩

private def fullTerm (coordinate : Fin d) : Expr d :=
  .hcomp (loopTerm coordinate) (sourceRows [fullSide coordinate])

private def fullNode (coordinate : Fin d) :
    TableNode motiveProjection circleProjection (atomAt coordinate) ([fullSide coordinate].map SourceRow.field) :=
  stationary [[]] (atomAt coordinate) (atomAt coordinate.succ) (atomLower coordinate false)

private noncomputable def fullOutcome (coordinate : Fin d) : Outcome motiveProjection d :=
  (fullNode coordinate).outcome circleKan motiveKan

private theorem fullValue (coordinate : Fin d) : (fullOutcome coordinate).value = (atomAt coordinate).value := by
  let rows := [fullSide coordinate].map SourceRow.field
  let row := (fullSide coordinate).field
  let node := fullNode coordinate
  have visible : row.face.holds CubeSub.identity := (Extent.formula_holds _ _).mpr rfl
  have cover : (systemExtent rows).holds CubeSub.identity := (systemExtent_iff _ _).mpr ⟨row, List.mem_cons_self, visible⟩
  have field := eliminateBox_onSide circleKan motiveKan (systemExtent_allowed rows) node.boundary
    CubeSub.identity cover
  change exampleMotive.restrict (fullOutcome coordinate).value CubeSub.identity =
    exampleMotive.restrict ((gluedWall rows node.overlap).value CubeSub.identity cover) (CubeSub.close true) at field
  rw [gluedWall_onRow node.overlap (show row ∈ rows from List.mem_cons_self) _ visible cover] at field
  change exampleMotive.restrict (fullOutcome coordinate).value CubeSub.identity =
    exampleMotive.restrict
      (exampleMotive.restrict (atomAt coordinate.succ).value CubeSub.identity.lift) (CubeSub.close true) at field
  rw [cube_lift_identity, exampleMotive.identity, exampleMotive.identity] at field
  exact field.trans (atomLower coordinate true)

private def testedCoordinate : Fin 3 := 2
private def firstGuard : Profile 3 := [(0, false)]
private def secondGuard : Profile 3 := [(1, false)]
private noncomputable def table : List (SourceRow motiveProjection 3) :=
  equalRows [firstGuard, secondGuard] (fullTerm testedCoordinate.succ) (fullOutcome testedCoordinate.succ)

private noncomputable def properNode :
    TableNode motiveProjection circleProjection (fullOutcome testedCoordinate) (table.map SourceRow.field) :=
  stationary [firstGuard, secondGuard] (fullOutcome testedCoordinate) (fullOutcome testedCoordinate.succ)
    (by rw [fullValue, fullValue]; exact atomLower testedCoordinate false)

private theorem properTyped :
    SystemTyped (.hcomp (fullTerm testedCoordinate) (sourceRows table)) := by
  unfold SystemTyped
  decide +kernel

private theorem capTyped : SystemTyped (fullTerm testedCoordinate) := by unfold SystemTyped; decide +kernel
private theorem lineTyped : SystemTyped (fullTerm testedCoordinate.succ) := by unfold SystemTyped; decide +kernel

private noncomputable def program :
    Elimination circleKan motiveKan methods (.hcomp (fullTerm testedCoordinate) (sourceRows table))
      (properNode.outcome circleKan motiveKan) :=
  .hcomp properTyped
    (.hcomp capTyped (.atom _) (.cons (.atom _) .nil) (fullNode testedCoordinate))
    (.cons (.hcomp lineTyped (.atom _) (.cons (.atom _) .nil) (fullNode testedCoordinate.succ))
      (.cons (.hcomp lineTyped (.atom _) (.cons (.atom _) .nil) (fullNode testedCoordinate.succ)) .nil))
    properNode

private def intersection : CubeSub 3 1 := Fin.cases .bottom (Fin.cases .bottom (fun _ => .literal 0 true))
private def outside : CubeSub 3 1 := fun _ => .literal 0 true

private noncomputable def firstRow : WholeRow exampleMotive 3 :=
  ⟨BoundSides.profileDimension firstGuard, (fullOutcome testedCoordinate.succ).value⟩

private noncomputable def secondRow : WholeRow exampleMotive 3 :=
  ⟨BoundSides.profileDimension secondGuard, (fullOutcome testedCoordinate.succ).value⟩

private theorem firstIn : firstRow ∈ table.map SourceRow.field := List.mem_cons_self
private theorem secondIn : secondRow ∈ table.map SourceRow.field := List.mem_cons_of_mem _ List.mem_cons_self

private theorem firstActive : firstRow.face.holds intersection := (Extent.formula_holds _ _).mpr rfl
private theorem secondActive : secondRow.face.holds intersection := (Extent.formula_holds _ _).mpr rfl

private theorem absent : ¬ (systemExtent (table.map SourceRow.field)).holds outside := by
  intro present
  obtain ⟨row, found, visible⟩ := (systemExtent_iff _ _).mp present
  change row ∈ [firstRow, secondRow] at found
  simp only [List.mem_cons, List.not_mem_nil, or_false] at found
  rcases found with rfl | rfl
  · have contradiction := (Extent.formula_holds _ _).mp visible
    change false = true at contradiction
    cases contradiction
  · have contradiction := (Extent.formula_holds _ _).mp visible
    change false = true at contradiction
    cases contradiction

theorem properIntersection :
    firstRow.face.holds intersection ∧ secondRow.face.holds intersection ∧
      ¬ (systemExtent (table.map SourceRow.field)).holds CubeSub.identity := by
  exact ⟨firstActive, secondActive, fun full => absent ((systemExtent _).stable full outside)⟩

private def identityProbe : (representable 1).At 1 := Quot.mk _ CubeSub.identity

private theorem atIntersection :
    ((properNode.outcome circleKan motiveKan).value (Quot.mk _ intersection)).1 = true := by
  have chosen := properNode.outcome_onRow circleKan motiveKan firstIn intersection firstActive
  change exampleMotive.restrict (properNode.outcome circleKan motiveKan).value intersection =
    exampleMotive.restrict (exampleMotive.restrict (fullOutcome testedCoordinate.succ).value intersection.lift)
      (CubeSub.close true) at chosen
  rw [fullValue] at chosen
  have sampled := congrArg (fun value : exampleMotive.At 1 => (value identityProbe).1) chosen
  change ((properNode.outcome circleKan motiveKan).value
    (Quot.mk _ (intersection.thenDo CubeSub.identity))).1 = true at sampled
  rw [cube_right_identity] at sampled
  exact sampled

private theorem awayFromWalls :
    ((properNode.outcome circleKan motiveKan).value (Quot.mk _ outside)).1 = false := by
  have witness := (properNode.outcome circleKan motiveKan).atBase
  refine (congrFun witness (Quot.mk _ outside)).trans ?_
  classical
  change (if active : properNode.baseBox.extent.holds outside then
    (properNode.baseBox.side.endpoint true).value outside active identityProbe else false) = false
  exact dite_eq_right absent

/-- Both original rows have a common visible probe. The result actually
    changes motive grade between that intersection and the open cover's
    exterior. The cap and the two whole lines have their own hcomp nodes. -/
theorem nonconstantTwoWallMotive :
    ((properNode.outcome circleKan motiveKan).value (Quot.mk _ intersection)).1 = true ∧
    ((properNode.outcome circleKan motiveKan).value (Quot.mk _ outside)).1 = false :=
  ⟨atIntersection, awayFromWalls⟩

theorem terminalTwoWalls {state : ReadyCuts.State program.compile.program}
    (reached : ReadyCuts.Reaches (ReadyCuts.initial program.compile.program) state) (terminal : ReadyCuts.Terminal state) :
    ((state.values program.compile.root).map (cast program.compile.resultType)).map Subtype.val =
      some (properNode.outcome circleKan motiveKan).value :=
  program.terminal reached terminal

end Example

end NatCubical.Glue.Sections.ScheduledCircleSystems
