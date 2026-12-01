import CubicalSignatureFunctionalRoofCylinders

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.IndexedModelProducts

open Signature LedgerIteration ConstructorCharts ScheduledTarget
open DeclarativeRaw.Named (Names)
open RawPrefixRecovery.Models (Rows Full)
open RoofLocalization (Model Strict)
open BoundSides (CubeSub)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} {header : Table.Checked sorts table}
  {body : Body (J := J) table} {I : Type m} {parts : I → Prefix (C := C) header body}
  (covers : Cover header body parts)

set_option hygiene false in
local notation "Models" => Model covers sortEq

set_option hygiene false in
local notation "ModelCat" => RoofLocalization.strictCategory covers sortEq

set_option hygiene false in
local notation "Written" => (stage (sortEq := sortEq) covers).written

set_option hygiene false in
local notation "Profile" => header.signature.profile C

variable {Index : Type m} (base : Models) (members : Index → Models)
  (maps : ∀ i, (ModelCat).Hom (members i) base)

private abbrev component (branch : Index) (sort : J.Obj) := (maps branch).carrier.component sort

/-- One literal base cube and all its compatible coordinates.
    This construction retains the base when the family is empty. -/
structure Cube (sort : J.Obj) (degree : Nat) where
  point : (base.carrier.carrier sort).At degree
  entries : ∀ i, ((members i).carrier.carrier sort).At degree
  compatible : ∀ i, (component covers base members maps i sort).apply (entries i) = point

namespace Cube

variable {covers base members maps}

theorem ext {sort : J.Obj} {d : Nat} {first next : Cube covers base members maps sort d}
    (onBase : first.point = next.point) (coordinates : ∀ i, first.entries i = next.entries i) : first = next := by
  obtain ⟨p,firstValues,_⟩ := first
  obtain ⟨q,nextValues,_⟩ := next
  change p = q at onBase
  subst q
  have equal : firstValues = nextValues := funext coordinates
  subst nextValues
  rfl

def pull {sort : J.Obj} {d e : Nat} (value : Cube covers base members maps sort d) (sub : CubeSub d e) :
    Cube covers base members maps sort e where
  point := (base.carrier.carrier sort).restrict value.point sub
  entries i := ((members i).carrier.carrier sort).restrict (value.entries i) sub
  compatible i := ((component covers base members maps i sort).natural (value.entries i) sub).symm.trans
    (congrArg (fun point => (base.carrier.carrier sort).restrict point sub) (value.compatible i))

end Cube

def carrier (sort : J.Obj) : Presheaf.{m} where
  At := Cube covers base members maps sort
  restrict := Cube.pull
  identity value := Cube.ext ((base.carrier.carrier sort).identity value.point)
    (fun index => ((members index).carrier.carrier sort).identity (value.entries index))
  compose value one two := Cube.ext ((base.carrier.carrier sort).compose value.point one two)
    (fun index => ((members index).carrier.carrier sort).compose (value.entries index) one two)
  congruent := by
    intro d e value one two same
    exact Cube.ext ((base.carrier.carrier sort).congruent value.point same)
      (fun index => ((members index).carrier.carrier sort).congruent (value.entries index) same)

def projectCube {fromSort toSort : J.Obj} (arrow : J.Hom fromSort toSort) {degree : Nat}
    (value : Cube covers base members maps fromSort degree) : Cube covers base members maps toSort degree where
  point := (base.carrier.arrow arrow).apply value.point
  entries i := ((members i).carrier.arrow arrow).apply (value.entries i)
  compatible i := ((maps i).carrier.commutes arrow (value.entries i)).symm.trans
    (congrArg (base.carrier.arrow arrow).apply (value.compatible i))

def diagram : Diagram.{m,m,m} J where
  carrier := carrier covers base members maps
  arrow arrow := ⟨projectCube covers base members maps arrow,fun value sub =>
    Cube.ext ((base.carrier.arrow arrow).natural value.point sub)
      (fun i => ((members i).carrier.arrow arrow).natural (value.entries i) sub)⟩
  identity value := Cube.ext (base.carrier.identity value.point)
    (fun index => (members index).carrier.identity (value.entries index))
  compose first next value := Cube.ext (base.carrier.compose first next value.point)
    (fun index => (members index).carrier.compose first next (value.entries index))

def baseProjection : DiagramMap (diagram covers base members maps) base.carrier where
  component _ := ⟨Cube.point,fun _ _ => rfl⟩
  commutes _ _ := rfl

def coordinateProjection (i : Index) : DiagramMap (diagram covers base members maps) (members i).carrier where
  component _ := ⟨fun cube => cube.entries i,fun _ _ => rfl⟩
  commutes _ _ := rfl

/-- A row retains the actual base witness and one actual row at
    each coordinate, with their input tuples agreeing in the base. -/
structure ProductRow (op : header.signature.Operation) where
  root : base.rows.Row op
  entries : ∀ i, (members i).rows.Row op
  compatible : ∀ i slot, (component covers base members maps i ((Profile).inputSort op slot)).apply
    ((members i).rows.input (entries i) slot) = base.rows.input root slot

private theorem matching_output {op : header.signature.Operation}
    (row : ProductRow covers base members maps op) (i : Index) :
    (component covers base members maps i ((Profile).outputSort op)).apply ((members i).rows.output (row.entries i)) =
      base.rows.output row.root :=
  ((maps i).rows.output (row.entries i)).symm.trans
    (base.full.1.functional ((maps i).rows.row (row.entries i)) row.root
      (fun slot => ((maps i).rows.input (row.entries i) slot).trans (row.compatible i slot)))

def records : Rows (C := C) header.signature (diagram covers base members maps) where
  Row := ProductRow covers base members maps
  input row slot := ⟨base.rows.input row.root slot,fun i => (members i).rows.input (row.entries i) slot,
    fun i => row.compatible i slot⟩
  output row := ⟨base.rows.output row.root,fun i => (members i).rows.output (row.entries i),
    matching_output covers base members maps row⟩

def baseRows : DemandInterpretation.Map (records covers base members maps) base.rows
    (baseProjection covers base members maps) :=
  ⟨ProductRow.root,fun _ _ => rfl,fun _ => rfl⟩

def coordinateRows (i : Index) : DemandInterpretation.Map (records covers base members maps) (members i).rows
    (coordinateProjection covers base members maps i) :=
  ⟨fun row => row.entries i,fun _ _ => rfl,fun _ => rfl⟩

section Evaluation

variable {scope : DemandScope.{m,m,m} J}
  (env : scope.Env (diagram covers base members maps))

set_option hygiene false in
local notation "BaseEnv" => env.map (baseProjection covers base members maps)

set_option hygiene false in
local notation "PartEnv(" j ")" => env.map (coordinateProjection covers base members maps j)

/-- Structural assembly of a well-founded typed evaluation at all
    coordinates. The result observes exactly the given actual cubes. -/
theorem assemble_evaluation {sort : J.Obj} {degree : Nat} (term : DemandTerm Profile scope sort degree)
    {root : (base.carrier.carrier sort).At degree}
    {entries : ∀ i, ((members i).carrier.carrier sort).At degree}
    (rootEval : DemandTerm.Eval base.rows (BaseEnv) term root)
    (entryEval : ∀ i, DemandTerm.Eval (members i).rows (PartEnv(i)) term (entries i)) :
    ∃ value : Cube covers base members maps sort degree,
      DemandTerm.Eval (records covers base members maps) env term value ∧
        value.point = root ∧ ∀ i, value.entries i = entries i := by
  induction term with
  | var name =>
    exact ⟨env name,.var name,TargetEvaluation.inspect base.rows _ rootEval,
      fun i => TargetEvaluation.inspect (members i).rows _ (entryEval i)⟩
  | restrict change term ih =>
    classical
    obtain ⟨baseValue,baseEval,baseRead⟩ := TargetEvaluation.inspect base.rows _ rootEval
    have childRead i := Classical.choose_spec (TargetEvaluation.inspect (members i).rows _ (entryEval i))
    obtain ⟨value,eval,readBase,readEntries⟩ := ih baseEval (fun i => (childRead i).1)
    refine ⟨value.pull change,.restrict change eval,?_,?_⟩
    · exact (congrArg (fun result => (base.carrier.carrier _).restrict result change) readBase).trans baseRead
    · intro i
      exact (congrArg (fun result => ((members i).carrier.carrier _).restrict result change) (readEntries i)).trans
        (childRead i).2
  | project arrow term ih =>
    classical
    obtain ⟨baseValue,baseEval,baseRead⟩ := TargetEvaluation.inspect base.rows _ rootEval
    have childRead i := Classical.choose_spec (TargetEvaluation.inspect (members i).rows _ (entryEval i))
    obtain ⟨value,eval,readBase,readEntries⟩ := ih baseEval (fun i => (childRead i).1)
    refine ⟨projectCube covers base members maps arrow value,.project arrow eval,?_,?_⟩
    · exact (congrArg (base.carrier.arrow arrow).apply readBase).trans baseRead
    · intro i
      exact (congrArg ((members i).carrier.arrow arrow).apply (readEntries i)).trans (childRead i).2
  | call operation arguments ih =>
    classical
    obtain ⟨baseRow,baseArgs,baseRead⟩ := TargetEvaluation.inspect base.rows _ rootEval
    let coordinate (i : Index) := Classical.choose (TargetEvaluation.inspect (members i).rows _ (entryEval i))
    have rowRead i := Classical.choose_spec (TargetEvaluation.inspect (members i).rows _ (entryEval i))
    have allInputs slot := ih slot (baseArgs slot) (fun i => (rowRead i).1 slot)
    let input slot := Classical.choose (allInputs slot)
    have inputRead slot := Classical.choose_spec (allInputs slot)
    let row : ProductRow covers base members maps operation := {
      root := baseRow
      entries := coordinate
      compatible := fun i slot =>
        (congrArg (component covers base members maps i ((Profile).inputSort operation slot)).apply
          ((inputRead slot).2.2 i)).symm.trans
            (((input slot).compatible i).trans (inputRead slot).2.1) }
    have evaluated slot :
        DemandTerm.Eval (records covers base members maps) env (arguments slot)
          ((records covers base members maps).input row slot) := by
      have exactInput : input slot = (records covers base members maps).input row slot :=
        Cube.ext (inputRead slot).2.1 (inputRead slot).2.2
      exact exactInput ▸ (inputRead slot).1
    exact ⟨(records covers base members maps).output row,
      DemandTerm.Eval.call (records := records covers base members maps) (env := env) arguments row evaluated,
      baseRead, fun i => (rowRead i).2⟩

theorem evaluation_iff {sort : J.Obj} {degree : Nat} (term : DemandTerm Profile scope sort degree)
    (value : Cube covers base members maps sort degree) :
    DemandTerm.Eval (records covers base members maps) env term value ↔
      DemandTerm.Eval base.rows (BaseEnv) term value.point ∧
        ∀ i, DemandTerm.Eval (members i).rows (PartEnv(i)) term (value.entries i) := by
  constructor
  · intro eval
    exact ⟨eval.map (baseRows covers base members maps),fun i => eval.map (coordinateRows covers base members maps i)⟩
  · rintro ⟨baseEval, entriesEval⟩
    obtain ⟨read, actual, onBase, onEntries⟩ :=
      assemble_evaluation covers base members maps env term baseEval entriesEval
    exact (Cube.ext onBase onEntries) ▸ actual

/-- Both kinds of guard test, definedness and equality, are
    checked at the base and every actual member of the family. -/
theorem guard_iff (test : DemandTest Profile scope) :
    test.Holds (records covers base members maps) env ↔
      test.Holds base.rows (BaseEnv) ∧ ∀ i, test.Holds (members i).rows (PartEnv(i)) := by
  constructor
  · intro found
    exact ⟨DemandTest.holds_map (baseRows covers base members maps) found,
      fun i => DemandTest.holds_map (coordinateRows covers base members maps i) found⟩
  · rintro ⟨root,coordinates⟩
    classical
    cases test with
    | defined term =>
      obtain ⟨_,depends⟩ := root
      have coordinate (i : Index) : ∃ v, DemandTerm.Eval (members i).rows (PartEnv(i)) term v := coordinates i
      obtain ⟨value,evaluated,_,_⟩ := assemble_evaluation covers base members maps env term depends
        (fun i => Classical.choose_spec (coordinate i))
      exact ⟨value,evaluated⟩
    | equal first next =>
      obtain ⟨_,rootFirst,rootNext⟩ := root
      have coordinate (i : Index) : ∃ v, DemandTerm.Eval (members i).rows (PartEnv(i)) first v ∧
          DemandTerm.Eval (members i).rows (PartEnv(i)) next v := coordinates i
      obtain ⟨value,firstEval,baseRead,entriesRead⟩ := assemble_evaluation covers base members maps env first
        rootFirst (fun i => (Classical.choose_spec (coordinate i)).1)
      refine ⟨value,firstEval,(evaluation_iff covers base members maps env next value).mpr ⟨?_,?_⟩⟩
      · exact baseRead.symm ▸ rootNext
      · intro i
        exact (entriesRead i).symm ▸ (Classical.choose_spec (coordinate i)).2

end Evaluation

/-- The pairwise-compatible rows satisfy the exact existing guard
    templates. Eligibility assembles positive local requests, and
    reverse correctness is reflected from those same local rows. -/
theorem fullTarget : FullTarget (records covers base members maps) ((Written).domains.templates C) where
  functional row next same :=
    Cube.ext (base.full.1.functional row.root next.root
      (fun slot => congrArg Cube.point (same slot)))
      (fun i => (members i).full.1.functional (row.entries i) (next.entries i)
        (fun slot => congrArg (fun actual => actual.entries i) (same slot)))
  eligible {op} env guards := by
    have each check := (guard_iff covers base members maps env _).mp (guards check)
    obtain ⟨root,rootInputs⟩ := base.full.1.eligible (env.map (baseProjection covers base members maps))
      (fun check => (each check).1)
    have localRows (i : Index) : ∃ row : (members i).rows.Row op, ∀ slot,
        (members i).rows.input row slot = (env slot).entries i :=
      (members i).full.1.eligible (env.map (coordinateProjection covers base members maps i))
        (fun check => (each check).2 i)
    classical
    let choose i := Classical.choose (localRows i)
    have selected i := Classical.choose_spec (localRows i)
    let row : ProductRow covers base members maps op := {
      root := root
      entries := choose
      compatible := fun i slot =>
        (congrArg (component covers base members maps i ((Profile).inputSort op slot)).apply (selected i slot)).trans
          (((env slot).compatible i).trans (rootInputs slot).symm) }
    exact ⟨row,fun slot => Cube.ext (rootInputs slot) (fun i => selected i slot)⟩
  reverse row guard := (guard_iff covers base members maps _ _).mpr
    ⟨base.full.1.reverse row.root guard,fun i => (members i).full.1.reverse (row.entries i) guard⟩

/-- All actual signed laws, including both endpoint observations,
    evaluate on the same assembled assigned row. -/
theorem computes : (Written).RowsCompute (records covers base members maps) := by
  intro i d law
  dsimp only
  intro row
  exact (evaluation_iff covers base members maps _ (((Written).equation law).result.lower C) _).mpr
    ⟨base.full.2 law row.root,fun i => (members i).full.2 law (row.entries i)⟩

def product : Models :=
  ⟨diagram covers base members maps,records covers base members maps,
    ⟨fullTarget covers base members maps,computes covers base members maps⟩⟩

def strictBase : (ModelCat).Hom (product covers base members maps) base :=
  ⟨baseProjection covers base members maps,baseRows covers base members maps⟩

def strictCoordinate (i : Index) : (ModelCat).Hom (product covers base members maps) (members i) :=
  ⟨coordinateProjection covers base members maps i,coordinateRows covers base members maps i⟩


set_option hygiene false in
local infixl:70 " ≫ₘ " => (ModelCat).thenDo

theorem coordinate_over_carrier (i : Index) :
    (strictCoordinate covers base members maps i ≫ₘ maps i).carrier =
      (strictBase covers base members maps).carrier :=
  DiagramMap.ext_components fun _ _ cube => cube.compatible i

include maps in
theorem coordinate_over_rows (separated : RoofNerves.RowSeparated base.rows) (i : Index) :
    strictCoordinate covers base members maps i ≫ₘ maps i = strictBase covers base members maps := by
  apply Strict.ext covers (coordinate_over_carrier covers base members maps i)
  intro op row
  apply separated
  intro slot
  exact ((maps i).rows.input (row.entries i) slot).trans (row.compatible i slot)

section Universal

variable {origin : Models}
  (root : (ModelCat).Hom origin base) (branches : ∀ i, (ModelCat).Hom origin (members i))
  (agrees : ∀ i, (branches i ≫ₘ maps i).carrier = root.carrier)

include agrees in
private theorem at_origin {sort : J.Obj} {d : Nat} (value : (origin.carrier.carrier sort).At d) (i : Index) :
    (component covers base members maps i sort).apply (((branches i).carrier.component sort).apply value) =
      (root.carrier.component sort).apply value :=
  congrArg (fun move : DiagramMap origin.carrier base.carrier => (move.component sort).apply value) (agrees i)

/-- The cone lift keeps each row supplied by the input maps.
    Only carrier compatibility is required for assembly. -/
def lift : (ModelCat).Hom origin (product covers base members maps) where
  carrier :=
    { component := fun sort => ⟨fun value => ⟨(root.carrier.component sort).apply value,
        fun i => ((branches i).carrier.component sort).apply value,
        at_origin covers base members maps root branches agrees value⟩,
        fun value sub => Cube.ext ((root.carrier.component sort).natural value sub)
          (fun i => ((branches i).carrier.component sort).natural value sub)⟩
      commutes arrow value := Cube.ext (root.carrier.commutes arrow value)
        (fun i => (branches i).carrier.commutes arrow value) }
  rows :=
    { row := fun row =>
        ⟨root.rows.row row,fun i => (branches i).rows.row row,fun i slot =>
          (congrArg (component covers base members maps i _).apply ((branches i).rows.input row slot)).trans
            ((at_origin covers base members maps root branches agrees (origin.rows.input row slot) i).trans
              (root.rows.input row slot).symm)⟩
      input row slot := Cube.ext (root.rows.input row slot) (fun i => (branches i).rows.input row slot)
      output row := Cube.ext (root.rows.output row) (fun i => (branches i).rows.output row) }

theorem lift_base :
    lift covers base members maps root branches agrees ≫ₘ strictBase covers base members maps = root :=
  rfl

theorem lift_coordinate (i : Index) :
    lift covers base members maps root branches agrees ≫ₘ strictCoordinate covers base members maps i = branches i :=
  rfl

theorem jointly_detect {first next : (ModelCat).Hom origin (product covers base members maps)}
    (onBase : first ≫ₘ strictBase covers base members maps = next ≫ₘ strictBase covers base members maps)
    (onCoordinates : ∀ i, first ≫ₘ strictCoordinate covers base members maps i =
      next ≫ₘ strictCoordinate covers base members maps i) :
    first = next := by
  apply Strict.ext covers
  · apply DiagramMap.ext_components
    intro sort d value
    exact Cube.ext (congrArg (fun move => (move.carrier.component sort).apply value) onBase)
      (fun i => congrArg (fun move => (move.carrier.component sort).apply value) (onCoordinates i))
  · intro op row
    have equalBase := congrArg (fun move => move.rows.row (op := op) row) onBase
    have equalParts i := congrArg (fun move => move.rows.row (op := op) row) (onCoordinates i)
    change (first.rows.row row).root = (next.rows.row row).root at equalBase
    have together : (first.rows.row row).entries = (next.rows.row row).entries := funext equalParts
    generalize first.rows.row row = firstRow at *
    generalize next.rows.row row = nextRow at *
    cases firstRow
    cases nextRow
    cases equalBase
    cases together
    rfl

theorem lift_unique (other : (ModelCat).Hom origin (product covers base members maps))
    (readsBase : other ≫ₘ strictBase covers base members maps = root)
    (readsPart : ∀ i, other ≫ₘ strictCoordinate covers base members maps i = branches i) :
    other = lift covers base members maps root branches agrees :=
  jointly_detect covers base members maps readsBase readsPart

end Universal

/-- Separate input tuples in each coordinate, including the base,
    determine the complete dependent row in the product. -/
theorem separated (root : RoofNerves.RowSeparated base.rows)
    (coordinates : ∀ i, RoofNerves.RowSeparated (members i).rows) :
    RoofNerves.RowSeparated (product covers base members maps).rows := by
  intro op first next same
  have onBase := root first.root next.root (fun slot => congrArg Cube.point (same slot))
  have onEntries : first.entries = next.entries :=
    funext fun i => coordinates i (first.entries i) (next.entries i)
      (fun slot => congrArg (fun value => value.entries i) (same slot))
  cases first
  cases next
  cases onBase
  cases onEntries
  rfl

variable (cof : Cofibrations)

/-- The product projection has actual chosen relative face fillers
    when the individual projections do. Fill each coordinate over
    the same base cube and retain the literal wall. -/
def certified (choose : ∀ i, LeftLeg cof (maps i).carrier) :
    LeftLeg cof (strictBase covers base members maps).carrier := by
  intro sort d extent allowed target boundary over
  let atCoordinate (i : Index) :=
    choose i sort extent allowed target
      (CubeLifting.mapPartial ((coordinateProjection covers base members maps i).component sort) boundary)
      (fun sub visible => ((boundary.value sub visible).compatible i).trans (over sub visible))
  exact ⟨⟨target,fun i => (atCoordinate i).value,fun i => (atCoordinate i).over⟩, rfl,
    fun sub visible => Cube.ext (over sub visible).symm (fun i => (atCoordinate i).agrees sub visible)⟩

section Cylinder

open FunctionalRoofCylinders (Cylinder)

variable (axes : Index → Cylinder covers cof base)

abbrev cylinderProduct :=
  product covers base (fun i => (axes i).apex) (fun i => (axes i).projection)

def corner (choose : Index → Bool) : (ModelCat).Hom base (cylinderProduct covers base cof axes) :=
  lift covers base (fun i => (axes i).apex) (fun i => (axes i).projection) ((ModelCat).id base)
    (fun i => (axes i).ends (choose i))
    (fun i => congrArg (fun move : (ModelCat).Hom base base => move.carrier) ((axes i).over (choose i)))

/-- Arbitrarily many actual axes supply a full certified product
    cylinder, with any two of its simultaneous corners prescribed. -/
def cylinder (ends : Bool → Index → Bool) : Cylinder covers cof base where
  apex := cylinderProduct covers base cof axes
  projection := strictBase covers base (fun i => (axes i).apex) (fun i => (axes i).projection)
  lifts := certified covers base (fun i => (axes i).apex) (fun i => (axes i).projection) cof
    (fun i => (axes i).lifts)
  ends i := corner covers base cof axes (ends i)
  over _ := rfl


/-- Coordinates without a fixed Boolean endpoint are the axes that
    remain active on a product face. -/
abbrev Active (mark : Index → Option Bool) := {i // mark i = none}

abbrev faceProduct (mark : Index → Option Bool) :=
  cylinderProduct covers base cof (fun i : Active mark => axes i.val)

def faceBase (mark : Index → Option Bool) : (ModelCat).Hom (faceProduct covers base cof axes mark) base :=
  strictBase covers base (fun i : Active mark => (axes i.val).apex) (fun i => (axes i.val).projection)

def faceCoordinate (mark : Index → Option Bool) (i : Active mark) :
    (ModelCat).Hom (faceProduct covers base cof axes mark) (axes i.val).apex :=
  strictCoordinate covers base (fun j : Active mark => (axes j.val).apex) (fun j => (axes j.val).projection) i

def readFace (mark : Index → Option Bool) (i : Index) :
    (ModelCat).Hom (faceProduct covers base cof axes mark) (axes i).apex :=
  match same : mark i with
  | none => faceCoordinate covers base cof axes mark ⟨i,same⟩
  | some side => faceBase covers base cof axes mark ≫ₘ (axes i).ends side

theorem read_active (mark : Index → Option Bool) (i : Active mark) :
    readFace covers base cof axes mark i.val = faceCoordinate covers base cof axes mark i := by
  unfold readFace
  split
  · rfl
  · rename_i side wrong
    have impossible := i.property.symm.trans wrong
    cases impossible

theorem read_pinned (mark : Index → Option Bool) {i : Index} {side : Bool} (named : mark i = some side) :
    readFace covers base cof axes mark i = faceBase covers base cof axes mark ≫ₘ (axes i).ends side := by
  unfold readFace
  split
  · rename_i impossible
    have wrong := named.symm.trans impossible
    cases wrong
  · rename_i other same
    have equal : other = side := Option.some.inj (same.symm.trans named)
    subst other
    rfl

private theorem face_read_over (mark : Index → Option Bool) (i : Index) :
    (readFace covers base cof axes mark i ≫ₘ (axes i).projection).carrier =
      (faceBase covers base cof axes mark).carrier := by
  cases pin : mark i with
  | none =>
    have active := read_active covers base cof axes mark ⟨i,pin⟩
    exact (congrArg (fun move => (move ≫ₘ (axes i).projection).carrier) active).trans
      (coordinate_over_carrier covers base (fun j : Active mark => (axes j.val).apex) (fun j => (axes j.val).projection) ⟨i,pin⟩)
  | some side =>
    exact (congrArg (fun move => (move ≫ₘ (axes i).projection).carrier)
      (read_pinned covers base cof axes mark pin)).trans
      (congrArg (fun move => (faceBase covers base cof axes mark ≫ₘ move).carrier) ((axes i).over side))

/-- Insert a face into the entire indexed product, taking each
    inactive coordinate from its literal chosen endpoint section. -/
def insertFace (mark : Index → Option Bool) :
    (ModelCat).Hom (faceProduct covers base cof axes mark) (cylinderProduct covers base cof axes) :=
  lift covers base (fun i => (axes i).apex) (fun i => (axes i).projection)
    (faceBase covers base cof axes mark) (readFace covers base cof axes mark)
    (face_read_over covers base cof axes mark)

theorem insert_over (mark : Index → Option Bool) :
    insertFace covers base cof axes mark ≫ₘ strictBase covers base (fun i => (axes i).apex) (fun i => (axes i).projection) =
      faceBase covers base cof axes mark :=
  rfl

theorem insert_coordinate (mark : Index → Option Bool) (i : Index) :
    insertFace covers base cof axes mark ≫ₘ
      strictCoordinate covers base (fun j => (axes j).apex) (fun j => (axes j).projection) i =
    readFace covers base cof axes mark i :=
  rfl

theorem inserting_detects {origin : Models} (mark : Index → Option Bool)
    {first next : (ModelCat).Hom origin (faceProduct covers base cof axes mark)}
    (same : first ≫ₘ insertFace covers base cof axes mark = next ≫ₘ insertFace covers base cof axes mark) :
    first = next := by
  apply jointly_detect covers base (fun i : Active mark => (axes i.val).apex) (fun i => (axes i.val).projection)
  · exact congrArg (fun arrow => arrow ≫ₘ strictBase covers base (fun i => (axes i).apex) (fun i => (axes i).projection)) same
  · intro i
    have coupled := congrArg (fun arrow => arrow ≫ₘ
      strictCoordinate covers base (fun j => (axes j).apex) (fun j => (axes j).projection) i.val) same
    have active := read_active covers base cof axes mark i
    exact (congrArg (fun move => first ≫ₘ move) active).symm.trans
      (coupled.trans (congrArg (fun move => next ≫ₘ move) active))

def Narrows (first next : Index → Option Bool) : Prop :=
  ∀ i side, next i = some side → first i = some side

/-- Read the axes that are active in the larger face. The inclusion
    is a strict map between the paired-row products. -/
def betweenFaces (first next : Index → Option Bool) :
    (ModelCat).Hom (faceProduct covers base cof axes first) (faceProduct covers base cof axes next) :=
  lift covers base (fun i : Active next => (axes i.val).apex) (fun i => (axes i.val).projection)
    (faceBase covers base cof axes first)
    (fun i => readFace covers base cof axes first i.val)
    (fun i => face_read_over covers base cof axes first i.val)

theorem between_insert (first next : Index → Option Bool) (narrows : Narrows first next) :
    betweenFaces covers base cof axes first next ≫ₘ insertFace covers base cof axes next =
      insertFace covers base cof axes first := by
  apply jointly_detect covers base (fun i => (axes i).apex) (fun i => (axes i).projection)
  · rfl
  · intro i
    change betweenFaces covers base cof axes first next ≫ₘ readFace covers base cof axes next i =
      readFace covers base cof axes first i
    cases pin : next i with
    | none =>
      exact congrArg (fun arrow => betweenFaces covers base cof axes first next ≫ₘ arrow)
        (read_active covers base cof axes next ⟨i,pin⟩)
    | some side =>
      exact (congrArg (fun arrow => betweenFaces covers base cof axes first next ≫ₘ arrow)
        (read_pinned covers base cof axes next pin)).trans
        (read_pinned covers base cof axes first (narrows i side pin)).symm

theorem between_id (mark : Index → Option Bool) :
    betweenFaces covers base cof axes mark mark = (ModelCat).id (faceProduct covers base cof axes mark) :=
  inserting_detects covers base cof axes mark (between_insert covers base cof axes mark mark (fun _ _ same => same))

theorem between_comp {first middle last : Index → Option Bool}
    (one : Narrows first middle) (two : Narrows middle last) :
    betweenFaces covers base cof axes first middle ≫ₘ betweenFaces covers base cof axes middle last =
      betweenFaces covers base cof axes first last := by
  apply inserting_detects covers base cof axes last
  exact (congrArg (fun arrow => betweenFaces covers base cof axes first middle ≫ₘ arrow)
    (between_insert covers base cof axes middle last two)).trans
      ((between_insert covers base cof axes first middle one).trans
        (between_insert covers base cof axes first last (fun i side pin => one i side (two i side pin))).symm)


/-- A face is any partial specification of coordinate endpoints.
    Morphisms release fixed coordinates, respecting the retained ends. -/
def faceCategory (Index : Type m) : SortCategory.{m,0} where
  Obj := Index → Option Bool
  Hom first next := PLift (Narrows first next)
  id _ := ⟨fun _ _ same => same⟩
  thenDo first next := ⟨fun i side pin => first.down i side (next.down i side pin)⟩
  id_then _ := Subsingleton.elim _ _
  then_id _ := Subsingleton.elim _ _
  assoc _ _ _ := Subsingleton.elim _ _

section RoofDiagram

open RoofLocalization (Functor Transformation)
open RoofNerves (wholeCategory WholeHom)

variable {target : Models} (evaluate : (ModelCat).Hom (cylinderProduct covers base cof axes) target)

set_option hygiene false in
local notation "Global" => wholeCategory covers cof base.rows target.rows sortEq

/-- One actual certified roof for each partial face, with evaluation
    obtained from the same entire product and strict model map. -/
def faceRoof (mark : Index → Option Bool) : (Global).Obj :=
  let left := faceBase covers base cof axes mark
  let right := insertFace covers base cof axes mark ≫ₘ evaluate
  ⟨⟨(faceProduct covers base cof axes mark).carrier,left.carrier,right.carrier,
      certified covers base (fun i : Active mark => (axes i.val).apex) (fun i => (axes i.val).projection)
        cof (fun i => (axes i.val).lifts)⟩,
    ⟨(faceProduct covers base cof axes mark).rows,(faceProduct covers base cof axes mark).full,left.rows,right.rows⟩⟩

def entireRoof : (Global).Obj :=
  let baseMap := strictBase covers base (fun i => (axes i).apex) (fun i => (axes i).projection)
  ⟨⟨(cylinderProduct covers base cof axes).carrier,baseMap.carrier,evaluate.carrier,
      certified covers base (fun i => (axes i).apex) (fun i => (axes i).projection) cof (fun i => (axes i).lifts)⟩,
    ⟨(cylinderProduct covers base cof axes).rows,(cylinderProduct covers base cof axes).full,baseMap.rows,evaluate.rows⟩⟩

def faceRoofMove {first next : Index → Option Bool} (narrows : Narrows first next) :
    (Global).Hom (faceRoof covers base cof axes evaluate first) (faceRoof covers base cof axes evaluate next) where
  value := (betweenFaces covers base cof axes first next).carrier
  carries := (betweenFaces covers base cof axes first next).rows
  left := rfl
  right := congrArg (fun arrow => (arrow ≫ₘ evaluate).carrier)
    (between_insert covers base cof axes first next narrows)
  leftRows _ _ := rfl
  rightRows op row := congrArg (fun arrow => (arrow ≫ₘ evaluate).rows.row (op := op) row)
    (between_insert covers base cof axes first next narrows)

def faceConeMove (mark : Index → Option Bool) :
    (Global).Hom (faceRoof covers base cof axes evaluate mark) (entireRoof covers base cof axes evaluate) where
  value := (insertFace covers base cof axes mark).carrier
  carries := (insertFace covers base cof axes mark).rows
  left := rfl
  right := rfl
  leftRows _ _ := rfl
  rightRows _ _ := rfl

/-- The actual strict refinement diagram of all these partial
    faces. Its identities and compositions are literal on rows. -/
noncomputable def roofDiagram : Functor (faceCategory Index) (Global) where
  obj := faceRoof covers base cof axes evaluate
  map arrow := faceRoofMove covers base cof axes evaluate arrow.down
  map_id mark := by
    have same := between_id covers base cof axes mark
    apply WholeHom.ext covers (congrArg Strict.carrier same)
    intro op row
    exact congrArg (fun arrow => arrow.rows.row (op := op) row) same
  map_comp {_ _ _} first next := by
    have same := (between_comp covers base cof axes first.down next.down).symm
    apply WholeHom.ext covers (congrArg Strict.carrier same)
    intro op row
    exact congrArg (fun arrow => arrow.rows.row (op := op) row) same

noncomputable def constantRoofDiagram : Functor (faceCategory Index) (Global) where
  obj _ := entireRoof covers base cof axes evaluate
  map _ := (Global).id (entireRoof covers base cof axes evaluate)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A single strict cone connects the entire face diagram to the
    common certified roof, at any finite simplicial degree. -/
noncomputable def roofCone : Transformation (roofDiagram covers base cof axes evaluate)
    (constantRoofDiagram covers base cof axes evaluate) where
  component := faceConeMove covers base cof axes evaluate
  natural {first next} arrow := by
    have same := between_insert covers base cof axes first next arrow.down
    apply WholeHom.ext covers (congrArg Strict.carrier same)
    intro op row
    exact congrArg (fun move => move.rows.row (op := op) row) same

noncomputable def nerveCone :
    RoofNerves.Nerve.SimplicialHomotopy (roofDiagram covers base cof axes evaluate)
      (constantRoofDiagram covers base cof axes evaluate) :=
  RoofNerves.Nerve.transformationHomotopy (roofCone covers base cof axes evaluate)

end RoofDiagram

end Cylinder

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.IndexedModelProducts
