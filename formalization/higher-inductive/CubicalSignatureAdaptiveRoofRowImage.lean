import CubicalSignatureAdaptiveRoofCommonRefinement

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves

open Signature LedgerIteration ConstructorCharts ScheduledTarget
open RawPrefixRecovery.Models (Rows Full)
open DeclarativeRaw.Named (Names)
open RoofLocalization (Functor Transformation)

universe m u v w x

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} {header : Table.Checked sorts table}
  {body : Body (J := J) table} {I : Type m} {parts : I → Prefix (C := C) header body}
  (covers : Cover header body parts) (cof : Cofibrations) {X Y : Diagram.{m,m,m} J}
  (source : Rows (C := C) header.signature X) (target : Rows (C := C) header.signature Y)

set_option hygiene false in
local notation "Global" => wholeCategory covers cof source target sortEq
set_option hygiene false in
local notation "Roof" => (Global).Obj

/-- The data of one row that a strict refinement must preserve.
    The endpoint entries are actual rows, including their witnesses. -/
structure RowKey (carrier : Diagram.{m,m,m} J) (op : header.signature.Operation) where
  inputs : (header.signature.head op).inputs.scope.Env carrier
  output : (carrier.carrier (header.signature.head op).sort).At (header.signature.head op).cube
  left : source.Row op
  right : target.Row op

def rowKey (roof : Roof) {op : header.signature.Operation} (row : roof.2.rows.Row op) :
    RowKey source target roof.1.carrier op :=
  ⟨roof.2.rows.input row, roof.2.rows.output row, roof.2.left.row row, roof.2.right.row row⟩

def DecoratedSeparated (roof : Roof) : Prop :=
  ∀ {op : header.signature.Operation} {first next : roof.2.rows.Row op},
    rowKey covers cof source target roof first = rowKey covers cof source target roof next → first = next

/-- At input-separated endpoints, the actual row images in the
two legs are determined by the middle inputs. Thus the decorated
row separation condition is just input separation of the apex. -/
theorem decoratedSeparated_iff_rowSeparated (roof : Roof)
    (leftSeparated : RowSeparated source) (rightSeparated : RowSeparated target) :
    DecoratedSeparated covers cof source target roof ↔ RowSeparated roof.2.rows := by
  constructor
  · intro separates op first next inputs
    have outputs := roof.2.full.1.functional first next inputs
    have left : roof.2.left.row first = roof.2.left.row next := by
      apply leftSeparated
      intro slot
      exact (roof.2.left.input first slot).trans
        ((congrArg _ (inputs slot)).trans (roof.2.left.input next slot).symm)
    have right : roof.2.right.row first = roof.2.right.row next := by
      apply rightSeparated
      intro slot
      exact (roof.2.right.input first slot).trans
        ((congrArg _ (inputs slot)).trans (roof.2.right.input next slot).symm)
    apply separates
    unfold rowKey
    rw [funext inputs, outputs, left, right]
  · intro separates op first next same
    exact separates first next (fun slot => congrArg (fun key => key.inputs slot) same)

section Image

variable (roof : Roof)

private abbrev RowImage (op : header.signature.Operation) :=
  {key : RowKey source target roof.1.carrier op // ∃ row, rowKey covers cof source target roof row = key}

private def imageRows : Rows (C := C) header.signature roof.1.carrier where
  Row := RowImage covers cof source target roof
  input row slot := row.val.inputs slot
  output row := row.val.output

private def toImage : DemandInterpretation.Map roof.2.rows (imageRows covers cof source target roof)
    (CoverModels.identity roof.1.carrier) where
  row entry := ⟨rowKey covers cof source target roof entry, ⟨entry, rfl⟩⟩
  input _ _ := rfl
  output _ := rfl

private noncomputable def chooseRow {op : header.signature.Operation}
    (row : RowImage covers cof source target roof op) : roof.2.rows.Row op :=
  Classical.choose row.property

private theorem chosen_key {op : header.signature.Operation}
    (row : RowImage covers cof source target roof op) :
    rowKey covers cof source target roof (chooseRow covers cof source target roof row) = row.val :=
  Classical.choose_spec row.property

private noncomputable def fromImage : DemandInterpretation.Map (imageRows covers cof source target roof) roof.2.rows
    (CoverModels.identity roof.1.carrier) where
  row := chooseRow covers cof source target roof
  input row slot := congrArg (fun key => key.inputs slot) (chosen_key covers cof source target roof row)
  output row := congrArg RowKey.output (chosen_key covers cof source target roof row)

private theorem imageFull :
    Full (stage (sortEq := sortEq) covers).written (imageRows covers cof source target roof) := by
  let read := fromImage covers cof source target roof
  let write := toImage covers cof source target roof
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro op a b same
    exact (read.output a).symm.trans
      ((roof.2.full.1.functional (read.row a) (read.row b)
        (fun slot => (read.input a slot).trans ((same slot).trans (read.input b slot).symm))).trans
          (read.output b))
  · intro op env checks
    obtain ⟨row, inputs⟩ := roof.2.full.1.eligible env (fun guard => DemandTest.holds_map read (checks guard))
    exact ⟨write.row row, inputs⟩
  · intro op row guard
    let test := ((stage (sortEq := sortEq) covers).written.domains.context op).test C guard
    have checked := DemandTest.holds_map write (roof.2.full.1.reverse (read.row row) guard)
    change test.Holds (imageRows covers cof source target roof) (fun slot => roof.2.rows.input (read.row row) slot) at checked
    exact Eq.mp (congrArg (test.Holds (imageRows covers cof source target roof)) (funext (read.input row))) checked
  · intro i d law
    dsimp only
    intro row
    let equation := (stage (sortEq := sortEq) covers).written.equation law
    have computed := (roof.2.full.2 law (read.row row)).map write
    change DemandTerm.Eval (imageRows covers cof source target roof) (fun slot => roof.2.rows.input (read.row row) slot)
      (equation.result.lower C) ((equation.lower C).observe (roof.2.rows.output (read.row row))) at computed
    have inputs := funext (read.input row)
    have output := congrArg (equation.lower C).observe (read.output row)
    exact output ▸ (inputs ▸ computed)

/-- Quotient the middle row witnesses while retaining both exact
    outer row assignments and all original guarded computations. -/
noncomputable def rowImage : Roof :=
  ⟨roof.1, ⟨imageRows covers cof source target roof, imageFull covers cof source target roof,
    ⟨fun row => row.val.left, fun row slot => by
      have kept := roof.2.left.input (chooseRow covers cof source target roof row) slot
      have read := chosen_key covers cof source target roof row
      exact (congrArg (fun key => source.input key.left slot) read).symm.trans
        (kept.trans (congrArg (fun key => (roof.1.left.component _).apply (key.inputs slot)) read)),
      fun row => by
        have kept := roof.2.left.output (chooseRow covers cof source target roof row)
        have read := chosen_key covers cof source target roof row
        exact (congrArg (fun key => source.output key.left) read).symm.trans
          (kept.trans (congrArg (fun key => (roof.1.left.component _).apply key.output) read))⟩,
    ⟨fun row => row.val.right, fun row slot => by
      have kept := roof.2.right.input (chooseRow covers cof source target roof row) slot
      have read := chosen_key covers cof source target roof row
      exact (congrArg (fun key => target.input key.right slot) read).symm.trans
        (kept.trans (congrArg (fun key => (roof.1.right.component _).apply (key.inputs slot)) read)),
      fun row => by
        have kept := roof.2.right.output (chooseRow covers cof source target roof row)
        have read := chosen_key covers cof source target roof row
        exact (congrArg (fun key => target.output key.right) read).symm.trans
          (kept.trans (congrArg (fun key => (roof.1.right.component _).apply key.output) read))⟩⟩⟩

theorem image_separated : DecoratedSeparated covers cof source target (rowImage covers cof source target roof) := by
  intro op a b same
  exact Subtype.ext same

noncomputable def projectImage : (Global).Hom roof (rowImage covers cof source target roof) :=
  ⟨CoverModels.identity roof.1.carrier, toImage covers cof source target roof,
    rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

noncomputable def restoreImage : (Global).Hom (rowImage covers cof source target roof) roof :=
  ⟨CoverModels.identity roof.1.carrier, fromImage covers cof source target roof,
    rfl, rfl,
    fun _ row => congrArg RowKey.left (chosen_key covers cof source target roof row),
    fun _ row => congrArg RowKey.right (chosen_key covers cof source target roof row)⟩

theorem restore_then_project :
    (Global).thenDo (restoreImage covers cof source target roof) (projectImage covers cof source target roof) =
      (Global).id (rowImage covers cof source target roof) := by
  apply WholeHom.ext covers
  · rfl
  · intro op row
    exact Subtype.ext (chosen_key covers cof source target roof row)

theorem project_then_restore (separated : DecoratedSeparated covers cof source target roof) :
    (Global).thenDo (projectImage covers cof source target roof) (restoreImage covers cof source target roof) =
      (Global).id roof := by
  apply WholeHom.ext covers
  · rfl
  · intro op row
    exact separated (chosen_key covers cof source target roof _)

end Image

section Maps

variable {a b : Roof} (move : (Global).Hom a b)

private def moveKey {op : header.signature.Operation} (key : RowKey source target a.1.carrier op) :
    RowKey source target b.1.carrier op :=
  ⟨fun slot => (move.value.component _).apply (key.inputs slot),
    (move.value.component _).apply key.output, key.left, key.right⟩

private theorem moveKey_exact {op : header.signature.Operation} (row : a.2.rows.Row op) :
    rowKey covers cof source target b (move.carries.row row) =
      moveKey covers cof source target move (rowKey covers cof source target a row) := by
  change RowKey.mk _ _ _ _ = RowKey.mk _ _ _ _
  exact congr (congr (congr (congrArg RowKey.mk (funext (move.carries.input row)))
    (move.carries.output row)) (move.leftRows op row)) (move.rightRows op row)

private def moveImageRow {op : header.signature.Operation}
    (entry : RowImage covers cof source target a op) : RowImage covers cof source target b op :=
  ⟨moveKey covers cof source target move entry.val, by
    obtain ⟨original, same⟩ := entry.property
    exact ⟨move.carries.row original, (moveKey_exact covers cof source target move original).trans
      (congrArg (moveKey covers cof source target move) same)⟩⟩

noncomputable def imageMap :
    (Global).Hom (rowImage covers cof source target a) (rowImage covers cof source target b) :=
  ⟨move.value, ⟨moveImageRow covers cof source target move, fun _ _ => rfl, fun _ => rfl⟩,
    move.left, move.right, fun _ _ => rfl, fun _ _ => rfl⟩

theorem project_natural :
    (Global).thenDo move (projectImage covers cof source target b) =
      (Global).thenDo (projectImage covers cof source target a) (imageMap covers cof source target move) := by
  apply WholeHom.ext covers
  · rfl
  · intro op row
    exact Subtype.ext (moveKey_exact covers cof source target move row)

end Maps

noncomputable def normalize : Functor Global Global where
  obj := rowImage covers cof source target
  map := imageMap covers cof source target
  map_id a := by
    apply WholeHom.ext covers rfl
    intro op entry
    exact Subtype.ext rfl
  map_comp first next := by
    apply WholeHom.ext covers rfl
    intro op entry
    exact Subtype.ext rfl

/-- The projection is a natural transformation of the actual
    strict refinement category, not merely an equality on components. -/
noncomputable def projection : Transformation (Nerve.identity Global) (normalize covers cof source target) where
  component := projectImage covers cof source target
  natural := project_natural covers cof source target

noncomputable def separatedCategory (sortEq : DecidableEq J.Obj) : SortCategory.{m+1,m} where
  Obj := {roof : Roof // DecoratedSeparated covers cof source target roof}
  Hom a b := (Global).Hom a.val b.val
  id a := (Global).id a.val
  thenDo := (Global).thenDo
  id_then := (Global).id_then
  then_id := (Global).then_id
  assoc := (Global).assoc

set_option hygiene false in
local notation "Separated" => separatedCategory covers cof source target sortEq
set_option hygiene false in
local notation "Norm" => normalize (sortEq := sortEq) covers cof source target
set_option hygiene false in
local notation "Forget" => includeSeparated (sortEq := sortEq) covers cof source target
set_option hygiene false in
local notation "Reduce" => reduceToSeparated (sortEq := sortEq) covers cof source target

noncomputable def includeSeparated : Functor Separated Global where
  obj := Subtype.val
  map := id
  map_id _ := rfl
  map_comp _ _ := rfl

noncomputable def reduceToSeparated : Functor Global Separated where
  obj roof := ⟨(Norm).obj roof, image_separated covers cof source target roof⟩
  map := (Norm).map
  map_id := (Norm).map_id
  map_comp := (Norm).map_comp

theorem reduce_forget : (Reduce).comp (Forget) = Norm := rfl

noncomputable def projectSeparated : Transformation (Nerve.identity Separated) ((Forget).comp (Reduce)) where
  component roof := projectImage covers cof source target roof.val
  natural := project_natural covers cof source target

private theorem separated_restore_natural {a b : (Separated).Obj} (move : (Separated).Hom a b) :
    (Global).thenDo ((Norm).map move) (restoreImage covers cof source target b.val) =
      (Global).thenDo (restoreImage covers cof source target a.val) move := by
  apply WholeHom.ext covers
  · rfl
  · intro op row
    apply b.property
    let projected := moveImageRow covers cof source target move row
    exact (chosen_key covers cof source target b.val projected).trans
      ((moveKey_exact covers cof source target move (chooseRow covers cof source target a.val row)).trans
        (congrArg (moveKey covers cof source target move) (chosen_key covers cof source target a.val row))).symm

noncomputable def restoreSeparated : Transformation ((Forget).comp (Reduce)) (Nerve.identity Separated) where
  component roof := restoreImage covers cof source target roof.val
  natural := separated_restore_natural covers cof source target

theorem separated_project_restore (roof : (Separated).Obj) :
    (Separated).thenDo ((projectSeparated covers cof source target).component roof)
      ((restoreSeparated covers cof source target).component roof) = (Separated).id roof :=
  project_then_restore covers cof source target roof.val roof.property

theorem separated_restore_project (roof : (Separated).Obj) :
    (Separated).thenDo ((restoreSeparated covers cof source target).component roof)
      ((projectSeparated covers cof source target).component roof) = (Separated).id ((Reduce).obj ((Forget).obj roof)) :=
  restore_then_project covers cof source target roof.val

/-- Every strict refinement to a decorated-separated roof factors
    uniquely through the canonical row image of its source. -/
theorem reflects_separation {a : Roof} {b : (Separated).Obj} (arrow : (Global).Hom a b.val) :
    ∃ factor : (Global).Hom ((Norm).obj a) b.val,
      (Global).thenDo (projectImage covers cof source target a) factor = arrow ∧
      ∀ next : (Global).Hom ((Norm).obj a) b.val,
        (Global).thenDo (projectImage covers cof source target a) next = arrow → next = factor := by
  let projectA := projectImage covers cof source target a
  let projectB := projectImage covers cof source target b.val
  let restoreA := restoreImage covers cof source target a
  let restoreB := restoreImage covers cof source target b.val
  let carried := (Norm).map arrow
  let factor := (Global).thenDo carried restoreB
  have factors : (Global).thenDo projectA factor = arrow :=
    ((Global).assoc projectA carried restoreB).symm.trans
      ((congrArg (fun edge => (Global).thenDo edge restoreB)
        (project_natural covers cof source target arrow).symm).trans
        (((Global).assoc arrow projectB restoreB).trans
          ((congrArg ((Global).thenDo arrow) (project_then_restore covers cof source target b.val b.property)).trans
            ((Global).then_id arrow))))
  refine ⟨factor, factors, ?_⟩
  intro next same
  have cancels (edge : (Global).Hom ((Norm).obj a) b.val) :
      (Global).thenDo restoreA ((Global).thenDo projectA edge) = edge :=
    ((Global).assoc restoreA projectA edge).symm.trans
      ((congrArg (fun compare => (Global).thenDo compare edge) (restore_then_project covers cof source target a)).trans
        ((Global).id_then edge))
  exact (cancels next).symm.trans ((congrArg ((Global).thenDo restoreA) (same.trans factors.symm)).trans (cancels factor))

namespace Nerve

/-- The interval category has two objects and one nonidentity arrow. -/
inductive TimeArrow : Bool → Bool → Type where
  | stay (side : Bool) : TimeArrow side side
  | cross : TimeArrow false true

private def TimeArrow.comp : {a b c : Bool} → TimeArrow a b → TimeArrow b c → TimeArrow a c
  | _, _, _, .stay _, next => next
  | _, _, _, .cross, .stay true => .cross

private theorem timeUnique {a b : Bool} (first next : TimeArrow a b) : first = next := by
  cases first <;> cases next <;> rfl

private def interval : SortCategory.{0,0} where
  Obj := Bool
  Hom := TimeArrow
  id := TimeArrow.stay
  thenDo := TimeArrow.comp
  id_then _ := timeUnique _ _
  then_id _ := timeUnique _ _
  assoc _ _ _ := timeUnique _ _

private def product (D : SortCategory.{u,v}) : SortCategory.{u,v} where
  Obj := D.Obj × Bool
  Hom a b := D.Hom a.1 b.1 × TimeArrow a.2 b.2
  id a := (D.id a.1, TimeArrow.stay a.2)
  thenDo first next := (D.thenDo first.1 next.1, first.2.comp next.2)
  id_then arrow := Prod.ext (D.id_then arrow.1) (timeUnique _ _)
  then_id arrow := Prod.ext (D.then_id arrow.1) (timeUnique _ _)
  assoc first next last := Prod.ext (D.assoc first.1 next.1 last.1) (timeUnique _ _)

section Cylinder

variable {D : SortCategory.{u,v}} {E : SortCategory.{w,x}} {F G : Functor D E} (change : Transformation F G)

private abbrev atTime (side : Bool) (vertex : D.Obj) : E.Obj := if side then G.obj vertex else F.obj vertex

private def edgeAtTime {a b : D.Obj} (arrow : D.Hom a b) {left right : Bool} (time : TimeArrow left right) :
    E.Hom (atTime (F := F) (G := G) left a) (atTime (F := F) (G := G) right b) :=
  match time with
  | .stay false => F.map arrow
  | .stay true => G.map arrow
  | .cross => E.thenDo (F.map arrow) (change.component b)

private theorem edgeAtTime_comp {a b c : D.Obj} {i j k : Bool}
    (left : TimeArrow i j) (right : TimeArrow j k) (f : D.Hom a b) (g : D.Hom b c) :
    edgeAtTime change (D.thenDo f g) (left.comp right) =
      E.thenDo (edgeAtTime change f left) (edgeAtTime change g right) := by
  cases left with
  | stay =>
    cases i with
    | false =>
      cases right with
      | stay => exact F.map_comp f g
      | cross =>
        exact (congrArg (fun edge => E.thenDo edge (change.component c)) (F.map_comp f g)).trans
          (E.assoc _ _ _)
    | true =>
      cases right
      exact G.map_comp f g
  | cross =>
    cases right
    exact (congrArg (fun edge => E.thenDo edge (change.component c)) (F.map_comp f g)).trans
      ((E.assoc _ _ _).trans ((congrArg (E.thenDo (F.map f)) (change.natural g)).trans (E.assoc _ _ _).symm))

private def cylinder : Functor (product D) E where
  obj pair := atTime (F := F) (G := G) pair.2 pair.1
  map pair := edgeAtTime change pair.1 pair.2
  map_id := by
    rintro ⟨vertex, side⟩
    cases side
    · exact F.map_id vertex
    · exact G.map_id vertex
  map_comp first next := edgeAtTime_comp change first.2 next.2 first.1 next.1

private def phase (vertex : Fin 2) : Bool :=
  if vertex.val = 0 then false else true

private def phaseRead {a b : Fin 2} (before : a ≤ b) : TimeArrow (phase a) (phase b) := by
  by_cases zero : a.val = 0
  · by_cases nextZero : b.val = 0
    · simpa only [phase, zero, nextZero, ite_true] using (TimeArrow.stay false)
    · simpa only [phase, zero, nextZero, ite_true, ite_false] using TimeArrow.cross
  · have nextPositive : b.val ≠ 0 := fun named => zero (Nat.eq_zero_of_le_zero (named ▸ before))
    simpa only [phase, zero, nextPositive, ite_false] using (TimeArrow.stay true)

private def timedSimplex {d : Nat} (simplex : Simplex D d) (time : OrdinalMap d 1) :
    Simplex (product D) d where
  obj vertex := (simplex.obj vertex, phase (time.value vertex))
  map arrow := (simplex.map arrow, phaseRead (time.mono arrow.down))
  map_id vertex := Prod.ext (simplex.map_id vertex) (timeUnique _ _)
  map_comp first next := Prod.ext (simplex.map_comp first next) (timeUnique _ _)

/-- This is an actual simplicial homotopy in every degree, with an
    arbitrary monotone map into the interval as its time coordinate. -/
def homotopy {d : Nat} (simplex : Simplex D d) (time : OrdinalMap d 1) : Simplex E d :=
  (timedSimplex simplex time).comp (cylinder change)

def constantTime (d : Nat) (side : Bool) : OrdinalMap d 1 where
  value _ := if side then 1 else 0
  mono _ := Nat.le_refl _

theorem homotopy_zero {d : Nat} (simplex : Simplex D d) :
    homotopy change simplex (constantTime d false) = map F simplex := by
  refine Functor.ext (first := homotopy change simplex (constantTime d false)) (next := map F simplex) rfl ?_
  apply heq_of_eq
  funext a b arrow
  have read : phaseRead ((constantTime d false).mono arrow.down) = TimeArrow.stay false := timeUnique _ _
  exact congrArg (edgeAtTime change (simplex.map arrow)) read

theorem homotopy_one {d : Nat} (simplex : Simplex D d) :
    homotopy change simplex (constantTime d true) = map G simplex := by
  refine Functor.ext (first := homotopy change simplex (constantTime d true)) (next := map G simplex) rfl ?_
  apply heq_of_eq
  funext a b arrow
  have read : phaseRead ((constantTime d true).mono arrow.down) = TimeArrow.stay true := timeUnique _ _
  exact congrArg (edgeAtTime change (simplex.map arrow)) read

theorem homotopy_restrict {d e : Nat} (simplex : Simplex D d) (time : OrdinalMap d 1) (shape : OrdinalMap e d) :
    homotopy change (restrict simplex shape) (shape.comp time) = restrict (homotopy change simplex time) shape :=
  rfl

end Cylinder

structure SimplicialHomotopy {D : SortCategory.{u,v}} {E : SortCategory.{w,x}} (F G : Functor D E) where
  value : ∀ {d : Nat}, Simplex D d → OrdinalMap d 1 → Simplex E d
  atZero : ∀ {d : Nat} (simplex : Simplex D d), value simplex (constantTime d false) = map F simplex
  atOne : ∀ {d : Nat} (simplex : Simplex D d), value simplex (constantTime d true) = map G simplex
  natural : ∀ {d e : Nat} (simplex : Simplex D d) (time : OrdinalMap d 1) (shape : OrdinalMap e d),
    value (restrict simplex shape) (shape.comp time) = restrict (value simplex time) shape

def transformationHomotopy {D : SortCategory.{u,v}} {E : SortCategory.{w,x}} {F G : Functor D E}
    (change : Transformation F G) : SimplicialHomotopy F G :=
  ⟨homotopy change, homotopy_zero change, homotopy_one change, homotopy_restrict change⟩

section Fixed

variable {D : SortCategory.{u,v}} {E : SortCategory.{w,x}}

private theorem homotopy_identity {F : Functor D E} (change : Transformation F F)
    (fixed : ∀ i, change.component i = E.id (F.obj i))
    {d : Nat} (simplex : Simplex D d) (time : OrdinalMap d 1) :
    homotopy change simplex time = map F simplex := by
  let projection : Functor (product D) E := {
    obj vertex := F.obj vertex.1
    map arrow := F.map arrow.1
    map_id vertex := F.map_id vertex.1
    map_comp first next := F.map_comp first.1 next.1 }
  have same : cylinder change = projection := by
    apply Functor.ext_pointwise
    · rintro ⟨vertex, side⟩
      cases side <;> rfl
    · rintro ⟨i, fromTime⟩ ⟨j, toTime⟩ ⟨edge, step⟩
      cases step with
      | stay => cases fromTime <;> rfl
      | cross =>
        exact heq_of_eq ((congrArg (E.thenDo (F.map edge)) (fixed j)).trans (E.then_id (F.map edge)))
  exact congrArg (timedSimplex simplex time).comp same

private theorem homotopy_identity_retag {F G reference : Functor D E} (change : Transformation F G)
    (source : F = reference) (target : G = reference)
    (fixed : ∀ i, HEq (change.component i) (E.id (reference.obj i)))
    {d : Nat} (simplex : Simplex D d) (time : OrdinalMap d 1) :
    homotopy change simplex time = map reference simplex := by
  cases source
  cases target
  exact homotopy_identity change (fun i => eq_of_heq (fixed i)) simplex time

universe a b

/-- A transformation whose restriction is the identity gives a homotopy
    constant on every simplex of the prescribed subdiagram, at all times. -/
theorem transformationHomotopy_fixed {B : SortCategory.{a,b}}
    (before : Functor B D) {F G : Functor D E} (reference : Functor B E) (change : Transformation F G)
    (source : before.comp F = reference) (target : before.comp G = reference)
    (fixed : ∀ i, HEq (change.component (before.obj i)) (E.id (reference.obj i)))
    {d : Nat} (simplex : Simplex B d) (time : OrdinalMap d 1) :
    (transformationHomotopy change).value (map before simplex) time = map reference simplex := by
  let restricted : Transformation (before.comp F) (before.comp G) := {
    component i := change.component (before.obj i)
    natural arrow := change.natural (before.map arrow) }
  exact homotopy_identity_retag restricted source target fixed simplex time

/-- A postprojection that sends the given transformation to identities
    sees the entire moving chain as constant, at arbitrary mixed times. -/
theorem homotopy_projected {B : SortCategory.{a,b}} (view : Functor E B)
    {F G : Functor D E} (change : Transformation F G)
    (target : G.comp view = F.comp view)
    (fixed : ∀ i, HEq (view.map (change.component i)) (B.id ((F.comp view).obj i)))
    {d : Nat} (simplex : Simplex D d) (time : OrdinalMap d 1) :
    (homotopy change simplex time).comp view = simplex.comp (F.comp view) := by
  let projected : Transformation (F.comp view) (G.comp view) :=
    ⟨fun i => view.map (change.component i), fun f =>
      ((view.map_comp _ _).symm.trans ((congrArg view.map (change.natural f)).trans (view.map_comp _ _)))⟩
  have cylinder_read : (cylinder change).comp view = cylinder projected := by
    apply Functor.ext_pointwise
    · rintro ⟨i, side⟩
      cases side <;> rfl
    · rintro ⟨i, low⟩ ⟨j, high⟩ ⟨f, tick⟩
      cases tick with
      | stay => cases low <;> rfl
      | cross => exact heq_of_eq (view.map_comp _ _)
  exact (congrArg (timedSimplex simplex time).comp cylinder_read).trans
    (homotopy_identity_retag projected rfl target fixed simplex time)

end Fixed

end Nerve

/-- Taking the decorated row image and including it back is homotopic
    to the identity on the actual global strict roof nerve. -/
noncomputable def normalizationHomotopy :
    Nerve.SimplicialHomotopy (Nerve.identity Global) ((Reduce).comp (Forget)) :=
  Nerve.transformationHomotopy (projection covers cof source target)

noncomputable def separatedHomotopy :
    Nerve.SimplicialHomotopy (Nerve.identity Separated) ((Forget).comp (Reduce)) :=
  Nerve.transformationHomotopy (projectSeparated covers cof source target)

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves
