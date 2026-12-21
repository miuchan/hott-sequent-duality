import CubicalSignatureAdaptiveReflectedEndpointRoofs
import CubicalSignatureAdaptiveRoofPathComparison

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CertifiedRoofSourceChange

open Signature LedgerIteration ConstructorCharts ScheduledTarget
open DeclarativeRaw.Named (Names)
open RoofLocalization (Model Strict Functor Transformation)
open ReflectedEndpointRoofs (mixedPullback mixedLift projectLeft projectRight mixed_square mixed_lift_unique)
open RoofNerves

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} {header : Table.Checked sorts table}
  {body : Body (J := J) table} {I : Type m} {parts : I → Prefix (C := C) header body}
  (covers : Cover header body parts) (cof : Cofibrations)

set_option hygiene false in
local notation "Models" => Model covers sortEq

set_option hygiene false in
local notation "ModelCat" => RoofLocalization.strictCategory covers sortEq

set_option hygiene false in
local infixl:70 " ≫ₘ " => (ModelCat).thenDo

variable {source lifted target : Models}
  (coverMap : (ModelCat).Hom lifted source) (certifies : LeftLeg cof coverMap.carrier)

set_option hygiene false in
local notation "Small" => wholeCategory covers cof lifted.rows target.rows sortEq

set_option hygiene false in
local notation "Big" => wholeCategory covers cof source.rows target.rows sortEq

private def apex {first last : Models} (roof : WholeRoof (sortEq := sortEq) covers cof first.rows last.rows) : Models :=
  ⟨roof.1.carrier,roof.2.rows,roof.2.full⟩

private def left {first last : Models} (roof : WholeRoof (sortEq := sortEq) covers cof first.rows last.rows) :
    (ModelCat).Hom (apex covers cof roof) first :=
  ⟨roof.1.left,roof.2.left⟩

private def right {first last : Models} (roof : WholeRoof (sortEq := sortEq) covers cof first.rows last.rows) :
    (ModelCat).Hom (apex covers cof roof) last :=
  ⟨roof.1.right,roof.2.right⟩

/-- Compose the actual left leg with the fixed certified cover,
    retaining the full apex and all actual witnesses of the right leg. -/
def pushRoof (roof : (Small).Obj) : (Big).Obj :=
  let over := left covers cof roof ≫ₘ coverMap
  ⟨⟨roof.1.carrier,over.carrier,roof.1.right,roof.1.lifting.compose certifies⟩,
    ⟨roof.2.rows,roof.2.full,over.rows,roof.2.right⟩⟩

def pushArrow {first next : (Small).Obj} (move : (Small).Hom first next) :
    (Big).Hom (pushRoof covers cof coverMap certifies first) (pushRoof covers cof coverMap certifies next) where
  value := move.value
  carries := move.carries
  left := congrArg (fun arrow => composeMap arrow coverMap.carrier) move.left
  right := move.right
  leftRows op row := congrArg (coverMap.rows.row (op := op)) (move.leftRows op row)
  rightRows := move.rightRows

noncomputable def push : Functor (Small) (Big) where
  obj := pushRoof covers cof coverMap certifies
  map := pushArrow covers cof coverMap certifies
  map_id _ := rfl
  map_comp _ _ := rfl

noncomputable def pullRoof (roof : (Big).Obj) : (Small).Obj :=
  let common := mixedPullback covers coverMap (left covers cof roof)
  let keep := projectLeft covers coverMap (left covers cof roof)
  let old := projectRight covers coverMap (left covers cof roof) ≫ₘ right covers cof roof
  ⟨⟨common.carrier,keep.carrier,old.carrier,
      ReflectedEndpointRoofs.mixed_left_certified covers cof coverMap (left covers cof roof) roof.1.lifting⟩,
    ⟨common.rows,common.full,keep.rows,old.rows⟩⟩

/-- The reversed orientation of the presheaf pullback also retains
    the fillers of the other leg. -/
def pullback_right_certified {A B D : Diagram.{m,m,m} J}
    {first : DiagramMap A D} {next : DiagramMap B D} (lift : LeftLeg cof first) :
    LeftLeg cof (DiagramPullback.right first next) := by
  intro sort d extent allowed target boundary over
  let sideData := CubeLifting.mapPartial ((DiagramPullback.left first next).component sort) boundary
  have fitted : CubeLifting.OnCube (first.component sort) ((next.component sort).apply target) sideData := by
    intro e sub visible
    exact ((boundary.value sub visible).property.symm.trans
      (congrArg (next.component sort).apply (over sub visible))).trans ((next.component sort).natural target sub).symm
  let chosen := lift sort extent allowed ((next.component sort).apply target) sideData fitted
  exact ⟨⟨(chosen.value,target),chosen.over.symm⟩,rfl,
    fun sub visible => Subtype.ext (Prod.ext (chosen.agrees sub visible) (over sub visible).symm)⟩

variable (separated : RowSeparated source.rows)

set_option hygiene false in
local notation "Push" => push covers cof (target := target) coverMap certifies

set_option hygiene false in
local notation "Pull(" roof ")" => pullRoof covers cof coverMap roof

/-- The projection of the full pullback onto its original roof
    comes with both literal row triangles. -/
noncomputable def counitArrow (roof : (Big).Obj) : (Big).Hom ((Push).obj (Pull(roof))) roof where
  value := (projectRight covers coverMap (left covers cof roof)).carrier
  carries := (projectRight covers coverMap (left covers cof roof)).rows
  left := congrArg Strict.carrier (mixed_square covers coverMap (left covers cof roof) separated).symm
  right := rfl
  leftRows op row := congrArg (fun arrow => arrow.rows.row (op := op) row)
    (mixed_square covers coverMap (left covers cof roof) separated).symm
  rightRows _ _ := rfl

def counit_certified (roof : (Big).Obj) :
    LeftLeg cof (counitArrow covers cof coverMap certifies separated roof).value :=
  pullback_right_certified cof certifies

section HomBijection

variable {smallRoof : (Small).Obj} {bigRoof : (Big).Obj}

private theorem strict_left_square (move : (Big).Hom ((Push).obj smallRoof) bigRoof) :
    left covers cof smallRoof ≫ₘ coverMap = (⟨move.value,move.carries⟩ :
      (ModelCat).Hom (apex covers cof smallRoof) (apex covers cof bigRoof)) ≫ₘ left covers cof bigRoof :=
  Strict.ext covers move.left.symm (fun op row => (move.leftRows op row).symm)

/-- A factorization into an original roof is read as the unique
    strict arrow to the full pullback roof on the chosen source. -/
noncomputable def raise (move : (Big).Hom ((Push).obj smallRoof) bigRoof) :
    (Small).Hom smallRoof (Pull(bigRoof)) := by
  let paired := mixedLift covers coverMap (left covers cof bigRoof)
    (left covers cof smallRoof) (⟨move.value,move.carries⟩ : (ModelCat).Hom (apex covers cof smallRoof) (apex covers cof bigRoof))
    (strict_left_square covers cof coverMap certifies move)
  exact ⟨paired.carrier,paired.rows,rfl,move.right,fun _ _ => rfl,move.rightRows⟩

noncomputable def lower (move : (Small).Hom smallRoof (Pull(bigRoof))) :
    (Big).Hom ((Push).obj smallRoof) bigRoof :=
  (Big).thenDo ((Push).map move) (counitArrow covers cof coverMap certifies separated bigRoof)

include separated in
theorem lower_raise (move : (Big).Hom ((Push).obj smallRoof) bigRoof) :
    lower covers cof coverMap certifies separated (raise covers cof coverMap certifies move) = move := by
  apply WholeHom.ext covers rfl
  intro op row
  rfl

include separated in
theorem raise_lower (move : (Small).Hom smallRoof (Pull(bigRoof))) :
    raise covers cof coverMap certifies (lower covers cof coverMap certifies separated move) = move := by
  let original : (ModelCat).Hom (apex covers cof smallRoof) (mixedPullback covers coverMap (left covers cof bigRoof)) :=
    ⟨move.value,move.carries⟩
  let old := lower covers cof coverMap certifies separated move
  have same := mixed_lift_unique covers coverMap (left covers cof bigRoof)
    (left covers cof smallRoof) (⟨old.value,old.carries⟩ :
      (ModelCat).Hom (apex covers cof smallRoof) (apex covers cof bigRoof))
    (strict_left_square covers cof coverMap certifies old) original
    (Strict.ext covers move.left move.leftRows) rfl
  apply WholeHom.ext covers (congrArg Strict.carrier same.symm)
  intro op row
  exact congrArg (fun arrow => arrow.rows.row (op := op) row) same.symm

include separated in
theorem lower_injective {one two : (Small).Hom smallRoof (Pull(bigRoof))}
    (same : lower covers cof coverMap certifies separated one = lower covers cof coverMap certifies separated two) :
    one = two :=
  (raise_lower covers cof coverMap certifies separated one).symm.trans
    ((congrArg (raise covers cof coverMap certifies) same).trans (raise_lower covers cof coverMap certifies separated two))

/-- Each actual factorization into the fixed original roof admits
    a unique comparison to its full pullback factorization. -/
theorem factorization_terminal (move : (Big).Hom ((Push).obj smallRoof) bigRoof) :
    ∃ chosen : (Small).Hom smallRoof (Pull(bigRoof)),
      lower covers cof coverMap certifies separated chosen = move ∧
      ∀ next : (Small).Hom smallRoof (Pull(bigRoof)),
        lower covers cof coverMap certifies separated next = move → next = chosen :=
  ⟨raise covers cof coverMap certifies move,lower_raise covers cof coverMap certifies separated move,
    fun _ same => lower_injective covers cof coverMap certifies separated
      (same.trans (lower_raise covers cof coverMap certifies separated move).symm)⟩

end HomBijection

section Adjunction

noncomputable def pullArrow {first next : (Big).Obj} (move : (Big).Hom first next) :
    (Small).Hom (Pull(first)) (Pull(next)) :=
  raise covers cof coverMap certifies ((Big).thenDo (counitArrow covers cof coverMap certifies separated first) move)

theorem lower_pullArrow {first next : (Big).Obj} (move : (Big).Hom first next) :
    lower covers cof coverMap certifies separated (pullArrow covers cof coverMap certifies separated move) =
      (Big).thenDo (counitArrow covers cof coverMap certifies separated first) move :=
  lower_raise covers cof coverMap certifies separated _

theorem lower_precompose {one two : (Small).Obj} {last : (Big).Obj}
    (first : (Small).Hom one two) (next : (Small).Hom two (Pull(last))) :
    lower covers cof coverMap certifies separated ((Small).thenDo first next) =
      (Big).thenDo ((Push).map first) (lower covers cof coverMap certifies separated next) :=
  rfl

theorem lower_postcompose {one : (Small).Obj} {two last : (Big).Obj}
    (first : (Small).Hom one (Pull(two))) (next : (Big).Hom two last) :
    lower covers cof coverMap certifies separated ((Small).thenDo first (pullArrow covers cof coverMap certifies separated next)) =
      (Big).thenDo (lower covers cof coverMap certifies separated first) next :=
  congrArg ((Big).thenDo ((Push).map first)) (lower_pullArrow covers cof coverMap certifies separated next)

/-- Actual pullback on roofs is the natural inverse to certified
    source change on their nerves. The functor uses no certificates
    for the refinement arrows themselves. -/
noncomputable def pull : Functor (Big) (Small) where
  obj := pullRoof covers cof coverMap
  map := pullArrow covers cof coverMap certifies separated
  map_id roof := by
    apply lower_injective covers cof coverMap certifies separated
    exact lower_pullArrow covers cof coverMap certifies separated ((Big).id roof)
  map_comp first next := by
    apply lower_injective covers cof coverMap certifies separated
    exact (lower_pullArrow covers cof coverMap certifies separated ((Big).thenDo first next)).trans
      ((congrArg (fun arrow => (Big).thenDo arrow next)
        (lower_pullArrow covers cof coverMap certifies separated first).symm).trans
        (lower_postcompose covers cof coverMap certifies separated
          (pullArrow covers cof coverMap certifies separated first) next).symm)

set_option hygiene false in
local notation "Pullback" => pull covers cof coverMap certifies separated

/-- The strict comparison from pushforward of the pullback to the
    original roof. Its carriers have the given face fillers. -/
noncomputable def counit :
    Transformation ((Pullback).comp (Push)) (Nerve.identity (Big)) where
  component := counitArrow covers cof coverMap certifies separated
  natural arrow := lower_pullArrow covers cof coverMap certifies separated arrow

noncomputable def unitArrow (roof : (Small).Obj) :
    (Small).Hom roof (Pull((Push).obj roof)) :=
  raise covers cof coverMap certifies ((Big).id ((Push).obj roof))

theorem lower_unit (roof : (Small).Obj) :
    lower covers cof coverMap certifies separated (unitArrow covers cof coverMap certifies roof) =
      (Big).id ((Push).obj roof) :=
  lower_raise covers cof coverMap certifies separated _

noncomputable def unit :
    Transformation (Nerve.identity (Small)) ((Push).comp (Pullback)) where
  component := unitArrow covers cof coverMap certifies
  natural {first next} arrow := by
    apply lower_injective covers cof coverMap certifies separated
    exact (lower_precompose covers cof coverMap certifies separated arrow
      (unitArrow covers cof coverMap certifies next)).trans
      ((congrArg ((Big).thenDo ((Push).map arrow)) (lower_unit covers cof coverMap certifies separated next)).trans
        ((congrArg (fun prior => (Big).thenDo prior ((Push).map arrow))
          (lower_unit covers cof coverMap certifies separated first).symm).trans
          (lower_postcompose covers cof coverMap certifies separated
            (unitArrow covers cof coverMap certifies first) ((Push).map arrow)).symm))

theorem left_triangle (roof : (Small).Obj) :
    (Big).thenDo ((Push).map ((unit covers cof coverMap certifies separated).component roof))
      ((counit covers cof coverMap certifies separated).component ((Push).obj roof)) =
    (Big).id ((Push).obj roof) :=
  lower_unit covers cof coverMap certifies separated roof

theorem right_triangle (roof : (Big).Obj) :
    (Small).thenDo ((unit covers cof coverMap certifies separated).component ((Pullback).obj roof))
      ((Pullback).map ((counit covers cof coverMap certifies separated).component roof)) =
    (Small).id ((Pullback).obj roof) := by
  apply lower_injective covers cof coverMap certifies separated
  exact (lower_postcompose covers cof coverMap certifies separated
    (unitArrow covers cof coverMap certifies ((Pullback).obj roof))
    (counitArrow covers cof coverMap certifies separated roof)).trans
    (congrArg (fun move => (Big).thenDo move (counitArrow covers cof coverMap certifies separated roof))
      (lower_unit covers cof coverMap certifies separated ((Pullback).obj roof)))

/-- Both strict roof nerves compare in all simplicial dimensions,
    by the unit and counit of the actual full-model pullback. -/
noncomputable def unitHomotopy :
    Nerve.SimplicialHomotopy (Nerve.identity (Small)) ((Push).comp (Pullback)) :=
  Nerve.transformationHomotopy (unit covers cof coverMap certifies separated)

noncomputable def counitHomotopy :
    Nerve.SimplicialHomotopy ((Pullback).comp (Push)) (Nerve.identity (Big)) :=
  Nerve.transformationHomotopy (counit covers cof coverMap certifies separated)

end Adjunction

section Composition

def reversedCover : WholeRoof (sortEq := sortEq) covers cof source.rows lifted.rows :=
  reversedGraphRoof covers coverMap.rows lifted.full certifies

noncomputable def composeWithReversedCover : Functor (Small) (Big) :=
  composeFixedLeft covers cof source.rows lifted.rows target.rows lifted.full.1.functional
    (reversedCover covers cof coverMap certifies)

set_option hygiene false in
local notation "Compose" => composeWithReversedCover covers cof (target := target) coverMap certifies

/-- Insert the actual diagonal pair to compare strict source change
    with roof composition by the reversed graph of the cover. -/
noncomputable def insertDiagonal (roof : (Small).Obj) :
    (Big).Hom ((Push).obj roof) ((Compose).obj roof) where
  value := DiagramPullback.lift (CoverModels.identity lifted.carrier) roof.1.left
    roof.1.left (CoverModels.identity roof.1.carrier) rfl
  carries := DemandInterpretation.Pullback.liftRows (Strict.identity covers lifted).rows roof.2.left
    lifted.full.1.functional roof.2.left (Strict.identity covers (apex covers cof roof)).rows rfl
  left := rfl
  right := rfl
  leftRows _ _ := rfl
  rightRows _ _ := rfl

/-- These diagonal insertions are natural on the actual roof nerve.
    The fixed-source-cover comparison therefore computes the same
    change as precomposition by the inverse certified graph. -/
noncomputable def compositionComparison : Transformation (Push) (Compose) where
  component := insertDiagonal covers cof coverMap certifies
  natural {first next} move := by
    apply WholeHom.ext covers
    · apply DiagramMap.ext_components
      intro sort d point
      apply Subtype.ext
      exact Prod.ext
        (congrArg (fun arrow : DiagramMap first.1.carrier lifted.carrier => (arrow.component sort).apply point)
          move.left) rfl
    · intro op row
      have onFirst := move.leftRows op row
      have rowEq : ∀
          (one two : DemandInterpretation.Pullback.Row (f := CoverModels.identity lifted.carrier) (g := next.1.left)
            (x := lifted.rows) (y := next.2.rows) op), one.left = two.left → one.right = two.right → one = two := by
        intro one two lower upper
        cases one
        cases two
        cases lower
        cases upper
        rfl
      exact rowEq _ _ onFirst rfl

noncomputable def compositionHomotopy : Nerve.SimplicialHomotopy (Push) (Compose) :=
  Nerve.transformationHomotopy (compositionComparison covers cof coverMap certifies)

end Composition

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CertifiedRoofSourceChange
