import CubicalSignatureRoofFillerIndependence
import CubicalSignatureAdaptiveBackwardNormalization
import CubicalSignatureAdaptiveReflectedEndpointRoofs

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.DerivedRoofComparison

open Signature LedgerIteration ConstructorCharts ScheduledTarget
open DeclarativeRaw.Named (Names)
open RoofLocalization (Model Strict Functor Transformation Inverse)
open RoofNerves
open RoofFillerIndependence (BareRoof)
open ReflectedEndpointRoofs (mixedPullback projectLeft projectRight mixedLift mixed_square mixed_lift_unique)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} {header : Table.Checked sorts table}
  {body : Body (J := J) table} {I : Type m} {parts : I → Prefix (C := C) header body}
  (covers : Cover header body parts) (cof : Cofibrations)

set_option hygiene false in
local notation "Models" => Model covers sortEq
set_option hygiene false in
local notation "Cat" => RoofLocalization.strictCategory covers sortEq
set_option hygiene false in
local infixl:70 " ≫ₘ " => (Cat).thenDo

variable (source target : Models)

set_option hygiene false in
local notation "Roofs" => BareRoof.category covers cof source target

/-- The actual strict zigzag `source ← apex → middle ← target`.
    The two backward legs admit relative face lifts. -/
structure ThreeArrow where
  apex : Models
  middle : Models
  left : (Cat).Hom apex source
  across : (Cat).Hom apex middle
  back : (Cat).Hom target middle
  leftCertified : Nonempty (LeftLeg cof left.carrier)
  backCertified : Nonempty (LeftLeg cof back.carrier)

variable {source target}

namespace ThreeArrow

structure Ladder (first next : ThreeArrow covers cof source target) where
  apex : (Cat).Hom first.apex next.apex
  middle : (Cat).Hom first.middle next.middle
  left : apex ≫ₘ next.left = first.left
  across : apex ≫ₘ next.across = first.across ≫ₘ middle
  back : first.back ≫ₘ middle = next.back

namespace Ladder

variable {first next last : ThreeArrow covers cof source target}

def identity (row : ThreeArrow covers cof source target) : Ladder covers cof row row :=
  ⟨(Cat).id row.apex, (Cat).id row.middle, rfl, rfl, rfl⟩

def compose (firstMove : Ladder covers cof first next) (nextMove : Ladder covers cof next last) :
    Ladder covers cof first last where
  apex := firstMove.apex ≫ₘ nextMove.apex
  middle := firstMove.middle ≫ₘ nextMove.middle
  left := (congrArg ((Cat).thenDo firstMove.apex) nextMove.left).trans firstMove.left
  across := (congrArg ((Cat).thenDo firstMove.apex) nextMove.across).trans
    (congrArg (fun arrow => arrow ≫ₘ nextMove.middle) firstMove.across)
  back := (congrArg (fun arrow => arrow ≫ₘ nextMove.middle) firstMove.back).trans nextMove.back

theorem ext {one two : Ladder covers cof first next}
    (apex : one.apex = two.apex) (middle : one.middle = two.middle) : one = two := by
  cases one
  cases two
  cases apex
  cases middle
  rfl

end Ladder

section Saturation

variable {first next : ThreeArrow covers cof source target}

open BackwardNormalization (Saturated certified_saturated saturated_factor)

set_option hygiene false in
local notation "Graph" => RoofLocalization.graph (sortEq := sortEq) covers cof
set_option hygiene false in
local notation "Local" => RoofLocalization.roofCategory covers sortEq cof
set_option hygiene false in
local infixl:70 " ≫ₗ " => (Local).thenDo

private theorem cancels_first {a b c : Models} {f : (Cat).Hom a b} {g : (Cat).Hom b c}
    (first : Saturated covers cof f) (combined : Saturated covers cof (f ≫ₘ g)) :
    Saturated covers cof g := by
  obtain ⟨invertFirst⟩ := first
  obtain ⟨invertBoth⟩ := combined
  let arrowF := (Graph).map f
  let arrowG := (Graph).map g
  let arrowBoth := (Graph).map (f ≫ₘ g)
  have composition : arrowBoth = arrowF ≫ₗ arrowG := (Graph).map_comp f g
  have right : arrowG ≫ₗ (invertBoth.inv ≫ₗ arrowF) = (Local).id ((Graph).obj b) := by
    apply Inverse.cancel_left invertFirst
    change arrowF ≫ₗ (arrowG ≫ₗ (invertBoth.inv ≫ₗ arrowF)) = arrowF ≫ₗ (Local).id ((Graph).obj b)
    rw [← (Local).assoc, ← composition, ← (Local).assoc, invertBoth.forward_inv, (Local).id_then, (Local).then_id]
  have left : (invertBoth.inv ≫ₗ arrowF) ≫ₗ arrowG = (Local).id ((Graph).obj c) := by
    rw [(Local).assoc, ← composition]
    exact invertBoth.inv_forward
  exact ⟨⟨invertBoth.inv ≫ₗ arrowF, right, left⟩⟩

/-- Every vertical strict map in a ladder is automatically inverted
    by localizing at the certified legs. The two proofs use the
    fixed endpoint identities and the literal row triangles. -/
theorem Ladder.saturated (move : Ladder covers cof first next) :
    Saturated covers cof move.apex ∧ Saturated covers cof move.middle := by
  obtain ⟨firstLeft⟩ := first.leftCertified
  obtain ⟨nextLeft⟩ := next.leftCertified
  obtain ⟨firstBack⟩ := first.backCertified
  obtain ⟨nextBack⟩ := next.backCertified
  exact ⟨saturated_factor covers cof move.left
    (certified_saturated covers cof next.left nextLeft) (certified_saturated covers cof first.left firstLeft),
    cancels_first covers cof (certified_saturated covers cof first.back firstBack)
      (move.back.symm ▸ certified_saturated covers cof next.back nextBack)⟩

end Saturation

variable (source target)

def category : SortCategory.{m+1,m} where
  Obj := ThreeArrow covers cof source target
  Hom := Ladder covers cof
  id := Ladder.identity covers cof
  thenDo := Ladder.compose covers cof
  id_then _ := rfl
  then_id _ := rfl
  assoc _ _ _ := rfl

/-- Only the middle model is reflected. Endpoints and apices may
    retain any number of distinct witnesses of the same row. -/
def separatedCategory : SortCategory.{m+1,m} where
  Obj := {zigzag : ThreeArrow covers cof source target // RowSeparated zigzag.middle.rows}
  Hom first next := Ladder covers cof first.val next.val
  id obj := Ladder.identity covers cof obj.val
  thenDo := Ladder.compose covers cof
  id_then _ := rfl
  then_id _ := rfl
  assoc _ _ _ := rfl

end ThreeArrow

set_option hygiene false in
local notation "Three" => ThreeArrow.category covers cof source target
set_option hygiene false in
local notation "Separated" => ThreeArrow.separatedCategory covers cof source target
set_option hygiene false in
local notation "Reflect" => FullModelRowReflection.reflect covers sortEq
set_option hygiene false in
local notation "Image(" model ")" => ((Reflect).obj model).val
set_option hygiene false in
local notation "Project(" model ")" => RoofLocalization.collapse covers model

variable (source target)

def insert : Functor (Roofs) (Three) where
  obj roof :=
    ⟨roof.apex, target, roof.left, roof.right, (Cat).id target, roof.certified,
      ⟨LeftLeg.identity target.carrier cof⟩⟩
  map move := ⟨move.value, (Cat).id target, move.left, move.right, rfl⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def includeSeparated : Functor (Separated) (Three) where
  obj := Subtype.val
  map := id
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem projection_natural {a b : Models} (arrow : (Cat).Hom a b) :
    arrow ≫ₘ Project(b) = Project(a) ≫ₘ (Reflect).map arrow :=
  FullModelRowReflection.unit (covers := covers) sortEq |>.natural arrow

noncomputable def separate : Functor (Three) (Separated) where
  obj z := ⟨⟨z.apex, Image(z.middle), z.left, z.across ≫ₘ Project(z.middle),
    z.back ≫ₘ Project(z.middle), z.leftCertified, z.backCertified.elim (fun lifting =>
      ⟨lifting.compose (RoofLocalization.collapse_certified covers cof z.middle)⟩)⟩,
    ((Reflect).obj z.middle).property⟩
  map {first next} move :=
    ⟨move.apex, (Reflect).map move.middle, move.left,
      (congrArg (fun arrow => arrow ≫ₘ Project(next.middle)) move.across).trans
        (congrArg ((Cat).thenDo first.across) (projection_natural covers move.middle)),
      (congrArg ((Cat).thenDo first.back) (projection_natural covers move.middle)).symm.trans
        (congrArg (fun arrow => arrow ≫ₘ Project(next.middle)) move.back)⟩
  map_id obj := ThreeArrow.Ladder.ext covers cof rfl ((Reflect).map_id obj.middle)
  map_comp first next := ThreeArrow.Ladder.ext covers cof rfl ((Reflect).map_comp first.middle next.middle)

noncomputable def separatedProjection :
    Transformation (Nerve.identity (Three))
      ((separate covers cof source target).comp (includeSeparated covers cof source target)) where
  component z := ⟨(Cat).id z.apex, Project(z.middle), rfl, rfl, rfl⟩
  natural move := ThreeArrow.Ladder.ext covers cof rfl (projection_natural covers move.middle)

noncomputable def separateHomotopy :
    Nerve.SimplicialHomotopy (Nerve.identity (Three))
      ((separate covers cof source target).comp (includeSeparated covers cof source target)) :=
  Nerve.transformationHomotopy (separatedProjection covers cof source target)

noncomputable def intoSeparated : Functor (Roofs) (Separated) :=
  (insert covers cof source target).comp (separate covers cof source target)

set_option hygiene false in
local notation "Into" => intoSeparated covers cof source target

section Pullback

variable (z : (Separated).Obj)

set_option hygiene false in
local notation "Apex" => mixedPullback covers z.val.across z.val.back
set_option hygiene false in
local notation "Left" => projectLeft covers z.val.across z.val.back
set_option hygiene false in
local notation "Right" => projectRight covers z.val.across z.val.back

/-- A full roof with its actual inputs, outputs and dependent laws
    supplied by the paired-row pullback. -/
noncomputable def pullRoof : (Roofs).Obj :=
  ⟨Apex, Left ≫ₘ z.val.left, Right, z.val.leftCertified.elim (fun first =>
    z.val.backCertified.elim (fun last => ⟨(LeftLeg.pullback last z.val.across.carrier).compose first⟩))⟩

private noncomputable def lowerMiddle :
    (Cat).Hom Image(target) z.val.middle :=
  (FullModelRowReflection.homBijection covers sortEq target ⟨z.val.middle,z.property⟩).toImage z.val.back

private theorem lower_middle_exact : Project(target) ≫ₘ lowerMiddle covers cof source target z = z.val.back :=
  (FullModelRowReflection.homBijection covers sortEq target ⟨z.val.middle,z.property⟩).left_right z.val.back

noncomputable def counitArrow : (Separated).Hom ((Into).obj (pullRoof covers cof source target z)) z :=
  ⟨Left, lowerMiddle covers cof source target z, rfl,
    (mixed_square covers z.val.across z.val.back z.property).trans
      (congrArg ((Cat).thenDo Right) (lower_middle_exact covers cof source target z).symm),
    lower_middle_exact covers cof source target z⟩

variable {roof : (Roofs).Obj}

private theorem square (move : (Separated).Hom ((Into).obj roof) z) :
    move.apex ≫ₘ z.val.across = roof.right ≫ₘ z.val.back :=
  move.across.trans (congrArg ((Cat).thenDo roof.right) move.back)

noncomputable def raise (move : (Separated).Hom ((Into).obj roof) z) :
    (Roofs).Hom roof (pullRoof covers cof source target z) :=
  ⟨mixedLift covers z.val.across z.val.back move.apex roof.right
      (square covers cof source target z move),
    move.left, rfl⟩

noncomputable def lower (move : (Roofs).Hom roof (pullRoof covers cof source target z)) :
    (Separated).Hom ((Into).obj roof) z :=
  (Separated).thenDo ((Into).map move) (counitArrow covers cof source target z)

theorem lower_raise (move : (Separated).Hom ((Into).obj roof) z) :
    lower covers cof source target z (raise covers cof source target z move) = move := by
  refine ThreeArrow.Ladder.ext covers cof ?_ ?_
  · rfl
  let bij := FullModelRowReflection.homBijection covers sortEq target ⟨z.val.middle,z.property⟩
  have first : (Reflect).map ((Cat).id target) = (Cat).id Image(target) := (Reflect).map_id target
  have second : lowerMiddle covers cof source target z = move.middle :=
    (congrArg bij.toImage move.back.symm).trans (bij.right_left move.middle)
  change (Reflect).map ((Cat).id target) ≫ₘ lowerMiddle covers cof source target z = move.middle
  rw [first]
  exact second

theorem raise_lower (move : (Roofs).Hom roof (pullRoof covers cof source target z)) :
    raise covers cof source target z (lower covers cof source target z move) = move := by
  apply BareRoof.Arrow.ext covers cof
  exact (mixed_lift_unique covers z.val.across z.val.back (move.value ≫ₘ Left) roof.right
    (square covers cof source target z (lower covers cof source target z move))
    move.value rfl move.right).symm

end Pullback

section Adjunction

set_option hygiene false in
local notation "PB(" row ")" => pullRoof covers cof source target row
set_option hygiene false in
local notation "Counit(" row ")" => counitArrow covers cof source target row
set_option hygiene false in
local notation "Lower(" arrow ")" => lower covers cof source target _ arrow

variable {first next : (Separated).Obj}

theorem lower_injective {roof : (Roofs).Obj} {one two : (Roofs).Hom roof PB(first)}
    (same : Lower(one) = Lower(two)) : one = two :=
  (raise_lower covers cof source target first one).symm.trans
    ((congrArg (raise covers cof source target first) same).trans (raise_lower covers cof source target first two))

noncomputable def pullArrow (move : (Separated).Hom first next) : (Roofs).Hom PB(first) PB(next) :=
  raise covers cof source target next ((Separated).thenDo Counit(first) move)

theorem lower_pullArrow (move : (Separated).Hom first next) :
    Lower(pullArrow covers cof source target move) = (Separated).thenDo Counit(first) move :=
  lower_raise covers cof source target next _

theorem lower_precompose {a b : (Roofs).Obj} (one : (Roofs).Hom a b) (two : (Roofs).Hom b PB(first)) :
    Lower((Roofs).thenDo one two) = (Separated).thenDo ((Into).map one) Lower(two) := by
  unfold lower
  rw [(Into).map_comp, (Separated).assoc]

theorem lower_postcompose {roof : (Roofs).Obj} (one : (Roofs).Hom roof PB(first)) (two : (Separated).Hom first next) :
    Lower((Roofs).thenDo one (pullArrow covers cof source target two)) = (Separated).thenDo Lower(one) two :=
  (lower_precompose covers cof source target one _).trans
    (congrArg ((Separated).thenDo ((Into).map one)) (lower_pullArrow covers cof source target two))

noncomputable def pull : Functor (Separated) (Roofs) where
  obj := pullRoof covers cof source target
  map := pullArrow covers cof source target
  map_id obj := by
    apply lower_injective covers cof source target
    refine (lower_pullArrow covers cof source target ((Separated).id obj)).trans ?_
    simp only [lower, (Into).map_id, (Separated).id_then, (Separated).then_id]
  map_comp first next := by
    apply lower_injective covers cof source target
    exact (lower_pullArrow covers cof source target ((Separated).thenDo first next)).trans
      ((congrArg (fun arrow => (Separated).thenDo arrow next) (lower_pullArrow covers cof source target first).symm).trans
        (lower_postcompose covers cof source target (pullArrow covers cof source target first) next).symm)

set_option hygiene false in
local notation "Pull" => pull covers cof source target

noncomputable def counit : Transformation ((Pull).comp (Into)) (Nerve.identity (Separated)) where
  component := counitArrow covers cof source target
  natural := lower_pullArrow covers cof source target

noncomputable def unitArrow (roof : (Roofs).Obj) : (Roofs).Hom roof PB((Into).obj roof) :=
  raise covers cof source target _ ((Separated).id ((Into).obj roof))

theorem lower_unitArrow (roof : (Roofs).Obj) :
    Lower(unitArrow covers cof source target roof) = (Separated).id ((Into).obj roof) :=
  lower_raise covers cof source target _ _

noncomputable def unit : Transformation (Nerve.identity (Roofs)) ((Into).comp (Pull)) where
  component := unitArrow covers cof source target
  natural {first next} move := by
    apply lower_injective covers cof source target
    exact (lower_precompose covers cof source target move (unitArrow covers cof source target next)).trans
      ((congrArg ((Separated).thenDo ((Into).map move)) (lower_unitArrow covers cof source target next)).trans
        ((congrArg (fun previous => (Separated).thenDo previous ((Into).map move))
          (lower_unitArrow covers cof source target first).symm).trans
        (lower_postcompose covers cof source target (unitArrow covers cof source target first) ((Into).map move)).symm))

theorem left_triangle (roof : (Roofs).Obj) :
    (Separated).thenDo ((Into).map ((unit covers cof source target).component roof))
      ((counit covers cof source target).component ((Into).obj roof)) =
      (Separated).id ((Into).obj roof) :=
  lower_unitArrow covers cof source target roof

theorem right_triangle (z : (Separated).Obj) :
    (Roofs).thenDo ((unit covers cof source target).component PB(z))
      ((Pull).map ((counit covers cof source target).component z)) = (Roofs).id PB(z) := by
  apply lower_injective covers cof source target
  change Lower((Roofs).thenDo (unitArrow covers cof source target PB(z))
      (pullArrow covers cof source target Counit(z))) = Lower((Roofs).id PB(z))
  rw [lower_postcompose]
  change (Separated).thenDo (Lower(unitArrow covers cof source target PB(z))) Counit(z) =
    (Separated).thenDo (((Into).map ((Roofs).id PB(z)))) Counit(z)
  rw [lower_unitArrow, (Into).map_id]

noncomputable def unitHomotopy :
    Nerve.SimplicialHomotopy (Nerve.identity (Roofs)) ((Into).comp (Pull)) :=
  Nerve.transformationHomotopy (unit covers cof source target)

noncomputable def counitHomotopy :
    Nerve.SimplicialHomotopy ((Pull).comp (Into)) (Nerve.identity (Separated)) :=
  Nerve.transformationHomotopy (counit covers cof source target)

noncomputable def collapse : Functor (Three) (Roofs) :=
  (separate covers cof source target).comp (Pull)

/-- This is the unit for the literal three-arrow insertion followed
    by the collapse, with no separation requirement on the endpoints. -/
noncomputable def insertCollapseHomotopy :
    Nerve.SimplicialHomotopy (Nerve.identity (Roofs))
      ((insert covers cof source target).comp (collapse covers cof source target)) :=
  unitHomotopy covers cof source target

/-- The opposite composite compares with the middle-row reflection.
    The reflection is itself homotopic to the full identity. -/
noncomputable def collapseInsertComparison :
    Transformation
      (((collapse covers cof source target).comp (insert covers cof source target)).comp
        ((separate covers cof source target).comp (includeSeparated covers cof source target)))
      ((separate covers cof source target).comp (includeSeparated covers cof source target)) where
  component z := ((counit covers cof source target).component ((separate covers cof source target).obj z))
  natural move := (counit covers cof source target).natural ((separate covers cof source target).map move)

noncomputable def collapseInsertHomotopy :
    Nerve.SimplicialHomotopy
      (((collapse covers cof source target).comp (insert covers cof source target)).comp
        ((separate covers cof source target).comp (includeSeparated covers cof source target)))
      ((separate covers cof source target).comp (includeSeparated covers cof source target)) :=
  Nerve.transformationHomotopy (collapseInsertComparison covers cof source target)

/-- Reflect the middle models in the opposite composite. Together
    with `collapseInsertHomotopy` and `separateHomotopy`, this is the
    homotopy zigzag between the opposite composite and the identity. -/
noncomputable def reflectCollapseInsertHomotopy :
    Nerve.SimplicialHomotopy ((collapse covers cof source target).comp (insert covers cof source target))
      (((collapse covers cof source target).comp (insert covers cof source target)).comp
        ((separate covers cof source target).comp (includeSeparated covers cof source target))) :=
  Nerve.transformationHomotopy {
    component z := (separatedProjection covers cof source target).component
      (((collapse covers cof source target).comp (insert covers cof source target)).obj z)
    natural move := (separatedProjection covers cof source target).natural
      (((collapse covers cof source target).comp (insert covers cof source target)).map move) }

end Adjunction

section Comma

variable (z : (Separated).Obj)

/-- An actual strict refinement from an inserted roof into the fixed
    zigzag, including the map into its middle model. -/
structure Factorization where
  roof : (Roofs).Obj
  leg : (Separated).Hom ((Into).obj roof) z

def factorizationCategory : SortCategory.{m+1,m} where
  Obj := Factorization covers cof source target z
  Hom first next := { move : (Roofs).Hom first.roof next.roof //
    (Separated).thenDo ((Into).map move) next.leg = first.leg }
  id obj := ⟨(Roofs).id obj.roof, by rw [(Into).map_id, (Separated).id_then]⟩
  thenDo first next := ⟨(Roofs).thenDo first.val next.val, by
    rw [(Into).map_comp, (Separated).assoc, next.property, first.property]⟩
  id_then _ := rfl
  then_id _ := rfl
  assoc _ _ _ := rfl

set_option hygiene false in
local notation "Factors" => factorizationCategory covers cof source target z

noncomputable def terminalFactorization : (Factors).Obj :=
  ⟨pullRoof covers cof source target z, counitArrow covers cof source target z⟩

set_option hygiene false in
local notation "Terminal" => terminalFactorization covers cof source target z

noncomputable def terminalMap (factor : (Factors).Obj) : (Factors).Hom factor (Terminal) :=
  ⟨raise covers cof source target z factor.leg, lower_raise covers cof source target z factor.leg⟩

theorem terminal_unique {factor : (Factors).Obj} (move : (Factors).Hom factor (Terminal)) :
    move = terminalMap covers cof source target z factor := by
  apply Subtype.ext
  apply lower_injective covers cof source target
  exact move.property.trans (lower_raise covers cof source target z factor.leg).symm

noncomputable def terminalFunctor : Functor (Factors) (Factors) where
  obj _ := Terminal
  map _ := (Factors).id (Terminal)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The entire strict comma nerve is contracted by its terminal
    full pullback. The homotopy commutes with every simplex map. -/
noncomputable def contractFactorizations :
    Nerve.SimplicialHomotopy (Nerve.identity (Factors)) (terminalFunctor covers cof source target z) :=
  Nerve.transformationHomotopy {
    component := terminalMap covers cof source target z
    natural _ := (terminal_unique covers cof source target z _).trans
      (terminal_unique covers cof source target z _).symm }

end Comma

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.DerivedRoofComparison
