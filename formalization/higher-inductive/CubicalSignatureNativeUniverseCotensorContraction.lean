import CubicalSignatureNativeUniverseCotensors
import CubicalSignatureNativeUniverseEnrichedRoofs
import CubicalRussellUaOperationRectangle

namespace NatCubical.Glue.Sections.SignatureNativeUniverseCotensorContraction

open BoundSides (CubeSub Dimension)
open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Model Arrow category)
open SignatureNativeUniverseEnrichedRoofs (Cube)
open SignatureAlgebraMapCubes (Parameters forget)
open CCHMGeometry (Formula)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators
  (ContractedFibres)

universe u

noncomputable section

/-- The all-zero vertex of the exterior clock. -/
def origin (rank : Nat) : CubeSub rank 0 := fun _ => .bottom

private def emptyClock (rank : Nat) : CubeSub 0 rank := fun index => index.elim0

/-- The newest coordinate is the contraction parameter, meeting every old clock coordinate. -/
def clock (rank : Nat) : CubeSub rank (rank+1) :=
  fun index => .meet (.literal index.succ true) (.literal 0 true)

/-- Vary the newest axis with every original clock coordinate fixed at zero. -/
def originLine (rank : Nat) : CubeSub (rank+1) 1 := Fin.cases (.literal 0 true) (fun _ => .bottom)

theorem clock_lower (rank : Nat) :
    CubeEquivalent ((clock rank).thenDo (CubeSub.close false)) ((origin rank).thenDo (emptyClock rank)) := by
  intro index valuation
  change (Dimension.meet (.literal index true) .bottom).erase.eval valuation = Dimension.bottom.erase.eval valuation
  simp [Dimension.erase, Formula.eval]

theorem clock_upper (rank : Nat) : CubeEquivalent ((clock rank).thenDo (CubeSub.close true)) CubeSub.identity := by
  intro index valuation
  change (Dimension.meet (.literal index true) .top).erase.eval valuation = (Dimension.literal index true).erase.eval valuation
  simp [Dimension.erase, Formula.eval]

theorem clock_fixed (rank : Nat) : CubeEquivalent ((clock rank).thenDo (originLine rank))
    ((origin rank).thenDo (emptyClock 1)) := by
  intro index valuation
  change (Dimension.meet .bottom (.literal 0 true)).erase.eval valuation = Dimension.bottom.erase.eval valuation
  rfl

variable {B : Context.{u}} {A C D : Model B} {rank : Nat}

def zeroMap (cube : Cube A C rank) : Arrow A C := (cube.restrict (origin rank)).atZero

theorem zeroMap_constant (arrow : Arrow A C) : zeroMap (Cube.constant (rank := rank) arrow) = arrow :=
  Cube.atZero_constant arrow

theorem zeroMap_precompose (arrow : Arrow A C) (cube : Cube C D rank) :
    zeroMap ((Cube.constant arrow).thenMap cube) = arrow.thenFamily (zeroMap cube) := by
  change (((Cube.constant arrow).thenMap cube).restrict (origin rank)).atZero = _
  rw [Cube.thenMap_restrict, Cube.constant_restrict, Cube.atZero_thenMap, Cube.atZero_constant]
  rfl

/-- The original actual map, evaluated while every exterior name runs from zero. -/
def clockPath (cube : Cube A C rank) : Cube A C (rank+1) := cube.restrict (clock rank)

theorem clockPath_lower (cube : Cube A C rank) :
    (clockPath cube).restrict (CubeSub.close false) = Cube.constant (zeroMap cube) := by
  refine (cube.restrict_compose (clock rank) (CubeSub.close false)).trans ?_
  refine (cube.restrict_congruent (clock_lower rank)).trans ?_
  refine (cube.restrict_compose (origin rank) (emptyClock rank)).symm.trans ?_
  rw [← Cube.constant_atZero (cube.restrict (origin rank)), Cube.constant_restrict]
  rfl

theorem clockPath_upper (cube : Cube A C rank) : (clockPath cube).restrict (CubeSub.close true) = cube :=
  (cube.restrict_compose (clock rank) (CubeSub.close true)).trans
    ((cube.restrict_congruent (clock_upper rank)).trans cube.restrict_id)

theorem clockPath_fixed (cube : Cube A C rank) : (clockPath cube).restrict (originLine rank) = Cube.constant (zeroMap cube) := by
  refine (cube.restrict_compose (clock rank) (originLine rank)).trans ?_
  refine (cube.restrict_congruent (clock_fixed rank)).trans ?_
  refine (cube.restrict_compose (origin rank) (emptyClock 1)).symm.trans ?_
  rw [← Cube.constant_atZero (cube.restrict (origin rank)), Cube.constant_restrict]
  rfl

theorem clockPath_thenMap (before : Cube A C rank) (after : Cube C D rank) :
    clockPath (before.thenMap after) = (clockPath before).thenMap (clockPath after) :=
  before.thenMap_restrict after (clock rank)

theorem clockPath_precompose (arrow : Arrow A C) (cube : Cube C D rank) :
    clockPath ((Cube.constant arrow).thenMap cube) = (Cube.constant arrow).thenMap (clockPath cube) := by
  rw [clockPath_thenMap]
  rfl

theorem clockPath_postcompose (cube : Cube A C rank) (arrow : Arrow C D) :
    clockPath (cube.thenMap (Cube.constant arrow)) = (clockPath cube).thenMap (Cube.constant arrow) := by
  rw [clockPath_thenMap]
  rfl

theorem clockPath_at {degree : Nat} (cube : Cube A C rank) (member : A.family.total.At degree)
    (probe : (representable (rank+1)).At degree) :
    (clockPath cube).value.apply (member, probe) = cube.value.apply (member, (cubeMap (clock rank)).apply probe) := rfl

section Currying

variable (source : Presheaf.{u+1})

/-- Reassemble the two generalized clock names without changing the source member. -/
def shuffle (rank : Nat) : Map (Parameters (Parameters source 1) rank) (Parameters source (rank+1)) where
  apply point := (point.1.1, (Russell.intervalRectangleInv rank).apply (point.2, point.1.2))
  natural point sub := Prod.ext rfl ((Russell.intervalRectangleInv rank).natural (point.2, point.1.2) sub)

private theorem shuffled_end (rank : Nat) (side : Bool) {d : Nat} (clock : (representable rank).At d) :
    (Russell.intervalRectangleInv rank).apply (clock, RelativeMapHomotopy.endPosition side) =
      (cubeMap (CubeSub.close side : CubeSub (rank+1) rank)).apply clock := by
  have reads := congrArg (fun name => name.apply clock) (Russell.intervalRectangle_end rank side)
  exact (congrArg (Russell.intervalRectangleInv rank).apply reads.symm).trans (Russell.intervalRectangle_left _)

private theorem shuffled_origin (rank : Nat) {d : Nat} (varying : (representable 1).At d)
    (point : (representable 0).At d) :
    (Russell.intervalRectangleInv rank).apply ((cubeMap (origin rank)).apply point, varying) =
      (cubeMap (originLine rank)).apply varying := by
  induction point using Quot.ind with
  | mk point =>
    induction varying using Quot.ind with
    | mk varying =>
      apply congrArg (Quot.mk _)
      funext coordinate
      exact Fin.cases rfl (fun _ => rfl) coordinate

private def selectEnd (side : Bool) : Map source (Parameters source 1) where
  apply point := (point, RelativeMapHomotopy.endPosition side)
  natural _ _ := by cases side <;> rfl

private theorem selectEnd_shuffled (rank : Nat) (side : Bool) {d : Nat}
    (point : (Parameters source rank).At d) :
    (shuffle source rank).apply ((selectEnd source side).apply point.1, point.2) =
      (SignatureAlgebraMapCubes.time source (CubeSub.close side : CubeSub (rank+1) rank)).apply point :=
  Prod.ext rfl (shuffled_end rank side point.2)

end Currying

section Line

private def liveTime (degree : Nat) : (representable 1).At (degree+1) := Quot.mk _ (fun _ => .literal 0 true)

private theorem time_end {d : Nat} (side : Bool) (name : (representable 0).At d) :
    (cubeMap (CubeSub.close side : CubeSub 1 0)).apply name = RelativeMapHomotopy.endPosition side := by
  induction name using Quot.ind with
  | mk sub =>
    apply congrArg (Quot.mk _)
    funext coordinate
    exact Fin.cases (by cases side <;> rfl) (fun impossible => impossible.elim0) coordinate

private theorem liveTime_end (d : Nat) (side : Bool) :
    (representable 1).restrict (liveTime d) (CubeSub.close side) = RelativeMapHomotopy.endPosition side := by
  apply congrArg (Quot.mk _)
  funext coordinate
  exact Fin.cases (by cases side <;> rfl) (fun impossible => impossible.elim0) coordinate

/-- A named one-cube of maps is a relative line on every source cube. -/
def relativeLine (cube : Cube A C 1) : RelativeMapHomotopy A.family.projection C.family.projection where
  line {d} point := cube.value.apply (A.family.total.restrict point CubeSub.weaken, liveTime d)
  lineAt point := (cube.over _).trans (A.family.projection.natural point CubeSub.weaken).symm
  natural point sub := (cube.value.natural _ sub.lift).trans
    (congrArg cube.value.apply (Prod.ext (restrict_weaken_lift A.family.total point sub) rfl))

theorem relativeLine_end (cube : Cube A C 1) (side : Bool) :
    (relativeLine cube).atEnd side = (cube.restrict (CubeSub.close side)).atZero := by
  apply FamilyMap.equal_of_value_eq
  intro d point
  refine (cube.value.natural (A.family.total.restrict point CubeSub.weaken, liveTime d) (CubeSub.close side)).trans ?_
  let name := (SignatureInferredResultRealization.pointParameter A.family.total).apply point
  exact congrArg cube.value.apply (Prod.ext (restrict_weaken_close A.family.total point side)
    ((liveTime_end d side).trans (time_end side name).symm))

end Line

section Construction

open SignatureNativeUniverseCotensors (cotensor readFamily nameFamily read_name name_read read_precompose name_precompose)

variable (U : Model B) (rank : Nat)

set_option hygiene false in
local notation "Cotensor" => (cotensor U rank)
set_option hygiene false in
local notation "Name" => (nameFamily U rank)
set_option hygiene false in
local notation "Read" => (readFamily U rank)

private def regroup (cube : Cube A U (rank+1)) :
    SignatureNativeUniverseCotensors.Cube ((forget A.family.total 1).thenMap A.family.projection) U rank where
  value := (shuffle A.family.total rank).thenMap cube.value
  over point := cube.over ((shuffle A.family.total rank).apply point)

def curryCube (cube : Cube A U (rank+1)) : Cube A Cotensor 1 := Name (regroup U rank cube)

private def faceFrom (A : Model B) (side : Bool) :
    FamilyMap A.family.projection ((forget A.family.total 1).thenMap A.family.projection) (Map.identityMap B) :=
  ⟨selectEnd A.family.total side, fun _ => rfl⟩

private theorem atZero_face (cube : Cube A Cotensor 1) (side : Bool) :
    (cube.restrict (CubeSub.close side)).atZero = (faceFrom A side).thenFamily cube := by
  apply FamilyMap.equal_of_value_eq
  intro d point
  exact congrArg (fun clock => cube.value.apply (point, clock))
    (time_end side ((SignatureInferredResultRealization.pointParameter A.family.total).apply point))

theorem curryCube_end (cube : Cube A U (rank+1)) (side : Bool) :
    ((curryCube U rank cube).restrict (CubeSub.close side)).atZero = Name (cube.restrict (CubeSub.close side)) := by
  refine (atZero_face U rank (curryCube U rank cube) side).trans ?_
  refine (name_precompose U rank (faceFrom A side) (regroup U rank cube)).symm.trans ?_
  apply congrArg Name
  apply FamilyMap.equal_of_value_eq
  intro d point
  exact congrArg cube.value.apply (selectEnd_shuffled A.family.total rank side point)

private abbrev generic : Cube Cotensor U rank := Read ((category B).id Cotensor)

def constantArrow : Arrow U Cotensor := Name (Cube.identity U rank)

def atOrigin : Arrow Cotensor U := zeroMap (generic U rank)

private theorem generic_on_constants :
    (Cube.constant (constantArrow U rank)).thenMap (generic U rank) = Cube.identity U rank :=
  (read_precompose U rank (constantArrow U rank) ((category B).id Cotensor)).symm.trans (read_name U rank _)

theorem constantArrow_atOrigin : (constantArrow U rank).thenFamily (atOrigin U rank) = (category B).id U :=
  (zeroMap_precompose (constantArrow U rank) (generic U rank)).symm.trans
    ((congrArg zeroMap (generic_on_constants U rank)).trans (zeroMap_constant _))

def deformationCube : Cube Cotensor Cotensor 1 := curryCube U rank (clockPath (generic U rank))

def deformation : RelativeMapHomotopy (Cotensor).family.projection (Cotensor).family.projection := relativeLine (deformationCube U rank)

theorem deformation_lower :
    (deformation U rank).atEnd false = (atOrigin U rank).thenFamily (constantArrow U rank) := by
  refine (relativeLine_end (deformationCube U rank) false).trans ?_
  refine (curryCube_end U rank (clockPath (generic U rank)) false).trans ?_
  refine (congrArg Name (clockPath_lower (generic U rank))).trans ?_
  exact name_precompose U rank (atOrigin U rank) (Cube.identity U rank)

theorem deformation_upper : (deformation U rank).atEnd true = (category B).id Cotensor := by
  refine (relativeLine_end (deformationCube U rank) true).trans ?_
  refine (curryCube_end U rank (clockPath (generic U rank)) true).trans ?_
  exact (congrArg Name (clockPath_upper (generic U rank))).trans (name_read U rank _)

theorem deformationCube_atOrigin :
    (deformationCube U rank).thenMap (Cube.constant (atOrigin U rank)) = Cube.constant (atOrigin U rank) := by
  apply FamilyMap.equal_of_value_eq
  intro d point
  let clockZero := (SignatureInferredResultRealization.pointParameter (Parameters (Cotensor).family.total 1)).apply point
  let originalZero := (SignatureInferredResultRealization.pointParameter (Cotensor).family.total).apply point.1
  have names : (generic U rank).value.apply
      ((deformationCube U rank).value.apply point, (cubeMap (origin rank)).apply clockZero) =
      (regroup U rank (clockPath (generic U rank))).value.apply (point, (cubeMap (origin rank)).apply clockZero) := by
    have atNamed : (Read (deformationCube U rank)).value.apply (point, (cubeMap (origin rank)).apply clockZero) =
        (regroup U rank (clockPath (generic U rank))).value.apply (point, (cubeMap (origin rank)).apply clockZero) :=
      congrArg (fun map : SignatureNativeUniverseCotensors.Cube ((forget (Cotensor).family.total 1).thenMap (Cotensor).family.projection) U rank =>
        map.value.apply (point, (cubeMap (origin rank)).apply clockZero)) (read_name U rank (regroup U rank (clockPath (generic U rank))))
    have compares := read_precompose U rank (deformationCube U rank) ((category B).id Cotensor)
    exact (congrArg (fun map : SignatureNativeUniverseCotensors.Cube ((forget (Cotensor).family.total 1).thenMap (Cotensor).family.projection) U rank =>
      map.value.apply (point, (cubeMap (origin rank)).apply clockZero)) compares).symm.trans atNamed
  change (generic U rank).value.apply
    ((deformationCube U rank).value.apply point, (cubeMap (origin rank)).apply originalZero) =
    (zeroMap (generic U rank)).value.apply point.1
  rw [show (cubeMap (origin rank)).apply originalZero = (cubeMap (origin rank)).apply clockZero from rfl, names]
  change (clockPath (generic U rank)).value.apply
    (point.1, (Russell.intervalRectangleInv rank).apply ((cubeMap (origin rank)).apply clockZero, point.2)) = _
  rw [shuffled_origin]
  exact congrArg (fun map => map.value.apply point) (clockPath_fixed (generic U rank))

def atOriginFibres : ContractedFibres
    (atOrigin U rank).value where
  centre := (constantArrow U rank).value
  sectionAt point := congrArg (fun map => map.value.apply point) (constantArrow_atOrigin U rank)
  line := (deformation U rank).line
  overLine {d} member := by
    have projected := congrArg (fun map : Cube Cotensor U 1 => map.value.apply ((Cotensor).family.total.restrict member CubeSub.weaken, liveTime d))
      (deformationCube_atOrigin U rank)
    exact projected.trans (((atOrigin U rank).value.natural member CubeSub.weaken).symm)
  lower member := congrArg (fun map => map.value.apply member) (deformation_lower U rank)
  upper member := congrArg (fun map => map.value.apply member) (deformation_upper U rank)
  natural := (deformation U rank).natural

private def extendArrow (arrow : Arrow A C) :
    FamilyMap ((forget A.family.total 1).thenMap A.family.projection)
      ((forget C.family.total 1).thenMap C.family.projection) (Map.identityMap B) where
  value := ⟨fun point => (arrow.value.apply point.1, point.2), fun point sub => Prod.ext (arrow.value.natural point.1 sub) rfl⟩
  over point := arrow.over point.1

theorem curryCube_precompose (arrow : Arrow A C) (cube : Cube C U (rank+1)) :
    curryCube U rank ((Cube.constant arrow).thenMap cube) = (Cube.constant arrow).thenMap (curryCube U rank cube) :=
  name_precompose U rank (extendArrow arrow) (regroup U rank cube)

theorem curryCube_constant (arrow : Arrow A U) :
    curryCube U rank (Cube.constant arrow) = Cube.constant (Name (Cube.constant arrow)) :=
  name_precompose U rank
    (⟨forget A.family.total 1, fun _ => rfl⟩ :
      FamilyMap ((forget A.family.total 1).thenMap A.family.projection) A.family.projection (Map.identityMap B))
    (Cube.constant arrow)

theorem deformationCube_fixed :
    (Cube.constant (constantArrow U rank)).thenMap (deformationCube U rank) = Cube.constant (constantArrow U rank) := by
  refine (curryCube_precompose U rank (constantArrow U rank) (clockPath (generic U rank))).symm.trans ?_
  rw [← clockPath_precompose, generic_on_constants]
  exact curryCube_constant U rank ((category B).id U)

end Construction

end
end NatCubical.Glue.Sections.SignatureNativeUniverseCotensorContraction
