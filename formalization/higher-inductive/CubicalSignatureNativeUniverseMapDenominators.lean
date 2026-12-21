import CubicalSignatureAlgebraMapCubes
import CubicalSignatureNativeUniverseMappingPaths

namespace NatCubical.Glue.Sections.SignatureNativeUniverseMapDenominators

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeAlgebraMaps (UniverseField)
open SignatureAlgebraMapCubes (At Line maps paths constant restrict endMap thenMap ofLine)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators
  (ContractedFibres UniformFillers)

universe u

noncomputable section

variable {X : Context.{u}} {source target : Map X russellUniverse.{u}} {output : UniverseField.{u}}

set_option hygiene false in
local notation "From" => (⟨X, source⟩ : UniverseField.{u})
set_option hygiene false in
local notation "To" => (⟨X, target⟩ : UniverseField.{u})

variable (denominator : UniverseField.MapOver (From) (To) (Map.identityMap X))

/-- Precompose actual mapping cubes at each parameter, with all their original generalized times. -/
def precompose (along : Map X output.base) :
    Map (maps (source := To) (target := output) along) (maps (source := From) (target := output) along) where
  apply cube := thenMap (constant denominator) cube
  natural _ _ := rfl

variable (fibres : ContractedFibres denominator.value)

/-- Uniformly selected fibre centres give a genuine map over the same native parameter context. -/
def centre : UniverseField.MapOver (To) (From) (Map.identityMap X) :=
  ⟨fibres.centre, fun point => (denominator.over (fibres.centre.apply point)).symm.trans
    (congrArg (To).over.apply (fibres.sectionAt point))⟩

theorem centre_section : (centre denominator fibres).thenFamily denominator = FamilyMap.identityFamily (To).over :=
  FamilyMap.equal_of_value_eq fibres.sectionAt

def inverse (along : Map X output.base) :
    Map (maps (source := From) (target := output) along) (maps (source := To) (target := output) along) :=
  precompose (centre denominator fibres) along

theorem precompose_inverse (along : Map X output.base) :
    (precompose denominator along).thenMap (inverse denominator fibres along) = Map.identityMap _ := by
  apply Map.equal_of_apply_eq
  intro rank cube
  apply FamilyMap.equal_of_value_eq
  intro degree point
  exact congrArg cube.value.apply (Prod.ext (fibres.sectionAt point.1) rfl)

/-- The contraction of a strict fibre lies over the unchanged external parameter. -/
def verticalLine : Line (source := From) (target := From) (Map.identityMap X) where
  line := fibres.line
  lineAt point := (denominator.over (fibres.line point)).symm.trans
    ((congrArg (To).over.apply (fibres.overLine point)).trans
      (((To).over.natural (denominator.value.apply point) CubeSub.weaken).symm.trans
        (congrArg (fun base => X.restrict base CubeSub.weaken) (denominator.over point))))
  natural := fibres.natural

theorem verticalLine_lower : (verticalLine denominator fibres).atEnd false = denominator.thenFamily (centre denominator fibres) :=
  FamilyMap.equal_of_value_eq fibres.lower

theorem verticalLine_upper : (verticalLine denominator fibres).atEnd true = FamilyMap.identityFamily (From).over :=
  FamilyMap.equal_of_value_eq fibres.upper

private def newest (rank : Nat) : CubeSub 1 (rank+1) := fun _ => .literal 0 true

private def noCoordinates (rank : Nat) : CubeSub 0 rank := fun coordinate => coordinate.elim0

private theorem newest_lift {rank degree : Nat} (sub : CubeSub rank degree) :
    (newest rank).thenDo sub.lift = newest degree := rfl

private theorem newest_close (rank : Nat) (side : Bool) :
    (newest rank).thenDo (CubeSub.close side) = (CubeSub.close side : CubeSub 1 0).thenDo (noCoordinates rank) := by
  funext axis
  have only : axis = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ axis.isLt))
  subst axis
  cases side <;> rfl

private theorem degenerate_zero {A B : UniverseField.{u}} {along : Map A.base B.base} (cube : At along 0) (rank : Nat) :
    restrict cube (noCoordinates rank) = constant (SignatureAlgebraMapCubes.atZero cube) := by
  exact (congrArg (fun cell => restrict cell (noCoordinates rank)) (SignatureAlgebraMapCubes.constant_atZero cube)).symm

def verticalCube (rank : Nat) : At (source := From) (target := From) (Map.identityMap X) (rank+1) :=
  restrict (ofLine (verticalLine denominator fibres)) (newest rank)

theorem verticalCube_restrict {rank degree : Nat} (sub : CubeSub rank degree) :
    restrict (verticalCube denominator fibres rank) sub.lift = verticalCube denominator fibres degree :=
  (SignatureAlgebraMapCubes.restrict_compose _ _ _).trans
    (congrArg (restrict (ofLine (verticalLine denominator fibres))) (newest_lift sub))

private theorem verticalCube_end (rank : Nat) (side : Bool) :
    restrict (verticalCube denominator fibres rank) (CubeSub.close side) = constant ((verticalLine denominator fibres).atEnd side) := by
  let path := ofLine (verticalLine denominator fibres)
  have face := SignatureAlgebraMapCubes.atOne_end path side
  rw [SignatureAlgebraMapCubes.atOne_ofLine] at face
  have mapsAgree : SignatureAlgebraMapCubes.atZero (restrict path (CubeSub.close side : CubeSub 1 0)) =
      (verticalLine denominator fibres).atEnd side :=
    FamilyMap.equal_of_value_eq fun point => congrArg (fun map => map.value.apply point) face.symm
  calc
    _ = restrict path ((newest rank).thenDo (CubeSub.close side)) := SignatureAlgebraMapCubes.restrict_compose _ _ _
    _ = restrict (restrict path (CubeSub.close side : CubeSub 1 0)) (noCoordinates rank) :=
      (congrArg (restrict path) (newest_close rank side)).trans (SignatureAlgebraMapCubes.restrict_compose _ _ _).symm
    _ = _ := (degenerate_zero _ _).trans (congrArg constant mapsAgree)

theorem verticalCube_lower (rank : Nat) :
    restrict (verticalCube denominator fibres rank) (CubeSub.close false) = constant (denominator.thenFamily (centre denominator fibres)) :=
  (verticalCube_end denominator fibres rank false).trans (congrArg constant (verticalLine_lower denominator fibres))

theorem verticalCube_upper (rank : Nat) :
    restrict (verticalCube denominator fibres rank) (CubeSub.close true) = constant (FamilyMap.identityFamily (From).over) :=
  (verticalCube_end denominator fibres rank true).trans (congrArg constant (verticalLine_upper denominator fibres))

/-- The inverse composite on the larger mapping presheaf is connected to the identity by
    a natural cube. Its newest coordinate is the chosen contraction in the strict fibre. -/
def retractHomotopy (along : Map X output.base) :
    Map (maps (source := From) (target := output) along) (paths (source := From) (target := output) along) where
  apply {rank} cube := thenMap (verticalCube denominator fibres rank) (restrict cube CubeSub.weaken)
  natural {rank degree} cube sub := by
    change At (source := From) (target := output) along rank at cube
    change restrict (thenMap (verticalCube denominator fibres rank) (restrict cube CubeSub.weaken)) sub.lift =
      thenMap (verticalCube denominator fibres degree) (restrict (restrict cube sub) CubeSub.weaken)
    rw [SignatureAlgebraMapCubes.thenMap_restrict, verticalCube_restrict,
      SignatureAlgebraMapCubes.restrict_compose, weaken_lift, ← SignatureAlgebraMapCubes.restrict_compose]

theorem retractHomotopy_lower (along : Map X output.base) :
    (retractHomotopy denominator fibres along).thenMap (endMap (source := From) (target := output) along false) =
      (inverse denominator fibres along).thenMap (precompose denominator along) := by
  apply Map.equal_of_apply_eq
  intro rank cube
  change At (source := From) (target := output) along rank at cube
  change restrict (thenMap (verticalCube denominator fibres rank) (restrict cube CubeSub.weaken)) (CubeSub.close false) = _
  rw [SignatureAlgebraMapCubes.thenMap_restrict, verticalCube_lower,
    SignatureAlgebraMapCubes.restrict_compose, weaken_close, SignatureAlgebraMapCubes.restrict_id]
  rfl

theorem retractHomotopy_upper (along : Map X output.base) :
    (retractHomotopy denominator fibres along).thenMap (endMap (source := From) (target := output) along true) = Map.identityMap _ := by
  apply Map.equal_of_apply_eq
  intro rank cube
  change At (source := From) (target := output) along rank at cube
  change restrict (thenMap (verticalCube denominator fibres rank) (restrict cube CubeSub.weaken)) (CubeSub.close true) = cube
  rw [SignatureAlgebraMapCubes.thenMap_restrict, verticalCube_upper,
    SignatureAlgebraMapCubes.restrict_compose, weaken_close, SignatureAlgebraMapCubes.restrict_id]
  apply FamilyMap.equal_of_value_eq
  intro d point
  rfl

private theorem verticalLine_projects :
    thenMap (ofLine (verticalLine denominator fibres)) (constant denominator) = constant denominator := by
  apply FamilyMap.equal_of_value_eq
  rintro d ⟨point, clock⟩
  induction clock using Quot.ind with
  | mk value =>
    change denominator.value.apply ((From).family.family.total.restrict (fibres.line point) (substituteNewest (value 0))) =
      denominator.value.apply point
    rw [← denominator.value.natural, fibres.overLine, (To).family.family.total.compose]
    exact (To).family.family.total.identity _

theorem verticalCube_projects (rank : Nat) : thenMap (verticalCube denominator fibres rank) (constant denominator) = constant denominator :=
  (SignatureAlgebraMapCubes.thenMap_restrict (ofLine (verticalLine denominator fibres)) (constant denominator) (newest rank)).symm.trans
    (congrArg (fun cube => restrict cube (newest rank)) (verticalLine_projects denominator fibres))

/-- The mapping-space contraction fixes the full image of precomposition, even if the original
    chosen contraction is not stationary at its own centre. -/
theorem retractHomotopy_fixed (along : Map X output.base) {rank : Nat}
    (cube : At (source := To) (target := output) along rank) :
    (retractHomotopy denominator fibres along).apply ((precompose denominator along).apply cube) =
      restrict ((precompose denominator along).apply cube) (CubeSub.weaken : CubeSub rank (rank+1)) := by
  apply FamilyMap.equal_of_value_eq
  intro degree point
  have projected := congrArg (fun map => map.value.apply point) (verticalCube_projects denominator fibres rank)
  exact congrArg (fun lifted => cube.value.apply (lifted, (cubeMap (CubeSub.weaken : CubeSub rank (rank+1))).apply point.2)) projected

/-- A strict retraction and a cubical homotopy relative to the image, on the full mapping
    presheaves of actual decoded families. -/
structure MappingEquivalence (along : Map X output.base) where
  backward : Map (maps (source := From) (target := output) along) (maps (source := To) (target := output) along)
  retraction : (precompose denominator along).thenMap backward = Map.identityMap _
  homotopy : Map (maps (source := From) (target := output) along) (paths (source := From) (target := output) along)
  lower : homotopy.thenMap (endMap (source := From) (target := output) along false) =
    backward.thenMap (precompose denominator along)
  upper : homotopy.thenMap (endMap (source := From) (target := output) along true) = Map.identityMap _
  fixed : ∀ {rank} (cube : At (source := To) (target := output) along rank),
    homotopy.apply ((precompose denominator along).apply cube) =
      restrict ((precompose denominator along).apply cube) (CubeSub.weaken : CubeSub rank (rank+1))

def equivalence (along : Map X output.base) : MappingEquivalence denominator along where
  backward := inverse denominator fibres along
  retraction := precompose_inverse denominator fibres along
  homotopy := retractHomotopy denominator fibres along
  lower := retractHomotopy_lower denominator fibres along
  upper := retractHomotopy_upper denominator fibres along
  fixed := retractHomotopy_fixed denominator fibres along

/-- Precomposition by an original-face uniform denominator is a cubical homotopy equivalence
    on untruncated decoded mapping presheaves. -/
def uniformEquivalence (uniform : UniformFillers (over := denominator.value) Cofibrations.original)
    (along : Map X output.base) : MappingEquivalence denominator along :=
  equivalence denominator uniform.contractedFibres along

/-- The actual signed lower endpoint of the native mapping-path object has the same full
    cubical homotopy inverse on all decoded mapping presheaves. -/
def mappingPathEquivalence (along : Map X output.base) :
    MappingEquivalence (output := output) (SignatureNativeUniverseMappingPaths.nativeFirst denominator) along :=
  uniformEquivalence (SignatureNativeUniverseMappingPaths.nativeFirst denominator)
    (SignatureNativeUniverseMappingPaths.nativeFirstUniform denominator) along

end
end NatCubical.Glue.Sections.SignatureNativeUniverseMapDenominators
