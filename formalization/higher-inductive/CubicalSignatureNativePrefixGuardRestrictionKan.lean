import CubicalSignatureNativePrefixRelativeMapSpaces
import CubicalSignatureNativeGuardedCellCornerKan

namespace NatCubical.Glue.Sections.SignatureNativePrefixGuardRestrictionKan

open SignatureIdentityCompiler (Context)
open SignatureAlgebraMapCubes (Parameters forget)
open SignatureNativeGuardedCellFilling (faceContext inclusion)
open SignatureNativeGuardedCellCorners (Goal corner)
open SignatureNativePrefixRelativeMapSpaces (Space restrict)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open CubicalMaps (Iso)
open BrownMappingPathFibration (pullbackKan)

universe u

noncomputable section

variable {S E A : Context.{u}} (face : CofibrantParameterFace Cofibrations.original S)
  (index : Map S A) (over : Map E A)

abbrev guardIndex := (inclusion face).thenMap index
abbrev Values := Space index over
abbrev Boundary := Space (guardIndex face index) over

/-- Restriction of actual maps over the prescribed index to the actual
    original guard, retaining every parameter cube. -/
def restriction : Map (Values index over) (Boundary face index over) :=
  restrict (guardIndex face index) over index (inclusion face) rfl

/-- In the joint mapping corner the prescribed index is constant in the
    exterior cube. The other coordinate is the entire guarded value. -/
def request : Map (Boundary face index over) (Goal face over) where
  apply {rank} cube := ⟨((forget S rank).thenMap index, cube.val), cube.property⟩
  natural _ _ := Subtype.ext rfl

abbrev Pullback := (corner face over).pullback (request face index over)

private def pack : Map (Values index over) (Pullback face index over) where
  apply cube := ⟨((restriction face index over).apply cube, cube.val), Subtype.ext (Prod.ext cube.property rfl)⟩
  natural _ _ := Subtype.ext rfl

private def unpack : Map (Pullback face index over) (Values index over) where
  apply cube := ⟨cube.val.2, congrArg (fun packet => packet.val.1) cube.property⟩
  natural _ _ := Subtype.ext rfl

private theorem roundtrip {d : Nat} (cube : (Pullback face index over).At d) :
    (pack face index over).apply ((unpack face index over).apply cube) = cube :=
  Subtype.ext (Prod.ext (Subtype.ext (congrArg (fun packet => packet.val.2) cube.property)) rfl)

/-- With prescribed index, literal restriction is the literal pullback
    of the joint relative corner. Both descriptions see whole maps. -/
def restrictionIso : Iso (Values index over) (Pullback face index over) where
  forward := pack face index over
  backward := unpack face index over
  backward_forward _ := Subtype.ext rfl
  forward_backward := roundtrip face index over

theorem restrictionIso_over :
    (restrictionIso face index over).over (restriction face index over) =
      (corner face over).pullbackProjection (request face index over) :=
  Map.equal_of_apply_eq fun cube => Subtype.ext (congrArg (fun packet => packet.val.2) cube.property)

/-- Any chosen original-face Kan operation on the result display induces
    a relative Kan operation on restriction to the checked guard. -/
def kan (chosen : Kan Cofibrations.original over) :
    Kan Cofibrations.original (restriction face index over) :=
  (restrictionIso face index over).readKan (restriction face index over)
    ((restrictionIso_over face index over).symm ▸
      pullbackKan (corner face over) (request face index over) (SignatureNativeGuardedCellCornerKan.kan face over chosen))

end
end NatCubical.Glue.Sections.SignatureNativePrefixGuardRestrictionKan
