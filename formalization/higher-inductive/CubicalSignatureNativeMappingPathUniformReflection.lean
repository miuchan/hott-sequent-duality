import CubicalSignatureNativeFixedSpanRelativeEquivalence

namespace NatCubical.Glue.Sections.SignatureNativeMappingPathUniformReflection

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseMappingPaths (triples first last graph graph_first graph_last trajectory trajectory_first trajectory_last line)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)

universe u
noncomputable section

variable {K : Context.{u}} {E D : Fibrant.{u+1,u} K}
  (f : FamilyMap E.family.projection D.family.projection (Map.identityMap K))

theorem graph_trajectory {d : Nat} (x : E.family.total.At d) :
    (trajectory f).line ((graph f).value.apply x) = D.family.total.restrict (f.value.apply x) CubeSub.weaken := by
  change ((SmallDisplayedPaths.Member.decode (family := D) (line := line f) _).encode).value = _
  exact congrArg PathLine.Member.value (SmallDisplayedPaths.Member.encode_decode _)

private abbrev UniformLast := UniformFillers (over := (last f).value) Cofibrations.original

variable {d : Nat} {face : Extent d} (allowed : Cofibrations.original.allows face)
  (goal : D.family.total.At d) (wall : Partial E.family.total face) (over : CubeLifting.OnCube f.value goal wall)
  (uniform : UniformLast f)

include over in
private theorem graphWall_over : CubeLifting.OnCube (last f).value goal (CubeLifting.mapPartial (graph f).value wall) :=
  fun sub visible => (congrArg (fun map => map.value.apply (wall.value sub visible)) (graph_last f)).trans (over sub visible)

private abbrev named :=
  uniform.lifts face allowed goal (CubeLifting.mapPartial (graph f).value wall) (graphWall_over f goal wall over)

private theorem cap_read {e : Nat} (sub : CubeSub d e) (visible : face.holds sub) :
    E.family.total.restrict ((first f).value.apply (named f allowed goal wall over uniform).value) sub =
      wall.value sub visible :=
  ((first f).value.natural _ sub).trans
    ((congrArg (first f).value.apply ((named f allowed goal wall over uniform).agrees sub visible)).trans
      (congrArg (fun map => map.value.apply (wall.value sub visible)) (graph_first f)))

private theorem side_read {e : Nat} (sub : CubeSub d e) (visible : face.holds sub) :
    D.family.total.restrict ((trajectory f).line (named f allowed goal wall over uniform).value) sub.lift =
      D.family.total.restrict (f.value.apply (wall.value sub visible)) CubeSub.weaken :=
  ((trajectory f).natural (named f allowed goal wall over uniform).value sub).trans
    ((congrArg (trajectory f).line ((named f allowed goal wall over uniform).agrees sub visible)).trans
      (graph_trajectory f (wall.value sub visible)))

/-- The complete target line has the chosen preliminary point at its lower
    end. Every original visible source cube stays constant on the side. -/
private def repairBox : Box f.value d where
  parameter := (trajectory f).line (named f allowed goal wall over uniform).value
  extent := face
  cap := (first f).value.apply (named f allowed goal wall over uniform).value
  side := wall.constantWall
  capAt := (congrArg (fun map => map.value.apply (named f allowed goal wall over uniform).value) (trajectory_first f)).symm
  sideAt sub visible := (f.value.natural (wall.value sub visible) CubeSub.weaken).symm.trans
    (side_read f allowed goal wall over uniform sub visible).symm
  lower sub visible := (restrict_weaken_close E.family.total (wall.value sub visible) false).trans
    (cap_read f allowed goal wall over uniform sub visible).symm

private theorem named_pull {e : Nat} (sub : CubeSub d e)
    (below : CubeLifting.OnCube f.value (D.family.total.restrict goal sub) (wall.pull sub)) :
    (triples f).family.total.restrict (named f allowed goal wall over uniform).value sub =
      (named f (Cofibrations.original.pull allowed sub) (D.family.total.restrict goal sub) (wall.pull sub) below uniform).value :=
  uniform.natural allowed goal (CubeLifting.mapPartial (graph f).value wall) (graphWall_over f goal wall over) sub
    (graphWall_over f (D.family.total.restrict goal sub) (wall.pull sub) below)

private theorem repairBox_pull {e : Nat} (sub : CubeSub d e)
    (below : CubeLifting.OnCube f.value (D.family.total.restrict goal sub) (wall.pull sub)) :
    (repairBox f allowed goal wall over uniform).pull sub =
      repairBox f (Cofibrations.original.pull allowed sub) (D.family.total.restrict goal sub) (wall.pull sub) below uniform := by
  apply Box.ext_components
  · exact ((trajectory f).natural (named f allowed goal wall over uniform).value sub).trans
      (congrArg (trajectory f).line (named_pull f allowed goal wall over uniform sub below))
  · rfl
  · exact ((first f).value.natural (named f allowed goal wall over uniform).value sub).trans
      (congrArg (first f).value.apply (named_pull f allowed goal wall over uniform sub below))
  · intros
    rfl

/-- A native Kan map is uniform when the last map of its relative mapping
    path is uniform. The original partial lift is held fixed along the
    entire repairing box. -/
def uniformOfLast (chosen : Kan Cofibrations.original f.value) (uniform : UniformLast f) :
    UniformFillers (over := f.value) Cofibrations.original where
  lifts _ allowed goal wall over :=
    let box := repairBox f allowed goal wall over uniform
    ⟨chosen.compose box allowed,
      (chosen.atUpper box allowed).trans
        ((congrArg (fun map => map.value.apply (named f allowed goal wall over uniform).value) (trajectory_last f)).trans
          (named f allowed goal wall over uniform).over),
      fun sub visible => (chosen.onSide box allowed sub visible).trans
        (restrict_weaken_close E.family.total (wall.value sub visible) true)⟩
  natural allowed goal wall over sub below :=
    (chosen.natural (repairBox f allowed goal wall over uniform) allowed sub).trans
      (chosen.compose_equal (repairBox_pull f allowed goal wall over uniform sub below) _ _)

/-- A chosen native Kan map with a relative homotopy inverse has
    original uniform fillers, with the same partial-boundary convention. -/
def uniformOfQuasiInverse (chosen : Kan Cofibrations.original f.value)
    (inverse : SignatureNativeRelativeMappingPathContraction.QuasiInverse f) :
    UniformFillers (over := f.value) Cofibrations.original :=
  uniformOfLast f chosen inverse.lastUniform

section FixedSpan

open SignatureNativeUniverseRoofs (Model Marked)
open SignatureNativeEndpointSpanReedyFunctor (ReedySpan category)
open SignatureNativeDependentSortDisplays (pack unpack pack_unpack unpack_pack)
open SignatureNativeFixedSpanRelativeEquivalence (read relativeModel relativeLastUniform read_unpacked)

variable {A : Context.{u}} {ends : Bool → Model A} {X Y : ReedySpan ends} (g : (category ends).Hom X Y)

/-- The uniform fillers for a fixed-profile Kan refinement keep both
    named endpoint values through the exact relative family chart. -/
def fixedProfileUniform (chosen : Kan Cofibrations.original (read g).value) :
    UniformFillers (over := (read g).value) Cofibrations.original :=
  uniformOfLast (read g) chosen (relativeLastUniform g)

/-- The profile-qualified map is marked in the original fixed native span category. -/
theorem fixedProfileMarked (chosen : Kan Cofibrations.original (read g).value) : Marked g.value :=
  ⟨UniformFillers.retract {
    intoDomain := pack (relativeModel X)
    backDomain := unpack (relativeModel X)
    intoBase := pack (relativeModel Y)
    backBase := unpack (relativeModel Y)
    intoSquare point := congrArg (fun cube => (pack (relativeModel Y)).apply (g.value.value.apply cube))
      (unpack_pack (relativeModel X) point)
    backSquare point := (congrArg (fun map => map.apply point) (read_unpacked g)).symm
    domainCancel := unpack_pack (relativeModel X)
    baseCancel := unpack_pack (relativeModel Y) } (fixedProfileUniform g chosen)⟩

end FixedSpan
end
end NatCubical.Glue.Sections.SignatureNativeMappingPathUniformReflection
