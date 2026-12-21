import CubicalSignatureNativeUniverseMappingPaths
import CubicalSignatureNativeUniverseRoofs
import CubicalSignatureLocalizationTransformations
import CubicalGlueFibreBaseChange

namespace NatCubical.Glue.Sections.SignatureNativeMappingPathFibreExtension

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Model Arrow Marked category)
open SignatureNativeUniverseMappingPaths (triples first last graph trajectory trajectory_first trajectory_last literal
  pack unpack pack_unpack unpack_pack firstUniform graph_first graph_last)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open RoofLocalization (Inverse)
open GuardedCarrierReflection

universe u

noncomputable section

variable {B : Context.{u}} {source target : Model B} (map : Arrow source target)

private abbrev D := Data.fullFibreData map
private abbrev total := (triples map).family.total
private abbrev F := target.family.total

variable {d : Nat} (goal : (F (target := target)).At d) {extent : Extent d}
  (wall : Partial (total map) extent) (fits : CubeLifting.OnCube (last map).value goal wall)

private def backwards : Wall (F (target := target)) extent where
  value {e} sub visible := (F (target := target)).restrict ((trajectory map).line (wall.value sub visible)) (reverseLineSub e)
  natural sub next before after :=
    (restrict_reverseLine_lift _ ((trajectory map).line (wall.value sub before)) next).trans
      (congrArg (fun value => (F (target := target)).restrict value (reverseLineSub _))
        (((trajectory map).natural (wall.value sub before) next).trans
          (congrArg (trajectory map).line (wall.natural sub next before after))))
  congruent same before after := congrArg (fun value => (F (target := target)).restrict ((trajectory map).line value)
    (reverseLineSub _)) (wall.congruent same before after)

/-- Read the actual partial mapping-path triple as a partial homotopy
    fibre with the reversed orientation expected by CCHM Glue. -/
def boundary : Data.FibreBoundary (data := D map) goal extent where
  piece := CubeLifting.mapPartial (first map).value wall
  path := backwards map wall
  pathAt := by
    intro e sub visible
    let old := wall.value sub visible
    have base : (triples map).family.projection.apply old = B.restrict (target.family.projection.apply goal) sub :=
      ((last map).over old).symm.trans
        ((congrArg target.family.projection.apply (fits sub visible)).trans (target.family.projection.natural goal sub).symm)
    change target.family.projection.apply ((F (target := target)).restrict ((trajectory map).line old) (reverseLineSub e)) = _
    rw [← target.family.projection.natural, (trajectory map).lineAt old, B.compose, reverseLine_weaken, base, B.compose]
    rfl
  lower sub visible :=
    (restrict_reverseLine_close _ ((trajectory map).line (wall.value sub visible)) false).trans
      ((congrArg (fun arrow => arrow.value.apply (wall.value sub visible)) (trajectory_last map)).trans (fits sub visible))
  upper sub visible :=
    (restrict_reverseLine_close _ ((trajectory map).line (wall.value sub visible)) true).trans
      (congrArg (fun arrow => arrow.value.apply (wall.value sub visible)) (trajectory_first map))

private def named {d : Nat} {goal : (F (target := target)).At d} (point : Data.FibrePoint (data := D map) goal) :
    (literal map).At d :=
  let line := (F (target := target)).restrict point.path (reverseLineSub d)
  ⟨(point.piece, line), Subtype.ext (Prod.ext
    ((restrict_reverseLine_close _ point.path false).trans point.upper)
    ((target.family.projection.natural point.path (reverseLineSub d)).symm.trans
      ((congrArg (fun q => B.restrict q (reverseLineSub d)) point.pathAt).trans
        ((B.compose (target.family.projection.apply goal) CubeSub.weaken (reverseLineSub d)).trans
          ((congrArg (B.restrict (target.family.projection.apply goal)) (reverseLine_weaken d)).trans
            (congrArg (B.restrict · CubeSub.weaken) point.pieceAt.symm))))))⟩

variable (extension : Data.FibreExtension (data := D map) (cof := Cofibrations.original))
  (allowed : Cofibrations.original.allows extent)

private abbrev selected := extension.extend goal extent True.intro allowed (boundary map goal wall fits)

private def lift := (unpack map).apply (named map (selected map goal wall fits extension allowed))

theorem lift_over : (last map).value.apply (lift map goal wall fits extension allowed) = goal := by
  let value := selected map goal wall fits extension allowed
  let lifted := lift map goal wall fits extension allowed
  have reads := congrArg (fun point : (literal map).At d => point.val.2) (pack_unpack map (named map value))
  exact (congrArg (fun arrow => arrow.value.apply lifted) (trajectory_last map)).symm.trans
    ((congrArg ((F (target := target)).restrict · (CubeSub.close true)) reads).trans
      ((restrict_reverseLine_close _ value.path true).trans value.lower))

theorem lift_wall {e : Nat} (sub : CubeSub d e) (visible : extent.holds sub) :
    (total map).restrict (lift map goal wall fits extension allowed) sub = wall.value sub visible := by
  let chosen := selected map goal wall fits extension allowed
  have reads : (pack map).apply ((total map).restrict (lift map goal wall fits extension allowed) sub) =
      (literal map).restrict (named map chosen) sub :=
    ((pack map).natural _ sub).symm.trans (congrArg ((literal map).restrict · sub) (pack_unpack map (named map chosen)))
  have same : (literal map).restrict (named map chosen) sub = (pack map).apply (wall.value sub visible) := by
    apply Subtype.ext
    apply Prod.ext
    · exact extension.pieceBoundary goal extent True.intro allowed (boundary map goal wall fits) sub visible
    · change (F (target := target)).restrict ((F (target := target)).restrict chosen.path (reverseLineSub d)) sub.lift =
        (trajectory map).line (wall.value sub visible)
      exact (restrict_reverseLine_lift _ chosen.path sub).trans
        ((congrArg ((F (target := target)).restrict · (reverseLineSub e))
          (extension.pathBoundary goal extent True.intro allowed (boundary map goal wall fits) sub visible)).trans
            (restrict_reverseLine_twice _ _))
  exact (unpack_pack map _).symm.trans
    ((congrArg (unpack map).apply (reads.trans same)).trans (unpack_pack map _))

theorem lift_natural {e : Nat} (sub : CubeSub d e)
    (after : CubeLifting.OnCube (last map).value ((F (target := target)).restrict goal sub) (wall.pull sub)) :
    (total map).restrict (lift map goal wall fits extension allowed) sub =
      lift map ((F (target := target)).restrict goal sub) (wall.pull sub) after extension (Cofibrations.original.pull allowed sub) := by
  let chosen := selected map goal wall fits extension allowed
  let later := selected map ((F (target := target)).restrict goal sub) (wall.pull sub) after extension
    (Cofibrations.original.pull allowed sub)
  have wallEq := Data.FibreBoundary.heq_fields (data := D map)
    (left := (boundary map goal wall fits).pull sub)
    (right := boundary map ((F (target := target)).restrict goal sub) (wall.pull sub) after)
    rfl rfl (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  have pieceEq : source.family.total.restrict chosen.piece sub = later.piece :=
    (extension.pieceNatural goal extent True.intro allowed (boundary map goal wall fits) sub True.intro).trans
      (extension.piece_congr rfl rfl wallEq True.intro True.intro _ _)
  have pathEq : (F (target := target)).restrict chosen.path sub.lift = later.path :=
    (extension.pathNatural goal extent True.intro allowed (boundary map goal wall fits) sub True.intro).trans
      (extension.path_congr rfl rfl wallEq True.intro True.intro _ _)
  have same : (literal map).restrict (named map chosen) sub = named map later := by
    apply Subtype.ext
    exact Prod.ext pieceEq ((restrict_reverseLine_lift _ chosen.path sub).trans
      (congrArg ((F (target := target)).restrict · (reverseLineSub e)) pathEq))
  exact ((unpack map).natural (named map chosen) sub).trans (congrArg (unpack map).apply same)

/-- A uniform CCHM extension of the homotopy fibres marks the last leg
    of the actual small native mapping path. -/
def lastUniform (extension : Data.FibreExtension (data := D map) (cof := Cofibrations.original)) :
    UniformFillers (over := (last map).value) Cofibrations.original where
  lifts _ allowed goal wall fits := ⟨lift map goal wall fits extension allowed,
    lift_over map goal wall fits extension allowed, lift_wall map goal wall fits extension allowed⟩
  natural allowed goal wall fits sub after := lift_natural map goal wall fits extension allowed sub after

/-- The native graph is an exact marked factorization. This supplies
    invertibility in the localization of the original family category. -/
def inverse (extension : Data.FibreExtension (data := D map) (cof := Cofibrations.original)) :
    Inverse ((Localization.includeMaps (D := category B) Marked).map map) :=
  (show Localization.MarkedFactor (C := category B) Marked map from
    ⟨triples map, graph map, first map, last map, graph_first map, graph_last map,
      ⟨firstUniform map⟩, ⟨lastUniform map extension⟩⟩).inverse

end
end NatCubical.Glue.Sections.SignatureNativeMappingPathFibreExtension
