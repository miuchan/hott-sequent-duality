import CubicalSignatureNativeFixedFunctionalMarkedRoofs

namespace NatCubical.Glue.Sections.SignatureNativeFixedMarkedRoofHammocks

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Inverse)
open RoofNerves
open OperationalHypercovers (Cocycle)
open GuardedCarrierReflection
open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Model)
open SignatureNativeEndpointSpanReedyFunctor (ReedySpan category)
open SignatureNativeFixedFunctionalRoofProfiles (FunctionalRoof exitUniform)
open SignatureNativeFixedFunctionalMarkedRoofs (marked toOriginal toOriginalInverse)
open SignatureNativeFixedSpanHammockEntrance (originalMarks entranceInverse)
open SignatureNativeFixedSpanProfileChart (read_injective read_write write write_marked)
open SignatureNativeFixedSpanRelativeEquivalence (read)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialFibrantReduction (nativeRealization)
open SyntacticCwF.Hammock

universe u
noncomputable section

variable {A : Context.{u}} {ends : Bool → Model A} (X Y : ReedySpan ends)

private abbrev M := originalMarks ends
private abbrev Sat := SaturatedRoofs.marking (M (ends := ends))
private abbrev C := SignatureMarkedOnlyNerves.category (M (ends := ends))

private def all : Marking (C (ends := ends)) where
  weak _ := True
  identity _ := trivial
  compose _ _ := trivial

private def into : Functor (C (ends := ends)) (category ends) where
  obj := id
  map := Subtype.val
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Both actual legs of a functional roof carry the original marking. -/
theorem right_marked (roof : FunctionalRoof X Y) : M.weak roof.val.right := by
  have reads := read_write (read roof.val.right)
  have same := read_injective reads
  exact same ▸ write_marked (read roof.val.right) (exitUniform X Y roof)

/-- Original marked functional roofs name honest two-leg roofs in the
    category of original marked span arrows. -/
def name : Functor (marked X Y) (Cocycle.category (all (ends := ends)).weak X Y) where
  obj roof := ⟨roof.val.apex, ⟨roof.val.left, roof.property.1⟩, ⟨roof.val.right, right_marked X Y roof⟩, trivial⟩
  map move := ⟨⟨move.val.value, move.property⟩, Subtype.ext move.val.left, Subtype.ext move.val.right⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Two-column entrance into the actual original unsaturated reduced
    hammock. Its vertical arrows are genuinely originally marked. -/
def entrance : Simplicial.Map (Simplicial.nerve (marked X Y)) (mappingSpace M X Y) :=
  ((Simplicial.nerveMap (name X Y)).thenMap
    (RoofWords.toHammock all all.weak (fun _ => trivial) (fun _ _ => trivial))).thenMap
    (mapMappingSpace M into (fun f _ => f.property) X Y)

abbrev saturation := mapMappingSpace Sat (Nerve.identity (category ends))
  (SaturatedRoofs.includesOriginal M) X Y

/-- The original entrance and the canonical saturated entrance use
    literally the same roof ladders in every simplex degree. -/
theorem entrance_saturation :
    (entrance X Y).thenMap (saturation X Y) =
      (Simplicial.nerveMap (toOriginal X Y)).thenMap (SaturatedRoofs.entrance M X Y) := by
  let j := into (ends := ends)
  let mark := M (ends := ends)
  let localMark := all (ends := ends)
  let leaves := RoofWords.toHammock localMark localMark.weak (X := X) (Y := Y)
    (fun _ => trivial) (fun _ _ => trivial)
  let orig := RoofWords.toHammock (SaturatedRoofs.marking mark) mark.weak (X := X) (Y := Y)
    (SaturatedRoofs.refinement_marked mark) (SaturatedRoofs.includesOriginal mark)
  let routed := RoofWords.mapRoof j localMark.weak mark.weak (fun f _ => f.property) X Y
  have natural := RoofWords.toHammock_natural j localMark.weak mark.weak
    (fun f _ => f.property) X Y localMark (SaturatedRoofs.marking mark)
    (fun f _ => SaturatedRoofs.includesOriginal mark f.val f.property) (fun _ => trivial)
    (SaturatedRoofs.refinement_marked mark) (fun _ _ => trivial) (SaturatedRoofs.includesOriginal mark)
  have routes : (name X Y).comp routed = toOriginal X Y := rfl
  have comparison : (mapMappingSpace (M := localMark) mark j (fun f _ => f.property) X Y).thenMap (saturation X Y) =
      mapMappingSpace (M := localMark) (SaturatedRoofs.marking mark) j
        (fun f _ => SaturatedRoofs.includesOriginal mark f.val f.property) X Y := by
    exact mapMappingSpace_comp (M := localMark) mark j (fun f _ => f.property)
      (SaturatedRoofs.marking mark) (Nerve.identity (category ends))
      (SaturatedRoofs.includesOriginal mark) X Y
  change ((Simplicial.nerveMap (name X Y)).thenMap leaves).thenMap
      ((mapMappingSpace (M := localMark) mark j (fun f _ => f.property) X Y).thenMap (saturation X Y)) =
      (Simplicial.nerveMap (toOriginal X Y)).thenMap orig
  rw [comparison]
  change (Simplicial.nerveMap (name X Y)).thenMap
      (leaves.thenMap (mapMappingSpace (M := localMark) (SaturatedRoofs.marking mark) j
        (fun f _ => SaturatedRoofs.includesOriginal mark f.val f.property) X Y)) = _
  rw [natural]
  change (Simplicial.nerveMap ((name X Y).comp routed)).thenMap orig = _
  exact congrArg (fun f => (Simplicial.nerveMap f).thenMap orig) routes

/-- The original entrance becomes an equivalence after its outputs
    are included into the actual saturated reduced hammock. -/
def compositeInverse :
    Inverse (nativeRealization.functor.map ((entrance X Y).thenMap (saturation X Y))) := by
  rw [entrance_saturation]
  exact nativeRealization.composed (toOriginalInverse X Y) (entranceInverse ends X Y)

/-- The canonical saturation map admits a realized section through
    actual originally marked functional roof ladders. -/
def sectionMap : SignatureSimplicialKanHomotopyCategory.category.Hom
    (nativeRealization.functor.obj (mappingSpace Sat X Y))
    (nativeRealization.functor.obj (mappingSpace M X Y)) :=
  SignatureSimplicialKanHomotopyCategory.category.thenDo (compositeInverse X Y).inv
    (nativeRealization.functor.map (entrance X Y))

theorem section_saturation :
    SignatureSimplicialKanHomotopyCategory.category.thenDo (sectionMap X Y)
      (nativeRealization.functor.map (saturation X Y)) =
    SignatureSimplicialKanHomotopyCategory.category.id (nativeRealization.functor.obj (mappingSpace Sat X Y)) := by
  let K := SignatureSimplicialKanHomotopyCategory.category
  exact (K.assoc _ _ _).trans
    ((congrArg (K.thenDo (compositeInverse X Y).inv)
      (nativeRealization.functor.map_comp (entrance X Y) (saturation X Y)).symm).trans
      (compositeInverse X Y).inv_forward)

end
end NatCubical.Glue.Sections.SignatureNativeFixedMarkedRoofHammocks
