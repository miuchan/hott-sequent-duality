import CubicalSignatureNativeNamedPathImage
import CubicalSignatureNativeNameMappingCylinder
import CubicalSignatureNativeUniformNameMonic

namespace NatCubical.Glue.Sections.SignatureNativeNameImageCover

open SignatureIdentityCompiler (Context)
open SignatureNativeNamedPathImage (Image inclusion onto)
open SignatureNativeNameMappingCylinder
  (resolution resolvedName resolvedName_reads resolvedName_lifts resolution_uniform resolution_small)
open SignatureNativeUniformNameMotion (LiftsUniform)
open SignatureNativeUniformNameMonic (injective)
open SignatureNativeRelativeKanSmallness (Small SmallAt)

universe u

noncomputable section

variable {S A : Context.{u}} (name : Map S A)

abbrev refined := resolution (inclusion name)
abbrev cover := (refined name).project

/-- Lift the image of the name, keeping all its original identifications
    on the full source of names. -/
def lifted : Map S (refined name).total := (onto name).thenMap (resolvedName (inclusion name))

theorem lifted_reads : (lifted name).thenMap (cover name) = name :=
  congrArg (onto name).thenMap (resolvedName_reads (inclusion name))

theorem lifted_equal_iff {d : Nat} (first next : S.At d) :
    (lifted name).apply first = (lifted name).apply next ↔ name.apply first = name.apply next := by
  constructor
  · intro same
    exact congrArg Subtype.val (injective (resolvedName_lifts (inclusion name)) d same)
  · intro same
    exact congrArg (resolvedName (inclusion name)).apply (Subtype.ext same)

private def intoLiftedImage : Map (Image name) (Image (lifted name)) where
  apply point := ⟨(resolvedName (inclusion name)).apply point, by
    obtain ⟨prior, rfl⟩ := SignatureNativeNamedPathImage.surjective name _ point
    exact ⟨prior, rfl⟩⟩
  natural point sub := Subtype.ext ((resolvedName (inclusion name)).natural point sub)

private theorem intoLiftedImage_surjective (d : Nat) : Function.Surjective (@(intoLiftedImage name).apply d) :=
  fun point => point.property.elim fun prior reads => ⟨(onto name).apply prior, Subtype.ext reads⟩

/-- The lifted image has the left lifting property for all uniform
    original-face maps, without imposing injectivity on the name. -/
theorem image_lifts : LiftsUniform (inclusion (lifted name)) := by
  intro E B over uniform start goal same
  let resize := intoLiftedImage name
  have fits : (resize.thenMap start).thenMap over =
      (resolvedName (inclusion name)).thenMap goal :=
    congrArg resize.thenMap same
  obtain ⟨chosen, atName, atGoal⟩ := resolvedName_lifts (inclusion name) over uniform
    (resize.thenMap start) goal fits
  refine ⟨chosen, ?_, atGoal⟩
  apply Map.equal_of_apply_eq
  intro d point
  obtain ⟨prior, rfl⟩ := intoLiftedImage_surjective name d point
  exact congrArg (fun map => map.apply prior) atName

abbrev uniform := resolution_uniform (inclusion name)

theorem small (smallA : Small.{u} A) : Small.{u} (refined name).total :=
  resolution_small (inclusion name)
    (fun d => SmallAt.of_injective Subtype.val (fun _ _ same => Subtype.ext same) (smallA d)) smallA

end

end NatCubical.Glue.Sections.SignatureNativeNameImageCover
