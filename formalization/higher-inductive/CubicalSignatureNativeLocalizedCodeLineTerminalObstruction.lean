import CubicalSignatureNativePrefixCodeLineTerminalObstruction
import CubicalSignatureNativeMixedCodeLineExtension

namespace NatCubical.Glue.Sections.SignatureNativeLocalizedCodeLineTerminalObstruction

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Inverse)
open GuardedCarrierReflection.Localization (descend)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixCodeLineModels (Model Arrow category)
open SignatureNativePrefixCodeLineTerminalObstruction
  (base endpoints Supports supports_along vertex_support vertexLine no_model_over_both)
open SignatureNativeUniverseRoofs (markedSection)

noncomputable section

abbrev Marks {X Y : Model endpoints} (arrow : Arrow X Y) :=
  SignatureNativeMixedCodeLineExtension.Marked (Prefix.native base) endpoints arrow

abbrev Localized := GuardedCarrierReflection.Localization.category (D := category endpoints) Marks

private def truths : SortCategory where
  Obj := Prop
  Hom first next := PLift (first → next)
  id _ := ⟨id⟩
  thenDo first next := ⟨next.down ∘ first.down⟩
  id_then _ := Subsingleton.elim _ _
  then_id _ := Subsingleton.elim _ _
  assoc _ _ _ := Subsingleton.elim _ _

private def support (side : Bool) : Functor (category endpoints) truths where
  obj line := Supports line.old side
  map arrow := ⟨supports_along arrow.native.old⟩
  map_id _ := @Subsingleton.elim (PLift (_ → _)) inferInstance _ _
  map_comp _ _ := @Subsingleton.elim (PLift (_ → _)) inferInstance _ _

private def supportInverse (side : Bool) {X Y : Model endpoints} (arrow : Arrow X Y) (mark : Marks arrow) :
    Inverse ((support side).map arrow) where
  inv := ⟨fun ⟨point, selected⟩ =>
    let lift := markedSection arrow.native.old.index mark.1.1
    ⟨lift.value.apply point, (congrArg ULift.down (lift.over point)).trans selected⟩⟩
  forward_inv := @Subsingleton.elim (PLift (_ → _)) inferInstance _ _
  inv_forward := @Subsingleton.elim (PLift (_ → _)) inferInstance _ _

/-- A localized native code-line arrow preserves which vertices of the
external two-point base are supported by its earlier model. -/
theorem supports_of_localized (side : Bool) {X Y : Model endpoints} (arrow : Localized.Hom X Y) :
    Supports X.old side → Supports Y.old side :=
  ((descend Marks (support side) (fun {_ _} move marked => supportInverse side move marked)).map arrow).down

/-- Inverting the original uniform matching marks still cannot give a
common receiving object to the two native realized lines. Consequently
this varying-prefix endpoint category does not become weakly terminal. -/
theorem no_weak_terminal_localized :
    ¬ ∃ target : Model endpoints, ∀ source : Model endpoints, Nonempty (Localized.Hom source target) := by
  rintro ⟨target, receives⟩
  obtain ⟨first⟩ := receives (vertexLine false)
  obtain ⟨last⟩ := receives (vertexLine true)
  exact no_model_over_both target
    ⟨supports_of_localized false first (vertex_support false), supports_of_localized true last (vertex_support true)⟩

end
end NatCubical.Glue.Sections.SignatureNativeLocalizedCodeLineTerminalObstruction
