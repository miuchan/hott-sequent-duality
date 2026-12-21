import CubicalSignatureNativePrefixRecursiveCellTower
import CubicalPresheafFilling

namespace NatCubical.Glue.Sections.SignatureNativeRelativeKanBoxArity

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower (Object Move)
open SignatureNativePrefixLoopPairLifting (Mono)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths (paths)

universe u

noncomputable section

variable {A : Context.{u}} (X : Object A)

private theorem pull_identity {d : Nat} (box : Box X.project d) : box.pull CubeSub.identity = box := by
  apply Box.ext_components
  · change A.restrict box.parameter (CubeSub.identity : CubeSub d d).lift = box.parameter
    rw [cube_lift_identity, A.identity]
  · apply Extent.ext_holds
    intro e probe
    change box.extent.holds (CubeSub.identity.thenDo probe) ↔ box.extent.holds probe
    rw [cube_left_identity]
  · exact X.total.identity box.cap
  · intro e probe before after
    exact box.side.value_congr (cube_left_identity probe) before after

/-- The original admissible relative boxes form a small presheaf. A cube
    keeps the whole parameter line, cap and side at every active probe. -/
def boxes : Context.{u} where
  At d := {box : Box X.project d // Cofibrations.original.allows box.extent}
  restrict cube sub := ⟨cube.val.pull sub, Cofibrations.original.pull cube.property sub⟩
  identity cube := Subtype.ext (pull_identity X cube.val)
  compose cube sub next := Subtype.ext (cube.val.pull_compose sub next)
  congruent := fun {_ _} cube {_ _} same => Subtype.ext (cube.val.pull_congruent same)

def line : Map (boxes X) (paths A) := ⟨fun box => box.val.parameter, fun _ _ => rfl⟩

variable {X Y Z : Object A} (change : Move X Y)

private theorem commutes {d : Nat} (cube : X.total.At d) : Y.project.apply (change.val.apply cube) = X.project.apply cube :=
  congrArg (fun map => map.apply cube) change.property

/-- Slice maps transport the actual cap and all side lines, leaving the
    admissible face and parameter line literally unchanged. -/
def map : Map (boxes X) (boxes Y) where
  apply cube := ⟨cube.val.map change.val (commutes change), cube.property⟩
  natural cube sub := Subtype.ext (cube.val.map_pull change.val (commutes change) sub)

theorem map_id (X : Object A) : map (Move.id X) = Map.identityMap _ :=
  Map.equal_of_apply_eq fun _ => Subtype.ext (Box.ext_components rfl rfl rfl (fun _ _ _ => rfl))

theorem map_comp (next : Move Y Z) : map (change.thenDo next) = (map change).thenMap (map next) :=
  Map.equal_of_apply_eq fun _ => Subtype.ext (Box.ext_components rfl rfl rfl (fun _ _ _ => rfl))

private theorem same_side {d e : Nat} {first next : Box Y.project d} (named : first = next)
    (probe : CubeSub d e) (old : first.extent.holds probe) (new : next.extent.holds probe) :
    first.side.value probe old = next.side.value probe new := by
  cases named
  rfl

theorem map_mono (mono : Mono change.val) : Mono (map change) := by
  intro d first next same
  apply Subtype.ext
  have named := congrArg Subtype.val same
  apply Box.ext_components (left := first.val) (right := next.val)
    (congrArg (fun value : Box Y.project d => value.parameter) named)
    (congrArg (fun value : Box Y.project d => value.extent) named)
  · exact mono d (congrArg Box.cap named)
  · intro e probe old new
    exact mono (e+1) (same_side named probe old new)

end
end NatCubical.Glue.Sections.SignatureNativeRelativeKanBoxArity
