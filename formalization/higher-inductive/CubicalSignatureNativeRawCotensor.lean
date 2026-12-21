import CubicalSignatureNativeGuardRelativeAlgebraMaps

namespace NatCubical.Glue.Sections.SignatureNativeRawCotensor

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePointedChoiceFilling (Cube maps postcompose)
open SignatureNativePrefixRelativeMapSpaces (Space)
open SignatureNativePrefixRecursiveCellTower (Object Move)
open SignatureNativeRecursiveAlgebraMapSpaces (composeCube constantCube)
open PrincipalMatching.DecodedConstructors.RepresentableSeedCubes (cubeParameters)

universe u

noncomputable section

variable {A : Context.{u}} (d : Nat)

private abbrev Clock := cubeParameters.{u+1} d

private def stationary : Map A (maps (Clock d) A) where
  apply point := ⟨fun site => (nameMap point).apply site.2, fun site sub => (nameMap point).natural site.2 sub⟩
  natural point sub := Map.equal_of_apply_eq fun site =>
    congrArg (fun f => f.apply site.2) (nameMap_restrict point sub).symm

/-- The cotensor in the raw slice uses the actual exterior cube and the
    whole maps over each stationary base value. -/
def power (Y : Object A) : Object A :=
  ⟨(postcompose (Clock d) Y.project).pullback (stationary d),
    (postcompose (Clock d) Y.project).pullbackProjection (stationary d)⟩

variable (Y : Object A)

def evaluation : (Space (power d Y).project Y.project).At d where
  val := {
    apply {e} point := point.1.val.2.apply (⟨point.2⟩, genericCube e)
    natural {e f} point sub := (point.1.val.2.natural (⟨point.2⟩, genericCube e) sub).trans
      (congrArg (fun tick => point.1.val.2.apply (⟨(representable d).restrict point.2 sub⟩, tick)) (Russell.generic_restrict sub)) }
  property := Map.equal_of_apply_eq fun {e} point => by
    have based := congrArg (fun cube => cube.apply (⟨point.2⟩, genericCube e)) point.1.property
    change Y.project.apply (point.1.val.2.apply (⟨point.2⟩, genericCube e)) = (nameMap point.1.val.1).apply (genericCube e) at based
    exact based.trans (nameMap_generic point.1.val.1)

variable {X : Object A}

def name (cube : (Space X.project Y.project).At d) : Move X (power d Y) where
  val := {
    apply point := ⟨(X.project.apply point, ⟨fun site => cube.val.apply ((nameMap point).apply site.2, site.1.down),
      fun site sub => (cube.val.natural ((nameMap point).apply site.2, site.1.down) sub).trans
        (congrArg (fun x => cube.val.apply (x, (representable d).restrict site.1.down sub)) ((nameMap point).natural site.2 sub))⟩),
      Map.equal_of_apply_eq fun site =>
        (congrArg (fun map => map.apply ((nameMap point).apply site.2, site.1.down)) cube.property).trans
          (congrArg (fun f => f.apply site.2) (nameMap_natural X.project point))⟩
    natural point sub := Subtype.ext (Prod.ext (X.project.natural point sub)
      (Map.equal_of_apply_eq fun site => congrArg (fun x => cube.val.apply (x, site.1.down))
        (congrArg (fun f => f.apply site.2) (nameMap_restrict point sub).symm))) }
  property := rfl

def read (map : Move X (power d Y)) : (Space X.project Y.project).At d :=
  composeCube (constantCube d map) (evaluation d Y)

theorem read_name (cube : (Space X.project Y.project).At d) : read d Y (name d Y cube) = cube := by
  apply Subtype.ext
  apply Map.equal_of_apply_eq
  intro e site
  change cube.val.apply ((nameMap site.1).apply (genericCube e), site.2) = cube.val.apply site
  exact congrArg (fun x => cube.val.apply (x, site.2)) (nameMap_generic site.1)

theorem name_read (map : Move X (power d Y)) : name d Y (read d Y map) = map := by
  apply Subtype.ext
  apply Map.equal_of_apply_eq
  intro e point
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · change X.project.apply point = (map.val.apply point).val.1
    exact (congrArg (fun f => f.apply point) map.property).symm
  · apply Map.equal_of_apply_eq
    rintro r ⟨clock, outer⟩
    induction outer using Quot.inductionOn with
    | _ outer =>
      have reads := congrArg (fun p => p.val.2.apply (clock, genericCube r)) (map.val.natural point outer)
      change (map.val.apply (X.total.restrict point outer)).val.2.apply (clock, genericCube r) =
        (map.val.apply point).val.2.apply (clock, Quot.mk _ outer)
      have past : ((power d Y).total.restrict (map.val.apply point) outer).val.2.apply (clock, genericCube r) =
          (map.val.apply point).val.2.apply (clock, Quot.mk _ outer) :=
        congrArg (fun time => (map.val.apply point).val.2.apply (clock, time)) (by
          change Quot.mk _ (outer.thenDo CubeSub.identity) = Quot.mk _ outer
          rw [cube_right_identity])
      exact reads.symm.trans past

theorem read_injective : Function.Injective (read (X := X) d Y) := by
  intro first next same
  exact (name_read d Y first).symm.trans ((congrArg (name d Y) same).trans (name_read d Y next))

theorem evaluation_read : read d Y (Move.id (power d Y)) = evaluation d Y := rfl

theorem read_then {W : Object A} (earlier : Move W X) (map : Move X (power d Y)) :
    read d Y (earlier.thenDo map) = (SignatureNativeGuardRelativeAlgebraMaps.pre earlier).apply (read d Y map) := rfl

end
end NatCubical.Glue.Sections.SignatureNativeRawCotensor
