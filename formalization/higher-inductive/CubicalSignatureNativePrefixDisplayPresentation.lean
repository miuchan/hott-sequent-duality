import CubicalSignatureNativePrefixEndpointTotals
import CubicalSignatureNativeDependentSortDisplays

namespace NatCubical.Glue.Sections.SignatureNativePrefixDisplayPresentation

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism indices totals)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions total projection)
open SignatureNativeDependentSortDisplays (fibrant iso unpack_projection)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open CubicalMaps (Iso)
open BrownMappingPaths (applyPaths)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {A S : Shape P} (over : Morphism A S)

/-- A chosen small display presents an existing evaluated projection
    with an objectwise isomorphism over its original base. -/
structure Presentation where
  family : ∀ X, Fibrant.{u+1,u} (S.space X)
  read : ∀ X, Iso (family X).family.total (A.space X)
  over : ∀ X, (read X).forward.thenMap (over.map X) = (family X).family.projection

variable {over} (display : Presentation over)

namespace Presentation

theorem backward_over (X : C.Obj) :
    (display.read X).backward.thenMap (display.family X).family.projection = over.map X := by
  apply Map.equal_of_apply_eq
  intro d point
  exact (congrArg (fun map => map.apply ((display.read X).backward.apply point)) (display.over X)).symm.trans
    (congrArg (over.map X).apply ((display.read X).forward_backward point))

private def move {X Y : C.Obj} (f : C.Hom X Y) :
    FamilyMap (display.family X).family.projection (display.family Y).family.projection (S.change f) where
  value := ((display.read X).forward.thenMap (A.change f)).thenMap (display.read Y).backward
  over point :=
    (congrArg (fun map => map.apply ((A.change f).apply ((display.read X).forward.apply point)))
      (display.backward_over Y)).trans
      ((congrArg (fun map => map.apply ((display.read X).forward.apply point)) (over.natural f)).symm.trans
        (congrArg (S.change f).apply (congrArg (fun map => map.apply point) (display.over X))))

/-- The actual strict fibre arrows are transported from the original
    evaluated projection by its two naming maps. -/
def endpoint : Endpoint S where
  family := display.family
  change f := display.move f
  map_id X := Map.equal_of_apply_eq fun point => by
    let original := (display.read X).forward.apply point
    change (display.read X).backward.apply ((A.change (C.id X)).apply original) = point
    exact (congrArg (fun map => (display.read X).backward.apply (map.apply original))
        (A.change_id X)).trans ((display.read X).backward_forward point)
  map_comp {X Y Z} f g := Map.equal_of_apply_eq fun point => by
    let original := (display.read X).forward.apply point
    let middle := (A.change f).apply original
    change (display.read Z).backward.apply ((A.change (C.thenDo f g)).apply original) =
      (display.read Z).backward.apply ((A.change g).apply ((display.read Y).forward.apply ((display.read Y).backward.apply middle)))
    exact (congrArg (fun map => (display.read Z).backward.apply (map.apply original)) (A.change_comp f g)).trans
      (congrArg (fun name => (display.read Z).backward.apply ((A.change g).apply name))
        ((display.read Y).forward_backward middle)).symm

private def trajectory {X Y : C.Obj} (f : C.Hom X Y) :=
  ((display.read (P f).apex).forward.thenMap (A.motion f)).thenMap (applyPaths (display.read Y).backward)

/-- The chosen small display uses the original total's whole trajectory
    in its own payload coordinates. -/
def motions : Motions display.endpoint where
  value := display.trajectory
  projects {X Y} f := by
    apply Map.equal_of_apply_eq
    intro d point
    let original := (display.read (P f).apex).forward.apply point
    exact (congrArg (fun map => map.apply ((A.motion f).apply original)) (display.backward_over Y)).trans
      ((congrArg (fun map => map.apply original) (over.preserves f)).symm.trans
        (congrArg (S.motion f).apply (congrArg (fun map => map.apply point) (display.over (P f).apex))))
  lower {X Y} f := by
    apply Map.equal_of_apply_eq
    intro d point
    let original := (display.read (P f).apex).forward.apply point
    let cap := (A.change (P f).left).apply original
    exact ((display.read Y).backward.natural ((A.motion f).apply original) (CubeSub.close false)).trans
      ((congrArg (display.read Y).backward.apply (congrArg (fun map => map.apply original) (A.motion_lower f))).trans
        (congrArg (fun value => (display.read Y).backward.apply ((A.change f).apply value))
          ((display.read X).forward_backward cap).symm))
  upper {_ Y} f := by
    apply Map.equal_of_apply_eq
    intro d point
    let original := (display.read (P f).apex).forward.apply point
    exact ((display.read Y).backward.natural ((A.motion f).apply original) (CubeSub.close true)).trans
      (congrArg (display.read Y).backward.apply (congrArg (fun map => map.apply original) (A.motion_upper f)))
  graph {X Y} f := by
    apply Map.equal_of_apply_eq
    intro d point
    let original := (display.read X).forward.apply point
    let drawn := (A.change (P f).graph).apply original
    exact (congrArg (fun value => (display.read Y).backward.apply ((A.motion f).apply value))
        ((display.read (P f).apex).forward_backward drawn)).trans
      ((congrArg (display.read Y).backward.apply (congrArg (fun map => map.apply original) (A.motion_graph f))).trans
        ((display.read Y).backward.natural ((A.change f).apply original) CubeSub.weaken).symm)

abbrev packed := total display.endpoint display.motions

def unpack : Morphism display.packed A where
  map X := (display.read X).forward
  natural {_ Y} _ := Map.equal_of_apply_eq fun _ => ((display.read Y).forward_backward _).symm
  preserves {_ Y} _ := Map.equal_of_apply_eq fun _ => ((display.read Y).forward_backward _).symm

def pack : Morphism A display.packed where
  map X := (display.read X).backward
  natural {X _} f := Map.equal_of_apply_eq fun point =>
    congrArg (fun value => (display.read _).backward.apply ((A.change f).apply value)) ((display.read X).forward_backward point)
  preserves {_ Y} f := Map.equal_of_apply_eq fun point =>
    congrArg (fun value => (display.read Y).backward.apply ((A.motion f).apply value))
      ((display.read (P f).apex).forward_backward point)

theorem pack_unpack : display.pack.thenMap display.unpack = Morphism.id A :=
  Morphism.ext (funext fun X => Map.equal_of_apply_eq (display.read X).forward_backward)

theorem unpack_pack : display.unpack.thenMap display.pack = Morphism.id display.packed :=
  Morphism.ext (funext fun X => Map.equal_of_apply_eq (display.read X).backward_forward)

theorem unpack_projection : display.unpack.thenMap over = projection display.endpoint display.motions :=
  Morphism.ext (funext display.over)

end Presentation

/-- The active native dependent carrier itself gives such a presentation,
    including all of its original model maps, Kan operations and motion. -/
def native (P : Paths carrier) : Presentation (SignatureNativePrefixExpressions.projection P) where
  family X := fibrant (carrier.obj X)
  read X := iso (carrier.obj X)
  over X := unpack_projection (carrier.obj X)

end
end NatCubical.Glue.Sections.SignatureNativePrefixDisplayPresentation
