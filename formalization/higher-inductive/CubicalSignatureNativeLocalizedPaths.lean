import CubicalSignatureNativeLocalizedFillerEvaluation
import CubicalSignatureNativeOrdinaryPathUniformity

namespace NatCubical.Glue.Sections.SignatureNativeLocalizedPaths

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixArityLimits (pathShape pathMorphism endpointMorphism)
open SignatureNativeResolutionLocalization (Roof Uniform shapes localized includeMaps)
open SignatureNativeOrdinaryPathUniformity (pathUniform)
open SignatureNativeLocalizedFillerEvaluation (evaluateLocalized transport)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Inverse)
open GuardedCarrierReflection

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {S T : Shape P}

def pathsFunctor (P : Paths carrier) : Functor (shapes P) (shapes P) where
  obj := pathShape
  map := pathMorphism
  map_id _ := Morphism.ext (funext fun _ => Map.equal_of_apply_eq fun _ => rfl)
  map_comp _ _ := Morphism.ext (funext fun _ => Map.equal_of_apply_eq fun _ => rfl)

def pathsLocalized (P : Paths carrier) : Functor (localized P) (localized P) :=
  Localization.descend (D := shapes P) Uniform ((pathsFunctor P).comp (includeMaps P))
    (fun move uniform => Localization.inverts (D := shapes P) Uniform (pathMorphism move)
      (fun X => ⟨pathUniform (move.map X) (Classical.choice (uniform X))⟩))

/-- Apply the full path operation to the actual resolution and its read.
The projection is still uniformly liftable. -/
def pathsRoof (roof : Roof S T) : Roof (pathShape S) (pathShape T) where
  resolution := ⟨pathShape roof.resolution.arity, pathMorphism roof.resolution.toArgument,
    fun X => pathUniform (roof.resolution.toArgument.map X) (roof.resolution.uniform X)⟩
  read := pathMorphism roof.read

theorem paths_reads (roof : Roof S T) :
    (pathsLocalized P).map roof.localizedMap = (pathsRoof roof).localizedMap := rfl

/-- At the actual mapping-path model the whole motion reads the localized
path operation. This compares maps into the full path presheaf. -/
theorem motion_reads (roof : Roof S T) {X Y : C.Obj} (arrow : C.Hom X Y) :
    Carrier.thenDo ((evaluateLocalized (P arrow).apex).map roof.localizedMap) (Carrier.graph (T.motion arrow)) =
    Carrier.thenDo (Carrier.graph (S.motion arrow)) ((evaluateLocalized Y).map (pathsRoof roof).localizedMap) :=
  transport roof (pathsRoof roof) (S.motion arrow) (T.motion arrow) (roof.resolution.arity.motion arrow)
    (roof.resolution.toArgument.preserves arrow) (roof.read.preserves arrow)

theorem paths_direct (map : Morphism S T) :
    (pathsLocalized P).map ((includeMaps P).map map) = (includeMaps P).map (pathMorphism map) := rfl

private theorem endpoint_square (map : Morphism S T) (side : Bool) :
    (pathMorphism map).thenMap (endpointMorphism T side) = (endpointMorphism S side).thenMap map :=
  Morphism.ext (funext fun X => Map.equal_of_apply_eq fun cube => (map.map X).natural cube (BoundSides.CubeSub.close side))

/-- Reading either original signed face commutes with the localized
evaluation of a whole path, for every strict roof. -/
theorem paths_face (roof : Roof S T) (side : Bool) :
    (localized P).thenDo (pathsRoof roof).localizedMap ((includeMaps P).map (endpointMorphism T side)) =
    (localized P).thenDo ((includeMaps P).map (endpointMorphism S side)) roof.localizedMap := by
  let L := includeMaps P
  let E := localized P
  let invert : ∀ {A D : Shape P} (move : Morphism A D), Uniform move → Inverse (E := E) (L.map move) :=
    @Localization.inverts (shapes P) Uniform
  let path := pathsRoof roof
  have before :
      E.thenDo (L.map path.resolution.toArgument) (L.map (endpointMorphism S side)) =
      E.thenDo (L.map (endpointMorphism roof.resolution.arity side)) (L.map roof.resolution.toArgument) :=
    (L.map_comp _ _).symm.trans ((congrArg L.map (endpoint_square roof.resolution.toArgument side)).trans (L.map_comp _ _))
  have after :
      E.thenDo (L.map path.read) (L.map (endpointMorphism T side)) =
      E.thenDo (L.map (endpointMorphism roof.resolution.arity side)) (L.map roof.read) :=
    (L.map_comp _ _).symm.trans ((congrArg L.map (endpoint_square roof.read side)).trans (L.map_comp _ _))
  have reached := Roof.after_argument L invert path
  have original := Roof.after_argument L invert roof
  have first := (E.assoc (L.map path.resolution.toArgument) path.localizedMap (L.map (endpointMorphism T side))).symm.trans
    (congrArg (fun move => E.thenDo move (L.map (endpointMorphism T side))) reached)
  have next := (E.assoc (L.map path.resolution.toArgument) (L.map (endpointMorphism S side)) roof.localizedMap).symm.trans
    ((congrArg (fun move => E.thenDo move roof.localizedMap) before).trans
      ((E.assoc _ _ _).trans (congrArg (E.thenDo (L.map (endpointMorphism roof.resolution.arity side))) original)))
  exact Inverse.cancel_left (invert path.resolution.toArgument (fun X => ⟨path.resolution.uniform X⟩))
    (first.trans (after.trans next.symm))

/-- Iterate complete path evaluation without forgetting any cubical axis. -/
def iterShape : Nat → Shape P → Shape P
  | 0, base => base
  | rank + 1, base => pathShape (iterShape rank base)

def iterRoof (roof : Roof S T) : (rank : Nat) → Roof (iterShape rank S) (iterShape rank T)
  | 0 => roof
  | rank + 1 => pathsRoof (iterRoof roof rank)

def iterMap (P : Paths carrier) : (rank : Nat) → {S T : Shape P} → (localized P).Hom S T →
    (localized P).Hom (iterShape rank S) (iterShape rank T)
  | 0, _, _, map => map
  | rank + 1, _, _, map => (pathsLocalized P).map (iterMap P rank map)

/-- At every depth the induced arrow is represented by the iterated
whole-path roof, with each projection still uniformly liftable. -/
theorem iterPaths_reads (roof : Roof S T) (rank : Nat) :
    iterMap P rank roof.localizedMap = (iterRoof roof rank).localizedMap := by
  induction rank with
  | zero => rfl
  | succ rank ih => exact (congrArg (pathsLocalized P).map ih).trans (paths_reads (iterRoof roof rank))

end
end NatCubical.Glue.Sections.SignatureNativeLocalizedPaths
