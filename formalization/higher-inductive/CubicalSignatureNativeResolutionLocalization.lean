import CubicalSignatureNativePrefixSharedResolutions
import CubicalSignatureGuardedCarrierReflection

namespace NatCubical.Glue.Sections.SignatureNativeResolutionLocalization

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixArityLimits (pullback left right square)
open SignatureNativePrefixSharedResolutions (Resolution)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open RoofLocalization (Functor Inverse)
open GuardedCarrierReflection

universe u x y a b

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} (P : Paths carrier)

/-- Evaluated arities and maps preserving both model arrows and their complete motions. -/
def shapes : SortCategory where
  Obj := Shape P
  Hom := Morphism
  id := Morphism.id
  thenDo := Morphism.thenMap
  id_then _ := Morphism.ext (funext fun _ => Map.equal_of_apply_eq fun _ => rfl)
  then_id _ := Morphism.ext (funext fun _ => Map.equal_of_apply_eq fun _ => rfl)
  assoc _ _ _ := Morphism.ext (funext fun _ => Map.equal_of_apply_eq fun _ => rfl)

variable {P} {S T U : Shape P}

def Uniform (map : Morphism T S) : Prop :=
  ∀ X, Nonempty (UniformFillers (over := map.map X) Cofibrations.original)

abbrev localized (P : Paths carrier) := Localization.category (D := shapes P) Uniform

abbrev includeMaps (P : Paths carrier) := Localization.includeMaps (D := shapes P) Uniform

/-- Change the argument of a resolution by an actual strict arity map.
The new projection carries original uniform lifts at every model. -/
def reindex (resolution : Resolution S) (change : Morphism T S) : Resolution T where
  arity := pullback change resolution.toArgument
  toArgument := left change resolution.toArgument
  uniform X := (resolution.uniform X).pullback (change.map X)

/-- Successive choices may depend on all previously chosen fillers. -/
def extend (first : Resolution S) (next : Resolution first.arity) : Resolution S where
  arity := next.arity
  toArgument := next.toArgument.thenMap first.toArgument
  uniform X := (next.uniform X).compose (first.uniform X)

structure Roof (S T : Shape P) where
  resolution : Resolution S
  read : Morphism resolution.arity T

namespace Roof

def direct (map : Morphism S T) : Roof S T :=
  ⟨⟨S, Morphism.id S, fun X => UniformFillers.identity (S.space X) Cofibrations.original⟩, map⟩

def compose (first : Roof S T) (next : Roof T U) : Roof S U :=
  ⟨extend first.resolution (reindex next.resolution first.read),
    (right first.read next.resolution.toArgument).thenMap next.read⟩

section Interpret

variable {D : SortCategory.{a,b}} (F : Functor (shapes P) D)
  (inverts : ∀ {L R : Shape P} (map : Morphism L R), Uniform map → Inverse (F.map map))

abbrev interpretation (roof : Roof S T) : D.Hom (F.obj S) (F.obj T) :=
  D.thenDo (inverts roof.resolution.toArgument (fun X => ⟨roof.resolution.uniform X⟩)).inv (F.map roof.read)

theorem after_argument (roof : Roof S T) :
    D.thenDo (F.map roof.resolution.toArgument) (roof.interpretation F inverts) = F.map roof.read :=
  (D.assoc _ _ _).symm.trans ((congrArg (fun map => D.thenDo map (F.map roof.read))
    (inverts roof.resolution.toArgument (fun X => ⟨roof.resolution.uniform X⟩)).forward_inv).trans (D.id_then _))

theorem unique (roof : Roof S T) (value : D.Hom (F.obj S) (F.obj T))
    (reads : D.thenDo (F.map roof.resolution.toArgument) value = F.map roof.read) :
    value = roof.interpretation F inverts :=
  Inverse.cancel_left (inverts roof.resolution.toArgument (fun X => ⟨roof.resolution.uniform X⟩))
    (reads.trans (roof.after_argument F inverts).symm)

theorem direct_reads (map : Morphism S T) : (direct map).interpretation F inverts = F.map map := by
  symm
  apply unique F inverts
  change D.thenDo (F.map (Morphism.id S)) (F.map map) = F.map map
  exact (congrArg (fun entry => D.thenDo entry (F.map map)) (F.map_id S)).trans (D.id_then _)

/-- A refinement that retains the original argument and reading represents
the same localized map. No lifting structure is needed on the refinement. -/
theorem refine_reads (first next : Roof S T)
    (common : Morphism first.resolution.arity next.resolution.arity)
    (base : common.thenMap next.resolution.toArgument = first.resolution.toArgument)
    (read : common.thenMap next.read = first.read) :
    first.interpretation F inverts = next.interpretation F inverts := by
  symm
  apply unique F inverts
  rw [← base]
  exact (congrArg (fun map => D.thenDo map (next.interpretation F inverts)) (F.map_comp _ _)).trans
    ((D.assoc _ _ _).trans ((congrArg (D.thenDo (F.map common)) (next.after_argument F inverts)).trans
      ((F.map_comp _ _).symm.trans (congrArg F.map read))))

/-- Pullback composition reads as categorical composition, so a later
evaluation can inspect the entire value computed by an earlier evaluation. -/
theorem compose_reads (first : Roof S T) (next : Roof T U) :
    (first.compose next).interpretation F inverts =
      D.thenDo (first.interpretation F inverts) (next.interpretation F inverts) := by
  symm
  apply unique F inverts
  let l := left first.read next.resolution.toArgument
  let r := right first.read next.resolution.toArgument
  have compare : l.thenMap first.read = r.thenMap next.resolution.toArgument :=
    Morphism.ext (funext (square first.read next.resolution.toArgument))
  change D.thenDo (F.map (l.thenMap first.resolution.toArgument))
    (D.thenDo (first.interpretation F inverts) (next.interpretation F inverts)) = F.map (r.thenMap next.read)
  calc
    _ = D.thenDo (F.map l) (D.thenDo (F.map first.resolution.toArgument)
          (D.thenDo (first.interpretation F inverts) (next.interpretation F inverts))) :=
        (congrArg (fun map => D.thenDo map _) (F.map_comp _ _)).trans (D.assoc _ _ _)
    _ = D.thenDo (F.map l) (D.thenDo (F.map first.read) (next.interpretation F inverts)) :=
        congrArg (D.thenDo (F.map l)) ((D.assoc _ _ _).symm.trans
          (congrArg (fun map => D.thenDo map _) (first.after_argument F inverts)))
    _ = D.thenDo (F.map (r.thenMap next.resolution.toArgument)) (next.interpretation F inverts) :=
        (D.assoc _ _ _).symm.trans (congrArg (fun map => D.thenDo map _)
          ((F.map_comp _ _).symm.trans (congrArg F.map compare)))
    _ = F.map (r.thenMap next.read) :=
        (congrArg (fun map => D.thenDo map _) (F.map_comp _ _)).trans ((D.assoc _ _ _).trans
          ((congrArg (D.thenDo (F.map r)) (next.after_argument F inverts)).trans (F.map_comp _ _).symm))

/-- A read already prescribed on the original argument descends exactly. -/
theorem prescribed (roof : Roof S T) (map : Morphism S T)
    (onResolution : roof.read = roof.resolution.toArgument.thenMap map) :
    roof.interpretation F inverts = F.map map := by
  symm
  apply unique F inverts
  exact (F.map_comp _ _).symm.trans (congrArg F.map onResolution.symm)

theorem postcompose (roof : Roof S T) (next : Morphism T U) :
    D.thenDo (roof.interpretation F inverts) (F.map next) =
      (⟨roof.resolution, roof.read.thenMap next⟩ : Roof S U).interpretation F inverts := by
  apply unique F inverts
  exact (D.assoc _ _ _).symm.trans ((congrArg (fun map => D.thenDo map (F.map next))
    (roof.after_argument F inverts)).trans (F.map_comp _ _).symm)

end Interpret

/-- The canonical class in the typed-word localization of evaluated arities. -/
def localizedMap (roof : Roof S T) : (localized P).Hom S T :=
  roof.interpretation (includeMaps P) (Localization.inverts (D := shapes P) Uniform)

theorem localized_compose (first : Roof S T) (next : Roof T U) :
    (first.compose next).localizedMap = (localized P).thenDo first.localizedMap next.localizedMap :=
  compose_reads (includeMaps P) (Localization.inverts (D := shapes P) Uniform) first next

theorem localized_prescribed (roof : Roof S T) (map : Morphism S T)
    (onResolution : roof.read = roof.resolution.toArgument.thenMap map) :
    roof.localizedMap = (includeMaps P).map map :=
  prescribed (includeMaps P) (Localization.inverts (D := shapes P) Uniform) roof map onResolution

theorem localized_postcompose (roof : Roof S T) (next : Morphism T U) :
    (localized P).thenDo roof.localizedMap ((includeMaps P).map next) =
      (⟨roof.resolution, roof.read.thenMap next⟩ : Roof S U).localizedMap :=
  postcompose (includeMaps P) (Localization.inverts (D := shapes P) Uniform) roof next

end Roof

end
end NatCubical.Glue.Sections.SignatureNativeResolutionLocalization
