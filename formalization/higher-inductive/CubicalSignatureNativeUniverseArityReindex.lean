import CubicalSignatureNativeCodeLineMatchingReindex
import CubicalSignatureNativeMixedPrefixes

namespace NatCubical.Glue.Sections.SignatureNativeUniverseArityReindex

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixUniverseModels (Model Arrow category matchingMap matchingTarget)
open SignatureNativeCodeLineMatchingReindex (reindexArrow reindexMatchingIso)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open CubicalMaps (Iso)
open BrownDenominators (UniformFillers)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {D S : Shape P.paths} (arity : Morphism D S)

/-- Reindex the small displayed family at the actual new arity, keeping
    its original chosen Kan structure through the Cartesian inclusion. -/
def model (X : Model S) : Model D := ⟨X.old, X.family.reindex (arity.map X.old)⟩

def displayRead (X : Model S) : FamilyMap (model arity X).projection X.projection (arity.map X.old) :=
  X.family.family.reindexFamilyMap (arity.map X.old)

def includeLift (X : Model S) : (displayRead arity X).Lift :=
  X.family.family.reindexLift (arity.map X.old)

variable {X Y Z : Model S}

def map (f : Arrow X Y) : Arrow (model arity X) (model arity Y) :=
  ⟨f.old, reindexArrow f.value (arity.map X.old) (arity.map Y.old) (D.change f.old) (arity.natural f.old)⟩

theorem map_reads (f : Arrow X Y) :
    (map arity f).value.value.thenMap (displayRead arity Y).value =
      (displayRead arity X).value.thenMap f.value.value :=
  Map.equal_of_apply_eq fun point =>
    SignatureNativeCodeLineMatchingReindex.reads f.value _ _ _ (arity.natural f.old) point

theorem map_id (X : Model S) : map arity (Arrow.id X) = Arrow.id (model arity X) := by
  refine Arrow.ext ?_ ?_
  · rfl
  apply Map.equal_of_apply_eq
  intro d point
  apply (includeLift arity X).ext
  · exact ((map arity (Arrow.id X)).value.over point).trans
      (congrArg (fun read => read.apply point.1) (D.change_id X.old))
  · exact congrArg (fun m => m.apply point) (map_reads arity (Arrow.id X))

theorem map_then (f : Arrow X Y) (g : Arrow Y Z) :
    map arity (f.thenMap g) = (map arity f).thenMap (map arity g) := by
  refine Arrow.ext ?_ ?_
  · rfl
  apply Map.equal_of_apply_eq
  intro d point
  apply (includeLift arity Z).ext
  · exact ((map arity (f.thenMap g)).value.over point).trans
      (((congrArg (fun read => read.apply point.1) (D.change_comp f.old g.old)).trans
        (congrArg (D.change g.old).apply ((map arity f).value.over point).symm)).trans
        ((map arity g).value.over ((map arity f).value.value.apply point)).symm)
  · exact (congrArg (fun m => m.apply point) (map_reads arity (f.thenMap g))).trans
      ((congrArg g.value.value.apply (congrArg (fun m => m.apply point) (map_reads arity f)).symm).trans
        (congrArg (fun m => m.apply ((map arity f).value.value.apply point)) (map_reads arity g)).symm)

/-- A native arity change acts on the actual models and strict whole
    family maps. -/
def functor : Functor (category S) (category D) where
  obj := model arity
  map := map arity
  map_id := map_id arity
  map_comp := map_then arity

/-- The new matching request is exactly the original one over the
    changed earlier argument. -/
def matchingChart (f : Arrow X Y) :
    Iso (matchingTarget (map arity f)) ((arity.map X.old).pullback (S.change f.old |>.pullbackForget Y.projection)) :=
  reindexMatchingIso (arity.map X.old) (arity.map Y.old) (D.change f.old) (arity.natural f.old)

/-- Original relative matching fills survive actual arity restriction. -/
def matchingUniform (f : Arrow X Y)
    (mark : UniformFillers (over := matchingMap f) Cofibrations.original) :
    UniformFillers (over := matchingMap (map arity f)) Cofibrations.original :=
  SignatureNativeCodeLineMatchingReindex.uniform f.value _ _ _ (arity.natural f.old) mark

theorem marked (f : Arrow X Y) (mark : (P.adjoinUniverse S).Marked f) :
    (P.adjoinUniverse D).Marked (map arity f) :=
  ⟨mark.1, mark.2.elim fun fills => ⟨matchingUniform arity f fills⟩⟩

end
end NatCubical.Glue.Sections.SignatureNativeUniverseArityReindex
