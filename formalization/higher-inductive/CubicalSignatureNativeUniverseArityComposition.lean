import CubicalSignatureNativeUniverseArityReindex

namespace NatCubical.Glue.Sections.SignatureNativeUniverseArityComposition

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixUniverseModels (Model Arrow category)
open SignatureNativeUniverseArityReindex (model map displayRead includeLift map_reads functor)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Inverse Transformation)
open CubicalMaps (Iso)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {D E S : Shape P.paths}
  (first : Morphism D S) (next : Morphism E D)

private abbrev sequence := next.thenMap first
private abbrev direct (X : Model S) := model (sequence first next) X
private abbrev repeated (X : Model S) := model next (model first X)

variable (X : Model S)

/-- The chosen small families of direct and successive native arity
    reindexing agree, including their chosen composition. -/
theorem model_comp : direct first next X = repeated first next X :=
  congrArg (Model.mk X.old) (X.family.reindex_compose (first.map X.old) (next.map X.old)).symm

private theorem restriction_agrees {d e : Nat} (point : (direct first next X).total.At d)
    (sub : BoundSides.CubeSub d e) :
    HEq ((direct first next X).total.restrict point sub).2
      ((repeated first next X).total.restrict point sub).2 :=
  (X.family.family.reindex_restrict_heq ((sequence first next).map X.old) point.2 sub).trans
    (((X.family.family.reindex (first.map X.old)).reindex_restrict_heq (next.map X.old) point.2 sub).trans
      (X.family.family.reindex_restrict_heq (first.map X.old) point.2 sub)).symm

/-- The chart is the identity on each literal argument and small
    member, and conjugates the two chosen restrictions. -/
def compositorIso : Iso (direct first next X).total (repeated first next X).total where
  forward := ⟨fun point => ⟨point.1, point.2⟩, fun point sub => Sigma.ext rfl (restriction_agrees first next X point sub).symm⟩
  backward := ⟨fun point => ⟨point.1, point.2⟩, fun point sub => Sigma.ext rfl (restriction_agrees first next X point sub)⟩
  backward_forward _ := rfl
  forward_backward _ := rfl

def compositor : Arrow (direct first next X) (repeated first next X) where
  old := P.models.id X.old
  value := ⟨(compositorIso first next X).forward, fun point =>
    (congrArg (fun m => m.apply point.1) (E.change_id X.old)).symm⟩

def inverse : Inverse (E := category E) (compositor first next X) where
  inv :=
    { old := P.models.id X.old
      value := ⟨(compositorIso first next X).backward, fun point =>
        (congrArg (fun m => m.apply point.1) (E.change_id X.old)).symm⟩ }
  forward_inv := Arrow.ext (P.models.id_then _) rfl
  inv_forward := Arrow.ext (P.models.id_then _) rfl

theorem compositor_marked : (P.adjoinUniverse E).Marked (compositor first next X) :=
  (P.adjoinUniverse E).isoMarked (inverse first next X)

/-- The compositor reads the identical member in the original family. -/
theorem compositor_reads :
    ((compositor first next X).value.value.thenMap (displayRead next (model first X)).value).thenMap
      (displayRead first X).value = (displayRead (sequence first next) X).value :=
  rfl

private abbrev repeatedRead (X : Model S) :=
  (displayRead next (model first X)).value.thenMap (displayRead first X).value

variable {X Y : Model S} (f : Arrow X Y)

private theorem repeated_reads :
    (map next (map first f)).value.value.thenMap (repeatedRead first next Y) =
      (repeatedRead first next X).thenMap f.value.value :=
  (congrArg (fun m => m.thenMap (displayRead first Y).value) (map_reads next (map first f))).trans
    (congrArg (displayRead next (model first X)).value.thenMap (map_reads first f))

/-- The original whole-family map is strictly natural under the
    compositor, with both constituent arity changes retained. -/
theorem natural :
    (map (sequence first next) f).thenMap (compositor first next Y) =
      (compositor first next X).thenMap (map next (map first f)) := by
  refine Arrow.ext ((P.models.then_id f.old).trans (P.models.id_then f.old).symm) ?_
  let left := ((map (sequence first next) f).thenMap (compositor first next Y)).value.value
  let right := ((compositor first next X).thenMap (map next (map first f))).value.value
  have reads : left.thenMap (repeatedRead first next Y) = right.thenMap (repeatedRead first next Y) :=
    ((congrArg (map (sequence first next) f).value.value.thenMap (compositor_reads first next Y)).trans
      (map_reads (sequence first next) f)).trans
      (((congrArg (compositor first next X).value.value.thenMap (repeated_reads first next f)).trans
        (congrArg (fun m => m.thenMap f.value.value) (compositor_reads first next X))).symm)
  apply Map.equal_of_apply_eq
  intro d point
  have sameBase : (repeated first next Y).projection.apply (left.apply point) =
      (repeated first next Y).projection.apply (right.apply point) :=
    ((map (sequence first next) f).value.over point).trans
      ((map next (map first f)).value.over ((compositor first next X).value.value.apply point)).symm
  apply (includeLift next (model first Y)).ext sameBase
  apply (includeLift first Y).ext
  · exact congrArg (next.map Y.old).apply sameBase
  · exact congrArg (fun m => m.apply point) reads

/-- Composition of arbitrary evaluated arity changes gives a marked
    pointwise invertible natural comparison on actual native models. -/
def compare : Transformation (functor (sequence first next)) ((functor first).comp (functor next)) where
  component := compositor first next
  natural := natural first next

section Three

variable {H : Shape P.paths} (last : Morphism H E) (X : Model S)

/-- For three arbitrary evaluated arity changes, the two composites
    of the marked comparison have equal original whole-family maps. -/
theorem compositor_assoc :
    (compositor (next.thenMap first) last X).thenMap (map last (compositor first next X)) =
      (compositor first (last.thenMap next) X).thenMap (compositor next last (model first X)) := by
  refine Arrow.ext ?_ ?_
  · rfl
  apply Map.equal_of_apply_eq
  intro d point
  apply (includeLift last (repeated first next X)).ext
  · exact ((map last (compositor first next X)).value.over point).trans
      (congrArg (fun m => m.apply point.1) (H.change_id X.old))
  · exact congrArg (fun m => m.apply point) (map_reads last (compositor first next X))

end Three

end
end NatCubical.Glue.Sections.SignatureNativeUniverseArityComposition
