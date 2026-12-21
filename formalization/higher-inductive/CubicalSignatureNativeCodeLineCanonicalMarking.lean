import CubicalSignatureNativePrefixCodeLineCanonicalArrows
import CubicalSignatureNativeCodeLineSignedMatching
import CubicalSignatureNativeCodeLinePairedMatching

namespace NatCubical.Glue.Sections.SignatureNativeCodeLineCanonicalMarking

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixCylinders (cylinder)
open SignatureNativePrefixCodeLineCanonicalTables (model chart whole signedTable include_reads
  chart_base_forward chart_base_backward atSigned_low_name atSigned_high_name)
open SignatureNativePrefixCodeLineCanonicalArrows (into into_low into_high sectionFunctor)
open SignatureNativePrefixCodeLineTableMaps (map_unique)
open SignatureNativeCodeLineTableMatching (matching)
open SignatureNativeCodeLineSignedMatching (name_natural)
open SignatureNativeCodeLinePairedMatching (component component_over pairUniform relabelUniform)
open SignatureNativeMixedCodeLineExtension (Marked)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} {ends : Bool → Endpoint S}
  (fills : ∀ X : P.models.Obj, ∀ side,
    UniformFillers (over := ((ends side).family X).family.projection) Cofibrations.original)
  {X Y : P.models.Obj} (f : P.models.Hom X Y)

private abbrev real := (sectionFunctor fills).map f
private abbrev raw (Z : P.models.Obj) := whole (S.space Z) (fun side => (ends side).family Z) (fills Z)
private abbrev part (Z : P.models.Obj) := signedTable (S.space Z) (fun side => (ends side).family Z) (fills Z)

private abbrev onPart (side : Bool) := SignatureNativeCodeLineSignedMatching.arrow (S.change f) side ((ends side).change f)

private def rawArrow : FamilyMap (raw fills X).family.projection (raw fills Y).family.projection ((cylinder S).change f) where
  value := (chart X (fills X)).forward.thenMap
    ((real fills f).native.value.value.thenMap (chart Y (fills Y)).backward)
  over point := (chart_base_backward Y (fills Y) _).trans
    (((real fills f).native.value.over _).trans (congrArg ((cylinder S).change f).apply (chart_base_forward X (fills X) point)))

private def throughPart (side : Bool) : FamilyMap (model X (fills X)).native.projection
    (part fills Y side).family.projection ((cylinder S).change f) where
  value := ((chart X (fills X)).backward.thenMap (component (K := part fills X) side)).thenMap (onPart f side).value
  over point := ((onPart f side).over _).trans (congrArg ((cylinder S).change f).apply
    ((component_over side ((chart X (fills X)).backward.apply point)).trans (chart_base_backward X (fills X) point)))

private theorem readOriginal (side : Bool) :
    (throughPart fills f side) = SignatureNativePrefixCodeLineTableMaps.map (model X (fills X)) f side := by
  apply map_unique
  apply Map.equal_of_apply_eq
  intro d point
  cases side with
  | false =>
    apply Eq.trans (congrArg (fun x => (onPart f false).value.apply ((component (K := part fills X) false).apply x))
      (include_reads X (fills X) false point))
    exact (congrArg (onPart f false).value.apply (atSigned_low_name (S.space X) (fun side => (ends side).family X) (fills X) point)).trans
      (congrArg (fun map => map.apply point) (name_natural (S.change f) false ((ends false).change f)))
  | true =>
    apply Eq.trans (congrArg (fun x => (onPart f true).value.apply ((component (K := part fills X) true).apply x))
      (include_reads X (fills X) true point))
    exact (congrArg (onPart f true).value.apply (atSigned_high_name (S.space X) (fun side => (ends side).family X) (fills X) point)).trans
      (congrArg (fun map => map.apply point) (name_natural (S.change f) true ((ends true).change f)))

private theorem parts (side : Bool) {d : Nat} (point : (raw fills X).family.total.At d) :
    (component (K := part fills Y) side).apply ((rawArrow fills f).value.apply point) =
    (onPart f side).value.apply ((component (K := part fills X) side).apply point) := by
  let x := (chart X (fills X)).forward.apply point
  have partRead : (SignatureNativePrefixCodeLineTableMaps.map (model X (fills X)) f side).value.apply x =
      (onPart f side).value.apply ((component (K := part fills X) side).apply point) :=
    (congrArg (fun map => map.value.apply x) (readOriginal fills f side)).symm.trans
      (congrArg (fun rawPoint => (onPart f side).value.apply ((component (K := part fills X) side).apply rawPoint))
        ((chart X (fills X)).backward_forward point))
  cases side with
  | false => exact (into_low (model X (fills X)) f (fills Y) x).trans partRead
  | true => exact (into_high (model X (fills X)) f (fills Y) x).trans partRead

/-- Relative fillers for both original endpoint comparisons are enough
    for the exact canonical section arrow under the original line marks. -/
def relativeUniform (filled : ∀ side, UniformFillers (over := matching ((ends side).change f)) Cofibrations.original) :
    UniformFillers (over := SignatureNativePrefixUniverseModels.matchingMap (real fills f).native) Cofibrations.original := by
  let sourceChart := chart X (fills X)
  let targetChart := chart Y (fills Y)
  have commutes : (real fills f).native.value.value.thenMap targetChart.backward =
      sourceChart.backward.thenMap (rawArrow fills f).value :=
    Map.equal_of_apply_eq fun point => (congrArg (fun p => targetChart.backward.apply ((real fills f).native.value.value.apply p))
      (sourceChart.forward_backward point)).symm
  exact relabelUniform (real fills f).native.value (rawArrow fills f) sourceChart.symm targetChart.symm
    (Map.equal_of_apply_eq (chart_base_backward X (fills X))) (Map.equal_of_apply_eq (chart_base_backward Y (fills Y))) commutes
    (pairUniform (F := part fills X) (G := part fills Y) (onPart f) (rawArrow fills f) (parts fills f)
      (fun side => SignatureNativeCodeLineSignedMatching.uniform (S.change f) side ((ends side).change f) (filled side)))

theorem marked (mark : P.Marked f) (filled : ∀ side,
    UniformFillers (over := matching ((ends side).change f)) Cofibrations.original) :
    Marked P ends (real fills f) := ⟨mark, ⟨relativeUniform fills f filled⟩⟩

end
end NatCubical.Glue.Sections.SignatureNativeCodeLineCanonicalMarking
