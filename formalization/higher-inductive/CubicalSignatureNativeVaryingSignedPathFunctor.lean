import CubicalSignatureNativeVaryingSignedPathNaming

namespace NatCubical.Glue.Sections.SignatureNativeVaryingSignedPathFunctor

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow category)
open SignatureNativePrefixCylinders (cylinder)
open SignatureNativeCodeLinePullbacks (Cylinder)
open SignatureNativeCodeLineFixedFibre (read installMove installedInclude installMove_marked_iff)
open SignatureNativeVaryingSignedPathNaming (object full readPath graphSign readPath_signed name name_reads)
open SignatureNativeSignedPathFunctor (identity)
open SignatureNativeSignedMappingPathFactor (read_injective graph_left graph_right)
open SignatureNativeUniverseMappingPaths (literal pack unpack pack_unpack unpack_pack graph first last trajectory_last)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation Inverse)
open GuardedCarrierReflection (inverseOfSection)
open GuardedCarrierReflection.Localization (includeMaps inverts)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} {ends : Bool → Endpoint S}
  {X Y Z : Model ends} (f : Arrow X Y)

private abbrev k (V : Model ends) := (identity (read ends V)).whole
private abbrev whole (f : Arrow X Y) := f.native.value.value
private abbrev base (f : Arrow X Y) := (cylinder S).change f.native.old

private def literalMap : Map (literal (k X)) (literal (k Y)) where
  apply point := ⟨((whole f).apply point.val.1, (whole f).apply point.val.2), Subtype.ext (Prod.ext
    (((whole f).natural point.val.2 (CubeSub.close false)).trans
      (congrArg (whole f).apply (congrArg (fun data => data.val.1) point.property)))
    ((f.native.value.over point.val.2).trans
      ((congrArg (base f).apply (congrArg (fun data => data.val.2) point.property)).trans
        (((base f).natural point.val.1.1 CubeSub.weaken).symm.trans
          (congrArg (fun point => (Cylinder (S.space Y.old)).restrict point CubeSub.weaken)
            (f.native.value.over point.val.1).symm)))))⟩
  natural point sub := Subtype.ext (Prod.ext ((whole f).natural point.val.1 sub) ((whole f).natural point.val.2 sub.lift))

/-- Both the original starting point and the entire path change by the
    same strict varying arrow. The old prefix arrow is kept on the base. -/
def triplesMap : FamilyMap (full X).family.projection (full Y).family.projection (base f) :=
  ⟨(pack (k X)).thenMap ((literalMap f).thenMap (unpack (k Y))), fun point =>
    f.native.value.over ((first (k X)).value.apply point)⟩

theorem pack_triplesMap {d : Nat} (point : (full X).family.total.At d) :
    (pack (k Y)).apply ((triplesMap f).value.apply point) = (literalMap f).apply ((pack (k X)).apply point) :=
  pack_unpack (k Y) _

private theorem packedGraph (V : Model ends) {d : Nat} (point : V.native.total.At d) :
    ((pack (k V)).apply ((graph (k V)).value.apply point)).val.2 =
      V.native.total.restrict point CubeSub.weaken := by
  change ((SmallDisplayedPaths.Member.decode (family := V.native.family)
    (line := SignatureNativeUniverseMappingPaths.line (k V)) _).encode).value = _
  exact congrArg PathLine.Member.value (SmallDisplayedPaths.Member.encode_decode _)

theorem triplesMap_graph {d : Nat} (point : X.native.total.At d) :
    (triplesMap f).value.apply ((graph (k X)).value.apply point) =
      (graph (k Y)).value.apply ((whole f).apply point) := by
  let before := (triplesMap f).value.apply ((graph (k X)).value.apply point)
  let after := (graph (k Y)).value.apply ((whole f).apply point)
  have payload : (pack (k Y)).apply before = (pack (k Y)).apply after :=
    (pack_triplesMap f _).trans (Subtype.ext (Prod.ext rfl
      ((congrArg (whole f).apply (packedGraph X point)).trans
        (((whole f).natural point CubeSub.weaken).symm.trans (packedGraph Y ((whole f).apply point)).symm))))
  exact (unpack_pack (k Y) before).symm.trans
    ((congrArg (unpack (k Y)).apply payload).trans (unpack_pack (k Y) after))

private def fullMove : FamilyMap (object X).native.projection (full Y).family.projection ((cylinder S).change f.native.old) :=
  (readPath X).thenFamily (triplesMap f)

private theorem signs (side : Bool) {d : Nat} (point : ((ends side).family X.old).family.total.At d) :
    (fullMove f).value.apply (((object X).includeEnd side).value.apply point) =
      (graphSign Y side).value.apply (((ends side).change f.native.old).value.apply point) := by
  have fixedInclude (V : Model ends) :
      ((read ends V).include side).value = (V.includeEnd side).value :=
    (installedInclude ends V.old (read ends V) side).symm
  let incoming := ((read ends X).include side).value.apply point
  let targetPoint := ((ends side).change f.native.old).value.apply point
  have boundaryEq : (whole f).apply incoming = ((read ends Y).include side).value.apply targetPoint :=
    (congrArg (fun map => (whole f).apply (map.apply point)) (fixedInclude X)).trans
      ((congrArg (fun map => map.apply point) (f.atEnd side)).trans
        (congrArg (fun map => map.apply targetPoint) (fixedInclude Y)).symm)
  exact (congrArg (triplesMap f).value.apply (readPath_signed X side point)).trans
    ((triplesMap_graph f incoming).trans (congrArg (graph (k Y)).value.apply boundaryEq))

def map : Arrow (object X) (object Y) := name f.native.old (fullMove f) (signs f)

theorem map_reads {d : Nat} (point : (object X).native.total.At d) :
    (readPath Y).value.apply ((map f).native.value.value.apply point) =
      (triplesMap f).value.apply ((readPath X).value.apply point) :=
  congrArg (fun move : Map (object X).native.total (full Y).family.total => move.apply point)
    (name_reads (X := object X) (Y := Y) f.native.old (fullMove f) (signs f))

private theorem triplesMap_id (Y : Model ends) {d : Nat} (point : (full Y).family.total.At d) :
    (triplesMap (Arrow.id Y)).value.apply point = point :=
  unpack_pack (k Y) point

private theorem triplesMap_comp (g : Arrow Y Z) {d : Nat} (point : (full X).family.total.At d) :
    (triplesMap (f.thenMap g)).value.apply point =
      (triplesMap g).value.apply ((triplesMap f).value.apply point) :=
  (congrArg (fun data => (unpack (k Z)).apply ((literalMap g).apply data)) (pack_triplesMap f point)).symm

/-- The signed path object is functorial on the actual varying code-line
    category. Its action uses all cubes, including the two signed faces. -/
def paths (ends : Bool → Endpoint S) : Functor (category ends) (category ends) where
  obj := object
  map := map
  map_id X := Arrow.ext (SignatureNativePrefixUniverseModels.Arrow.ext rfl
    (Map.equal_of_apply_eq fun point => read_injective (identity (read ends X))
      ((map_reads (Arrow.id X) point).trans (triplesMap_id X _))))
  map_comp {_ _ Z} f g := Arrow.ext (SignatureNativePrefixUniverseModels.Arrow.ext rfl
    (Map.equal_of_apply_eq fun point => read_injective (identity (read ends Z))
      ((map_reads (f.thenMap g) point).trans
        ((triplesMap_comp f g _).trans
          ((congrArg (triplesMap g).value.apply (map_reads f point)).symm.trans
            (map_reads g ((map f).native.value.value.apply point)).symm)))))

private abbrev lowerMove (Y : Model ends) : Arrow (object Y) Y :=
  (installMove (SignatureNativeSignedPathFunctor.lower (read ends Y))).val

private abbrev upperMove (Y : Model ends) : Arrow (object Y) Y :=
  (installMove (SignatureNativeSignedPathFunctor.upper (read ends Y))).val

private theorem triplesMap_first {d : Nat} (point : (full X).family.total.At d) :
    (first (k Y)).value.apply ((triplesMap f).value.apply point) =
      (whole f).apply ((first (k X)).value.apply point) :=
  congrArg (fun data => data.val.1) (pack_triplesMap f point)

private theorem pack_last (V : Model ends) {d : Nat} (point : (full V).family.total.At d) :
    V.native.total.restrict ((pack (k V)).apply point).val.2 (CubeSub.close true) = (last (k V)).value.apply point :=
  congrArg (fun map => map.value.apply point) (trajectory_last (k V))

private theorem triplesMap_last {d : Nat} (point : (full X).family.total.At d) :
    (last (k Y)).value.apply ((triplesMap f).value.apply point) =
      (whole f).apply ((last (k X)).value.apply point) :=
  (pack_last Y _).symm.trans
    ((congrArg (fun data : (literal (k Y)).At d => Y.native.total.restrict data.val.2 (CubeSub.close true))
      (pack_triplesMap f point)).trans
      (((whole f).natural ((pack (k X)).apply point).val.2 (CubeSub.close true)).trans
        (congrArg (whole f).apply (pack_last X point))))

/-- Both signed-path evaluations are natural over arbitrary earlier
    arrows, with the original readings of the full displayed family. -/
def lower (ends : Bool → Endpoint S) : Transformation (paths ends) (RoofNerves.Nerve.identity (category ends)) where
  component := lowerMove
  natural f := Arrow.ext (SignatureNativePrefixUniverseModels.Arrow.ext
    ((P.models.then_id _).trans (P.models.id_then _).symm)
    (Map.equal_of_apply_eq fun point =>
      (congrArg (first (k _)).value.apply (map_reads f point)).trans (triplesMap_first f _)))

def upper (ends : Bool → Endpoint S) : Transformation (paths ends) (RoofNerves.Nerve.identity (category ends)) where
  component := upperMove
  natural f := Arrow.ext (SignatureNativePrefixUniverseModels.Arrow.ext
    ((P.models.then_id _).trans (P.models.id_then _).symm)
    (Map.equal_of_apply_eq fun point =>
      (congrArg (last (k _)).value.apply (map_reads f point)).trans (triplesMap_last f _)))

/-- Both evaluations are original relative marks, because they are
    fixed-arity evaluations at the identity of the actual earlier model. -/
theorem lower_marked (Y : Model ends) :
    SignatureNativeMixedCodeLineExtension.Marked P ends ((lower ends).component Y) :=
  (installMove_marked_iff (SignatureNativeSignedPathFunctor.lower (read ends Y))).mpr
    (SignatureNativeSignedPathFunctor.lower_marked (read ends Y))

theorem upper_marked (Y : Model ends) :
    SignatureNativeMixedCodeLineExtension.Marked P ends ((upper ends).component Y) :=
  (installMove_marked_iff (SignatureNativeSignedPathFunctor.upper (read ends Y))).mpr
    (SignatureNativeSignedPathFunctor.upper_marked (read ends Y))

private def constantMove (Y : Model ends) : Arrow Y (object Y) :=
  (installMove (SignatureNativeSignedPathFunctor.constant (read ends Y))).val

private theorem constant_lower (Y : Model ends) :
    (constantMove Y).thenMap ((lower ends).component Y) = Arrow.id Y :=
  Arrow.ext (SignatureNativePrefixUniverseModels.Arrow.ext (P.models.id_then _)
    (congrArg (fun move => move.whole.value) (graph_left (identity (read ends Y)))))

private theorem constant_upper (Y : Model ends) :
    (constantMove Y).thenMap ((upper ends).component Y) = Arrow.id Y :=
  Arrow.ext (SignatureNativePrefixUniverseModels.Arrow.ext (P.models.id_then _)
    (congrArg (fun move => move.whole.value) (graph_right (identity (read ends Y)))))

private abbrev marks {A D : Model ends} (move : Arrow A D) :=
  SignatureNativeMixedCodeLineExtension.Marked P ends move

private abbrev Q (ends : Bool → Endpoint S) :=
  includeMaps (D := category ends) marks

/-- The marked evaluations induce equal arrows after ordinary
    localization, using their one common constant section. -/
theorem evaluations_localized (Y : Model ends) :
    (Q ends).map ((lower ends).component Y) = (Q ends).map ((upper ends).component Y) := by
  let evaluation := Q ends
  let lo := (lower ends).component Y
  let hi := (upper ends).component Y
  let graph := constantMove Y
  let loInv := inverts (D := category ends) marks lo (lower_marked Y)
  let hiInv := inverts (D := category ends) marks hi (upper_marked Y)
  have lowerSplit : _ :=
    (evaluation.map_comp graph lo).symm.trans
      ((congrArg evaluation.map (constant_lower Y)).trans (evaluation.map_id Y))
  have upperSplit : _ :=
    (evaluation.map_comp graph hi).symm.trans
      ((congrArg evaluation.map (constant_upper Y)).trans (evaluation.map_id Y))
  exact Inverse.unique (inverseOfSection loInv lowerSplit) (inverseOfSection hiInv upperSplit)

/-- A genuine varying signed path map compares its read endpoints in the
    original localization, with no requirement that its earlier arrow
    be an identity or be marked. -/
theorem pathEndpoints_localized (path : Arrow X (object Y)) :
    (Q ends).map (path.thenMap ((lower ends).component Y)) =
      (Q ends).map (path.thenMap ((upper ends).component Y)) := by
  let L := GuardedCarrierReflection.Localization.category (D := category ends) marks
  let F := Q ends
  let first := (lower ends).component Y
  let next := (upper ends).component Y
  exact (F.map_comp path first).trans
    ((congrArg (L.thenDo (F.map path)) (evaluations_localized Y)).trans (F.map_comp path next).symm)

end
end NatCubical.Glue.Sections.SignatureNativeVaryingSignedPathFunctor
