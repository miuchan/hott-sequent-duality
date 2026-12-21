import CubicalSignatureNativeVaryingReedySpans
import CubicalSignatureNativeSignedPathFunctor

namespace NatCubical.Glue.Sections.SignatureNativeVaryingSignedPathNaming

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow)
open SignatureNativePrefixCylinders (cylinder)
open SignatureNativeCodeLinePullbacks (Cylinder)
open SignatureNativeCodeLineFixedFibre (install read installedInclude)
open SignatureNativeSignedPathFunctor (identity pathLine)
open SignatureNativeSignedMappingPathFactor
  (signed nameCube read_nameCube nameCube_over read_injective read_signed)
open SignatureNativeSignedRestriction (AtSigns signedNamed)
open SignatureNativePrefixCodeLineKanRealignment (signFace signFace_iff)
open SignatureNativeUniverseMappingPaths (triples)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} {ends : Bool → Endpoint S}

private abbrev fixed (Y : Model ends) := read ends Y

abbrev object (Y : Model ends) : Model ends :=
  install ends Y.old (pathLine (fixed Y))

abbrev full (Y : Model ends) := triples (identity (fixed Y)).whole

abbrev readPath (Y : Model ends) :=
  SignatureNativeSignedMappingPathFactor.read (identity (fixed Y))

abbrev graphSign (Y : Model ends) :=
  signed (identity (fixed Y))

/-- The read map of the native signed path line gives the original constant
    path graph on either signed endpoint. -/
theorem readPath_signed (Y : Model ends) (side : Bool) {d : Nat}
    (point : ((ends side).family Y.old).family.total.At d) :
    (readPath Y).value.apply (((object Y).includeEnd side).value.apply point) =
      (graphSign Y side).value.apply point :=
  (congrArg (fun map => (readPath Y).value.apply (map.apply point))
    (installedInclude ends Y.old (pathLine (fixed Y)) side)).trans
      (read_signed (identity (fixed Y)) side point)

variable {X Y : Model ends} (f : P.models.Hom X.old Y.old)
  (whole : FamilyMap X.native.projection (full Y).family.projection ((cylinder S).change f))

/-- On a signed source probe the prescribed target triple is the graph
    of the actual endpoint comparison of the earlier arrow. -/
abbrev RespectsSigns : Prop :=
  ∀ side {d : Nat} (point : ((ends side).family X.old).family.total.At d),
    whole.value.apply ((X.includeEnd side).value.apply point) =
      (graphSign Y side).value.apply (((ends side).change f).value.apply point)

variable (reads : RespectsSigns f whole)

include reads in
private theorem landsAtSigns {d : Nat} (point : X.native.total.At d) :
    AtSigns (graphSign Y) (whole.value.apply point) := by
  intro e sub side active
  let value := X.native.total.restrict point sub
  have sameClock : ((Cylinder (S.space Y.old)).restrict (whole.value.apply point).1 sub).2 = value.1.2 :=
    (congrArg (fun param => ((Cylinder (S.space Y.old)).restrict param sub).2) (whole.over point)).trans rfl
  have visible : (signFace (S.space X.old) side).Holds value.1 :=
    (signFace_iff _ side value.1).mpr (sameClock.symm.trans ((signFace_iff _ side _).mp active))
  let found := (X.includeEnd_lift side).lift value.1.1 value (signedNamed value.1 side visible).symm
  refine ⟨((ends side).change f).value.apply found, ?_⟩
  exact (reads side found).symm.trans
    ((congrArg whole.value.apply ((X.includeEnd_lift side).lift_value _ _ _)).trans
      (whole.value.natural point sub).symm)

private def named {d : Nat} (point : X.native.total.At d) : (object Y).native.total.At d :=
  nameCube (identity (fixed Y)) (whole.value.apply point) (landsAtSigns f whole reads point)

private theorem named_read {d : Nat} (point : X.native.total.At d) :
    (readPath Y).value.apply (named f whole reads point) = whole.value.apply point :=
  read_nameCube (identity (fixed Y)) _ _

/-- A map into the real signed path carrier over an arbitrary earlier
    arrow is obtained from its ambient triples and their actual signed
    graph reads. The small path carrier and chosen endpoint Kan operations
    are those of the existing fixed path line at the receiving model. -/
def name : Arrow X (object Y) where
  native := ⟨f, ⟨⟨named f whole reads, fun point sub => by
    apply read_injective (identity (fixed Y))
    exact ((readPath Y).value.natural (named f whole reads point) sub).symm.trans
      ((congrArg ((full Y).family.total.restrict · sub) (named_read f whole reads point)).trans
        ((whole.value.natural point sub).trans (named_read f whole reads (X.native.total.restrict point sub)).symm))⟩,
    fun point => (nameCube_over (identity (fixed Y)) _ (landsAtSigns f whole reads point)).trans (whole.over point)⟩⟩
  atEnd side := Map.equal_of_apply_eq fun point => by
    apply read_injective (identity (fixed Y))
    exact (named_read f whole reads _).trans
      ((reads side point).trans (readPath_signed Y side (((ends side).change f).value.apply point)).symm)

theorem name_reads : (name f whole reads).native.value.value.thenMap (readPath Y).value = whole.value :=
  Map.equal_of_apply_eq fun point => named_read f whole reads point

end
end NatCubical.Glue.Sections.SignatureNativeVaryingSignedPathNaming
