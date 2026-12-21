import CubicalSignatureNativeVaryingCodeLineSpans
import CubicalSignatureNativeOrdinaryPathUniformity

namespace NatCubical.Glue.Sections.SignatureNativeVaryingMarkedLineSpans

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCylinders (cylinder)
open SignatureNativeCodeLineTransportSpans (clock)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow)
open SignatureNativePrefixUniverseModels (matchingMap matchingTarget)
open SignatureNativeMixedCodeLineExtension (Marked)
open SignatureNativeVaryingCodeLineSpans (totalObject totalMap totalMap_trajectory clock_change)
open SignatureNativeLinePathSpans (trajectory nameMap nameMap_trajectory ext)
open SignatureNativeOrdinaryPathUniformity (pathUniform)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths applyPaths)
open BrownDenominators (UniformFillers)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} {ends : Bool → Endpoint S}
  {X Y : Model ends} (f : Arrow X Y)

private abbrev oldMatching := matchingMap f.native
private abbrev newMatching := matchingMap (totalMap f)
private abbrev source := trajectory (clock (S.space X.old)) X.native.family
private abbrev target := trajectory (clock (S.space Y.old)) Y.native.family

/-- A request to lift a whole path over an earlier prefix retains the
    original target path and the actual clock at the original input. -/
def request : Map (matchingTarget (totalMap f)) (paths (matchingTarget f.native)) where
  apply point := ⟨((target (Y := Y)).apply point.val.1, (clock (S.space X.old)).line point.val.2),
    (clock_change (S.change f.native.old) point.val.2).trans
      (congrArg (clock (S.space Y.old)).line point.property)⟩
  natural point sub := Subtype.ext (Prod.ext
    ((target (Y := Y)).natural point.val.1 sub) ((clock (S.space X.old)).natural point.val.2 sub))

private abbrev chart := (applyPaths (oldMatching f)).pullback (request f)

private theorem pack_reads {d : Nat} (point : (totalObject X).total.At d) :
    (request f).apply ((newMatching f).apply point) =
      (applyPaths (oldMatching f)).apply ((source (X := X)).apply point) :=
  Subtype.ext (Prod.ext (totalMap_trajectory f point) rfl)

private def pack : Map (totalObject X).total (chart f) where
  apply point := ⟨((newMatching f).apply point, (source (X := X)).apply point), (pack_reads f point).symm⟩
  natural point sub := Subtype.ext (Prod.ext
    ((newMatching f).natural point sub) ((source (X := X)).natural point sub))

private def chartBase : Map (chart f) (S.space X.old) :=
  ⟨fun point => point.val.1.val.2, fun _ _ => rfl⟩

private def chartLine : Map (chart f) (paths X.native.total) :=
  ⟨fun point => point.val.2, fun _ _ => rfl⟩

private theorem chartLine_over {d : Nat} (point : (chart f).At d) :
    ((chartLine f).apply point).1 = (clock (S.space X.old)).line ((chartBase f).apply point) :=
  congrArg (fun point : (matchingTarget f.native).At (d+1) => point.val.2) point.property

private def unpack : Map (chart f) (totalObject X).total :=
  (SignatureNativeLinePathSpans.nameMap (clock (S.space X.old)) X.native.family
    (chartBase f) (chartLine f) (chartLine_over f)).value

private theorem unpack_line {d : Nat} (point : (chart f).At d) :
    (source (X := X)).apply ((unpack f).apply point) = point.val.2 :=
  nameMap_trajectory (clock (S.space X.old)) X.native.family
    (chartBase f) (chartLine f) (chartLine_over f) point

private theorem unpack_matching {d : Nat} (point : (chart f).At d) :
    (newMatching f).apply ((unpack f).apply point) = point.val.1 := by
  apply Subtype.ext
  refine Prod.ext ?_ rfl
  apply ext (clock (S.space Y.old)) Y.native.family
  · exact point.val.1.property
  · exact (totalMap_trajectory f ((unpack f).apply point)).trans
      ((congrArg f.native.value.value.apply (unpack_line f point)).trans
        (congrArg (fun q : (matchingTarget f.native).At (d+1) => q.val.1) point.property))

private theorem unpack_pack {d : Nat} (point : (totalObject X).total.At d) :
    (unpack f).apply ((pack f).apply point) = point :=
  ext (clock (S.space X.old)) X.native.family rfl (unpack_line f ((pack f).apply point))

private theorem pack_unpack {d : Nat} (point : (chart f).At d) :
    (pack f).apply ((unpack f).apply point) = point :=
  Subtype.ext (Prod.ext (unpack_matching f point) (unpack_line f point))

/-- The unrestricted space of full clock lifts is the literal pullback of
    the old path matching map along the written clock request. -/
def matchingChart : CubicalMaps.Iso (totalObject X).total (chart f) where
  forward := pack f
  backward := unpack f
  backward_forward := unpack_pack f
  forward_backward := pack_unpack f

theorem matchingChart_request :
    (matchingChart f).forward.thenMap ((applyPaths (oldMatching f)).pullbackProjection (request f)) =
      newMatching f :=
  rfl

theorem matchingChart_trajectory :
    (matchingChart f).forward.thenMap ((applyPaths (oldMatching f)).pullbackForget (request f)) =
      source (X := X) :=
  rfl

/-- The matching map of the varying span is the actual pullback of the
    path action of the matching map of whole code lines. The chart
    retains the old argument and the original entire lifted cube. -/
def matchingUniform (fills : UniformFillers (over := oldMatching f) Cofibrations.original) :
    UniformFillers (over := newMatching f) Cofibrations.original :=
  UniformFillers.retract (larger := (applyPaths (oldMatching f)).pullbackProjection (request f)) {
    intoDomain := (matchingChart f).forward
    backDomain := (matchingChart f).backward
    intoBase := Map.identityMap _
    backBase := Map.identityMap _
    intoSquare _ := rfl
    backSquare := unpack_matching f
    domainCancel := (matchingChart f).backward_forward
    baseCancel _ := rfl
  } ((pathUniform (oldMatching f) fills).pullback (request f))

/-- Whole-lift spans preserve the original matching marks when the
    whole code line and its earlier map are marked. -/
theorem totalMap_marked (mark : Marked P ends f) : (P.adjoinUniverse S).Marked (totalMap f) :=
  ⟨mark.1, ⟨matchingUniform f (Classical.choice mark.2)⟩⟩

end
end NatCubical.Glue.Sections.SignatureNativeVaryingMarkedLineSpans
