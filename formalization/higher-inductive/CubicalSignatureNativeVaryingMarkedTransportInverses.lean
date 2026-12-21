import CubicalSignatureNativeSampledMarkedTransportRoof

namespace NatCubical.Glue.Sections.SignatureNativeVaryingMarkedTransportInverses

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow)
open SignatureNativeCodeLineTableMatching (matching)
open SignatureNativeCodeLineFixedFibre (install read FibreArrow readMove installMove intoFibre installMove_marked_iff)
open SignatureNativeFixedCodeLineTransport (Line)
open SignatureNativeMarkedLineTableReindexing
open SignatureNativeVaryingReedySpans (JointSpan includeFixed includeLocalizedFixed transport)
open SignatureNativeVaryingSpanLineSampling (centerRoute realizedLine)
open SignatureNativeVaryingSpanFixedComparison (readSpan install_readSpan install_transport)
open SignatureNativeReedySpanGlueComparison (unit unitInverse realizeLine)
open SignatureNativeVaryingSignedSpanCategory (Move)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open RoofLocalization (Inverse)
open GuardedCarrierReflection (mapInverse composeInverse)
open GuardedCarrierReflection.Localization (includeMaps MarkedFactor inverts)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} {ends : Bool → Endpoint S}

private abbrev lines := SignatureNativePrefixCodeLineModels.category ends
private abbrev lineMarks {A D : Model ends} (f : Arrow A D) :=
  SignatureNativeMixedCodeLineExtension.Marked P ends f

section Vertical

variable {old : P.models.Obj} {first next : Line (SignatureNativeCodeLineFixedFibre.fixedEnds ends old)}
  (f : FibreArrow first next)

private abbrev fixed := readMove f
private abbrev data := SignatureNativeSignedMappingPathFactor.markedFactor (fixed f)
  (SignatureNativeSignedLineRefinementInverse.lastUniform (fixed f))
private abbrev lift := intoFibre ends old
private abbrev graph := ((lift (ends := ends) (old := old)).map (data f).graph).val
private abbrev left := ((lift (ends := ends) (old := old)).map (data f).left).val
private abbrev right := ((lift (ends := ends) (old := old)).map (data f).right).val

/-- The fixed signed path factor reads back as a factor by original
    marks of the actual varying category over the earlier identity. -/
def verticalFactor : MarkedFactor (C := lines (ends := ends)) lineMarks f.val where
  apex := install ends old (data f).apex
  graph := graph f
  left := left f
  right := right f
  graph_left :=
    congrArg Subtype.val (((lift (ends := ends) (old := old)).map_comp _ _).symm.trans
      ((congrArg (lift (ends := ends) (old := old)).map (data f).graph_left).trans
        ((lift (ends := ends) (old := old)).map_id _)))
  graph_right := by
    have reads := ((lift (ends := ends) (old := old)).map_comp (data f).graph (data f).right).symm.trans
      (congrArg (lift (ends := ends) (old := old)).map (data f).graph_right)
    exact (congrArg Subtype.val reads).trans (Arrow.ext (SignatureNativePrefixUniverseModels.Arrow.ext f.property.symm rfl))
  left_marked := (installMove_marked_iff (data f).left).mpr (data f).left_marked
  right_marked := (installMove_marked_iff (data f).right).mpr (data f).right_marked

def verticalInverse :
    Inverse ((includeMaps (D := lines (ends := ends)) lineMarks).map f.val) :=
  (verticalFactor f).inverse

end Vertical

/-- Every actual varying signed arrow over a marked earlier arrow is
    inverted at the original line marks whenever both relative endpoint
    filling maps are uniform along that earlier arrow. The earlier
    lift is the actual signed-table reindexing, and the remaining
    factor is a strict vertical map. -/
def inverseOverMarked {X Y : Model ends} (a : Arrow X Y)
    (mark : P.Marked a.native.old)
    (fills : ∀ side, UniformFillers (over := matching ((ends side).change a.native.old)) Cofibrations.original) :
    Inverse ((includeMaps (D := lines (ends := ends)) lineMarks).map a) := by
  let w := a.native.old
  let actual := object Y w fills
  let project := projection Y w fills
  let v : FibreArrow (read ends X) (read ends actual) :=
    ⟨factor Y w fills a (P.models.id X.old) (P.models.id_then w).symm, rfl⟩
  let Q := includeMaps (D := lines (ends := ends)) lineMarks
  have reads : ((GuardedCarrierReflection.Localization.category (D := lines (ends := ends)) lineMarks).thenDo
      (Q.map v.val) (Q.map project)) = Q.map a :=
    (Q.map_comp _ _).symm.trans
      (congrArg Q.map (factor_commutes Y w fills a (P.models.id X.old) (P.models.id_then w).symm))
  exact reads ▸ composeInverse (verticalInverse v)
    (inverts (D := lines (ends := ends)) lineMarks project (projection_marked Y w fills mark))

private abbrev spans := SignatureNativeVaryingReedySpans.category ends
private abbrev spanMarks {A D : JointSpan ends} (f : (spans (ends := ends)).Hom A D) :=
  SignatureNativeVaryingSignedSpanCategory.Marked ends f

private def sameSpanIso {A D : JointSpan ends} (same : A.span = D.span) :
    Σ f : (spans (ends := ends)).Hom A D, Inverse (E := spans (ends := ends)) f := by
  cases A with
  | mk A ka =>
    cases D with
    | mk D kd =>
      change A = D at same
      cases same
      let C := SignatureNativeVaryingSignedSpanCategory.category ends
      exact ⟨C.id A, ⟨C.id A, C.id_then _, C.id_then _⟩⟩

private theorem viaCharts {A B C D : JointSpan ends} (source : A.span = B.span) (target : C.span = D.span)
    (direct : (spans (ends := ends)).Hom A D) (inside : (spans (ends := ends)).Hom B C)
    (same : HEq direct.middle inside.middle) :
    (spans (ends := ends)).thenDo ((spans (ends := ends)).thenDo (sameSpanIso source).1 inside)
      (sameSpanIso target).1 = direct := by
  cases A with
  | mk A ka =>
    cases B with
    | mk B kb =>
      cases C with
      | mk C kc =>
        cases D with
        | mk D kd =>
          change A = B at source
          change C = D at target
          cases source
          cases target
          let raw := SignatureNativeVaryingSignedSpanCategory.category ends
          change raw.thenDo (raw.thenDo (raw.id _) inside) (raw.id _) = direct
          exact (congrArg (fun f => raw.thenDo f (raw.id _)) (raw.id_then inside)).trans
            ((raw.then_id inside).trans (Move.ext ends (eq_of_heq same).symm))

/-- The original center route of any actual jointly fibrant varying
    span is inverted in the original span localization. The proof
    transports the fixed Reedy-span unit and its inverse along the
    two strict fixed-model charts, retaining the original center map. -/
def centerRouteInverse (X : JointSpan ends) :
    Inverse ((includeMaps (D := spans (ends := ends)) spanMarks).map (centerRoute X)) := by
  let old := X.span.middle.old
  let fixed : SignatureNativeEndpointSpanReedyFunctor.ReedySpan
      (SignatureNativeCodeLineFixedFibre.fixedEnds ends old) := ⟨readSpan ends X.span, X.kan⟩
  let enter := includeFixed ends old
  let source : X.span = (enter.obj fixed).span := (install_readSpan ends X.span).symm
  let target : (enter.obj ((SignatureNativeReedyEndpointSpans.transport _).obj (realizeLine fixed))).span =
      ((transport ends).obj (realizedLine X)).span := install_transport ends old (realizeLine fixed)
  let before := sameSpanIso source
  let inside := enter.map (unit fixed)
  let after := sameSpanIso target
  let Q := includeMaps (D := spans (ends := ends)) spanMarks
  have reads : (spans (ends := ends)).thenDo ((spans (ends := ends)).thenDo before.1 inside) after.1 =
      centerRoute X :=
    viaCharts source target (centerRoute X) inside HEq.rfl
  have innerInv : Inverse (Q.map inside) :=
    mapInverse (includeLocalizedFixed ends old) (unitInverse fixed)
  have combined : Inverse (Q.map ((spans (ends := ends)).thenDo ((spans (ends := ends)).thenDo before.1 inside) after.1)) :=
    (Q.map_comp _ _).symm ▸ composeInverse
      ((Q.map_comp _ _).symm ▸ composeInverse (mapInverse Q before.2) innerInv) (mapInverse Q after.2)
  exact (congrArg Q.map reads) ▸ combined

end
end NatCubical.Glue.Sections.SignatureNativeVaryingMarkedTransportInverses
