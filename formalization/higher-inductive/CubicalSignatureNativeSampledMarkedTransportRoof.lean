import CubicalSignatureNativeMarkedLineTableReindexing
import CubicalSignatureNativeVaryingSpanPathTransposition
import CubicalSignatureNativeSignedLineRefinementInverse
import CubicalSignatureGraphRoofPostcomparison

namespace NatCubical.Glue.Sections.SignatureNativeSampledMarkedTransportRoof

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow)
open SignatureNativePrefixCylinders (cylinder)
open SignatureNativeCodeLineTableMatching (matching)
open SignatureNativeCodeLineFixedFibre (install read readMove intoFibre installMove installMove_marked_iff FibreArrow)
open SignatureNativeVaryingReedySpans (transport)
open SignatureNativeVaryingSpanLineSampling (realizedLine toLine centerRoute)
open SignatureNativeVaryingSpanPathTransposition
  (Square evaluated crossing half crossing_center crossing_half half_original)
open SignatureNativeMarkedLineTableReindexing
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)
open BrownDenominators (UniformFillers)
open RoofLocalization (Inverse)
open GuardedCarrierReflection (composeInverse)
open GuardedCarrierReflection.Localization (includeMaps inverts MarkedFactor)
open SignatureGraphRoofPostcomparison (render)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} {ends : Bool → Endpoint S}
  {X Y : Model ends}

private abbrev spans := SignatureNativeVaryingReedySpans.category ends
private abbrev lines := SignatureNativePrefixCodeLineModels.category ends
private abbrev nativeMark {A D : Model ends} (f : Arrow A D) :=
  SignatureNativeMixedCodeLineExtension.Marked P ends f
private abbrev spanMark {A D : (spans (ends := ends)).Obj} (f : (spans (ends := ends)).Hom A D) :=
  SignatureNativeVaryingSignedSpanCategory.Marked ends f

abbrev SpanRoof (X Y : Model ends) :=
  Cocycle (D := spans (ends := ends)) spanMark ((transport ends).obj X) ((transport ends).obj Y)

variable (roof : SpanRoof X Y)
  (fills : ∀ side, UniformFillers (over := matching ((ends side).change roof.left.middle.old)) Cofibrations.original)

private abbrev old := roof.apex.span.middle.old
private abbrev w := roof.left.middle.old
private abbrev glued := realizedLine roof.apex
private abbrev pulled := object X (w roof) fills
private abbrev res := projection X (w roof) fills

/-- Factor the sampled left leg through the marked, potentially
    non-Cartesian, reindexing of the receiving line. This factor is a
    genuine vertical signed map over the original earlier apex. -/
def verticalFactor : FibreArrow (read ends (glued roof)) (read ends (pulled roof fills)) :=
  ⟨factor X (w roof) fills (toLine roof.left) (P.models.id (old roof)) (P.models.id_then _).symm, rfl⟩

private abbrev fixedFactor := readMove (verticalFactor roof fills)

private def markedFactor :=
  SignatureNativeSignedMappingPathFactor.markedFactor (fixedFactor roof fills)
    (SignatureNativeSignedLineRefinementInverse.lastUniform (fixedFactor roof fills))

private abbrev apex := install ends (old roof) (markedFactor roof fills).apex
private abbrev graph := (installMove (markedFactor roof fills).graph).val
private abbrev intoGlued := (installMove (markedFactor roof fills).left).val
private abbrev intoPulled := (installMove (markedFactor roof fills).right).val

private theorem graph_intoGlued : (graph roof fills).thenMap (intoGlued roof fills) = Arrow.id (glued roof) :=
  let lifted := intoFibre ends (old roof)
  congrArg Subtype.val ((lifted.map_comp _ _).symm.trans
    ((congrArg lifted.map (markedFactor roof fills).graph_left).trans (lifted.map_id _)))

private theorem graph_intoPulled : (graph roof fills).thenMap (intoPulled roof fills) = (verticalFactor roof fills).val := by
  let lifted := intoFibre ends (old roof)
  have equal := (lifted.map_comp (markedFactor roof fills).graph (markedFactor roof fills).right).symm.trans
    (congrArg lifted.map (markedFactor roof fills).graph_right)
  have reads : (lifted.map (fixedFactor roof fills)).val = (verticalFactor roof fills).val :=
    Arrow.ext (SignatureNativePrefixUniverseModels.Arrow.ext rfl rfl)
  exact (congrArg Subtype.val equal).trans reads

private abbrev lineQ := includeMaps (D := lines (ends := ends)) nativeMark

/-- The originally sampled left arrow, before any replacement, is
    already inverted by the ordinary localization at the genuine native
    marks. The vertical factor uses two actual marked evaluations. -/
def sampledLeftInverse : Inverse ((lineQ (ends := ends)).map (toLine roof.left)) := by
  let split : MarkedFactor (C := lines (ends := ends)) nativeMark (verticalFactor roof fills).val :=
    ⟨apex roof fills, graph roof fills, intoGlued roof fills, intoPulled roof fills,
      graph_intoGlued roof fills, graph_intoPulled roof fills,
      (installMove_marked_iff (markedFactor roof fills).left).mpr (markedFactor roof fills).left_marked,
      (installMove_marked_iff (markedFactor roof fills).right).mpr (markedFactor roof fills).right_marked⟩
  let project := inverts (D := lines (ends := ends)) nativeMark (res roof fills) (projection_marked X (w roof) fills roof.cover.1)
  let E := lineQ (ends := ends)
  have composition : (GuardedCarrierReflection.Localization.category (D := lines (ends := ends)) nativeMark).thenDo
      (E.map (verticalFactor roof fills).val) (E.map (res roof fills)) = E.map (toLine roof.left) :=
    (E.map_comp _ _).symm.trans
      (congrArg E.map (factor_commutes X (w roof) fills (toLine roof.left) (P.models.id (old roof)) (P.models.id_then _).symm))
  exact composition ▸ composeInverse split.inverse project

/-- Produce an actual line roof above the same earlier roof. Its left
    leg is a composite of two original native marks; no mark of the
    outgoing earlier arrow is required. -/
def liftedRoof : Cocycle (D := lines (ends := ends)) nativeMark X Y where
  apex := apex roof fills
  left := (intoPulled roof fills).thenMap (res roof fills)
  right := (intoGlued roof fills).thenMap (toLine roof.right)
  cover := (P.adjoinUniverse (cylinder S)).composeMarked
    ((installMove_marked_iff (markedFactor roof fills).right).mpr (markedFactor roof fills).right_marked)
    (projection_marked X (w roof) fills roof.cover.1)

theorem left_earlier : (liftedRoof roof fills).left.native.old = roof.left.middle.old := P.models.id_then _

theorem right_earlier : (liftedRoof roof fills).right.native.old = roof.right.middle.old := P.models.id_then _

/-- The constant graph reads the exact sampled left arrow before its
    correction to an original marked denominator. -/
theorem graph_left : (graph roof fills).thenMap (liftedRoof roof fills).left = toLine roof.left :=
  ((lines (ends := ends)).assoc _ _ _).symm.trans
    ((congrArg (fun a => a.thenMap (res roof fills)) (graph_intoPulled roof fills)).trans
      (factor_commutes X (w roof) fills (toLine roof.left) (P.models.id (old roof)) (P.models.id_then _).symm))

theorem graph_right : (graph roof fills).thenMap (liftedRoof roof fills).right = toLine roof.right :=
  ((lines (ends := ends)).assoc _ _ _).symm.trans
    ((congrArg (fun a => a.thenMap (toLine roof.right)) (graph_intoGlued roof fills)).trans
      ((lines (ends := ends)).id_then _))

private abbrev renderRoof := render (transport ends) nativeMark spanMark
  (fun f covered => SignatureNativeVaryingSignedSpanCategory.transport_marked ends f covered) X Y

abbrev image : SpanRoof X Y := (renderRoof (X := X) (Y := Y)).obj (liftedRoof roof fills)

/-- The literal apex comparison, before rectifying its two protected
    endpoint-path triangles to strict roof triangles. -/
def apexComparison : (spans (ends := ends)).Hom roof.apex (image roof fills).apex :=
  (spans (ends := ends)).thenDo (centerRoute roof.apex) ((transport ends).map (graph roof fills))

private theorem triangle {Z : Model ends} (leg : Arrow (apex roof fills) Z)
    (sampled : Arrow (glued roof) Z)
    (same : (graph roof fills).thenMap leg = sampled) :
    (spans (ends := ends)).thenDo (apexComparison roof fills) ((transport ends).map leg) =
      (spans (ends := ends)).thenDo (centerRoute roof.apex) ((transport ends).map sampled) :=
  ((spans (ends := ends)).assoc _ _ _).trans
    (congrArg ((spans (ends := ends)).thenDo (centerRoute roof.apex))
      (((transport ends).map_comp (graph roof fills) leg).symm.trans (congrArg (transport ends).map same)))

/-- The actual chosen crossing route supplies the first endpoint of
    the left comparison. Its other endpoint agrees strictly with the
    lower evaluation of the chosen half path. -/
theorem crossing_left :
    evaluated (crossing roof.left) true =
      (spans (ends := ends)).thenDo (apexComparison roof fills) (image roof fills).left :=
  (crossing_center roof.left).trans
    (triangle roof fills (liftedRoof roof fills).left (toLine roof.left) (graph_left roof fills)).symm

/-- The same actual crossing calculation holds for the arbitrary
    outgoing leg, without a marking requirement there. -/
theorem crossing_right :
    evaluated (crossing roof.right) true =
      (spans (ends := ends)).thenDo (apexComparison roof fills) (image roof fills).right :=
  (crossing_center roof.right).trans
    (triangle roof fills (liftedRoof roof fills).right (toLine roof.right) (graph_right roof fills)).symm

private abbrev Q := includeMaps (D := spans (ends := ends)) spanMark
private abbrev loc := GuardedCarrierReflection.Localization.category (D := spans (ends := ends)) spanMark

private theorem evaluated_same {Z : Model ends} {apex : SignatureNativeVaryingReedySpans.JointSpan ends}
    {f : P.models.Hom apex.span.middle.old Z.old} (square : Square f) :
    (Q (ends := ends)).map (evaluated square false) = (Q (ends := ends)).map (evaluated square true) := by
  let E := Q (ends := ends)
  let lower := (SignatureNativeVaryingSignedPathFunctor.lower ends).component Z
  let upper := (SignatureNativeVaryingSignedPathFunctor.upper ends).component Z
  let start := SignatureNativeVaryingSpanPathTransposition.transpose square
  have endsEq : E.map ((transport ends).map lower) = E.map ((transport ends).map upper) :=
    congrArg (SignatureNativeVaryingReedySpans.localizedTransport ends).map
      (SignatureNativeVaryingSignedPathFunctor.evaluations_localized Z)
  exact (E.map_comp start ((transport ends).map lower)).trans
    ((congrArg ((loc (ends := ends)).thenDo (E.map start)) endsEq).trans
      (E.map_comp start ((transport ends).map upper)).symm)

private theorem left_localized :
    (loc (ends := ends)).thenDo ((Q (ends := ends)).map (apexComparison roof fills))
      ((Q (ends := ends)).map (image roof fills).left) = (Q (ends := ends)).map roof.left := by
  let E := Q (ends := ends)
  exact (E.map_comp _ _).symm.trans ((congrArg E.map (crossing_left roof fills).symm).trans
    ((evaluated_same (crossing roof.left)).symm.trans ((congrArg E.map (crossing_half roof.left)).trans
      ((evaluated_same (half roof.left)).trans (congrArg E.map (half_original roof.left))))))

private theorem right_localized :
    (loc (ends := ends)).thenDo ((Q (ends := ends)).map (apexComparison roof fills))
      ((Q (ends := ends)).map (image roof fills).right) = (Q (ends := ends)).map roof.right := by
  let E := Q (ends := ends)
  exact (E.map_comp _ _).symm.trans ((congrArg E.map (crossing_right roof fills).symm).trans
    ((evaluated_same (crossing roof.right)).symm.trans ((congrArg E.map (crossing_half roof.right)).trans
      ((evaluated_same (half roof.right)).trans (congrArg E.map (half_original roof.right))))))

/-- Although the apex comparison only has the proven path triangles
    before localization, it is itself inverted at the original marks. -/
def apexComparisonInverse : Inverse ((Q (ends := ends)).map (apexComparison roof fills)) := by
  let C := loc (ends := ends)
  let F := Q (ends := ends)
  let old := inverts spanMark roof.left roof.cover
  let new := inverts spanMark (image roof fills).left (image roof fills).cover
  have factors : F.map (apexComparison roof fills) = C.thenDo (F.map roof.left) new.inv := by
    apply Inverse.cancel_right new
    exact (left_localized roof fills).trans
      (((C.assoc _ _ _).trans ((congrArg (C.thenDo (F.map roof.left)) new.inv_forward).trans (C.then_id _))).symm)
  exact factors.symm ▸ composeInverse old ⟨F.map (image roof fills).left, new.inv_forward, new.forward_inv⟩

/-- A roof's two actual legs read as their fraction in the ordinary
    localization at the original span marks. -/
def fraction (roof : SpanRoof X Y) : (loc (ends := ends)).Hom ((transport ends).obj X) ((transport ends).obj Y) :=
  (loc (ends := ends)).thenDo (inverts spanMark roof.left roof.cover).inv ((Q (ends := ends)).map roof.right)

/-- The genuine marked lifted roof maps to the exact original ordinary
    fraction. Both left denominators are original marks; the two
    crossing paths give the needed comparisons in that localization. -/
theorem fraction_reads : fraction (image roof fills) = fraction roof := by
  let C := loc (ends := ends)
  let F := Q (ends := ends)
  let old := inverts spanMark roof.left roof.cover
  let new := inverts spanMark (image roof fills).left (image roof fills).cover
  let apex := F.map (apexComparison roof fills)
  have leftInv : C.thenDo old.inv apex = new.inv := by
    apply Inverse.cancel_right new
    exact (C.assoc _ _ _).trans
      ((congrArg (C.thenDo old.inv) (left_localized roof fills)).trans (old.inv_forward.trans new.inv_forward.symm))
  change C.thenDo new.inv (F.map (image roof fills).right) = C.thenDo old.inv (F.map roof.right)
  exact (congrArg (fun earlier => C.thenDo earlier (F.map (image roof fills).right)) leftInv.symm).trans
    ((C.assoc _ _ _).trans (congrArg (C.thenDo old.inv) (right_localized roof fills)))

end
end NatCubical.Glue.Sections.SignatureNativeSampledMarkedTransportRoof
