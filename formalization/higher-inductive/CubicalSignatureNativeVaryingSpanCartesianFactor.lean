import CubicalSignatureNativeVaryingTransportCartesian
import CubicalSignatureNativeCartesianMatchingFactor

namespace NatCubical.Glue.Sections.SignatureNativeVaryingSpanCartesianFactor

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint Model)
open SignatureNativeVaryingReedySpans (JointSpan transport)
open SignatureNativeVaryingSignedSpanCategory (Move)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators
  (UniformFillers)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} {ends : Bool → Endpoint S}

private abbrev C := SignatureNativeVaryingReedySpans.category ends

private theorem leg_base (X : JointSpan ends) (side : Bool) {d : Nat} (point : X.span.middle.total.At d) :
    ((X.span.leg side).value.value.apply point).1 = point.1 :=
  ((X.span.leg side).value.over point).trans
    ((congrArg (fun change => (S.change change).apply point.1) (X.span.overId side)).trans
      (congrArg (fun map => map.apply point.1) (S.change_id X.span.middle.old)))

private theorem leg_reads {X Y : JointSpan ends} (f : (C (ends := ends)).Hom X Y)
    (side : Bool) {d : Nat} (point : X.span.middle.total.At d) :
    (Y.span.leg side).value.value.apply (f.middle.value.value.apply point) =
      ((ends side).change f.middle.old).value.apply ((X.span.leg side).value.value.apply point) :=
  congrArg (fun move => (SignatureNativePrefixUniverseModels.Arrow.value move).value.apply point) (f.signed side)

variable {W X Y : JointSpan ends} (h : (C (ends := ends)).Hom X Y) (cartesian : h.middle.value.Lift)
  (endsLift : ∀ side, ((ends side).change h.middle.old).Lift)
  (g : (C (ends := ends)).Hom W Y) (k : P.models.Hom W.span.middle.old X.span.middle.old)
  (over : g.middle.old = P.models.thenDo k h.middle.old)

include over in
private theorem factor_fits {d : Nat} (point : W.span.middle.total.At d) :
    Y.span.middle.projection.apply (g.middle.value.value.apply point) =
      (S.change h.middle.old).apply ((S.change k).apply point.1) :=
  (g.middle.value.over point).trans ((congrArg (fun f => (S.change f).apply point.1) over).trans
    (congrArg (fun map => map.apply point.1) (S.change_comp k h.middle.old)))

private def factorValue : FamilyMap W.span.middle.projection X.span.middle.projection (S.change k) :=
  ⟨liftMap cartesian (W.span.middle.projection.thenMap (S.change k)) g.middle.value.value (factor_fits h g k over),
    fun point => cartesian.lift_parameter _ _ (factor_fits h g k over point)⟩

private theorem factor_reads {d : Nat} (point : W.span.middle.total.At d) :
    h.middle.value.value.apply ((factorValue h cartesian g k over).value.apply point) =
      g.middle.value.value.apply point :=
  cartesian.lift_value _ _ (factor_fits h g k over point)

include endsLift in
private theorem factor_signed (side : Bool) {d : Nat} (point : W.span.middle.total.At d) :
    (X.span.leg side).value.value.apply ((factorValue h cartesian g k over).value.apply point) =
      ((ends side).change k).value.apply ((W.span.leg side).value.value.apply point) := by
  let a := (factorValue h cartesian g k over).value.apply point
  let b := (W.span.leg side).value.value.apply point
  apply (endsLift side).ext
  · exact (leg_base X side a).trans (((factorValue h cartesian g k over).over point).trans
      ((congrArg (S.change k).apply (leg_base W side point)).symm.trans (((ends side).change k).over b).symm))
  · exact (leg_reads h side a).symm.trans
      ((congrArg (Y.span.leg side).value.value.apply (factor_reads h cartesian g k over point)).trans
        ((leg_reads g side point).trans
          ((congrArg (fun old => ((ends side).change old).value.apply b) over).trans
            (congrArg (fun map => map.apply b) ((ends side).map_comp k h.middle.old)))))

/-- A refinement into an actual varying joint span factors through a
    Cartesian span map. Both original endpoint triangles follow from
    the Cartesian tests of their specified endpoint diagrams. -/
def factor : (C (ends := ends)).Hom W X where
  middle := ⟨k, factorValue h cartesian g k over⟩
  signed side := SignatureNativePrefixUniverseModels.Arrow.ext
    ((congrArg (P.models.thenDo k) (X.span.overId side)).trans ((P.models.then_id k).trans
      ((P.models.id_then k).symm.trans (congrArg (fun old => P.models.thenDo old k) (W.span.overId side).symm))))
    (Map.equal_of_apply_eq fun point => factor_signed h cartesian endsLift g k over side point)

theorem factor_commutes :
    (C (ends := ends)).thenDo (factor h cartesian endsLift g k over) h = g :=
  Move.ext ends (SignatureNativePrefixUniverseModels.Arrow.ext over.symm
    (Map.equal_of_apply_eq fun point => factor_reads h cartesian g k over point))

theorem factor_unique (candidate : (C (ends := ends)).Hom W X) (overCandidate : candidate.middle.old = k)
    (factors : (C (ends := ends)).thenDo candidate h = g) :
    candidate = factor h cartesian endsLift g k over := by
  refine Move.ext ends (SignatureNativePrefixUniverseModels.Arrow.ext overCandidate (Map.equal_of_apply_eq fun point => ?_))
  apply cartesian.ext
  · exact (candidate.middle.value.over point).trans
      ((congrArg (fun move => (S.change move).apply point.1) overCandidate).trans
        ((factorValue h cartesian g k over).over point).symm)
  · exact (congrArg (fun move => (Move.middle move).value.value.apply point) factors).trans
      (factor_reads h cartesian g k over point).symm

/-- The strict factor of an original marked refinement is marked when
    its specified earlier leg is marked. No mark of the endpoint
    projections to the terminal context is required. -/
theorem factor_marked (mark : SignatureNativeVaryingSignedSpanCategory.Marked ends g)
    (earlier : P.Marked k) : SignatureNativeVaryingSignedSpanCategory.Marked ends (factor h cartesian endsLift g k over) := by
  have composite : ((factor h cartesian endsLift g k over).middle.thenMap h.middle) = g.middle :=
    congrArg Move.middle (factor_commutes h cartesian endsLift g k over)
  exact ⟨earlier, (SignatureNativeCartesianMatchingFactor.uniform_iff
    (factor h cartesian endsLift g k over).middle h.middle cartesian).mpr
      (composite.symm ▸ mark.2)⟩

end
end NatCubical.Glue.Sections.SignatureNativeVaryingSpanCartesianFactor
