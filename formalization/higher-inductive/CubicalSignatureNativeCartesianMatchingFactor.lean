import CubicalSignatureNativeVaryingCartesianLine

namespace NatCubical.Glue.Sections.SignatureNativeCartesianMatchingFactor

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixUniverseModels (Model Arrow matchingTarget matchingMap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open CubicalMaps (Iso)
open BrownDenominators (UniformFillers)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} {X Y Z : Model S}
  (f : Arrow X Y) (g : Arrow Y Z) (cartesian : g.value.Lift)

private def forward : Map (matchingTarget f) (matchingTarget (f.thenMap g)) where
  apply point := ⟨(g.value.value.apply point.val.1, point.val.2),
    (congrArg (fun map => map.apply point.val.2) (S.change_comp f.old g.old)).trans
      ((congrArg (S.change g.old).apply point.property).trans (g.value.over point.val.1).symm)⟩
  natural point sub := Subtype.ext (Prod.ext (g.value.value.natural point.val.1 sub) rfl)

private theorem before_fits {d : Nat} (point : (matchingTarget (f.thenMap g)).At d) :
    Z.projection.apply point.val.1 = (S.change g.old).apply ((S.change f.old).apply point.val.2) :=
  point.property.symm.trans (congrArg (fun map => map.apply point.val.2) (S.change_comp f.old g.old))

private def lifted {d : Nat} (point : (matchingTarget (f.thenMap g)).At d) :=
  cartesian.lift ((S.change f.old).apply point.val.2) point.val.1 (before_fits f g point)

private def backward : Map (matchingTarget (f.thenMap g)) (matchingTarget f) where
  apply point := ⟨(lifted f g cartesian point, point.val.2),
    (cartesian.lift_parameter _ _ (before_fits f g point)).symm⟩
  natural point sub := by
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    refine cartesian.ext ?_ ?_
    · exact (Y.projection.natural (lifted f g cartesian point) sub).symm.trans
        ((congrArg (fun base => (S.space Y.old).restrict base sub)
          (cartesian.lift_parameter _ _ (before_fits f g point))).trans
            (((S.change f.old).natural point.val.2 sub).trans (cartesian.lift_parameter _ _ _).symm))
    · exact (g.value.value.natural (lifted f g cartesian point) sub).symm.trans
        ((congrArg (Z.total.restrict · sub) (cartesian.lift_value _ _ (before_fits f g point))).trans
          (cartesian.lift_value _ _ _).symm)

/-- Postcomposing by a genuinely Cartesian family arrow changes the
    native relative matching target by a strict cubical isomorphism. -/
def matchingComparison : Iso (matchingTarget f) (matchingTarget (f.thenMap g)) where
  forward := forward f g
  backward := backward f g cartesian
  backward_forward point := Subtype.ext (Prod.ext
    (cartesian.ext ((cartesian.lift_parameter _ _ _).trans point.property) (cartesian.lift_value _ _ _)) rfl)
  forward_backward point := Subtype.ext (Prod.ext (cartesian.lift_value _ _ (before_fits f g point)) rfl)

theorem matching_reads :
    (matchingMap f).thenMap (matchingComparison f g cartesian).forward = matchingMap (f.thenMap g) := rfl

include cartesian in
/-- Both original relative matching tests are equivalent without any
    assumptions on the old arrows or the endpoint fibres. -/
theorem uniform_iff :
    Nonempty (UniformFillers (over := matchingMap f) Cofibrations.original) ↔
      Nonempty (UniformFillers (over := matchingMap (f.thenMap g)) Cofibrations.original) := by
  let chart := matchingComparison f g cartesian
  constructor
  · rintro ⟨uniform⟩
    exact ⟨UniformFillers.retract (larger := matchingMap f) {
      intoDomain := Map.identityMap _
      backDomain := Map.identityMap _
      intoBase := chart.backward
      backBase := chart.forward
      intoSquare point := (chart.backward_forward ((matchingMap f).apply point)).symm
      backSquare _ := rfl
      domainCancel _ := rfl
      baseCancel := chart.forward_backward } uniform⟩
  · rintro ⟨uniform⟩
    exact ⟨UniformFillers.retract (larger := matchingMap (f.thenMap g)) {
      intoDomain := Map.identityMap _
      backDomain := Map.identityMap _
      intoBase := chart.forward
      backBase := chart.backward
      intoSquare _ := rfl
      backSquare point := (chart.backward_forward ((matchingMap f).apply point)).symm
      domainCancel _ := rfl
      baseCancel := chart.backward_forward } uniform⟩

end
end NatCubical.Glue.Sections.SignatureNativeCartesianMatchingFactor
