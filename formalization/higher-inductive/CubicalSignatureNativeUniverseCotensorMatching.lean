import CubicalSignatureNativeUniverseCotensorAction
import CubicalSignatureKaposiKovacsDisplayedUniverse

namespace NatCubical.Glue.Sections.SignatureNativeUniverseCotensors

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open CubicalMaps (Iso)
open BrownDenominators (UniformFillers)
open SignatureNativeUniverseRelativeCotensor (postcomposeUniform)

universe u

noncomputable section

variable {A B : Context.{u}} {X : Fibrant.{u+1,u} A} {Y : Fibrant.{u+1,u} B} {base : Map A B}
  (arrow : FamilyMap X.family.projection Y.family.projection base)

/-- The literal matching request retains both the full target cube and
    the actual source arity at which that cube is read. -/
def matching : Map X.family.total (base.pullback Y.family.projection) where
  apply point := ⟨(arrow.value.apply point, X.family.projection.apply point), (arrow.over point).symm⟩
  natural point sub := Subtype.ext (Prod.ext (arrow.value.natural point sub) (X.family.projection.natural point sub))

private def fromMatch (lift : arrow.Lift) : Map (base.pullback Y.family.projection) X.family.total :=
  liftMap lift (base.pullbackForget Y.family.projection) (base.pullbackProjection Y.family.projection)
    (fun point => point.property.symm)

/-- A family with cartesian lifts is the exact literal matching target. -/
def matchingIso (lift : arrow.Lift) : Iso X.family.total (base.pullback Y.family.projection) where
  forward := matching arrow
  backward := fromMatch arrow lift
  backward_forward point := lift.ext (lift.lift_parameter _ _ (arrow.over point))
    (lift.lift_value _ _ (arrow.over point))
  forward_backward point := Subtype.ext (Prod.ext (lift.lift_value _ _ point.property.symm)
    (lift.lift_parameter _ _ point.property.symm))

private abbrev projection := Y.family.reindexFamilyMap base
private abbrev cartesian := Y.family.reindexLift base

/-- Regard the arbitrary-base arrow as a fixed-base map into the
    original displayed target pulled back to the source arity. -/
def overSource : FamilyMap X.family.projection (Y.reindex base).family.projection (Map.identityMap A) where
  value := liftMap cartesian X.family.projection arrow.value arrow.over
  over point := (cartesian (Y := Y) (base := base)).lift_parameter (X.family.projection.apply point)
    (arrow.value.apply point) (arrow.over point)

theorem overSource_reads {d : Nat} (point : X.family.total.At d) :
    projection.value.apply ((overSource arrow).value.apply point) = arrow.value.apply point :=
  (cartesian (Y := Y) (base := base)).lift_value (X.family.projection.apply point)
    (arrow.value.apply point) (arrow.over point)

private abbrev oldChart : Iso (Y.reindex base).family.total (base.pullback Y.family.projection) :=
  matchingIso (X := Y.reindex base) projection cartesian

private theorem oldChart_reads {d : Nat} (point : X.family.total.At d) :
    (oldChart (Y := Y) (base := base)).forward.apply ((overSource arrow).value.apply point) = (matching arrow).apply point :=
  Subtype.ext (Prod.ext (overSource_reads arrow point) ((overSource arrow).over point))

private def relativeUniform (uniform : UniformFillers (over := matching arrow) Cofibrations.original) :
    UniformFillers (over := (overSource arrow).value) Cofibrations.original :=
  let chart := oldChart (Y := Y) (base := base)
  UniformFillers.retract {
    intoDomain := Map.identityMap X.family.total
    backDomain := Map.identityMap X.family.total
    intoBase := chart.forward
    backBase := chart.backward
    intoSquare point := (oldChart_reads arrow point).symm
    backSquare point := (chart.backward_forward ((overSource arrow).value.apply point)).symm.trans
      (congrArg chart.backward.apply (oldChart_reads arrow point))
    domainCancel _ := rfl
    baseCancel := chart.backward_forward } uniform

variable (rank : Nat)

/-- The cotensored reindexing is identified with the actual pullback of
    the cotensored target, including both strict matching coordinates. -/
abbrev reindexMatchingIso (Y : Fibrant.{u+1,u} B) (base : Map A B) (rank : Nat) :
    Iso (cotensor (Y.reindex base) rank).family.total (base.pullback (cotensor Y rank).family.projection) :=
  matchingIso (X := cotensor (Y.reindex base) rank) (Y := cotensor Y rank)
    (reindexAction Y base rank) (reindexChart Y base rank)

private theorem cotensor_reads {d : Nat} (point : (cotensor X rank).family.total.At d) :
    (reindexMatchingIso Y base rank).forward.apply ((action (overSource arrow) rank).value.apply point) =
      (matching (action arrow rank)).apply point := by
  apply Subtype.ext
  apply Prod.ext
  · apply asCube_injective Y rank
    exact (action_block (X := Y.reindex base) projection rank _).trans
      ((congrArg projection.value.apply (action_block (overSource arrow) rank point)).trans
        ((overSource_reads arrow (asCube X rank point)).trans (action_block arrow rank point).symm))
  · rfl

private def cotensorRelativeUniform (uniform : UniformFillers (over := matching arrow) Cofibrations.original) :
    UniformFillers (over := (action (overSource arrow) rank).value) Cofibrations.original := by
  rw [action_fixed]
  exact postcomposeUniform (overSource arrow) rank (relativeUniform arrow uniform)

/-- Uniform fillers for the original actual matching map yield uniform
    fillers for the whole cotensored matching map over the same arity arrow. -/
def matchingUniform (uniform : UniformFillers (over := matching arrow) Cofibrations.original) :
    UniformFillers (over := matching (action arrow rank)) Cofibrations.original :=
  let chart := reindexMatchingIso Y base rank
  UniformFillers.retract {
    intoDomain := Map.identityMap (cotensor X rank).family.total
    backDomain := Map.identityMap (cotensor X rank).family.total
    intoBase := chart.backward
    backBase := chart.forward
    intoSquare point := (chart.backward_forward ((action (overSource arrow) rank).value.apply point)).symm.trans
      (congrArg chart.backward.apply (cotensor_reads arrow rank point))
    backSquare point := (cotensor_reads arrow rank point).symm
    domainCancel _ := rfl
    baseCancel := chart.forward_backward } (cotensorRelativeUniform arrow rank uniform)

end
end NatCubical.Glue.Sections.SignatureNativeUniverseCotensors
