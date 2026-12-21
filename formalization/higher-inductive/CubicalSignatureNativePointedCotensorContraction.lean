import CubicalSignatureNativePointedCotensors
import CubicalSignatureNativePointedMappingPaths
import CubicalSignatureNativeUniverseCotensorContraction

namespace NatCubical.Glue.Sections.SignatureNativePointedCotensorContraction

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureAlgebraMapCubes (Parameters)
open SignatureNativePointedRoofs (Model Arrow category Refinement hypercovers components includeGraphs)
open SignatureNativePointedCotensors (model pointFamily constantArrow StrictCube)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Inverse)

universe u

noncomputable section

variable {B : Context.{u}} {A C : Model B}

section Clock

variable (target : Model B) (rank : Nat)

/-- Evaluation at zero preserves the actual constant name of the chosen point strictly. -/
def origin : Arrow (model target rank) target where
  value := SignatureNativeUniverseCotensorContraction.atOrigin target.family rank
  point_eq := by
    let collapse := SignatureNativeUniverseCotensorContraction.atOrigin target.family rank
    refine (congrArg (fun point => point.thenMap collapse.value) (constantArrow target rank).point_eq).symm.trans ?_
    exact congrArg (fun name => target.point.thenMap name.value)
      (SignatureNativeUniverseCotensorContraction.constantArrow_atOrigin target.family rank)

theorem constant_origin : (constantArrow target rank).thenMap (origin target rank) = Arrow.id target :=
  Arrow.ext (SignatureNativeUniverseCotensorContraction.constantArrow_atOrigin target.family rank)

/-- The whole unpointed clock cube fixes the actual named constant point on every probe. -/
def clockCube : StrictCube (model target rank) (model target rank) 1 where
  value := SignatureNativeUniverseCotensorContraction.deformationCube target.family rank
  point_eq := by
    apply Map.equal_of_apply_eq
    intro d probe
    let c := (constantArrow target rank).value.value
    have named : c.apply (target.point.apply probe.1) = (model target rank).point.apply probe.1 :=
      congrArg (fun map => map.apply probe.1) (constantArrow target rank).point_eq
    have stationary := congrArg (fun map => map.value.apply (target.point.apply probe.1, probe.2))
      (SignatureNativeUniverseCotensorContraction.deformationCube_fixed target.family rank)
    exact (congrArg (fun point => (SignatureNativeUniverseCotensorContraction.deformationCube target.family rank).value.apply
      (point, probe.2)) named.symm).trans (stationary.trans named)

/-- The fixed-point contraction is a relative line on the whole native model. -/
def clockLine : RelativeMapHomotopy (model target rank).family.family.projection (model target rank).family.family.projection :=
  SignatureNativeUniverseCotensorContraction.deformation target.family rank

theorem clockLine_lower : (clockLine target rank).atEnd false = ((origin target rank).thenMap (constantArrow target rank)).value :=
  SignatureNativeUniverseCotensorContraction.deformation_lower target.family rank

theorem clockLine_upper : (clockLine target rank).atEnd true = (Arrow.id (model target rank)).value :=
  SignatureNativeUniverseCotensorContraction.deformation_upper target.family rank

theorem clockLine_point {d : Nat} (point : B.At d) :
    (clockLine target rank).line ((model target rank).point.apply point) =
      (model target rank).family.family.total.restrict ((model target rank).point.apply point) CubeSub.weaken := by
  let clock : (representable 1).At (d+1) := Quot.mk _ (fun _ => .literal 0 true)
  let named := (model target rank).point
  let cube := clockCube target rank
  change cube.value.value.apply ((model target rank).family.family.total.restrict (named.apply point) CubeSub.weaken, clock) = _
  exact (congrArg (fun value => cube.value.value.apply (value, clock)) (named.natural point CubeSub.weaken)).trans
    ((congrArg (fun map => map.apply (B.restrict point CubeSub.weaken, clock)) cube.point_eq).trans
      (named.natural point CubeSub.weaken).symm)

end Clock

section Graphs

open SignatureNativePointedMappingPaths (CoherentMap factor factor_first factor_last factor_over factor_along)
open SignatureHypercoverSpanComposition (graph)
open SignatureHypercoverLocalization (refine_eq)
open RelativeMapHomotopy (stationary stationary_end)

variable (first : Arrow A C)

private def strictMap : CoherentMap A C :=
  ⟨first.value, stationary (pointFamily C),
    (congrArg FamilyMap.value (stationary_end (pointFamily C) false)).trans first.point_eq.symm,
    congrArg FamilyMap.value (stationary_end (pointFamily C) true)⟩

variable (line : RelativeMapHomotopy A.family.family.projection C.family.family.projection)
  (lower : line.atEnd false = first.value)

include lower in
private theorem starts : (line.atEnd false).value = (Map.identityMap A.family.family.total).thenMap first.value.value :=
  congrArg FamilyMap.value lower

private def factorName : Map A.family.family.total (strictMap first).apex.family.family.total :=
  factor first.value A.family.family.projection (Map.identityMap A.family.family.total) rfl line (starts first line lower)

variable (fixed : ∀ {d} (point : B.At d),
  line.line (A.point.apply point) = C.family.family.total.restrict (C.point.apply point) CubeSub.weaken)

private def pointedFactor : Arrow A (strictMap first).apex where
  value := ⟨factorName first line lower, fun point => congrArg (fun name => name.apply point)
    (factor_over first.value A.family.family.projection (Map.identityMap A.family.family.total) rfl line (starts first line lower))⟩
  point_eq := factor_along first.value A.family.family.projection (Map.identityMap A.family.family.total) rfl
    line (starts first line lower) A.point (Map.identityMap B) A.point (Map.equal_of_apply_eq A.sectionAt)
    (strictMap first).homotopy (strictMap first).lower rfl (fun point => fixed point)

private def refineGraph (last : Arrow A C) (upper : line.atEnd true = last.value) :
    Refinement (graph (hypercovers B) last) (strictMap first).toRoof where
  value := pointedFactor first line lower fixed
  left := Arrow.ext (FamilyMap.equal_of_value_eq fun point => congrArg (fun name => name.apply point)
    (factor_first first.value A.family.family.projection (Map.identityMap A.family.family.total) rfl line (starts first line lower)))
  right := Arrow.ext (FamilyMap.equal_of_value_eq fun point => congrArg (fun name => name.apply point)
    ((factor_last first.value A.family.family.projection (Map.identityMap A.family.family.total) rfl line
      (starts first line lower)).trans (congrArg FamilyMap.value upper)))

include lower fixed in
/-- A relative homotopy stationary at the distinguished point gives two genuinely pointed
    refinements into one small mapping-path roof. It therefore identifies the endpoint graphs. -/
theorem graph_path (last : Arrow A C) (upper : line.atEnd true = last.value) :
    (includeGraphs B).map first = (includeGraphs B).map last := by
  have fixedFirst {d : Nat} (point : B.At d) :
      (stationary first.value).line (A.point.apply point) =
        C.family.family.total.restrict (C.point.apply point) CubeSub.weaken :=
    congrArg (fun member => C.family.family.total.restrict member CubeSub.weaken)
      (congrArg (fun name => name.apply point) first.point_eq)
  let before := refineGraph first (stationary first.value) (stationary_end first.value false) (fun point => fixedFirst point)
    first (stationary_end first.value true)
  let after := refineGraph first line lower (fun point => fixed point) last upper
  exact (refine_eq before).trans (refine_eq after).symm

end Graphs

/-- The named constant arrow is invertible in the strict pointed roof localization. -/
def constantInverse (target : Model B) (rank : Nat) :
    Inverse (E := components B) ((includeGraphs B).map (constantArrow target rank)) where
  inv := (includeGraphs B).map (origin target rank)
  forward_inv := ((includeGraphs B).map_comp _ _).symm.trans
    ((congrArg (includeGraphs B).map (constant_origin target rank)).trans ((includeGraphs B).map_id target))
  inv_forward := ((includeGraphs B).map_comp _ _).symm.trans
    ((graph_path ((origin target rank).thenMap (constantArrow target rank)) (clockLine target rank)
      (clockLine_lower target rank) (fun _ => clockLine_point target rank _) (Arrow.id (model target rank))
      (clockLine_upper target rank)).trans ((includeGraphs B).map_id (model target rank)))

end
end NatCubical.Glue.Sections.SignatureNativePointedCotensorContraction
