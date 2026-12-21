import CubicalSignatureNativePrefixDirectedSlice
import CubicalSignatureAdaptiveCoverLifting

namespace NatCubical.Glue.Sections.SignatureNativePrefixDirectedSlice

open PrincipalMatching (DirectedStages)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe z u v w

/-- Inverse cube functions of a natural, pointwise bijective map are natural. -/
noncomputable def isoOfBijective {X : Presheaf.{u}} {Y : Presheaf.{v}} (map : Map X Y)
    (bijective : ∀ d, Function.Injective (@map.apply d) ∧ Function.Surjective (@map.apply d)) : Iso X Y := by
  let inverse {d : Nat} (point : Y.At d) : X.At d := Classical.choose ((bijective d).2 point)
  have reads {d : Nat} (point : Y.At d) : map.apply (inverse point) = point :=
    Classical.choose_spec ((bijective d).2 point)
  refine ⟨map, ⟨@inverse, ?_⟩, fun point => (bijective _).1 (reads (map.apply point)), @reads⟩
  intro d e point sub
  apply (bijective e).1
  rw [← map.natural, reads, reads]

namespace BaseChange

variable {stages : DirectedStages.{z}} {chain : Chain.{z,u} stages}
variable {A : Presheaf.{v}} {B : Presheaf.{w}} (source : Over chain A) (change : Map B A)

def stage {a b : stages.Stage} (step : stages.reaches a b) :
    Map ((source.project a).pullback change) ((source.project b).pullback change) where
  apply point := ⟨(point.val.1, (chain.advance step).apply point.val.2),
    (congrArg (fun map => map.apply point.val.2) (source.compatible step)).trans point.property⟩
  natural point sub := Subtype.ext (Prod.ext rfl ((chain.advance step).natural point.val.2 sub))

/-- Every stage is the literal pullback over the new base. -/
def diagram : Chain.{z,max u w} stages where
  stage a := (source.project a).pullback change
  advance step := stage source change step
  identity point := Subtype.ext (Prod.ext rfl (chain.identity point.val.2))
  compose first next point := Subtype.ext (Prod.ext rfl (chain.compose first next point.val.2))

def over : Over (diagram source change) B where
  project a := (source.project a).pullbackProjection change
  compatible _ := rfl

def stageComparison (a : stages.Stage) :
    Map ((diagram source change).stage a) (source.projection.pullback change) where
  apply point := ⟨(point.val.1, (chain.inclusion a).apply point.val.2),
    (congrArg (fun map => map.apply point.val.2) (source.inclusion_projection a)).trans point.property⟩
  natural point sub := Subtype.ext (Prod.ext rfl ((chain.inclusion a).natural point.val.2 sub))

/-- The canonical map keeps the new base parameter and sends the old
    component into the original colimit. -/
def cone : Cocone (diagram source change) (source.projection.pullback change) where
  maps := stageComparison source change
  compatible step := Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext rfl
    (congrArg (fun map => map.apply point.val.2) (chain.inclusion_advance step)))

abbrev compare : Map (diagram source change).colimit (source.projection.pullback change) :=
  (cone source change).factor

theorem compare_stage (a : stages.Stage) :
    ((diagram source change).inclusion a).thenMap (compare source change) = stageComparison source change a := rfl

theorem compare_projection :
    (compare source change).thenMap (source.projection.pullbackProjection change) =
      (over source change).projection :=
  (diagram source change).ext fun _ => rfl

theorem compare_injective (d : Nat) : Function.Injective (@(compare source change).apply d) := by
  intro left right same
  obtain ⟨a, first, rfl⟩ := (diagram source change).represented left
  obtain ⟨b, next, rfl⟩ := (diagram source change).represented right
  have sameBase : first.val.1 = next.val.1 := congrArg (fun point => point.val.1) same
  have sameColimit : (chain.inclusion a).apply first.val.2 = (chain.inclusion b).apply next.val.2 :=
    congrArg (fun point => point.val.2) same
  obtain ⟨c, afterFirst, afterNext, sameValue⟩ := (chain.inclusion_equal_iff _ _).mp sameColimit
  exact ((diagram source change).inclusion_equal_iff first next).mpr
    ⟨c, afterFirst, afterNext, Subtype.ext (Prod.ext sameBase sameValue)⟩

theorem compare_surjective (d : Nat) : Function.Surjective (@(compare source change).apply d) := by
  intro point
  obtain ⟨a, original, named, reads⟩ := source.represented_fibre point.val.2 (change.apply point.val.1) point.property
  exact ⟨((diagram source change).inclusion a).apply ⟨(point.val.1, original), named⟩,
    Subtype.ext (Prod.ext rfl reads)⟩

/-- Base change commutes with the directed colimit of presheaves in the
    slice, with no monicity assumption on the transitions. -/
noncomputable def iso : Iso (diagram source change).colimit (source.projection.pullback change) :=
  isoOfBijective (compare source change) fun d => ⟨compare_injective source change d, compare_surjective source change d⟩

theorem iso_forward_stage (a : stages.Stage) :
    ((diagram source change).inclusion a).thenMap (iso source change).forward = stageComparison source change a := rfl

theorem iso_backward_stage (a : stages.Stage) :
    (stageComparison source change a).thenMap (iso source change).backward = (diagram source change).inclusion a :=
  Map.equal_of_apply_eq fun point => (iso source change).backward_forward ((diagram source change).inclusion a |>.apply point)

def compareOver : FamilyMap (over source change).projection (source.projection.pullbackProjection change)
    (Map.identityMap B) :=
  ⟨compare source change, fun point =>
    congrArg (fun map => map.apply point) (compare_projection source change)⟩

noncomputable def inverseOver : FamilyMap (source.projection.pullbackProjection change) (over source change).projection
    (Map.identityMap B) where
  value := (iso source change).backward
  over point := (congrArg (fun map => map.apply ((iso source change).backward.apply point))
    (compare_projection source change)).symm.trans
      (congrArg (source.projection.pullbackProjection change).apply ((iso source change).forward_backward point))

end BaseChange

end NatCubical.Glue.Sections.SignatureNativePrefixDirectedSlice
