import CubicalSignatureNativePrefixDirectedBaseChange

namespace NatCubical.Glue.Sections.SignatureNativePrefixDirectedSlice

open PrincipalMatching (DirectedStages)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe z u v w x

variable {stages : DirectedStages.{z}}

/-- A natural transformation of directed presheaf diagrams with the same stage order. -/
structure ChainMap (X : Chain.{z,u} stages) (Y : Chain.{z,v} stages) where
  atStage : ∀ a, Map (X.stage a) (Y.stage a)
  natural : ∀ {a b} (step : stages.reaches a b),
    (X.advance step).thenMap (atStage b) = (atStage a).thenMap (Y.advance step)

namespace ChainMap

variable {X : Chain.{z,u} stages} {Y : Chain.{z,v} stages} (map : ChainMap X Y)

theorem natural_at {a b : stages.Stage} (step : stages.reaches a b) {d : Nat} (point : (X.stage a).At d) :
    (map.atStage b).apply ((X.advance step).apply point) = (Y.advance step).apply ((map.atStage a).apply point) :=
  congrArg (fun part => part.apply point) (map.natural step)

def colimitCone : Cocone X Y.colimit where
  maps a := (map.atStage a).thenMap (Y.inclusion a)
  compatible step := (congrArg (fun arrow => arrow.thenMap (Y.inclusion _)) (map.natural step)).trans
    (congrArg (map.atStage _).thenMap (Y.inclusion_advance step))

abbrev colimit : Map X.colimit Y.colimit := map.colimitCone.factor

theorem colimit_reads (a : stages.Stage) :
    (X.inclusion a).thenMap map.colimit = (map.atStage a).thenMap (Y.inclusion a) := rfl

end ChainMap

namespace Chain

variable (X : Chain.{z,u} stages)

theorem advance_equal {a b c e : stages.Stage} {d : Nat} {first : (X.stage a).At d} {next : (X.stage b).At d}
    (fromFirst : stages.reaches a c) (fromNext : stages.reaches b c) (later : stages.reaches c e)
    (same : (X.advance fromFirst).apply first = (X.advance fromNext).apply next) :
    (X.advance (stages.trans fromFirst later)).apply first = (X.advance (stages.trans fromNext later)).apply next :=
  (X.compose fromFirst later first).symm.trans
    ((congrArg (X.advance later).apply same).trans (X.compose fromNext later next))

end Chain

namespace Pullback

variable {X : Chain.{z,u} stages} {Y : Chain.{z,v} stages} {Z : Chain.{z,w} stages}
variable (left : ChainMap X Z) (right : ChainMap Y Z)

abbrev atStage (a : stages.Stage) : Presheaf.{max u v} := (right.atStage a).pullback (left.atStage a)

def advance {a b : stages.Stage} (step : stages.reaches a b) : Map (atStage left right a) (atStage left right b) where
  apply point := ⟨((X.advance step).apply point.val.1, (Y.advance step).apply point.val.2),
    (right.natural_at step point.val.2).trans
      ((congrArg (Z.advance step).apply point.property).trans (left.natural_at step point.val.1).symm)⟩
  natural point sub := Subtype.ext (Prod.ext ((X.advance step).natural point.val.1 sub)
    ((Y.advance step).natural point.val.2 sub))

/-- The diagram of literal pullbacks at the original stages. -/
def diagram : Chain.{z,max u v} stages where
  stage := atStage left right
  advance := advance left right
  identity point := Subtype.ext (Prod.ext (X.identity point.val.1) (Y.identity point.val.2))
  compose first next point := Subtype.ext (Prod.ext (X.compose first next point.val.1)
    (Y.compose first next point.val.2))

def toLeft : ChainMap (diagram left right) X where
  atStage a := (right.atStage a).pullbackProjection (left.atStage a)
  natural _ := rfl

def toRight : ChainMap (diagram left right) Y where
  atStage a := (right.atStage a).pullbackForget (left.atStage a)
  natural _ := rfl

abbrev ofColimits : Presheaf.{max z u v} := right.colimit.pullback left.colimit

def stageComparison (a : stages.Stage) : Map (atStage left right a) (ofColimits left right) where
  apply point := ⟨((X.inclusion a).apply point.val.1, (Y.inclusion a).apply point.val.2),
    congrArg (Z.inclusion a).apply point.property⟩
  natural point sub := Subtype.ext (Prod.ext ((X.inclusion a).natural point.val.1 sub)
    ((Y.inclusion a).natural point.val.2 sub))

def cone : Cocone (diagram left right) (ofColimits left right) where
  maps := stageComparison left right
  compatible step := Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext
    (congrArg (fun part => part.apply point.val.1) (X.inclusion_advance step))
    (congrArg (fun part => part.apply point.val.2) (Y.inclusion_advance step)))

abbrev compare : Map (diagram left right).colimit (ofColimits left right) := (cone left right).factor

theorem compare_first :
    (compare left right).thenMap (right.colimit.pullbackProjection left.colimit) = (toLeft left right).colimit :=
  (diagram left right).ext fun _ => rfl

theorem compare_second :
    (compare left right).thenMap (right.colimit.pullbackForget left.colimit) = (toRight left right).colimit :=
  (diagram left right).ext fun _ => rfl

theorem compare_injective (d : Nat) : Function.Injective (@(compare left right).apply d) := by
  intro aPoint bPoint same
  obtain ⟨a, first, rfl⟩ := (diagram left right).represented aPoint
  obtain ⟨b, next, rfl⟩ := (diagram left right).represented bPoint
  have sameLeft : (X.inclusion a).apply first.val.1 = (X.inclusion b).apply next.val.1 :=
    congrArg (fun point => point.val.1) same
  have sameRight : (Y.inclusion a).apply first.val.2 = (Y.inclusion b).apply next.val.2 :=
    congrArg (fun point => point.val.2) same
  obtain ⟨c, ac, bc, equalLeft⟩ := (X.inclusion_equal_iff _ _).mp sameLeft
  obtain ⟨e, ae, be, equalRight⟩ := (Y.inclusion_equal_iff _ _).mp sameRight
  obtain ⟨f, cf, ef⟩ := stages.upper c e
  exact ((diagram left right).inclusion_equal_iff first next).mpr
    ⟨f, stages.trans ac cf, stages.trans bc cf, Subtype.ext (Prod.ext
      (X.advance_equal ac bc cf equalLeft) (Y.advance_equal ae be ef equalRight))⟩

theorem compare_surjective (d : Nat) : Function.Surjective (@(compare left right).apply d) := by
  intro point
  obtain ⟨a, x, ex⟩ := X.represented point.val.1
  obtain ⟨b, y, ey⟩ := Y.represented point.val.2
  obtain ⟨c, ac, bc⟩ := stages.upper a b
  let xc := (X.advance ac).apply x
  let yc := (Y.advance bc).apply y
  have readX : (X.inclusion c).apply xc = point.val.1 :=
    (congrArg (fun part => part.apply x) (X.inclusion_advance ac)).trans ex
  have readY : (Y.inclusion c).apply yc = point.val.2 :=
    (congrArg (fun part => part.apply y) (Y.inclusion_advance bc)).trans ey
  have inColimit :
      (Z.inclusion c).apply ((right.atStage c).apply yc) = (Z.inclusion c).apply ((left.atStage c).apply xc) :=
    (congrArg right.colimit.apply readY).trans (point.property.trans (congrArg left.colimit.apply readX).symm)
  obtain ⟨e, ce, _, equal⟩ := (Z.inclusion_equal_iff _ _).mp inColimit
  let xe := (X.advance ce).apply xc
  let ye := (Y.advance ce).apply yc
  have same : (right.atStage e).apply ye = (left.atStage e).apply xe :=
    (right.natural_at ce yc).trans (equal.trans (left.natural_at ce xc).symm)
  have readX' : (X.inclusion e).apply xe = point.val.1 :=
    (congrArg (fun part => part.apply xc) (X.inclusion_advance ce)).trans readX
  have readY' : (Y.inclusion e).apply ye = point.val.2 :=
    (congrArg (fun part => part.apply yc) (Y.inclusion_advance ce)).trans readY
  exact ⟨((diagram left right).inclusion e).apply ⟨(xe, ye), same⟩, Subtype.ext (Prod.ext readX' readY')⟩

/-- Directed colimits commute with pullbacks of diagrams of presheaves.
    The cospan equation is established at an actual common later stage. -/
noncomputable def iso : Iso (diagram left right).colimit (ofColimits left right) :=
  isoOfBijective (compare left right) fun d => ⟨compare_injective left right d, compare_surjective left right d⟩

theorem iso_forward_stage (a : stages.Stage) :
    ((diagram left right).inclusion a).thenMap (iso left right).forward = stageComparison left right a := rfl

theorem iso_backward_stage (a : stages.Stage) :
    (stageComparison left right a).thenMap (iso left right).backward = (diagram left right).inclusion a :=
  Map.equal_of_apply_eq fun point => (iso left right).backward_forward (((diagram left right).inclusion a).apply point)

section Slice

variable {A : Presheaf.{x}} (base : Over X A)

/-- Pulling back the common base projection along the left leg agrees
    strictly with the projection from the colimit pullback. -/
def over : Over (diagram left right) A where
  project a := ((toLeft left right).atStage a).thenMap (base.project a)
  compatible step := (congrArg (fun part => part.thenMap (base.project _)) ((toLeft left right).natural step)).trans
    (congrArg ((toLeft left right).atStage _).thenMap (base.compatible step))

abbrev targetProjection : Map (ofColimits left right) A :=
  (right.colimit.pullbackProjection left.colimit).thenMap base.projection

theorem compare_over : (compare left right).thenMap (targetProjection left right base) =
    (over left right base).projection :=
  (diagram left right).ext fun _ => rfl

def compareOver : FamilyMap (over left right base).projection (targetProjection left right base) (Map.identityMap A) :=
  ⟨compare left right, fun point => congrArg (fun part => part.apply point) (compare_over left right base)⟩

noncomputable def inverseOver :
    FamilyMap (targetProjection left right base) (over left right base).projection (Map.identityMap A) where
  value := (iso left right).backward
  over point := (congrArg (fun part => part.apply ((iso left right).backward.apply point))
    (compare_over left right base)).symm.trans
      (congrArg (targetProjection left right base).apply ((iso left right).forward_backward point))

end Slice

end Pullback

end NatCubical.Glue.Sections.SignatureNativePrefixDirectedSlice
