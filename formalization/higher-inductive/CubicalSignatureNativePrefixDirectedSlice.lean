import CubicalPrincipalMatchingSupport
import CubicalKanBaseChange

namespace NatCubical.Glue.Sections.SignatureNativePrefixDirectedSlice

open PrincipalMatching (SortCategory Diagram DiagramMap DirectedStages DiagramChain)

universe z u v w x s

private def one : SortCategory.{0,0} where
  Obj := PUnit
  Hom _ _ := PUnit
  id _ := PUnit.unit
  thenDo _ _ := PUnit.unit
  id_then _ := rfl
  then_id _ := rfl
  assoc _ _ _ := rfl

private def diagram (X : Presheaf.{u}) : Diagram.{0,0,u} one where
  carrier _ := X
  arrow _ := Map.identityMap X
  identity _ := rfl
  compose _ _ _ := rfl

private def diagramMap {X : Presheaf.{u}} {Y : Presheaf.{v}} (map : Map X Y) : DiagramMap (diagram X) (diagram Y) where
  component _ := map
  commutes _ _ := rfl

/-- A directed diagram of actual cubical presheaves. -/
structure Chain (stages : DirectedStages.{z}) where
  stage : stages.Stage → Presheaf.{u}
  advance : ∀ {a b}, stages.reaches a b → Map (stage a) (stage b)
  identity : ∀ {a d} (value : (stage a).At d), (advance (stages.refl a)).apply value = value
  compose : ∀ {a b c d} (first : stages.reaches a b) (next : stages.reaches b c)
    (value : (stage a).At d), (advance next).apply ((advance first).apply value) =
      (advance (stages.trans first next)).apply value

variable {stages : DirectedStages.{z}}

namespace Chain

variable (chain : Chain.{z,u} stages)

private def actual : DiagramChain stages one where
  stage a := diagram (chain.stage a)
  advance step := diagramMap (chain.advance step)
  identity value := chain.identity value
  compose first next value := chain.compose first next value

theorem advance_identity (a : stages.Stage) : chain.advance (stages.refl a) = Map.identityMap (chain.stage a) :=
  Map.equal_of_apply_eq fun point => chain.identity point

theorem advance_compose {a b c : stages.Stage} (first : stages.reaches a b) (next : stages.reaches b c) :
    (chain.advance first).thenMap (chain.advance next) = chain.advance (stages.trans first next) :=
  Map.equal_of_apply_eq fun point => chain.compose first next point

/-- The pointwise quotient by equality at a common later stage. -/
abbrev colimit : Presheaf.{max z u} := chain.actual.colimit.carrier PUnit.unit

def inclusion (a : stages.Stage) : Map (chain.stage a) chain.colimit :=
  (chain.actual.inclusion a).component PUnit.unit

theorem inclusion_advance {a b : stages.Stage} (step : stages.reaches a b) :
    (chain.advance step).thenMap (chain.inclusion b) = chain.inclusion a :=
  Map.equal_of_apply_eq fun point => chain.actual.include_move step point

theorem represented {d : Nat} (point : chain.colimit.At d) :
    ∃ a, ∃ original : (chain.stage a).At d, (chain.inclusion a).apply original = point :=
  chain.actual.represented point

theorem inclusion_equal_iff {a b : stages.Stage} {d : Nat} (left : (chain.stage a).At d)
    (right : (chain.stage b).At d) :
    (chain.inclusion a).apply left = (chain.inclusion b).apply right ↔
      ∃ c, ∃ first : stages.reaches a c, ∃ next : stages.reaches b c,
        (chain.advance first).apply left = (chain.advance next).apply right :=
  chain.actual.include_equal_iff left right

/-- Joint representatives for a possibly infinite table of cubes, using
    a common bound for that table's index type. -/
theorem representatives {Support : Type s} (bounded : stages.HasCommonBound Support)
    (dimension : Support → Nat) (points : ∀ part, chain.colimit.At (dimension part)) :
    ∃ a, ∃ originals : ∀ part, (chain.stage a).At (dimension part),
      ∀ part, (chain.inclusion a).apply (originals part) = points part :=
  chain.actual.lift_bounded bounded (fun _ => PUnit.unit) dimension points

theorem represented_finite {count : Nat} (dimension : Fin count → Nat)
    (points : ∀ part, chain.colimit.At (dimension part)) :
    ∃ a, ∃ originals : ∀ part, (chain.stage a).At (dimension part),
      ∀ part, (chain.inclusion a).apply (originals part) = points part :=
  chain.actual.lift_finite (fun _ => PUnit.unit) dimension points

/-- Equations of bounded support hold together at one later stage. -/
theorem equal_bounded {Support : Type s} (bounded : stages.HasCommonBound Support)
    {a b : stages.Stage} (dimension : Support → Nat) (left : ∀ part, (chain.stage a).At (dimension part))
    (right : ∀ part, (chain.stage b).At (dimension part))
    (agrees : ∀ part, (chain.inclusion a).apply (left part) = (chain.inclusion b).apply (right part)) :
    ∃ c, ∃ first : stages.reaches a c, ∃ next : stages.reaches b c, ∀ part,
      (chain.advance first).apply (left part) = (chain.advance next).apply (right part) :=
  chain.actual.equal_bounded bounded (fun _ => PUnit.unit) dimension left right agrees

theorem equal_finite {a b : stages.Stage} {count : Nat} (dimension : Fin count → Nat)
    (left : ∀ part, (chain.stage a).At (dimension part))
    (right : ∀ part, (chain.stage b).At (dimension part))
    (agrees : ∀ part, (chain.inclusion a).apply (left part) = (chain.inclusion b).apply (right part)) :
    ∃ c, ∃ first : stages.reaches a c, ∃ next : stages.reaches b c, ∀ part,
      (chain.advance first).apply (left part) = (chain.advance next).apply (right part) :=
  chain.actual.equal_finite (fun _ => PUnit.unit) dimension left right agrees

theorem inclusion_mono
    (monic : ∀ {a b} (step : stages.reaches a b) (d : Nat), Function.Injective (@(chain.advance step).apply d))
    (a : stages.Stage) (d : Nat) : Function.Injective (@(chain.inclusion a).apply d) := by
  intro first next identified
  obtain ⟨c, earlier, _, same⟩ := (chain.inclusion_equal_iff first next).mp identified
  exact monic earlier d same

theorem ext {T : Presheaf.{v}} {left right : Map chain.colimit T}
    (components : ∀ a, (chain.inclusion a).thenMap left = (chain.inclusion a).thenMap right) : left = right := by
  apply Map.equal_of_apply_eq
  intro d point
  obtain ⟨a, value, rfl⟩ := chain.represented point
  exact congrArg (fun map => map.apply value) (components a)

end Chain

variable (chain : Chain.{z,u} stages)

/-- A cocone of actual stage maps with every transition respected. -/
structure Cocone (T : Presheaf.{v}) where
  maps : ∀ a, Map (chain.stage a) T
  compatible : ∀ {a b} (step : stages.reaches a b), (chain.advance step).thenMap (maps b) = maps a

namespace Cocone

variable {chain} {T : Presheaf.{v}} (cone : Cocone chain T)

private def actual : chain.actual.Cocone (diagram T) where
  maps a := diagramMap (cone.maps a)
  compatible step value := congrArg (fun map => map.apply value) (cone.compatible step)

def factor : Map chain.colimit T := cone.actual.factor.component PUnit.unit

theorem factor_inclusion (a : stages.Stage) : (chain.inclusion a).thenMap cone.factor = cone.maps a := rfl

theorem factor_unique (map : Map chain.colimit T) (onStage : ∀ a, (chain.inclusion a).thenMap map = cone.maps a) :
    map = cone.factor := chain.ext fun a => (onStage a).trans (cone.factor_inclusion a).symm

theorem ext {first next : Cocone chain T} (maps : first.maps = next.maps) : first = next := by
  cases first
  cases next
  cases maps
  rfl

def read (map : Map chain.colimit T) : Cocone chain T where
  maps a := (chain.inclusion a).thenMap map
  compatible step := congrArg (fun part => part.thenMap map) (chain.inclusion_advance step)

theorem factor_read (map : Map chain.colimit T) : (read map).factor = map :=
  ((read map).factor_unique map (fun _ => rfl)).symm

theorem read_factor : read cone.factor = cone := ext (funext fun a => cone.factor_inclusion a)

end Cocone

/-- Projections of all stages to a common slice base. -/
structure Over (A : Presheaf.{v}) where
  project : ∀ a, Map (chain.stage a) A
  compatible : ∀ {a b} (step : stages.reaches a b), (chain.advance step).thenMap (project b) = project a

namespace Over

variable {chain} {A : Presheaf.{v}} (source : Over chain A)

abbrev cocone : Cocone chain A where
  maps := source.project
  compatible := source.compatible

abbrev projection : Map chain.colimit A := source.cocone.factor

theorem inclusion_projection (a : stages.Stage) : (chain.inclusion a).thenMap source.projection = source.project a :=
  source.cocone.factor_inclusion a

def includeStage (a : stages.Stage) : FamilyMap (source.project a) source.projection (Map.identityMap A) :=
  ⟨chain.inclusion a, fun point => congrArg (fun map => map.apply point) (source.inclusion_projection a)⟩

theorem represented_fibre {d : Nat} (point : chain.colimit.At d) (parameter : A.At d)
    (over : source.projection.apply point = parameter) :
    ∃ a, ∃ original : (chain.stage a).At d,
      (source.project a).apply original = parameter ∧ (chain.inclusion a).apply original = point := by
  obtain ⟨a, original, rfl⟩ := chain.represented point
  exact ⟨a, original, ((source.includeStage a).over original).symm.trans over, rfl⟩

/-- Joint representatives retain each specified base parameter strictly. -/
theorem representatives {Support : Type s} (bounded : stages.HasCommonBound Support) (dimension : Support → Nat)
    (points : ∀ part, chain.colimit.At (dimension part)) (parameter : ∀ part, A.At (dimension part))
    (over : ∀ part, source.projection.apply (points part) = parameter part) :
    ∃ a, ∃ original : ∀ part, (chain.stage a).At (dimension part), ∀ part,
      (source.project a).apply (original part) = parameter part ∧
        (chain.inclusion a).apply (original part) = points part := by
  obtain ⟨a, original, reads⟩ := chain.representatives bounded dimension points
  exact ⟨a, original, fun part =>
    ⟨((source.includeStage a).over (original part)).symm.trans
      ((congrArg source.projection.apply (reads part)).trans (over part)), reads part⟩⟩

end Over

section Relative

variable {chain} {A : Presheaf.{v}} {B : Presheaf.{w}} {T : Presheaf.{x}}
variable (source : Over chain A) (target : Map T B) (change : Map A B)

/-- A cocone of stage maps over one specified change of base. -/
structure SliceCocone where
  cocone : Cocone chain T
  projects : ∀ a, (cocone.maps a).thenMap target = (source.project a).thenMap change

namespace SliceCocone

variable {source target change} (data : SliceCocone source target change)

def stage (a : stages.Stage) : FamilyMap (source.project a) target change :=
  ⟨data.cocone.maps a, fun point => congrArg (fun map => map.apply point) (data.projects a)⟩

def factor : FamilyMap source.projection target change where
  value := data.cocone.factor
  over point := by
    have commutes : data.cocone.factor.thenMap target = source.projection.thenMap change :=
      chain.ext fun a =>
        (congrArg (fun map => map.thenMap target) (data.cocone.factor_inclusion a)).trans
          ((data.projects a).trans (congrArg (fun map => map.thenMap change) (source.inclusion_projection a)).symm)
    exact congrArg (fun map => map.apply point) commutes

theorem factor_inclusion (a : stages.Stage) : (chain.inclusion a).thenMap data.factor.value = (data.stage a).value :=
  data.cocone.factor_inclusion a

theorem factor_unique (map : FamilyMap source.projection target change)
    (pieces : ∀ a, (chain.inclusion a).thenMap map.value = (data.stage a).value) : map = data.factor :=
  FamilyMap.equal_of_value_eq fun point => congrArg (fun map => map.apply point) (data.cocone.factor_unique _ pieces)

def read (map : FamilyMap source.projection target change) : SliceCocone source target change where
  cocone := Cocone.read map.value
  projects a := Map.equal_of_apply_eq fun point =>
    (map.over ((chain.inclusion a).apply point)).trans
      (congrArg change.apply (congrArg (fun projection => projection.apply point) (source.inclusion_projection a)))

theorem factor_read (map : FamilyMap source.projection target change) : (read map).factor = map :=
  ((read map).factor_unique map (fun _ => rfl)).symm

theorem ext {first next : SliceCocone source target change} (cocone : first.cocone = next.cocone) : first = next := by
  cases first
  cases next
  cases cocone
  rfl

theorem read_factor : read data.factor = data := ext data.cocone.read_factor

end SliceCocone

end Relative
end NatCubical.Glue.Sections.SignatureNativePrefixDirectedSlice
