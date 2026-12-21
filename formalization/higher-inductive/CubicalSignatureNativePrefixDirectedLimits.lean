import CubicalSignatureNativePrefixDirectedSlice
import CubicalPrincipalMatchingTransfinite

namespace NatCubical.Glue.Sections.SignatureNativePrefixDirectedSlice

open PrincipalMatching (DirectedStages OrdinalShape)

universe z u v

variable {stages : DirectedStages.{z}}

namespace Chain

variable (chain : Chain.{z,u} stages)

/-- The old stages retain their actual carriers when a new last stage is added. -/
def topStage (tip : Presheaf.{u}) : stages.withTop.Stage → Presheaf.{u}
  | some a => chain.stage a
  | none => tip

variable {tip : Presheaf.{u}} (cone : Cocone chain tip)

private def topAdvance : ∀ {a b : stages.withTop.Stage}, stages.withTop.reaches a b →
    Map (chain.topStage tip a) (chain.topStage tip b)
  | some _, some _, step => chain.advance step
  | some a, none, _ => cone.maps a
  | none, none, _ => Map.identityMap tip
  | none, some _, unreachable => False.elim unreachable

/-- Joining any actual cocone as a new last stage. -/
def addTop : Chain.{z,u} stages.withTop where
  stage := chain.topStage tip
  advance := chain.topAdvance cone
  identity := by
    intro a d value
    cases a
    · rfl
    · exact chain.identity value
  compose := by
    intro a b c d first next value
    cases a <;> cases b <;> cases c <;>
      first
      | exact False.elim first
      | exact False.elim next
      | rfl
      | exact chain.compose first next value
      | exact congrArg (fun map => map.apply value) (cone.compatible first)

@[simp]
theorem addTop_earlier {a b : stages.Stage} (step : stages.reaches a b) :
    (chain.addTop cone).advance (a := some a) (b := some b) step = chain.advance step := rfl

@[simp]
theorem addTop_last (a : stages.Stage) :
    (chain.addTop cone).advance (DirectedStages.reaches_top stages (some a)) = cone.maps a := rfl

def colimitCocone : Cocone chain chain.colimit where
  maps := chain.inclusion
  compatible := chain.inclusion_advance

end Chain

namespace Over

variable {chain : Chain.{z,u} stages} {A : Presheaf.{v}} (source : Over chain A)
variable {tip : Presheaf.{u}} (cone : Cocone chain tip) (project : Map tip A)

/-- Extend an actual slice diagram at a specified compatible tip projection. -/
def addTop (projects : ∀ a, (cone.maps a).thenMap project = source.project a) : Over (chain.addTop cone) A where
  project
    | some a => source.project a
    | none => project
  compatible := by
    intro a b step
    cases a <;> cases b
    · rfl
    · exact False.elim step
    · exact projects _
    · exact source.compatible step

end Over

section Limit

variable (chain : Chain.{z,max z u} stages)

/-- A last stage given by the actual predecessor colimit, using a universe
    large enough to contain the predecessor indices. -/
def Chain.addLimit : Chain.{z,max z u} stages.withTop := chain.addTop chain.colimitCocone

@[simp]
theorem Chain.addLimit_earlier {a b : stages.Stage} (step : stages.reaches a b) :
    chain.addLimit.advance (a := some a) (b := some b) step = chain.advance step := rfl

@[simp]
theorem Chain.addLimit_last (a : stages.Stage) :
    chain.addLimit.advance (DirectedStages.reaches_top stages (some a)) = chain.inclusion a := rfl

variable {chain} {A : Presheaf.{v}} (source : Over chain A)

def Over.addLimit : Over chain.addLimit A :=
  source.addTop chain.colimitCocone source.projection source.inclusion_projection

@[simp]
theorem Over.addLimit_earlier (a : stages.Stage) : source.addLimit.project (some a) = source.project a := rfl

@[simp]
theorem Over.addLimit_last : source.addLimit.project none = source.projection := rfl

end Limit

namespace Ordinal

/-- Regard the entire ordinal shape as a directed stage set. -/
def allStages (order : OrdinalShape.{z}) (start : order.Index) : DirectedStages.{z} where
  Stage := order.Index
  reaches := order.atOrBefore
  start := start
  refl _ := Or.inl rfl
  trans := by
    intro a b c first next
    rcases first with rfl | first
    · exact next
    rcases next with rfl | next
    · exact Or.inr first
    · exact Or.inr (order.trans first next)
  upper a b := by
    rcases order.trichotomy a b with first | same | next
    · exact ⟨b, Or.inr first, Or.inl rfl⟩
    · exact ⟨b, Or.inl same, Or.inl rfl⟩
    · exact ⟨a, Or.inl rfl, Or.inr next⟩

variable {order : OrdinalShape.{z}} {start : order.Index}
variable (chain : Chain.{z,u} (allStages order start))
variable (cut : order.Index) (earlier : {a : order.Index // order.before a cut})

/-- The actual part of a directed ordinal diagram strictly below a noninitial cut. -/
def predecessors : Chain.{z,u} (order.predecessors cut earlier) where
  stage a := chain.stage a.val
  advance step := chain.advance step
  identity value := chain.identity value
  compose first next value := chain.compose first next value

/-- Original transition maps provide the canonical comparison from the
    predecessor colimit to the given cut stage. -/
def toCutCocone : Cocone (predecessors chain cut earlier) (chain.stage cut) where
  maps a := chain.advance (Or.inr a.property)
  compatible {_ b} step := chain.advance_compose step (Or.inr b.property)

abbrev toCut : Map (predecessors chain cut earlier).colimit (chain.stage cut) :=
  (toCutCocone chain cut earlier).factor

theorem toCut_inclusion (a : {a : order.Index // order.before a cut}) :
    ((predecessors chain cut earlier).inclusion a).thenMap (toCut chain cut earlier) =
      chain.advance (Or.inr a.property) := rfl

theorem toCut_mono {d : Nat}
    (incoming : ∀ a (below : order.before a cut),
      Function.Injective (@(chain.advance (Or.inr below)).apply d)) :
    Function.Injective (@(toCut chain cut earlier).apply d) := by
  intro left right same
  obtain ⟨a, value, rfl⟩ := (predecessors chain cut earlier).represented left
  obtain ⟨b, next, rfl⟩ := (predecessors chain cut earlier).represented right
  obtain ⟨c, first, second⟩ := (order.predecessors cut earlier).upper a b
  apply ((predecessors chain cut earlier).inclusion_equal_iff value next).mpr
  refine ⟨c, first, second, incoming c.val c.property ?_⟩
  exact (chain.compose first (Or.inr c.property) value).trans
    (same.trans (chain.compose second (Or.inr c.property) next).symm)

theorem toCut_surjective_iff {d : Nat} :
    Function.Surjective (@(toCut chain cut earlier).apply d) ↔
      ∀ (point : (chain.stage cut).At d), ∃ a, ∃ below : order.before a cut, ∃ value : (chain.stage a).At d,
        (chain.advance (Or.inr below)).apply value = point := by
  constructor
  · intro onto point
    obtain ⟨represented, rfl⟩ := onto point
    obtain ⟨a, value, rfl⟩ := (predecessors chain cut earlier).represented represented
    exact ⟨a.val, a.property, value, rfl⟩
  · intro covered point
    obtain ⟨a, below, value, found⟩ := covered point
    exact ⟨((predecessors chain cut earlier).inclusion ⟨a, below⟩).apply value, found⟩

variable {A : Presheaf.{v}} (source : Over chain A)

def restrictOver : Over (predecessors chain cut earlier) A where
  project a := source.project a.val
  compatible step := source.compatible step

def toCutOver : FamilyMap (restrictOver chain cut earlier source).projection (source.project cut)
    (Map.identityMap A) :=
  (⟨toCutCocone chain cut earlier, fun a => source.compatible (Or.inr a.property)⟩ :
    SliceCocone (restrictOver chain cut earlier source) (source.project cut) (Map.identityMap A)).factor

@[simp]
theorem toCutOver_value : (toCutOver chain cut earlier source).value = toCut chain cut earlier := rfl

end Ordinal

end NatCubical.Glue.Sections.SignatureNativePrefixDirectedSlice
