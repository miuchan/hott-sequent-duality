import CubicalPrincipalMatchingColimit
import CubicalSignatureIdentityCompiler

namespace NatCubical.Glue.Sections.SignatureNativePrefixSliceSequence

open SignatureIdentityCompiler (Context)
open PrincipalMatching (SortCategory Diagram DiagramMap SuccessorSequence DiagramChain)

universe u

noncomputable section

private def one : SortCategory.{0,0} where
  Obj := PUnit
  Hom _ _ := PUnit
  id _ := PUnit.unit
  thenDo _ _ := PUnit.unit
  id_then _ := rfl
  then_id _ := rfl
  assoc _ _ _ := rfl

private def diagram (X : Context.{u}) : Diagram one where
  carrier _ := X
  arrow _ := Map.identityMap X
  identity _ := rfl
  compose _ _ _ := rfl

private def diagramMap {X Y : Context.{u}} (map : Map X Y) : DiagramMap (diagram X) (diagram Y) where
  component _ := map
  commutes _ _ := rfl

/-- An actual sequence of cubical presheaves and consecutive natural maps. -/
structure Chain where
  stage : Nat → Context.{u}
  next : ∀ n, Map (stage n) (stage (n + 1))

namespace Chain

variable (chain : Chain.{u})

private def sequence : SuccessorSequence one where
  stage n := diagram (chain.stage n)
  next n := diagramMap (chain.next n)

private abbrev actual := chain.sequence.chain

def advance {a b : Nat} (below : a ≤ b) : Map (chain.stage a) (chain.stage b) :=
  (chain.sequence.advance a b below).component PUnit.unit

theorem advance_refl (n : Nat) : chain.advance (Nat.le_refl n) = Map.identityMap (chain.stage n) :=
  Map.equal_of_apply_eq fun point => chain.sequence.advance_refl point

theorem advance_step {a b : Nat} (below : a ≤ b) :
    chain.advance (Nat.le_succ_of_le below) = (chain.advance below).thenMap (chain.next b) :=
  Map.equal_of_apply_eq fun point => chain.sequence.advance_step below point

theorem advance_compose {a b c : Nat} (first : a ≤ b) (next : b ≤ c) :
    (chain.advance first).thenMap (chain.advance next) = chain.advance (Nat.le_trans first next) :=
  Map.equal_of_apply_eq fun point => chain.sequence.advance_compose first next point

/-- The same pointwise eventual-equality quotient as the directed
    diagram colimit. No extra identifications are imposed. -/
abbrev colimit : Context.{u} := chain.actual.colimit.carrier PUnit.unit

def inclusion (n : Nat) : Map (chain.stage n) chain.colimit := (chain.actual.inclusion n).component PUnit.unit

theorem inclusion_advance {a b : Nat} (below : a ≤ b) :
    (chain.advance below).thenMap (chain.inclusion b) = chain.inclusion a :=
  Map.equal_of_apply_eq fun point => chain.actual.include_move below point

theorem inclusion_next (n : Nat) : (chain.next n).thenMap (chain.inclusion (n + 1)) = chain.inclusion n := by
  have immediate := (chain.advance_step (Nat.le_refl n)).trans
    (congrArg (fun map => map.thenMap (chain.next n)) (chain.advance_refl n))
  exact (congrArg (fun map => map.thenMap (chain.inclusion (n + 1))) immediate).symm.trans
    (chain.inclusion_advance (Nat.le_succ n))

theorem represented {d : Nat} (point : chain.colimit.At d) :
    ∃ n, ∃ original : (chain.stage n).At d, (chain.inclusion n).apply original = point :=
  chain.actual.represented point

theorem inclusion_equal_iff {a b d : Nat} (first : (chain.stage a).At d) (next : (chain.stage b).At d) :
    (chain.inclusion a).apply first = (chain.inclusion b).apply next ↔
      ∃ c, ∃ before : a ≤ c, ∃ after : b ≤ c,
        (chain.advance before).apply first = (chain.advance after).apply next :=
  chain.actual.include_equal_iff first next

/-- Any actual finite table of generalized cubes has representatives at
    one stage, including when its entries have different dimensions. -/
theorem represented_finite {count : Nat} (dimension : Fin count → Nat)
    (points : ∀ slot, chain.colimit.At (dimension slot)) :
    ∃ n, ∃ originals : ∀ slot, (chain.stage n).At (dimension slot),
      ∀ slot, (chain.inclusion n).apply (originals slot) = points slot :=
  chain.actual.lift_finite (fun _ => PUnit.unit) dimension points

/-- Finitely many actual equations between stage cubes already hold at
    one later stage. No monicity assumption is used here. -/
theorem equal_finite {a b count : Nat} (dimension : Fin count → Nat)
    (left : ∀ slot, (chain.stage a).At (dimension slot)) (right : ∀ slot, (chain.stage b).At (dimension slot))
    (agrees : ∀ slot, (chain.inclusion a).apply (left slot) = (chain.inclusion b).apply (right slot)) :
    ∃ n, ∃ first : a ≤ n, ∃ next : b ≤ n, ∀ slot,
      (chain.advance first).apply (left slot) = (chain.advance next).apply (right slot) :=
  chain.actual.equal_finite (fun _ => PUnit.unit) dimension left right agrees

theorem advance_mono (monic : ∀ n d, Function.Injective (@(chain.next n).apply d)) {a b : Nat} (below : a ≤ b)
    (d : Nat) : Function.Injective (@(chain.advance below).apply d) := by
  induction b with
  | zero =>
    have atZero : a = 0 := Nat.eq_zero_of_le_zero below
    subst a
    rw [chain.advance_refl]
    exact fun _ _ same => same
  | succ b ih =>
    by_cases same : a = b + 1
    · subst a
      rw [chain.advance_refl]
      exact fun _ _ same => same
    · have earlier : a ≤ b := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne below same)
      rw [chain.advance_step earlier]
      exact (monic b d).comp (ih earlier)

theorem inclusion_mono (monic : ∀ n d, Function.Injective (@(chain.next n).apply d)) (n d : Nat) :
    Function.Injective (@(chain.inclusion n).apply d) := by
  intro first next identified
  obtain ⟨c, earlier, _, same⟩ := (chain.inclusion_equal_iff first next).mp identified
  exact chain.advance_mono monic earlier d same

theorem ext {T : Context.{u}} {left right : Map chain.colimit T}
    (components : ∀ n, (chain.inclusion n).thenMap left = (chain.inclusion n).thenMap right) : left = right := by
  apply Map.equal_of_apply_eq
  intro d point
  obtain ⟨n, value, rfl⟩ := chain.represented point
  exact congrArg (fun map => map.apply value) (components n)

end Chain

variable (chain : Chain.{u})

/-- Consecutive compatibility suffices for a cocone on the whole sequence. -/
structure Cocone (T : Context.{u}) where
  maps : ∀ n, Map (chain.stage n) T
  successor : ∀ n, (chain.next n).thenMap (maps (n + 1)) = maps n

namespace Cocone

variable {chain} {T : Context.{u}} (cone : Cocone chain T)

theorem advance {a b : Nat} (below : a ≤ b) : (chain.advance below).thenMap (cone.maps b) = cone.maps a := by
  induction b with
  | zero =>
    have equal := Nat.eq_zero_of_le_zero below
    subst a
    rw [chain.advance_refl]
    rfl
  | succ b ih =>
    by_cases equal : a = b + 1
    · subst a
      rw [chain.advance_refl]
      rfl
    · have earlier : a ≤ b := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne below equal)
      rw [chain.advance_step earlier]
      exact (congrArg (chain.advance earlier).thenMap (cone.successor b)).trans (ih earlier)

private def actual : chain.actual.Cocone (diagram T) where
  maps n := diagramMap (cone.maps n)
  compatible below value := congrArg (fun map => map.apply value) (cone.advance below)

def factor : Map chain.colimit T := cone.actual.factor.component PUnit.unit

theorem factor_inclusion (n : Nat) : (chain.inclusion n).thenMap cone.factor = cone.maps n := rfl

theorem factor_unique (map : Map chain.colimit T) (onStage : ∀ n, (chain.inclusion n).thenMap map = cone.maps n) :
    map = cone.factor := chain.ext fun n => (onStage n).trans (cone.factor_inclusion n).symm

theorem ext {first next : Cocone chain T} (maps : first.maps = next.maps) : first = next := by
  cases first
  cases next
  cases maps
  rfl

end Cocone

/-- The projections of an actual sequence to its fixed slice base. -/
structure Over (A : Context.{u}) where
  project : ∀ n, Map (chain.stage n) A
  successor : ∀ n, (chain.next n).thenMap (project (n + 1)) = project n

namespace Over

variable {chain} {A : Context.{u}} (source : Over chain A)

abbrev cocone : Cocone chain A := ⟨source.project, source.successor⟩

abbrev projection : Map chain.colimit A := source.cocone.factor

theorem inclusion_projection (n : Nat) : (chain.inclusion n).thenMap source.projection = source.project n :=
  source.cocone.factor_inclusion n

def includeStage (n : Nat) : FamilyMap (source.project n) source.projection (Map.identityMap A) :=
  ⟨chain.inclusion n, fun point => congrArg (fun map => map.apply point) (source.inclusion_projection n)⟩

theorem represented_fibre {d : Nat} (point : chain.colimit.At d) (parameter : A.At d)
    (over : source.projection.apply point = parameter) :
    ∃ n, ∃ original : (chain.stage n).At d,
      (source.project n).apply original = parameter ∧ (chain.inclusion n).apply original = point := by
  obtain ⟨n, original, rfl⟩ := chain.represented point
  exact ⟨n, original, ((source.includeStage n).over original).symm.trans over, rfl⟩

end Over

section Relative

variable {chain} {A B T : Context.{u}} (source : Over chain A) (target : Map T B) (change : Map A B)

/-- A cocone of actual slice maps over the same specified change of base. -/
structure SliceCocone where
  cocone : Cocone chain T
  projects : ∀ n, (cocone.maps n).thenMap target = (source.project n).thenMap change

namespace SliceCocone

variable {source target change} (data : SliceCocone source target change)

def stage (n : Nat) : FamilyMap (source.project n) target change :=
  ⟨data.cocone.maps n, fun point => congrArg (fun map => map.apply point) (data.projects n)⟩

/-- The strict colimit map lies over the original base change. The map is
    the same factor obtained before forgetting the stage projections. -/
def factor : FamilyMap source.projection target change where
  value := data.cocone.factor
  over point := by
    have commutes : data.cocone.factor.thenMap target = source.projection.thenMap change :=
      chain.ext fun n =>
        (congrArg (fun map => map.thenMap target) (data.cocone.factor_inclusion n)).trans
          ((data.projects n).trans (congrArg (fun map => map.thenMap change) (source.inclusion_projection n)).symm)
    exact congrArg (fun map => map.apply point) commutes

theorem factor_inclusion (n : Nat) : (chain.inclusion n).thenMap data.factor.value = (data.stage n).value :=
  data.cocone.factor_inclusion n

theorem factor_unique (map : FamilyMap source.projection target change)
    (pieces : ∀ n, (chain.inclusion n).thenMap map.value = (data.stage n).value) : map = data.factor :=
  FamilyMap.equal_of_value_eq fun point => congrArg (fun map => map.apply point) (data.cocone.factor_unique _ pieces)

def read (map : FamilyMap source.projection target change) : SliceCocone source target change where
  cocone := ⟨fun n => (chain.inclusion n).thenMap map.value, fun n =>
    congrArg (fun part => part.thenMap map.value) (chain.inclusion_next n)⟩
  projects n := Map.equal_of_apply_eq fun point =>
    (map.over ((chain.inclusion n).apply point)).trans
      (congrArg change.apply (congrArg (fun projection => projection.apply point) (source.inclusion_projection n)))

theorem factor_read (map : FamilyMap source.projection target change) : (read map).factor = map :=
  ((read map).factor_unique map (fun _ => rfl)).symm

theorem ext {first next : SliceCocone source target change} (cocone : first.cocone = next.cocone) : first = next := by
  cases first
  cases next
  cases cocone
  rfl

theorem read_factor : read data.factor = data :=
  ext (Cocone.ext (funext fun n => data.cocone.factor_inclusion n))

end SliceCocone

end Relative

end
end NatCubical.Glue.Sections.SignatureNativePrefixSliceSequence
