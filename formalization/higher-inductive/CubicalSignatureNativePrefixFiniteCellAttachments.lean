import CubicalSignatureNativePrefixCellAttachment

namespace NatCubical.Glue.Sections.SignatureNativePrefixFiniteCellAttachments

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixCellAttachment (pushout seed cell glue descend)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u w

noncomputable section

/-- All the attaching maps in a family land in the same original seed. -/
structure Cell (S : Context.{u}) where
  guard : Context.{u}
  space : Context.{u}
  includeGuard : Map guard space
  boundary : Map guard S

def Cell.move {S T : Context.{u}} (cell : Cell S) (inclusion : Map S T) : Cell T :=
  ⟨cell.guard, cell.space, cell.includeGuard, cell.boundary.thenMap inclusion⟩

def coproduct {I : Type w} (parts : I → Context.{u}) : Presheaf.{max (u+1) w} where
  At d := (i : I) × (parts i).At d
  restrict point sub := ⟨point.1, (parts point.1).restrict point.2 sub⟩
  identity point := congrArg (Sigma.mk point.1) ((parts point.1).identity point.2)
  compose point first next := congrArg (Sigma.mk point.1) ((parts point.1).compose point.2 first next)
  congruent := fun {_ _} point {_ _} same => congrArg (Sigma.mk point.1) ((parts point.1).congruent point.2 same)

def insert {I : Type w} (parts : I → Context.{u}) (i : I) : Map (parts i) (coproduct parts) :=
  ⟨fun point => ⟨i, point⟩, fun _ _ => rfl⟩

def route {I : Type w} {parts : I → Context.{u}} {T : Context.{u}} (send : ∀ i, Map (parts i) T) :
    Map (coproduct parts) T :=
  ⟨fun point => (send point.1).apply point.2, fun point sub => (send point.1).natural point.2 sub⟩

section Universal

variable {S : Context.{u}} {n : Nat} (cells : Fin n → Cell S)

structure Cocone (T : Context.{u}) where
  onSeed : Map S T
  onCell : ∀ i, Map (cells i).space T
  agrees : ∀ i, (cells i).boundary.thenMap onSeed = (cells i).includeGuard.thenMap (onCell i)

/-- A concrete presentation retaining every original cell and its exact
    universal maps. -/
structure Presentation where
  total : Context.{u}
  component : Cocone cells total
  name : ∀ {T : Context.{u}}, Cocone cells T → Map total T
  seedRead : ∀ {T : Context.{u}} (data : Cocone cells T), component.onSeed.thenMap (name data) = data.onSeed
  cellRead : ∀ {T : Context.{u}} (data : Cocone cells T) (i : Fin n), (component.onCell i).thenMap (name data) = data.onCell i
  unique : ∀ {T : Context.{u}} (data : Cocone cells T) (candidate : Map total T),
    component.onSeed.thenMap candidate = data.onSeed →
    (∀ i, (component.onCell i).thenMap candidate = data.onCell i) → candidate = name data

namespace Presentation

variable {cells} (first next : Presentation cells)

def map : Map first.total next.total := first.name next.component

theorem map_seed : first.component.onSeed.thenMap (map first next) = next.component.onSeed := first.seedRead _

theorem map_cell (i : Fin n) : (first.component.onCell i).thenMap (map first next) = next.component.onCell i :=
  first.cellRead _ i

theorem ext {T : Context.{u}} {left right : Map first.total T}
    (seed : first.component.onSeed.thenMap left = first.component.onSeed.thenMap right)
    (cells : ∀ i, (first.component.onCell i).thenMap left = (first.component.onCell i).thenMap right) : left = right :=
  let data : Cocone _ T := ⟨first.component.onSeed.thenMap right, fun i => (first.component.onCell i).thenMap right,
    fun i => congrArg (fun move => move.thenMap right) (first.component.agrees i)⟩
  (first.unique data left seed cells).trans (first.unique data right rfl (fun _ => rfl)).symm

private theorem maps_cancel : (map first next).thenMap (map next first) = Map.identityMap first.total := by
  apply ext first
  · exact (congrArg (fun move => move.thenMap (map next first)) (map_seed first next)).trans (map_seed next first)
  · intro i
    exact (congrArg (fun move => move.thenMap (map next first)) (map_cell first next i)).trans (map_cell next first i)

def compare : Iso first.total next.total where
  forward := map first next
  backward := map next first
  backward_forward point := congrArg (fun move => move.apply point) (maps_cancel first next)
  forward_backward point := congrArg (fun move => move.apply point) (maps_cancel next first)

theorem compare_seed : first.component.onSeed.thenMap (compare first next).forward = next.component.onSeed := map_seed first next

theorem compare_cell (i : Fin n) : (first.component.onCell i).thenMap (compare first next).forward = next.component.onCell i :=
  map_cell first next i

/-- The comparison is over the original common base if the output
    parameter is evaluated on the given common slice cocone. -/
theorem compare_over {A : Context.{u}} (over : Cocone cells A) :
    (compare first next).forward.thenMap (next.name over) = first.name over := by
  apply first.unique over
  · exact (congrArg (fun move => move.thenMap (next.name over)) (compare_seed first next)).trans (next.seedRead over)
  · intro i
    exact (congrArg (fun move => move.thenMap (next.name over)) (compare_cell first next i)).trans (next.cellRead over i)

end Presentation
end Universal

section Simultaneous

variable {S : Context.{u}} {n : Nat} (cells : Fin n → Cell S)

private abbrev allGuards := coproduct (fun i => (cells i).guard)

private abbrev allCells := coproduct (fun i => (cells i).space)

private def includeAll : Map (allGuards cells) (allCells cells) :=
  route fun i => (cells i).includeGuard.thenMap (insert (fun i => (cells i).space) i)

private def boundaryAll : Map (allGuards cells) S := route fun i => (cells i).boundary

abbrev simultaneousTotal := pushout (includeAll cells) (boundaryAll cells)

private def assembled : Cocone cells (simultaneousTotal cells) where
  onSeed := seed (includeAll cells) (boundaryAll cells)
  onCell i := (insert (fun i => (cells i).space) i).thenMap (cell (includeAll cells) (boundaryAll cells))
  agrees i := congrArg (insert (fun i => (cells i).guard) i).thenMap (glue (includeAll cells) (boundaryAll cells))

private theorem route_agrees {T : Context.{u}} (data : Cocone cells T) :
    (boundaryAll cells).thenMap data.onSeed = (includeAll cells).thenMap (route data.onCell) :=
  Map.equal_of_apply_eq fun point => congrArg (fun move => move.apply point.2) (data.agrees point.1)

/-- Attach the actual coproduct of original guards and cells in one step. -/
def simultaneous : Presentation cells where
  total := simultaneousTotal cells
  component := assembled cells
  name data := descend (includeAll cells) (boundaryAll cells) data.onSeed (route data.onCell) (route_agrees cells data)
  seedRead _ := rfl
  cellRead _ _ := rfl
  unique data candidate old new := by
    apply SignatureNativePrefixCellAttachment.descend_unique (includeAll cells) (boundaryAll cells) _ _ _ candidate old
    exact Map.equal_of_apply_eq fun point => congrArg (fun move => move.apply point.2) (new point.1)

private theorem includeAll_mono (admitted : ∀ i d, Function.Injective (@(cells i).includeGuard.apply d)) :
    ∀ d, Function.Injective (@(includeAll cells).apply d) := by
  rintro d ⟨i, first⟩ ⟨j, next⟩ agrees
  change (⟨i, (cells i).includeGuard.apply first⟩ : (allCells cells).At d) = ⟨j, (cells j).includeGuard.apply next⟩ at agrees
  have equal := (Sigma.mk.inj agrees).1
  subst j
  exact congrArg (Sigma.mk i) (admitted i d (eq_of_heq (Sigma.mk.inj agrees).2))

theorem simultaneous_seed_mono (admitted : ∀ i d, Function.Injective (@(cells i).includeGuard.apply d)) (d : Nat) :
    Function.Injective (@(simultaneous cells).component.onSeed.apply d) :=
  SignatureNativePrefixCellAttachment.seed_mono (includeAll cells) (boundaryAll cells) (includeAll_mono cells admitted) d

theorem simultaneous_guard_iff (admitted : ∀ i d, Function.Injective (@(cells i).includeGuard.apply d))
    (i : Fin n) {d : Nat} (original : S.At d) (added : (cells i).space.At d) :
    (simultaneous cells).component.onSeed.apply original = ((simultaneous cells).component.onCell i).apply added ↔
      ∃ guard : (cells i).guard.At d, (cells i).includeGuard.apply guard = added ∧
        (cells i).boundary.apply guard = original := by
  have all := SignatureNativePrefixCellAttachment.seed_cell_iff (includeAll cells) (boundaryAll cells)
    (includeAll_mono cells admitted) original (⟨i, added⟩ : (allCells cells).At d)
  exact all.trans ⟨fun ⟨⟨j, guard⟩, intoCell, intoSeed⟩ => by
    have index : j = i := congrArg Sigma.fst intoCell
    subst j
    exact ⟨guard, eq_of_heq (Sigma.mk.inj intoCell).2, intoSeed⟩,
    fun ⟨guard, intoCell, intoSeed⟩ => ⟨⟨i, guard⟩, congrArg (Sigma.mk i) intoCell, intoSeed⟩⟩

end Simultaneous

section Successive

variable {S : Context.{u}} {n : Nat} (cells : Fin (n+1) → Cell S)

abbrev headTotal := pushout (cells 0).includeGuard (cells 0).boundary

private abbrev headSeed := seed (cells 0).includeGuard (cells 0).boundary

private abbrev headCell := cell (cells 0).includeGuard (cells 0).boundary

/-- Later attachments still use their original cells and guards; only
    their boundary maps are postcomposed with the seed inclusion. -/
def remaining (i : Fin n) : Cell (headTotal cells) := (cells i.succ).move (headSeed cells)

variable {T : Context.{u}} (data : Cocone cells T)

private def firstMap : Map (headTotal cells) T :=
  descend (cells 0).includeGuard (cells 0).boundary data.onSeed (data.onCell 0) (data.agrees 0)

private def tailData : Cocone (remaining cells) T where
  onSeed := firstMap cells data
  onCell i := data.onCell i.succ
  agrees i := data.agrees i.succ

variable (rest : Presentation (remaining cells))

private def accruedCell (i : Fin (n+1)) : Map (cells i).space rest.total :=
  Fin.cases (motive := fun i => Map (cells i).space rest.total)
    ((headCell cells).thenMap rest.component.onSeed) (fun later => rest.component.onCell later) i

private def accumulated : Cocone cells rest.total where
  onSeed := (headSeed cells).thenMap rest.component.onSeed
  onCell := accruedCell cells rest
  agrees i := Fin.cases
    (motive := fun i => (cells i).boundary.thenMap ((headSeed cells).thenMap rest.component.onSeed) =
      (cells i).includeGuard.thenMap (accruedCell cells rest i))
    (congrArg (fun move => move.thenMap rest.component.onSeed) (glue (cells 0).includeGuard (cells 0).boundary))
    (fun later => rest.component.agrees later) i

private def advance : Presentation cells where
  total := rest.total
  component := accumulated cells rest
  name data := rest.name (tailData cells data)
  seedRead data := congrArg (headSeed cells).thenMap (rest.seedRead (tailData cells data))
  cellRead data i := Fin.cases
    (motive := fun i => (accruedCell cells rest i).thenMap (rest.name (tailData cells data)) = data.onCell i)
    (congrArg (headCell cells).thenMap (rest.seedRead (tailData cells data)))
    (fun later => rest.cellRead (tailData cells data) later) i
  unique data candidate onSeed onCells := by
    apply rest.unique (tailData cells data) candidate
    · apply SignatureNativePrefixCellAttachment.ext (cells 0).includeGuard (cells 0).boundary
      · exact onSeed
      · exact onCells 0
    · exact fun i => onCells i.succ

/-- Attach in order. Every pending boundary remains a map from its same
    original guard over the common seed. -/
def successive : ∀ {S : Context.{u}} {n : Nat} (cells : Fin n → Cell S), Presentation cells
  | S, 0, _ => {
      total := S
      component := ⟨Map.identityMap S, fun i => i.elim0, fun i => i.elim0⟩
      name data := data.onSeed
      seedRead _ := rfl
      cellRead _ i := i.elim0
      unique _ _ given _ := given }
  | _, _+1, cells => advance cells (successive (remaining cells))

end Successive

section Comparison

variable {S : Context.{u}} {n : Nat} (cells : Fin n → Cell S)

/-- The simultaneous pushout and the successive attachments are strictly
    the same over their original seed and all named constructor cells. -/
def comparison : Iso (simultaneous cells).total (successive cells).total :=
  Presentation.compare (simultaneous cells) (successive cells)

theorem comparison_seed : (simultaneous cells).component.onSeed.thenMap (comparison cells).forward =
    (successive cells).component.onSeed :=
  Presentation.compare_seed (simultaneous cells) (successive cells)

theorem comparison_cell (i : Fin n) : ((simultaneous cells).component.onCell i).thenMap (comparison cells).forward =
    (successive cells).component.onCell i :=
  Presentation.compare_cell (simultaneous cells) (successive cells) i

theorem comparison_over {A : Context.{u}} (over : Cocone cells A) :
    (comparison cells).forward.thenMap ((successive cells).name over) = (simultaneous cells).name over :=
  Presentation.compare_over (simultaneous cells) (successive cells) over

/-- In the successive order, an old cube meets the named original cell
    exactly through its own original guard. -/
theorem successive_guard_iff (admitted : ∀ i d, Function.Injective (@(cells i).includeGuard.apply d))
    (i : Fin n) {d : Nat} (original : S.At d) (added : (cells i).space.At d) :
    (successive cells).component.onSeed.apply original = ((successive cells).component.onCell i).apply added ↔
      ∃ guard : (cells i).guard.At d, (cells i).includeGuard.apply guard = added ∧
        (cells i).boundary.apply guard = original := by
  rw [← simultaneous_guard_iff cells admitted i original added]
  have seedRead := congrArg (fun move => move.apply original) (comparison_seed cells)
  have cellRead := congrArg (fun move => move.apply added) (comparison_cell cells i)
  rw [← seedRead, ← cellRead]
  exact ⟨fun same => ((comparison cells).backward_forward ((simultaneous cells).component.onSeed.apply original)).symm.trans
    ((congrArg (comparison cells).backward.apply same).trans
      ((comparison cells).backward_forward (((simultaneous cells).component.onCell i).apply added))),
    fun same => congrArg (comparison cells).forward.apply same⟩

end Comparison

end
end NatCubical.Glue.Sections.SignatureNativePrefixFiniteCellAttachments
